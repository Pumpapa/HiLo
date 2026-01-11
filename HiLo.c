#include <stdio.h> // fprintf etc
#include <stdlib.h> // unint etc
#include <stdint.h> // uint8_t etc
#include <stdarg.h> // __VA_ARGS__ etc
#include <string.h> // strlen, strcpy
#include <wctype.h> // wide (unicode) chars in ID's

// determine nofargs for variadic macros https://stackoverflow.com/questions/2124339/c-preprocessor-va-args-number-of-arguments
//ToDo long macro use only for testing, remove check later
#define NOFARGS_AUX(_1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11, _12, _13, _14, _15, _16, _17, _18, _19, _20, _21, _22, _23, _24, _25, _26, _27, _28, _29, _30, _31, _32, _33, _34, _35, _36, _37, _38, _39, _40, _41, _42, _43, _44, _45, _46, _47, _48, _49, N, ...) N
#define COUNT(...) NOFARGS_AUX(__VA_ARGS__, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1)

void breakpoint() {//defined to be able to set a breakpoint in macros
    return;
}
#define assert(c, ...) do { if (!(c)) error(__VA_ARGS__); } while (0)
#define error(...) do { breakpoint(); fprintf(stderr, "***ERROR***\n"); fprintf(stderr, __VA_ARGS__); \
    fprintf(stderr, "\n"); fflush(stderr); exit(1); } while (0)
void nl() { // for debugging only
    fprintf( stdout, "\n");
}

/*****************************************\
|***           Tagged Values           ***|
\*****************************************/

enum tag {REF, SYM, NUM, DTA}; // Tagged values: 0 ref to node  1 symbol  2 number  3 other data

typedef uint32_t tval; // tagged value
typedef uint8_t byte;

typedef uint32_t idx; // negative index off memHi
typedef uint32_t off; // offset off memLo >>2
// Note: body addrs are at word boundaries, so 2 lsb's are always 0;
// they are shifted out to enlarge potential memory space to 16GB
// In theory, idx allows for 64 GB headerspace, off allows for 16 GB bodyspace

#define tag(t) (t&3)
int isREF(tval t) { return (((t)&3)==REF); }
int isNREF(tval t) { return (((t)&3)!=0); }
int isSYM(tval t) { return (((t)&3)==SYM); }
int isNUM(tval t) { return (((t)&3)==NUM); }
int isDTA(tval t) { return (((t)&3)==DTA); }

/*****************************************\
|***            File I/O               ***|
\*****************************************/

FILE *file;
int csz, fopn;
#define bsz 8*1024
char buf[bsz+1], *bufp;

void Fopen(char *nm) {
    strcpy(buf, nm);
    strcat(buf, ".hilo");
    file = fopen(buf, "r");
    if (!file) error("failed to open file: %s", buf);
    fopn = 1;
}
int Fget() {
    if (csz==0) {
        if (!fopn) return EOF; // error("no open file");
        bufp = buf;
        csz = fread(buf, 1, bsz, file);
        if (csz==0) {
            fclose(file);
            fopn=0;
            return EOF;
        }
    }
    csz--;
    return *bufp++;
}

/*****************************************\
|***           Node structure          ***|
\*****************************************/

typedef struct hdr {
    uint8_t flags : 8;
    unsigned int ar : 24;
    uint32_t sz : 32;
    idx nxt;
    off bdy;
} hdr, *href;

// References:
// idx: index of a hdr negative off memHi.
// off: shifted offset to a body, positive off memLo
// href: full pointer to hdr, bytes in body, child in body (tvals)

byte *memLo; href memHi; // forward, used in these aux functions

byte *Bref(off off) { return memLo+4*off; }
tval *Tref(off off) { return ((tval *)(memLo+4*off)); }
href Href(idx idx) { return memHi-idx; }
idx Idx(href h) { return memHi-h; }
off OffB(byte *b) { return (b-memLo)/4; }
off OffT(tval *t) { return (((byte *)(t))-memLo)/4; }

href decHref(tval t) { return Href(t/4); }
tval encHref(href h) { return 4*Idx(h); }
#define asNUM(i) (4*(i)+NUM)
#define asDTA(i) (4*(i)+DTA)
#define unTAGD(t) ((int)(t>>2))

#define noh memHi // empty list (no hdr) (tval:0)

enum gcmarks {ANCHD=0x04, FREE=0x08, PADD=0x10, MARK=0x20, BAGD=0x40, EXTD=0x80};

#define bitset(t,n) ((n)|=(t))
#define bitrst(t,n) ((n)&=(~(t)))
#define bithas(t,n) ((n)&(t))
#define bithsnt(t,n) (((n)&(t))==0)

int rawstrlen(uint8_t *p) { //
    int res = 1;
    while (*p++)
        res++;
    return res;
}
int pad(int i,int n) { // pad to next unit boundary, n is 2-power
    n -= 1;
    return (i&n) == 0 ? i : (i|n)+1;
}
int arity(href n) {
    return bithas(EXTD,n->flags) ? n->ar : (n->flags)&3;
}
int strsz(href n) {
    return bithas(EXTD,n->flags)
           ? n->sz
           : bithas(PADD,n->flags)
             ? ((byte *)(n))[1]
             : sizeof(hdr) - 1 - sizeof(tval) * ((n->flags)&3);
}
int bodysize(href n) {
    return sizeof(tval)*arity(n)+strsz(n);
}

#define Ci(hrf,i) C(hrf)[i]
tval *C(href n) { // array of children
    return bithas(EXTD,n->flags)
           ? Tref(n->bdy)
           : (tval *)( ((byte *)(n)) + sizeof(hdr) - sizeof(tval) * arity(n) );
}
#define ci(hrf,i) c(hrf)[i]
byte *c(href n) { // array of data bytes
    return bithas(EXTD,n->flags)
           ? Bref(n->bdy) + sizeof(tval)*n->ar
           : bithas(PADD,n->flags)
             ? ((byte *)(n))+2
             : ((byte *)(n))+1;
}

/*****************************************\
|*******                           *******|
|***           Memory Management       ***|
|*******                           *******|
\*****************************************/

// Because memory is finite, memory management must reclaim unused nodes to be able to build new nodes
// Nodes which are inaccessible are certain to be unused
// To find accessible nodes, GC (the Garbage Collector) identifies
// * nodes directly accessible from the engine state
// * or indirectly after recursive traversal of all children of accessible nodes
// the engine's components subscribe relevant variables for GC
// In each component these variables are initialised and maintained
// When a node is created in such a component, which may necessitate GC, GC starts by 'marking'
// those nodes.

// Every node has a header, which holds meta-data such as size and flags.

// * a 'small' node fits in the header itself and may contain up to 15 data bytes, or three tagged values,
//   or a combination not exceeding 15 bytes
// * a 'big' node has a separate body which contains tagged values and data bytes
// * usually

/*****************************************\
|***             Memory Layout         ***|
\*****************************************/

// Growing refers to the capability to create a node incrementally (see below).
// bodiesHi points beyond bodies, or the start of a growing node; here points beyond it

int MEMSIZE; // configured

int growing;
byte *memLo, *bodiesHi, *here;
href hdrsLo, memHi;
href freeHdrs;

/*****************************************\
|***              Headers              ***|
\*****************************************/

int NofAllocHdrs; // headers allocated at once (configured)
void allocHdrs(int n) {
    if (((byte *) (hdrsLo - n)) < here) {
        n = (((byte *) (hdrsLo)) - here) / sizeof(hdr);
    }
    assert(n>0,"can't allocate headers");
    for (int i = 1; i < n; i++) {
        (--hdrsLo)->flags = FREE;
        hdrsLo->nxt = Idx(freeHdrs);
        freeHdrs = hdrsLo;
    }
}

/*****************************************\
|***      Subscription + Cache         ***|
\*****************************************/

// Between creation of a node and placement in a persistent engine mechanism, the risk of
// premature garbage collection must be avoided. This is done by
// 1. subscribing nodes
// 2. placing nodes (temporarily) in a cache
// * When such nodes are persistent, across multiple functions, subscription is used
// * When larger numbers of nodes are created (for instance for testing) a cache is used

#define useCache() tval CP = 0, cv= 0; TSubscribe(&CP, &cv);
#define releaseCache() TUnsubscribe(&CP, &cv);
#define Ctnd(...)  (cv = tNODEt(__VA_ARGS__), CP = tNODEt(CP,cv), cv)
#define Cbnd(...)  (cv = bNODEt(__VA_ARGS__), CP = tNODEt(CP,cv), cv)
#define Cnd(...)  (cv = NODEt(__VA_ARGS__), CP = tNODEt(CP,cv), cv)

// Mark & sweep memory management uses client references to nodes that are in use ('roots')
// to separate client code from MM code, subscription is used: each variable that holds a node in use
// is subscribed while it holds a live reference and is unsubscribed afterwards

#define nofSubscribers 20 // no config, this is statically tied to program code. Increase on overflow.
void *HSubs[nofSubscribers];
void *TSubs[nofSubscribers];

#define HSubscribe(...) subscribe(HSubs,COUNT(__VA_ARGS__), __VA_ARGS__)
#define TSubscribe(...) subscribe(TSubs,COUNT(__VA_ARGS__), __VA_ARGS__)
void subscribe(void *A[],int len,...) {
    va_list vals;
    va_start(vals, len);
    for (int i=0, j=0; i<nofSubscribers; i++) {
        if (A[i]==0) {
            void *x = va_arg(vals, void *);
            //fprintf(stdout,"sub: %lx \n",(ulong)x);
            A[i] = x;
            if (++j<len) continue;
            va_end(vals);
            return;
        }
    }
    error("too many subscribers");
}
#define HUnsubscribe(...) unsubscribe(HSubs,COUNT(__VA_ARGS__), __VA_ARGS__)
#define TUnsubscribe(...) unsubscribe(TSubs,COUNT(__VA_ARGS__), __VA_ARGS__)
void unsubscribe(void *A[],int len,...) {
    va_list vals;
    va_start(vals, len);
    int j=0;
    void *xj;
    nextsubscriber:
    xj = va_arg(vals, void *);
    //fprintf(stdout, "uns: %lx \n",  (ulong) xj);
    for (int i = 0; i < nofSubscribers; i++) {
        if (A[i] == xj) {
            A[i] = 0;
            if (++j < len) goto nextsubscriber;
            va_end(vals);
            return;
        }
    }
    error("unknown subscriber");
}
void markq(tval n); // forward
void markSubscribers() {
    for (int i=0; i<nofSubscribers; i++) {
        if (HSubs[i]!=0) {
            href *hp = ((href *)(HSubs[i]));
            //fprintf(stdout, "mrk: %lx \n",  (ulong) hp);
            markq(encHref(*hp));
        }
        if (TSubs[i]!=0) {
            tval *tp = ((tval *)(TSubs[i]));
            //fprintf(stdout, "mrk: %lx \n",  (ulong) tp);
            markq(*tp);
        }
    }
}

/*****************************************\
|***   Forward GC special treatment    ***|
\*****************************************/

void markStack();
idx bigNodes, *bigNodesEnd;
void resetBigNodes();
void appendBigNode();;
idx anchdNodes;
void addAnchdNode();

/*****************************************\
|***          Garbage Collection       ***|
\*****************************************/

// The bag is used to store nodes that have been identified as in-use but the children
// of which have not yet been visited. There are two ways to bag: push into bag if there
// is room, or set BAGD-bit otherwise. In that case also set bagged to request extra cycle

// Note Bag (and Stacks) are placed in the string-part of nodes; they are never handled
// generically by GC but have their own specific role in GC. This simplifies GC (less special cases)
// pointer such as BP, SP point in anchored memory

href db, Builtins, Semi; // GC Globals
href Bag, Stacks, Frames; // GC Globals (forward)

href Bag;
int BAGSZ; // configured (#idxs)
idx *BP;
int bagged;
void initBag() {
    BP = ((idx *)(c(Bag)));
    bagged = 0;
}
int BagUsed() {
    return BP-((idx *)(c(Bag)));
}
void bag(idx v) {
    *(BP++)=(v);
}
idx debag() {
    return *(--BP);
}
void bagq(href n) { // add to bag if space, or set BAGD otherwise
    //fprintf(stdout,"bagq(%ld)\n",memHi-n);
    if (BagUsed()<BAGSZ) {
        bag(Idx(n));
    } else {
        bitset(BAGD,n->flags);
        bagged = 1;
    }
}
void markq(tval n) { // if unmarked ref, mark; if small mark+bag unmarked ref children; if extd, bag
    //fprintf(stdout,"markq(%d)\n",isREF(n)?n/4:666);
    if (isREF(n)&&n!=0) {
        href h = decHref(n);
        if (bithsnt(MARK,h->flags)) {
            bitset(MARK,h->flags);
            if (bithas(EXTD,h->flags)) {
                bagq(h);
            } else { // process small node immediately since it's swapped in
                tval *childs = C(h);
                for (int i=arity(h); i--; ) {
                    if (isREF(childs[i])) {
                        href childi = decHref(childs[i]);
                        if (bithsnt(MARK, childi->flags)) {
                            bitset(MARK, childi->flags);
                            bagq(childi);
                        }
                    }
                }
            }
        }
    }
}

enum gcmode {MarkOnly,Compactify};

int gen=0;
#define releaseHdr(n) n->nxt = Idx(freeHdrs); n->flags = FREE; freeHdrs = n;
void gc(int dq) {
    gen++;
    //fprintf( stdout, "GC gen(%s) %d\n", dq==Compactify?"C":"M",gen);
    href n,nn;
    initBag();
    markq(encHref(Bag));

    markSubscribers();
    markStack();
    if (Semi) { // Semi is a partially filled-in header; do not recurse
        bitset(MARK,Semi->flags);
    }
    if (growing) {
        for (tval *p = (tval *)bodiesHi; p<(tval *)here; p++) {
            markq(*p);
        }
    }

    do { // nodes in bag are marked but not yet child-processed
        while (BagUsed()>0) {
            n = Href(debag());
            tval *childs = C(n);
            for (int i=arity(n); i--; ) {
                markq(childs[i]);
            }
        }
        if (bagged) {
            bagged = 0;
            for (n = hdrsLo; n<memHi; ) {
                if (bithas(BAGD,n->flags)) {
                    bitrst(BAGD,n->flags);
                    tval *childs = C(n);
                    for (int i=arity(n); i--; ) {
                        markq(childs[i]);
                    }
                }
                n += bithas(ANCHD,n->flags)
                     ? 1 + (pad(bodysize(n),sizeof(hdr))/sizeof(hdr))
                     : 1;
            }
        }
    } while (bagged);
    assert(!growing,"can't compactify while growing a node");
    if (dq==Compactify) bodiesHi = memLo;
    // process big nodes in body-order, compactify if requested
    n = Href(bigNodes);
    resetBigNodes();
    while (n!=noh) {
        nn = Href(n->nxt);
        if (bithas(MARK,n->flags)) {
            bitrst(MARK,n->flags);
            appendBigNode(Idx(n));
            if (dq==Compactify) {
                byte *p = bodiesHi;
                byte *q = Bref(n->bdy);
                if (p != q) {
                    for (int i = bodysize(n); i--; ) {
                        *p++ = *q++;
                    }
                    n->bdy = OffB(bodiesHi);
                }
                bodiesHi += pad(bodysize(n),sizeof(tval));
            }
        } else {
            n->nxt = Idx(freeHdrs);
            freeHdrs = n;
            n->flags = FREE;
        }
        n = nn;
    }
    // process anchored
    n = Href(anchdNodes);
    anchdNodes = 0;
    while (n!=noh) {
        nn = Href(n->nxt);
        if (bithas(MARK,n->flags)) {
            bitrst(MARK, n->flags);
            addAnchdNode(Idx(n));
        } else {
            for (int i=bodysize(n)/sizeof(hdr); i-->0; ) {
                n->nxt = Idx(freeHdrs);
                n->flags = FREE;
                freeHdrs = n;
                n++;
            }
        }
        n = nn;
    }
    // process small
    for (n = hdrsLo; n<memHi; ) {
        if (bithsnt(FREE|EXTD|MARK,n->flags)) {
            releaseHdr(n);
        } else {
            bitrst(MARK,n->flags);
        }
        n += bithas(ANCHD,n->flags)
             ? 1 + (pad(bodysize(n),sizeof(hdr))/sizeof(hdr))
             : 1;
    }
}

/*****************************************\
|***      Create Node (low level)      ***|
\*****************************************/
#define popFromFreeList() \
    if (freeHdrs!=noh) { \
        h=freeHdrs; \
        /*breakpoint(h);*/ \
        freeHdrs=Href(freeHdrs->nxt); \
        h->flags=0; /*reset all flags */ \
        return h; \
    }
href newHdr() { // yields hdr with flag 0
    //fprintf(stdout,"newHdr()\n");
    href h;
    popFromFreeList(); // returns if one is found
    gc(MarkOnly); // identify (un)used hdrs
    popFromFreeList(); // returns if one is found
    gc(Compactify);
    popFromFreeList(); // returns if one is found
    allocHdrs(NofAllocHdrs);// can we allocate some headers from current body space
    popFromFreeList(); // returns if one is found
    error("Out of Memory (no hdrs)");
}

href new(int ar, int sz, int init) {
    //fprintf(stdout,"new(%d,%d,%d)\n",ar,sz,init);
    href h = newHdr();
    int bdysz = sizeof(tval)*ar+sz;
    if (bdysz<sizeof(hdr)) {
        h->flags = ar | PADD*(bdysz < sizeof(hdr)-1);
        if (init) {
            for (byte *p = ((byte *) (h + 1)); --p != ((byte *) (h));) {
                *p = 0;
            }
        }
        if (bdysz < sizeof(hdr)-1) {
            ((byte *)(h))[1] = sz;
        }
        return h;
    }
    assert(!growing,"can't allocate non-anchored big node while growing a node");
    bdysz = pad(bdysz,sizeof(tval));
    if (bdysz<=((byte *)(hdrsLo))-bodiesHi) goto alloc;
    Semi = h;
    gc(Compactify);
    Semi=noh;
    if (bdysz<=((byte *)(hdrsLo))-bodiesHi) goto alloc;
    error("Out of Memory (no space for body)");
    alloc:
    h->flags = EXTD; // zero other flags
    appendBigNode(Idx(h));
    h->ar = ar;
    h->sz = sz;
    h->bdy = OffB(bodiesHi);
    if (init) {
        for (int i = bdysz; i;) {
            bodiesHi[--i] = 0;
        }
    }
    bodiesHi += bdysz;
    return h;
}

/*****************************************\
|***     Create Node (higher level)    ***|
\*****************************************/

// PASS removes parentheses from list of args; COUNT counts number of args
// tNODE creates a node with just tvals, bNODE with just bytes, and NODE((bts),(tvs)) with bytes and tvals
// LINK: in a linked list (through field 0) pushes a new element with bytes and tval
// tLINK: in a linked list (through field 0) pushes a new element with tvals
// tPUSH pushes node with just tvals on list, PUSH pushes tvals on list and adds bytes to that node
//ToDo check on long macro use only for testing, remove check later
#define PASS(...) __VA_ARGS__
#define NODE(BYTES,TVALS) strex( node(COUNT BYTES, COUNT TVALS, PASS TVALS), COUNT BYTES, PASS BYTES)
#define tNODE(...) node(0,COUNT(__VA_ARGS__), __VA_ARGS__)
#define bNODE(...) strex( node(COUNT(__VA_ARGS__), 0), COUNT(__VA_ARGS__), __VA_ARGS__)
#define NODEt(BYTES,TVALS) encHref(strex( node(COUNT BYTES, COUNT TVALS, PASS TVALS), COUNT BYTES, PASS BYTES))
#define tNODEt(...) encHref(node(0,COUNT(__VA_ARGS__), __VA_ARGS__))
#define bNODEt(...) encHref(strex( node(COUNT(__VA_ARGS__), 0), COUNT(__VA_ARGS__), __VA_ARGS__))
#define LINK(s,BYTES,TVALS) s = strex( node(COUNT BYTES,1+COUNT TVALS, encHref(s),  PASS TVALS), COUNT BYTES, PASS BYTES)
#define tLINK(s, ...) s = node(0,1+COUNT(__VA_ARGS__), encHref(s),  ## __VA_ARGS__)

href node(int chars, int len, ...) { // create node with n bytes and m tvals, fill tvals
    //fprintf(stdout,"node(%d)\n",len);
    href h = new(len,chars,1);
    va_list vals;
    va_start(vals, len);
    for (int i = 0; i < len; i++) {
        Ci(h,i) = va_arg(vals, tval);
    }
    va_end(vals);
    return h;
}
// note: strex always called jointly with node, so there is always sufficient space
href strex(href nd, int len, ...) { // extend node with n chars
    va_list vals;
    va_start(vals, len);
    for (int i = 0; i < len; i++) {
        ci(nd,i) = va_arg(vals, tval);
    }
    va_end(vals);
    return nd;
}

/*****************************************\
|*******                           *******|
|***            Special Nodes          ***|
|*******                           *******|
\*****************************************/

/*****************************************\
|***            Big Nodes              ***|
\*****************************************/

// bigNodes (i.e. nodes with a body) points to the beginning of the list of big nodes ordered by body address
// bigNodesEnd is the location where the next big node can be appended to that list, its body at bodiesHi
idx bigNodes, *bigNodesEnd;
void resetBigNodes() {
    bigNodes = 0;
    bigNodesEnd = & bigNodes;
}
void appendBigNode(idx n) {
    * bigNodesEnd = n;
    href h = Href(n);
    bigNodesEnd = &h->nxt;
    h->nxt = 0;
}

/*****************************************\
|***         Anchored Nodes            ***|
\*****************************************/

// An Anchored Node is a node the content of which will never be moved
// (in a compactifying garbage collector this isn't normally guaranteed)
// a relevant use-case is the ability to maintain pointers inside nodes
// * if the node fits in a header, it is put there as a normal node (headers are never moved)
// * otherwise a header and body are placed in header space
// when the node becomes unused, the entire header and body are converted to (unused) headers
// since headers are never reclaimed as free memory, this constitutes a form of memory leak
// when used on transient data. Minimize transient use of anchored nodes

// anchdNodes points to the beginning of the list of anchored nodes
// body is located after header; when unused, header & body are converted to headers

idx anchdNodes;
href newAnchrd(int ar, int sz, int init) {
    href h;
    byte *limit = growing ? here : bodiesHi;
    int bdysz = sizeof(tval)*ar+sz;
    if (bdysz<sizeof(hdr)) return new(ar, sz, init);
    bdysz = pad(bdysz,sizeof(hdr));
    if ((bdysz+sizeof(hdr))<=((byte *)(hdrsLo))-limit) goto alloc;
    gc(Compactify);
    if ((bdysz+sizeof(hdr))<=((byte *)(hdrsLo))-limit) goto alloc;
    error("Out of Memory (no space for anchored body)");
    alloc:
    hdrsLo -= (1+(bdysz/sizeof(hdr)));
    h = hdrsLo;
    h->flags = EXTD|ANCHD; // zero other flags
    addAnchdNode(Idx(h));
    h->ar = ar;
    h->sz = sz;
    h->bdy = OffB(((byte *)(h+1)));
    if (init) {
        byte *p=((byte *)(h+1));
        for ( ; --bdysz; ) {
            p[bdysz] = 0;
        }
    }
    return h;
}
void addAnchdNode(idx n) {
    href h = Href(n);
    h->nxt = anchdNodes;
    anchdNodes = n;
}


/*****************************************\
|***           Growing Nodes           ***|
\*****************************************/

// Ordinarily, nodes are created with a given size (arity and byte-size)
// growNode allows to allocate a node while its size is unknown beforehand
// A use-case is node-creation while processing file input with indeterminate-length content
// This is implemented
// * by growing the node in the free space between bodiesHi and headersLo is free.
// * 'placing' it after growing
//   (possibly moving it's content if it should be anchored or it fits within the header
// Note that
// * only one node can be grown at a time and
// * no other nodes can be created while a node is grown.
// This guarantees no GC while growing.
int grAr, grSz;
href grCache;
void growNode() {
    if (grCache==noh) grCache = new(0,0,0);
    growing=1;
    grAr=0; grSz=0;
    here = bodiesHi;
}
void ungrow() {
    growing = 0;
}
void growTval(tval t) {
    assert(growing!=2,"first grow tvals, then grow bytes");
    tval *h = (tval *)here;
    *h++ = t;
    grAr++;
    here = (byte *)h;
}
void growByte(byte b) {
    growing = 2;
    *here++ = b;
    grSz++;
}
// ToDo nu is field 2 hardwired
void growNodeLst(tval lst) {
    href h = decHref(lst);
    while (h!=noh) {
        growTval(Ci(h,2));
        h = decHref(Ci(h,0));
    }
}
void moveContent(tval *from, href to, int ar, int sz) {
    tval *Cto = C(to);
    tval *Cfrom = from;
    if (ar > 0) {
        for (int i = ar; i-- != 0; ) {
            *Cto++ = *Cfrom++;
        }
    }
    byte *cto = c(to);
    byte *cfrom = (byte *)Cfrom;
    if (sz > 0) {
        for (int i = sz; i-- != 0; ) {
            *cto++ = *cfrom++;
        }
    }
}
href placeGrown(int terminate,int anchd) {
    if (terminate && grSz>0) { *here++ = 0; grSz++; }
    assert(here<(byte *)hdrsLo,"Out of system memory");
    assert(growing,"Not growing a node");
    growing = 0;
    href h;
    int len = here - bodiesHi; // desired content already at bodiesHi
    if (len < sizeof(hdr)) { // node fits in handle, which is always anchored
        releaseHdr(grCache); // release to free so that free exists
        grCache = noh;
        h = new(grAr, grSz, 0);
        moveContent((tval *)bodiesHi, h, grAr, grSz);
    } else if (anchd) {
        h = newAnchrd(grAr, grSz, 0);
        moveContent((tval *)bodiesHi, h, grAr, grSz);
    } else {
        h = new(grAr, grSz, 0); // updates bodiesHi but leaves content
    }
    return h;
}

/*****************************************\
|***               Stacks              ***|
\*****************************************/

// The Lo engine uses two stacks: R and S. They occupy one node and grow towards each other.
// SP points to lowest empty slot (Push == *SP++); RP to lowest non-empty slot (Push = *--RP)
// ToDo: grow this node upon stack collision

// Note Stacks (and Bag) are placed in the string-part of nodes; they are never handled
// generically by GC but have their own specific role in GC

href Stacks;
int STKSZ; // total stacks size (#tvals), configured
#define STKFREE (((tval *)(RP))-SP)
tval *SP0, *SP;
byte *RP0, *RP;

#define pushS *SP++=
#define popS *--SP
#define topS  *(SP-1)
#define scndS  *(SP-2)
#define thrdS  *(SP-3)
#define dropS --SP;
#define pushR(X) \
RP -= sizeof((X)); \
( *((typeof(X)*)(RP)) = (X) );
#define popR(X) \
X = *(typeof(X)*)RP; \
RP += sizeof(X);
#define topR(X) X = *(typeof(X) *)RP;
#define dropR(X) RP += sizeof(X);

void initStacks() {
    SP = SP0 = (tval *)c(Stacks);
    RP = RP0 = (byte *)(c(Stacks)+STKSZ*sizeof(tval));
    // stack underflow can be somewhat tested by checking these values:
    pushS (tval)0xa5a5a5a5;
    pushR((tval)0xa5a5a5a5);
}
void checkStacks() {
    assert(*SP0==(tval)0xa5a5a5a5 && *((tval *)(RP0-sizeof(tval)))==0xa5a5a5a5, "Stack underflow");
}
void markStack() {
    // Note: the S stack is garbage collected, but the R stack never
    //   is, and may even hold non-tagged-values
    markq(encHref(Stacks));
    for (tval *p = SP0; p<SP; p++) {
        markq(*p);
    }
}

/*****************************************\
|***              Output, pt 1         ***|
\*****************************************/

void dumpHdr(tval t) {
    href h = decHref(t);
    int f = h->flags;
    if (f&EXTD) {
        fprintf( stdout, "Nd %d: Ar:%d, Sz:%d, Bd: %d || Flg:%d, Anch:%d, Fre:%d, Pad:%d, Mrk:%d, Bag:%d, Ext:%d\n",
            unTAGD(t), arity(h), strsz(h), h->bdy, f, f&ANCHD, f&FREE, f&PADD, f&MARK, f&BAGD, f&EXTD );
    } else {
        fprintf( stdout, "Nd %d: Ar:%d, Sz:%d, Bd: --- || Flg:%d, Anch:%d, Fre:%d, Pad:%d, Mrk:%d, Bag:%d, Ext:%d\n",
            unTAGD(t), arity(h), strsz(h), f, f&ANCHD, f&FREE, f&PADD, f&MARK, f&BAGD, f&EXTD );
    }
}

char *dumpConst(tval t); // forward; define after all constants have been defined
void dumpNode(tval t); // forward: needs tables to print symbols

int pool(tval sym); // forward, needed for dumpTval
void dumpTval(tval t) {
    if (t==0) {
        fprintf(stdout, "丄");
        return;
    }
    if (isNREF(t)) {
        switch (t&3) {
            case SYM:
                fprintf( stdout, "sym=x0%x", unTAGD(t));
                break;
            case NUM:
                fprintf( stdout, "num=%c%d=x0%x", t&0x80000000?'-':'+',t&0x80000000?0x40000000-(t/4):t/4, unTAGD(t));
                break;
            case DTA:
                fprintf( stdout, "dta=%d=x0%x", t/4, unTAGD(t));
                break;
        }

        if (unTAGD(t)>0x20 && unTAGD(t) < 0x7f) {
            fprintf( stdout, "='%c'", unTAGD(t));
        }
        char *s = dumpConst(t);
        if (s && *s!='%') {
            fprintf( stdout, "=%s~%d", dumpConst(t), pool(t));
        }
    } else {
        href h = decHref(t);
        if (arity(h)==0&&strsz(h)<100) {
            fprintf(stdout,"\"%s\"",c(h));
        } else {
            fprintf(stdout, "@%ld", memHi - decHref(t));
        }
    }
}
void dumpSStack(int n) {
    //stack contains 0xa5a5a5a5 for underflow-check. This is not shown
    fprintf(stdout,"S[%ld]:   ", SP-SP0-1);
    if (SP0<SP) {
        if (n==0||SP0>SP-n) n=SP-SP0;
        for (tval *p = SP-n+1; p < SP; p++) {
            dumpTval(*p);
            fprintf(stdout, "  ");
        }
    }
    fprintf(stdout,"\n");
}
void dumpLList(int linkfld, tval t, int cnt) {
    href s = decHref(t);
    fprintf( stdout, "Linked List <<<<<<<<< \n");
    while (s!=noh && --cnt) {
        dumpNode(encHref(s));
        s = decHref(Ci(s,linkfld));
    }
    fprintf( stdout, " END >>>>>>>>>\n");
}
#define dumpTreeX(t) dumptree(t,0,20)
void dumptreeX(tval t, int ind, int max) { // note: recurses (only for debugging)
    for (;;) {
        if ((t&3)==0&&t!=0) {
            for (int j=0; j<ind; j++) {
                fprintf(stdout, "   ");
            }
            dumpNode(t);
            href h = decHref(t);
            for (int i=0; i<arity(h); i++) {
                tval ci = Ci(h,i);
                assert(ci!=encHref(h),"stopit");
                if(ind>=max) {
                    fprintf( stdout, "PRUNED (too deep) %ld", SP-SP0);
                } else {
                    dumptreeX(ci, ind+1, max);
                }
            }
        }
    }
}
#define dumpTree(t) dumptree(t,0,20)
void dumptree(tval t, int ind, int max) {
  start:
    if ((t & 3) != 0 || t == 0) goto pop;;
    for (int i = 0; i < ind; i++) {
      fprintf(stdout, "  ");
    }
    dumpNode(t);
    href h = decHref(t);
    int i = 0;
  next:
    if (i >= arity(h)) goto pop;
    if (ind + 1 >= max) {
        fprintf(stdout, "PRUNED (too deep) %ld", SP - SP0);
    } else {
        pushS t;   pushS asNUM(i);   pushS asNUM(ind);
        t =  Ci(h, i);
        ind++;
        goto start;
    }
    i++;
    goto next;
  pop:
    if (ind == 0) return;
    ind = unTAGD(popS);
    i = unTAGD(popS) + 1;
    t = popS;
    h = decHref(t);
    goto next;
}
void dumpAll(int incfree) {
    fprintf( stdout, "\nDumpAll:==================================================================\n");
    for (href h = hdrsLo; h<memHi;) {
        if (h!=Stacks && h!=Bag) {
            dumpNode(encHref(h));
        }
        h += bithas(h->flags,ANCHD) ? 1+bodysize(h) : 1;
    }
}

/*****************************************\
|***           Linked Lists            ***|
\*****************************************/

// todo append geeft iets terug maar dat wordt niet gebruikt
tval *append(tval *prev,tval tp) {
    //fprintf(stdout,"append(...)\n");
    href h = new(2,0,1);
    Ci(h,1) = tp;
    *prev = encHref(h);
    return &(Ci(h,0));
}
tval *append1(tval *prev, tval tp,tval val) {
    //fprintf(stdout,"append1(...)\n");
    href h = new(3,0,1);
    Ci(h,1) = tp;
    Ci(h,2) = val;
    *prev = encHref(h);
    return &(Ci(h,0));
}
tval revLLst(tval t, int idx) {
    tval u=0;
    href h;
    while (t!=0) {
        h = decHref(t);
        t = Ci(h,idx);
        Ci(h,idx) = u;
        u = encHref(h);
    }
    return u;
}
int lenLLst(tval t,int idx) {
    //fprintf(stdout,"lenNXT(%d)\n",t/4);
    href h;
    int i = 0;
    while (t!=0) {
        h = decHref(t);
        t = Ci(h,idx);
        i++;
    }
    return i;
}

/*****************************************\
|***              enum's               ***|
\*****************************************/

// This implementation uses a number of enum's to define named numeric codes such as
// scanner token types. To aid debugging, these numeric values should be disjoint (and
// not all start at 0, as is the default). To this end each such enum defines an
// otherwise unused maximum value (named MaxXXX for type XXX) and the subsequent
// enum begins numbering at that value. A (mild) downside is that components therefore
// 'know' their previous component, which is global knowledge.
// Also to facilitate debugging, for each such enum-value, a string name of that
// value is defined in a global array.

/*****************************************\
|***              Tables               ***|
\*****************************************/

// Hashtables for identifiers (Str => Sym) and for var-val envs (Sym => Val)
// The table-header has a pointer (href) to a super, 2^n buckets and
// buckets are linked lists of k-v pairs (fields NXT, KEY, VAL) and a 16-bit count for that bucket
// Header also has 2+1 chars to encode 2^n as a mask, and the key type

#define pow2(n) (1 << (n))
int sNodeRawStrCmp(tval s, byte *t, int tlen) { // cmp strNode w raw str+len
    //fprintf(stdout,"sNodeRawStrCmp(%d,%ld,%d)\n",s/4,(ulong)t,tlen);
    href hs = decHref(s);
    int slen = strsz(hs);
    if (tlen!=slen) return 0;
    byte *p = c(hs);
    for (;slen--;) {
        if (*p++!=*t++) return 0;
    }
    return 1;
}
int sNodesCmp(tval s, tval t) { // cmp strNodes
    //fprintf(stdout,"sNodesCmp(%d,%d)\n",s/4,t/4);
    return sNodeRawStrCmp(s,c(decHref(t)),strsz(decHref(t)));
}
int hashRawStrLen(byte *p, int len) { // hash raw str w len
    int h = 5381; // see http://www.cse.yorku.ca/~oz/hash.html
    while (len--)
        h = h*33 + *p++;
    return h;
}
int hashRawStr(byte *p) { // hash 0-terminated raw str
    //fprintf(stdout,"hashRawStr(%s)\n",(char *)p);
    return hashRawStrLen(p,rawstrlen(p));
}
int hashStrNode(tval t) { // hash strNode
    //fprintf(stdout,"hashStrNode(%d)\n",t/4);
    href h = decHref(t);
    return hashRawStrLen(c(h),strsz(h));
}
uint hashTval(tval t) {// see https://stackoverflow.com/questions/3058139/hash-32bit-int-to-16bit-int
    //fprintf(stdout,"hashTval(%d)\n",t/4);
    return  (t * 0x80008001) >> 16;
}

typedef enum keyTp { tvalKey, strKey, rawKey, } keyTp;
typedef union key { tval t; char *s; } key;

void dumpTblNds(keyTp keyTp, key k, tval t, char *s) {
    fprintf( stdout, "%s ", s);
    if (keyTp==rawKey) {
        fprintf( stdout, "\"%s\"", k.s);
    } else {
        dumpTval(k.t);
    }
    fprintf( stdout, "  ,  ");
    dumpTval(t);
    fprintf( stdout, "\n");
}

//#define NXT V0 exists allready
#define KEY 1
#define VAL 2
#define SPR 0
#define MXH 0
#define MXL 1
#define KTI 2
tval mkStrNd(char *from) {
    //if (dumpthreads&MM) fprintf(stdout,"mkStrNd\n");
    growNode();
    while (*from) {
        growByte(*from++);
    }
    href h = placeGrown(1,0);
    return encHref(h);
}
href mkTable(int n, href spr, keyTp keyTp) {
    //fprintf(stdout,"mkTable(%d,%ld,%d)\n",n,spr-memHi,keyTp);
    // No raw key since key is stored
    assert(keyTp!=rawKey,"only make tvalKey and strKey tables");
    int pow = pow2(n);
    href h = new(pow+1,3,1);
    Ci(h,SPR)=encHref(spr);
    ci(h,MXH)=((pow-1)>>8)&0xFF;
    ci(h,MXL)=(pow-1)&0xFF;
    ci(h,KTI)=keyTp;
    return h;
}
void dumpTable(href tbl) {
    fprintf( stdout, "TABLE<<<<<<<<< m:%d s:%d t:%d\n",(ci(tbl,MXH)<<8)+ci(tbl,MXL),Ci(tbl,SPR)/4,ci(tbl,KTI));
    for (int i=1; i<arity(tbl); i++) {
        if (Ci(tbl,i) != 0) {
            href bckt = decHref(Ci(tbl,i));
            while (bckt != noh) {
                fprintf( stdout, "    ");
                dumpTval(Ci(bckt,KEY));
                fprintf( stdout, ", ");
                dumpTval(Ci(bckt,VAL));
                fprintf( stdout, ", \n");
                bckt = decHref(Ci(bckt,0));
            }
        }
    }
    fprintf( stdout, " END >>>>>>>>>\n");
}
tval get(href tbl, int spr, keyTp keyTp, key key) {
    //fprintf(stdout,"get(@%ld,%d,%d,%ld)\n",memHi-tbl,spr,keyTp,(ulong)key.s);
    int hsh = keyTp==rawKey ? hashRawStr(key.s) : keyTp==strKey ? hashStrNode(key.t) : hashTval(key.t);
    if ((keyTp==tvalKey && ci(tbl,KTI)==strKey) ||
        (keyTp==strKey && ci(tbl,KTI)==tvalKey) ||
        (keyTp==rawKey && ci(tbl,KTI)==tvalKey)) {
            error("bad keytype combo");
    }
    int mask;
    href bckt;
    for (;;) {
        mask = (ci(tbl,MXH)<<8)+ci(tbl,MXL);
        bckt = decHref(Ci(tbl,1+(hsh&mask)));
        while (bckt != noh) {
            if (keyTp==tvalKey ? key.t==Ci(bckt,KEY)
                               : keyTp==strKey ? sNodesCmp(key.t,Ci(bckt,KEY))
                                               : sNodeRawStrCmp(Ci(bckt,KEY),key.s,rawstrlen(key.s))) {
                //if (dumpthreads&TBL) dumpTblNds(keyTp, key, Ci(bckt, VAL), "got ");
                return Ci(bckt, VAL);
            }
            bckt = decHref(Ci(bckt,0));
        }
        tbl = decHref(Ci(tbl,SPR));
        if (!spr || tbl==noh) return 0;
    }
}
tval set(href tbl, int spr, keyTp keyTp, key key, tval val) {
    //fprintf(stdout,"set(@%ld,%d,%d,%ld,%d)\n",memHi-tbl,spr,keyTp,(ulong)key.s,val);
    int hsh = keyTp==rawKey ? hashRawStr(key.s) : keyTp==strKey ? hashStrNode(key.t) : hashTval(key.t);
    int mask = (ci(tbl,MXH)<<8)+ci(tbl,MXL);
    href bckt = decHref(Ci(tbl,1+(hsh&mask)));
    for (;;) {
        while (bckt != noh) {
            if (keyTp==tvalKey ? key.t==Ci(bckt,KEY)
                               : keyTp==strKey ? sNodesCmp(key.t,Ci(bckt,KEY))
                                               : sNodeRawStrCmp(Ci(bckt,KEY),key.s,rawstrlen(key.s))) {
                //if (dumpthreads&TBL) dumpTblNds(keyTp, key, Ci(bckt, VAL), "got ");
                Ci(bckt, VAL) = val;
                return val;
            }
            bckt = decHref(Ci(bckt,0));
        }
        if (spr) {
            bckt = decHref(Ci(tbl,SPR));
            continue;
        }
        return 0;
    }
}
void insert(href tbl, keyTp keyTp, key key, tval val) {
    //fprintf(stdout,"insert(@%ld,%d,%ld,%d)\n",memHi-tbl,keyTp,(ulong)key.s,val);
    tval T=0; TSubscribe(&T);
    if (keyTp==rawKey) {
        key.t = T = mkStrNd(key.s);
        keyTp=strKey;
    }
    assert(ci(tbl,KTI)==keyTp,"poodle! bad keyTp");
    int hsh = keyTp==strKey ? hashStrNode(key.t) : hashTval(key.t);
    int mask = (ci(tbl,MXH)<<8)+ci(tbl,MXL);
    href x = new(3,3,0);
    Ci(x,0) = Ci(tbl,1+(hsh&mask));
    Ci(x,KEY) = key.t;
    Ci(x,VAL) = val;
    Ci(tbl,1+(hsh&mask)) = encHref(x);
    TUnsubscribe(&T);
    //if (dumpthreads&TBL) dumpTblNds(keyTp,key,val,"inserted ");
}
// ToDo: delete

/*****************************************\
|***   Global tables  +  Trace info    ***|
\*****************************************/

href sym_db; // nodeArray of tables for each symbol pool, each table maps name => sym
href rev_db;  // sym => name (str)
href rdr_db; // named nodes in readers ToDo: is this needed?
href pt_db; // map parse tree symbols to lo/dlgt symbols
href lo_db; // lo delegates
href dlgt_db; // delegates
href env_db; // var-val environment


void dumpNode(tval t) {
    if (t&3) {
        if (isNUM(t)) fprintf(stdout, "#%d", unTAGD(t));
        if (isDTA(t)) fprintf(stdout, "'%d'", unTAGD(t));
        if (isSYM(t)) fprintf(stdout, "$%s", c(decHref(get(rev_db, 0, tvalKey, (union key) t))));
        return;
    }
    href h = decHref(t);
    if (bithsnt(FREE,h->flags)) {
        fprintf( stdout, "nd %ld-", memHi-h);
        fprintf( stdout, bithas(FREE,h->flags) ? "F" : "");
        fprintf( stdout, bithas(PADD,h->flags) ? "P" : "");
        fprintf( stdout, bithas(MARK,h->flags) ? "M" : "");
        fprintf( stdout, bithas(BAGD,h->flags) ? "B" : "");
        fprintf( stdout, bithas(EXTD,h->flags) ? "X" : "");
        fprintf( stdout, bithas(ANCHD,h->flags) ? "A" : "");
    }
    if (bithsnt(FREE,h->flags)) {
        fprintf( stdout, "<%d,%d>[", arity(h), strsz(h));
        for (int i=0; i<arity(h); i++) {
            tval ci = Ci(h,i);
            dumpTval(ci);
            fprintf( stdout, ", ");
        }
        fprintf( stdout, "]\"");
        int prntchrs = *c(h)>20;
        for (int i=0; i<strsz(h); i++) {
            char di = ci(h,i);
            if (prntchrs) {
                fprintf( stdout, "%c", di);
            } else {
                fprintf( stdout, "0x%x ", di);
            }
        }
        fprintf( stdout, "\"");
    }
    if (bithsnt(FREE,h->flags)) fprintf( stdout, "\n");
}

/*****************************************\
|***              Symbols              ***|
\*****************************************/

#define POOLBITS 4

int pool(tval sym) {
    return (sym>>2)&(pow2(POOLBITS)-1);
}
int symbolInc = 0xa5a5a5a5;
long symbolCounter = 0x5a5a5a5a;
tval ampSym; // forward (todo: & is special for the time being)
tval symbol(int pl, keyTp keyTp, key key) {
    //fprintf(stdout,"symbol(%d,%ld)\n",keyTp,(ulong)key.s);
    href db = decHref(Ci(sym_db,pl));
    tval sym = get(db,0,keyTp,key);
    if (sym) return sym;
    sym = (symbolCounter << (POOLBITS+2)) | ((pl&(pow2(POOLBITS)-1))<<2) | SYM;
    symbolCounter = (symbolCounter+symbolInc) & 0x3fffffff;
    tval T=0; TSubscribe(&T);
    if (keyTp==rawKey) {
        key.t = T = mkStrNd(key.s);
        keyTp=strKey;
    }
    insert(db,keyTp,key,sym);
    insert(rev_db,tvalKey,(union key)sym,key.t);
    TUnsubscribe(&T);
    return sym;
}

#define TryGetSymbol(ktp,key,...) tryGetSymbol(ktp,key,COUNT(__VA_ARGS__), __VA_ARGS__)
tval tryGetSymbol(keyTp keyTp, key key, int len, ...) {
    tval tb,u;
    va_list vals;
    va_start(vals, len);
    for (int i=0; i<len; i++) {
        int idx = va_arg(vals, int);
        tb = Ci(sym_db, idx);
        u = get(decHref(tb), 0, keyTp, key);
        if (u) {
            va_end(vals);
            return u;
        }
    }
    return 0;
}

/*****************************************\
|***         Builtin Symbols           ***|
\*****************************************/
#define NEW_POOL(name)  static const int name = __COUNTER__

NEW_POOL(BUILTINpool);
char *builtin[] =
    {"``", //0
     "()", "[]", "{}", "<>", //4
     "(,)", "[,]", "{,}", "<,>", //8
     "(;)", "[;]", "{;}", "<;>", //12
     "(:)", "[:]", "{:}", "<:>", //16
     "(.)", "[.]", "{.}", "<.>", //20
     "UNITs!","EXPs!",//22
     "`num`", "`dta`", "`sym`", "`str`", "`ref`", //27
     "&", "`", "@", "@i", "_", //32
     "=", //33
     "" // terminates at empty string
    };
tval atSym, atiSym, ampSym, uscSym, bckqSym, lparRparSym, lparCmRparSym, langRangSym, langCmRangSym, lsqRsqSym,
    lsqCmRsqSym, lsqSemiRsqSym, lbraRbraSym, lbraSemiRbraSym, lbraCmRbraSym,
    UNITs, EXPs,
    numSym, dtaSym, refSym,
    eqSym;
void initBuiltins() {
    //fprintf(stdout,"initPredefSyms()\n");
    int len=0;
    for (int i=0; *(builtin[i++]); ) { len++; }
    Builtins = new(len,0,1);
    for (int i=0; i<len; i++) {
        Ci(Builtins,i) = symbol(BUILTINpool, rawKey, (key)builtin[i]);
        //if (dumpthreads&INIT) dumpAll(0);
    }
    lparRparSym = Ci(Builtins,1);
    lsqRsqSym = Ci(Builtins,2);
    lbraRbraSym = Ci(Builtins,3);
    langRangSym = Ci(Builtins,4);
    lparCmRparSym = Ci(Builtins,5);
    langCmRangSym = Ci(Builtins,8);
    lsqCmRsqSym = Ci(Builtins,6);
    lsqSemiRsqSym = Ci(Builtins,10);
    lbraCmRbraSym = Ci(Builtins,7);
    lbraSemiRbraSym = Ci(Builtins,11);
    UNITs = Ci(Builtins,21);
    EXPs = Ci(Builtins,22);
}
tval parSepaSym(char par, char sepa) {
    int res = 0;
    switch (par) {
        case '(': res += 1; break;
        case '[': res += 2; break;
        case '{': res += 3; break;
        case '<': res += 4; break;
    }
    switch (sepa) {
        case ',': res += 4; break;
        case ';': res += 8; break;
        case ':': res += 12; break;
        case '.': res += 16; break;
    }
    return Ci(Builtins,res);
}

/*****************************************\
|***              Scanner              ***|
\*****************************************/

typedef enum tokenT { REFt=0,
    SYMt, NUMt, DTAt, CHRt, LPARt, SEPAt, RPARt, OPCt, PSt, FWRDt, FSTRt, EOFt, SPCt, MaxTokenT
} tokenT;

#define tokenTs \
        nm[NUMt]="NUMt"; nm[DTAt]="DTAt"; nm[CHRt]="CHRt"; nm[REFt]="REFt"; nm[SYMt]="SYMt"; \
        nm[LPARt]="LPARt"; nm[SEPAt]="SEPAt"; nm[RPARt]="RPARt"; nm[OPCt]="OPCt"; nm[PSt]="PSt"; \
        nm[FWRDt]="FWRDt"; nm[FSTRt]="FSTRt"; nm[SPCt]="SPCt"; nm[EOFt]="EOFt"

NEW_POOL(RDRpool); // parse-tree types

int c0 = 0, c1 = 0, c2=0;
#define INITC c0 = c1 = c2 = 0;
#define READC c0=c1, c1=c2, c2=Fget(), /*fprintf(stdout,"%c",c2),*/ c1
#define THISC c1
#define NEXTC c2
#define PREVC c0

href scanString() {
    int num, len;
    growNode();
    for (;;) {
        if (READC == '"') break;
        if (THISC == '\\') {
            switch (READC) {
                case 't': THISC = '\t'; break;
                case 'n': THISC = '\n'; break;
                case 'r': THISC = '\r'; break;
                case '1': case '2': case '3': case '4': case '5':
                case '6': case '7': case '8': case '9':
                    num = THISC-'0';
                    len = 1;
                    for (;;) {
                        switch (NEXTC) {
                            case '0': case '1': case '2': case '3': case '4':
                            case '5': case '6': case '7': case '8': case '9':
                                num = 10 * num + NEXTC-'0';
                                len++;
                                READC;
                                continue;
                        }
                        break;
                    }
                    assert(len<=3,"bad dec number as character");
                    THISC = num;
                    break;
                case '0':
                    assert(READC=='x',"bad hex");
                    num = THISC-'0';
                    len = 1;
                    for (;;) {
                        switch (NEXTC) {
                            case '0': case '1': case '2': case '3': case '4':
                            case '5': case '6': case '7': case '8': case '9':
                                num = 16 * num + NEXTC-'0';
                                len++;
                                READC;
                                continue;
                            case 'a': case 'b': case 'c': case 'd': case 'e': case 'f':
                                num = 16 * num + NEXTC-'a';
                                len++;
                                READC;
                                continue;
                            case 'A': case 'B': case 'C': case 'D': case 'E': case 'F':
                                num = 16 * num + NEXTC-'A';
                                len++;
                                READC;
                                continue;
                        }
                        break;
                    }
                    assert(len<=2,"bad hex number as character");
                    THISC = num;
                default:
                    // others stay themselves
            }
        }
        growByte(THISC);
    }
    return(placeGrown(1,0));
}

typedef enum entryP {
    digitZero, decimalNumber,
} entryP;

tval *scanNum(entryP ep, int num, int sgn, int prep, tval *pT) {
    switch(ep) {
        case digitZero:
            if (NEXTC=='x') {
                READC;
                while (READC >= '0' && THISC <= '9' || THISC >= 'a' && THISC <= 'f' || THISC >= 'A' && THISC <= 'F') {
                    num = 16 * num + (THISC <= '9' ? THISC - '0' : THISC <= 'F' ? 10 + THISC - 'A' : 10 + THISC - 'a');
                }
                break;
            } else if (NEXTC=='0') {
                READC;
                READC;
                pT = append1(pT, asDTA(REFt), 0);
                return pT;
            }
            // fallthrough intended
        case decimalNumber:
            while (READC>='0'&&THISC<='9') {
                num = 10*num+THISC-'0';
            }
            break;
    }
    switch ((char)prep) { // ToDo @ en $ kunnen niet voorkomen
        case '-':   pT = append1(pT, asDTA(NUMt), asNUM(sgn*num));
            break;
        case '#':   pT = append1(pT, asDTA(DTAt), asDTA(num));
            break;
        /*case '@':   pT = append1(pT, asDTA(REFt), encHref(memHi-num));
            break;
        case '$':   pT = append1(pT, asDTA(SYMt), asSYM(num));
            break;*/
    }
    return pT;
}
typedef struct scanOptions {
    int lineContinuation; // e.g. in C macros
    int percentComment; // e.g. in Prolog
    int hashComment; // e.g. in bash
    int hashDTAprefix; // e.g. in bash
    int exclamationComment; // e.g. in TeX
    int angleparens; // <...> are parentheses
    int underscorestartsID; // e.g. _id
    int ampersandstartsID; // e.g. &id
    int atsymbolstartsID; // e.g. @id
    int dollarstartsID; // e.g. $id
    int dotissepa; // e.g. 127.0.0.1
    int colonissepa; // e.g. 2001:0DB8::ABCD:0000:0000:1234
} scanOptions;
#define SCANOPTIONS_DEFAULTS { \
    .lineContinuation = 0, \
    .percentComment = 0, \
    .hashComment = 0, \
    .hashDTAprefix = 0, \
    .exclamationComment = 0, \
    .angleparens = 1, \
    .underscorestartsID = 0, \
    .ampersandstartsID = 0, \
    .atsymbolstartsID = 0, \
    .dollarstartsID = 0, \
    .dotissepa = 0, \
    .colonissepa = 0, \
    }
scanOptions scanoptions;
void initScanner(scanOptions *opts) {
    *opts = (scanOptions)SCANOPTIONS_DEFAULTS;
}
#define WHEN(x) if (!opts->x) break;
tval scan(const scanOptions* opts) {
    tval T = 0, *pT = &T; TSubscribe(&T);
    href X=noh; HSubscribe(&X);
    INITC; READC; READC;
    for (;;) {
        if (opts) {
            switch (THISC) {
                case '\\': WHEN(lineContinuation);
                    if (NEXTC=='\n') {
                        READC;
                    }
                    goto whitespace;
                case '%': WHEN(percentComment);
                    if (NEXTC==' '||NEXTC=='\t') goto opc;
                    goto linecomment;
                case '#':
                    if (opts->hashDTAprefix && NEXTC >= '0' && NEXTC <= '9') goto prefixednum;
                    if (opts->hashComment) goto linecomment;
                    break;
                case '!': WHEN(exclamationComment);
                    if (NEXTC==' '||NEXTC=='\t') goto opc;
                    goto linecomment;
                case '<': WHEN(angleparens);
                    if (NEXTC==' '||NEXTC=='\t'||
                        NEXTC=='!'||NEXTC=='#'||NEXTC=='$'||NEXTC=='%'||NEXTC=='^'||NEXTC=='&'||/*NEXTC=='+'||*/NEXTC=='-'||NEXTC=='*'||NEXTC=='/'||
                        NEXTC=='='||NEXTC=='?'||NEXTC=='|'||NEXTC=='~'||NEXTC=='`'||NEXTC=='<'||NEXTC=='>'||NEXTC==':') goto opc;
                    goto lpar;
                case '>': WHEN(angleparens);
                    if (PREVC==' '||PREVC=='\t'||
                        PREVC=='#'||PREVC=='$'||PREVC=='&'||/*PREVC=='+'||*/PREVC=='-'||PREVC=='*'||PREVC=='/'||
                        PREVC=='<'||PREVC==':') goto opc;
                    goto rpar;
                case '_': WHEN(underscorestartsID);
                    goto id;
                case '&': WHEN(ampersandstartsID);
                    goto id;
                case '@': WHEN(atsymbolstartsID);
                    goto id;
                case '$': WHEN(dollarstartsID);
                    goto id;
                case '.': WHEN(dotissepa);
                    if (NEXTC=='+'||NEXTC=='*'||NEXTC=='/'||NEXTC=='='||NEXTC=='?'||NEXTC=='^'||NEXTC=='|'||NEXTC=='`'
                        ||NEXTC=='-'||NEXTC=='!'||NEXTC=='#'||NEXTC=='<'||NEXTC=='>'||NEXTC=='.'||NEXTC==':') goto opc;
                    goto separator;
                case ':': WHEN(colonissepa);
                    if (NEXTC=='+'||NEXTC=='*'||NEXTC=='/'||NEXTC=='='||NEXTC=='?'||NEXTC=='^'||NEXTC=='|'||NEXTC=='`'
                        ||NEXTC=='-'||NEXTC=='!'||NEXTC=='#'||NEXTC=='<'||NEXTC=='>'||NEXTC=='.'||NEXTC==':') goto opc;
                    goto separator;
            }
        }
        switch (THISC) {
            case ' ': case '\n': case '\r': case '\t': case '\v': case '\f':
                whitespace: break;
            case '-':
                prefixednum: // THISC is - (negative num) or (opc) or # and hashDTAprefix
                if (NEXTC >= '0' && NEXTC <= '9') {
                    READC;
                    pT = scanNum(THISC == '0'?digitZero:decimalNumber,THISC-'0', (PREVC == '-' ? -1 : 1), PREVC, pT);
                    continue;
                }
                goto opc;
            case '0':
                pT = scanNum(digitZero,0,1,'-',pT);
                continue;
            case '1': case '2': case '3': case '4': case '5': case '6': case '7': case '8': case '9':
                pT = scanNum(decimalNumber,THISC-'0',1,'-',pT);
                continue;
            case '\'': //data (char)
                if (READC == '\\') {
                    switch (READC) {
                        case 't': THISC = '\t'; break;
                        case 'n': THISC = '\n'; break;
                        case 'r': THISC = '\r'; break;
                            // others stay themselves
                    }
                }
                pT = append1(pT, asDTA(DTAt), asDTA(THISC));
                assert(READC=='\'',"expected ' got character %c (%d)",THISC,THISC);
                break;
            case '"':
                X = scanString();
                pT = append1(pT, asDTA(REFt), encHref(X));
                X = noh;
                break;
            case 'A': case 'B': case 'C': case 'D': case 'E': case 'F': case 'G':
            case 'H': case 'I': case 'J': case 'K': case 'L': case 'M': case 'N':
            case 'O': case 'P': case 'Q': case 'R': case 'S': case 'T': case 'U':
            case 'V': case 'W': case 'X': case 'Y': case 'Z':
            case 'a': case 'b': case 'c': case 'd': case 'e': case 'f': case 'g':
            case 'h': case 'i': case 'j': case 'k': case 'l': case 'm': case 'n':
            case 'o': case 'p': case 'q': case 'r': case 's': case 't': case 'u':
            case 'v': case 'w': case 'x': case 'y': case 'z': //id
                id:
                growNode();
                do {
                    growByte(THISC);
                } while (READC=='_'||THISC>='0'&&THISC<='9'||THISC>='a'&&THISC<='z'||THISC>='A'&&THISC<='Z');
                X = placeGrown(1,0);
                pT = append1(pT, asDTA(SYMt), encHref(X));
                X = noh;
                continue;
            case '(': case '{': case '[':
                lpar:
                pT = append1(pT, asDTA(LPARt), asDTA(THISC));
                break;
            case ')': case '}': case ']':
                rpar:
                pT = append1(pT, asDTA(RPARt), asDTA(THISC));
                break;
            case ',': case ';':
                separator:
                pT = append1(pT, asDTA(SEPAt), asDTA(THISC));
                break;
            case '/':
                switch (READC) {
                    case '/':
                        linecomment:
                        while (READC!='\n') {}
                        break;
                    case '*':
                        int depth = 1; // Start at 1 for outer /*
                        while (depth > 0) {
                            READC;
                            if (THISC == '*' && NEXTC == '/') {
                                depth--;
                                READC;
                            } else if (THISC == '/' && NEXTC == '*') {
                                depth++;
                                READC;
                            }
                        }
                        break;
                    default:
                        goto opc;
                }
                break;
            case '_': case '&': case '@': case '$': case '.': case ':':
            /*case '-':*/ case '+': /*case '*': case '/':*/ case '!': case '#': /*case '$':*/ case '%':
            case '^': /*case '&':*/ case '=': case '?': case '|': case '~': case '`':
            opc:
                growNode();
                growByte(THISC);
                while (READC=='!'||THISC=='#'||THISC=='$'||THISC=='%'||THISC=='^'||THISC=='&'||THISC=='+'||THISC=='-'||THISC=='*'||THISC=='/'||
                    THISC=='='||THISC=='?'||THISC=='|'||THISC=='~'||THISC=='`'||THISC=='<'||THISC=='>'||THISC==':') {
                    growByte(THISC);
                }
                X = placeGrown(1,0);
                pT = append1(pT, asDTA(OPCt), encHref(X));
                X = noh;
                continue;
            case EOF:
                append(pT,asDTA(EOFt));
                HUnsubscribe(&X);
                TUnsubscribe(&T);
                return T;
            default:
                error("unexpected character %c (%d)",THISC,THISC);
        };
      breakouter:
        READC;
    }
}

/*****************************************\
|***              Parser               ***|
\*****************************************/

// to check balancing parentheses:
tval invpar(tval par) {
    switch ((char) (unTAGD(par))) {
        case '(': return asDTA(')');
        case '[': return asDTA(']');
        case '{': return asDTA('}');
        case '<': return asDTA('>');
        case ')': return asDTA('(');
        case ']': return asDTA('[');
        case '}': return asDTA('{');
        case '>': return asDTA('<');
    }
}

// parser has internal states, externally visible parse-node types, and subject types
// internal types are values but external types, ops, ids: symbols in the parse tree
NEW_POOL(PARSERpool); // parse-tree types
NEW_POOL(LOpool); // 'Lo' delegates'
NEW_POOL(DLGTpool); // identifiers
NEW_POOL(OPpool); // operators

//token mngmnt
#define nextT T = Ci(h, 0); h = decHref(T)
#define popT T = pop(); h = decHref(T)

// internal parser states and types
typedef enum pstateT { DONE=MaxTokenT,
    EXPx, NESTx, UNITx,
    EXPSp, UNITSp, NESTEXPp, DLGTp, OPp,
    DLGT, NESTEXP, OP, UNITS, EXPS, RAWVAL, MaxPstateT
} pstateT;
#define pstateTs \
nm[DONE]="DONE", nm[EXPx]="EXPx", nm[NESTx]="NESTx", nm[UNITx]="UNITx", \
nm[EXPSp]="EXPSp", nm[UNITSp]="UNITSp", nm[NESTEXPp]="NESTEXPp", nm[DLGTp]="DLGTp", nm[OPp]="OPp", \
nm[DLGT]="DLGT", nm[NESTEXP]="NESTEXP", nm[OP]="OP", nm[UNITS]="UNITS", nm[EXPS]="EXPS", nm[RAWVAL]="RAWVAL"

//external parse-tree types
tval SPCh, VALh, IDh, NESTh, UNITSh, DLGTh, NESTEXPh, OPh, EXPSh, UNITSe, NESTSe, EXPSe;
void initParserHooks() {
    SPCh = symbol(PARSERpool, rawKey, (key)"SPCh");
    VALh = symbol(PARSERpool, rawKey, (key)"VALh");
    IDh = symbol(PARSERpool, rawKey, (key)"IDh");
    NESTh = symbol(PARSERpool, rawKey, (key)"NESTh");
    UNITSh = symbol(PARSERpool, rawKey, (key)"UNITSh");
    DLGTh = symbol(PARSERpool, rawKey, (key)"DLGTh");
    NESTEXPh = symbol(PARSERpool, rawKey, (key)"NESTEXPh");
    OPh = symbol(PARSERpool, rawKey, (key)"OPh");
    EXPSh = symbol(PARSERpool, rawKey, (key)"EXPSh");
    UNITSe = symbol(PARSERpool, rawKey, (key)"UNITSe");
    NESTSe = symbol(PARSERpool, rawKey, (key)"NESTSe");
    EXPSe = symbol(PARSERpool, rawKey, (key)"EXPSe");
}

int pNODLGTS = 0; //1: Lisp-like syntax: `f(` isn't delegate call but a sym followed by a list. Hence, `sym nest*` becomes just `sym`
#define GOTOp(st) pstate = st; continue
#define RETURNp H = S; pstate = unTAGD(Ci(H,1)); S = decHref(Ci(S,0)); break
tval parse(tval t) {
    //fprintf(stdout,"parse(%d)\n",t/4);
    href S=noh, H=noh;  HSubscribe(&S,&H); // H is set by RETURN
    tval T=t, U=0, X=0; TSubscribe(&T,&U,&X);
    pstateT pstate;
    tLINK(S, asDTA(DONE));
    pstate = EXPx;
    for (;;) {
        //dumpLList(0,decHref(T),0);
        switch (pstate) {
            case EXPx:
                //fprintf(stdout,"dbpq  EXPx "); dumpNode(T);
                tLINK(S, asDTA(UNITSp), 0);
                GOTOp(UNITx);
            case UNITx:
                //fprintf(stdout,"dbpq  UNITx "); dumpNode(T);
                switch (unTAGD(Ci(decHref(T),1))) {
                    case NUMt: case DTAt: case REFt:
                        U = encHref(tNODE(VALh,Ci(decHref(T),2)));
                        //fprintf(stdout,"dbpq  UNITx>> "); dumpNode(U);
                        T = Ci(decHref(T),0);
                        RETURNp; // x
                    case SYMt:
                        U = Ci(decHref(T),2); // Symbol
                        //if (strsz(decHref(U))==2 && ci(decHref(U),0)=='&') { // To Do this hack only one &
                        //    U = ampSym;
                        //} else {
                            U = symbol(DLGTpool, strKey, (key)U);
                        //}
                        T = Ci(decHref(T),0);
                        if (unTAGD(Ci(decHref(T),1)) != LPARt || pNODLGTS) { // not f( or not accepting dlgt call
                            U = encHref(tNODE(IDh,U));
                            //fprintf(stdout,"dbpq  SYMt>> "); dumpNode(U);
                            RETURNp;
                        }
                        tLINK(S, asDTA(DLGTp), U, 0);
                        GOTOp(NESTx);
                    case LPARt: // keeps Lpar, Sepa and Accumulator
                        //fprintf(stdout,"dbpq  UNITx-LPARt "); dumpNode(T);
                        tLINK(S,  asDTA(NESTEXPp), 0);
                        GOTOp(NESTx);
                    case OPCt:
                        //fprintf(stdout,"dbpq  UNITx-OPCt "); dumpNode(T);
                        U = symbol(OPpool, strKey, (key)(Ci(decHref(T),2)));
                        T = Ci(decHref(T),0);
                        tLINK(S, asDTA(OPp), U, 0);
                        GOTOp(UNITx);
                    default:
                        dumpLList(0,T,20);
                        error("Unexpected token, expected UNIT");
                }
                break;
            case NESTx:
                //fprintf(stdout,"dbpq  NESTx "); dumpNode(T);
                U = Ci(decHref(T),2); // lpar
                T = Ci(decHref(T),0);
                if (unTAGD(Ci(decHref(T),1)) == RPARt) {
                    assert(Ci(decHref(T),2)==invpar(U),"Rpar Mismatch");
                    T = Ci(decHref(T),0);
                    U = encHref(tNODE(NESTh,parSepaSym(unTAGD(U),0)));
                    //fprintf(stdout,"dbpq  NESTx>> "); dumpNode(U);
                    RETURNp; // ()
                }
                tLINK(S,  asDTA(EXPSp), U, 0, 0);
                GOTOp(EXPx);
            case UNITSp:
                //fprintf(stdout,"dbpq  UNITSp "); dumpNode(T);
                Ci(H,2) = encHref(tNODE(UNITSe, U, Ci(H,2))); // extend list of units
                if (unTAGD(Ci(decHref(T),1)) == EOFt || unTAGD(Ci(decHref(T),1)) == RPARt || unTAGD(Ci(decHref(T),1)) == SEPAt ) {
                    X = revLLst(Ci(H,2),2);
                    U = encHref(tNODE(UNITSh,X,asNUM(lenLLst(X,2))));
                    //fprintf(stdout,"dbpq  UNITSp>> "); dumpNode(U);
                    RETURNp;
                }
                S = H;
                GOTOp(UNITx);
            case DLGTp:
                //fprintf(stdout,"dbpq  DLGTp "); dumpNode(T);
                Ci(H,3) = encHref(tNODE(NESTSe, U, Ci(H,3))); // extend list of nests
                if (unTAGD(Ci(decHref(T),1)) == LPARt ) {
                    S = H;
                    GOTOp(NESTx);
                }
                //// pattern f(...) parens with 0 args
                //U=revNXT(Ci(H,V3)); growNode(); growTval(Ci(H,V2)); growNodeLst(U); U = encHref(placeGrown(0,0));
                X = revLLst(Ci(H,3),2);
                U = encHref(tNODE(DLGTh,Ci(H,2),X,asNUM(lenLLst(X,2))));
                //fprintf(stdout,"dbpq  DLGTp>> "); dumpNode(U);
                RETURNp; // f(...)
            case NESTEXPp:
                //fprintf(stdout,"dbpq  NESTEXPp "); dumpNode(T);
                Ci(H,2) = encHref(tNODE(NESTSe, U, Ci(H,2))); // extend list of nests
                //// pattern {;}(...) parens with 0 args
                //U=revNXT(Ci(H,V2)); growNode(); growTval(EXPs); growNodeLst(U); U = encHref(placeGrown(0,0));
                X = revLLst(Ci(H,2),2);
                U = encHref(tNODE(NESTEXPh,X,asNUM(lenLLst(X,2))));
                //fprintf(stdout,"dbpq  NESTEXPSp>> "); dumpNode(U);
                RETURNp; // <.>(...)
            case OPp:
                //fprintf(stdout,"dbpq  OPp "); dumpNode(T);
                //growNode(); growTval(Ci(H,V2)); growTval(U); U = encHref(placeGrown(0,0));
                U = encHref(tNODE(OPh,Ci(H,2),U));
                //fprintf(stdout,"dbpq  OPp>> "); dumpNode(U);
                RETURNp; // op(...)
            case EXPSp:
                //fprintf(stdout,"dbpq  EXPSp "); dumpNode(T);
                Ci(H,4) = encHref(tNODE(EXPSe, U, Ci(H,4)));
                if (unTAGD(Ci(decHref(T),1)) == SEPAt ) {
                    //fprintf(stdout,"dbpq  EXPSp-SEPA "); dumpNode(T);
                    if (Ci(H,3) == 0) { // first sepa
                        Ci(H,3) = Ci(decHref(T),2);
                    } else assert(Ci(H,3)==Ci(decHref(T),2),"Sepa Mismatch");
                    T = Ci(decHref(T),0);
                    if (unTAGD(Ci(decHref(T),1)) == RPARt ) {// was terminating separator
                        goto finaliseList;
                    }
                    S = H;
                    GOTOp(EXPx);
                }
                if (unTAGD(Ci(decHref(T),1)) == RPARt ) {
                    //fprintf(stdout,"dbpq  EXPSp-RPAR "); dumpNode(T);
                    finaliseList:
                    assert(Ci(H,2)==invpar(Ci(decHref(T),2)), "Rpar Mismatch");
                    T = Ci(decHref(T),0);
                    //U=revNXT(Ci(H,V4)); growNode(); growTval(parSepaSym(decDta(Ci(H,V2)),decDta(Ci(H,V3)))); growNodeLst(U)); U = encHref(placeGrown(0,0));
                    X = revLLst(Ci(H,4),2);
                    U = encHref(tNODE(EXPSh,parSepaSym(unTAGD(Ci(H,2)),unTAGD(Ci(H,3))), X,asNUM(lenLLst(X,2))));
                    //fprintf(stdout,"dbpq  EXPSp>> "); dumpNode(U);
                    /*if (arity(h = decHref(U))==2) { // reduce {;}(``(...)) => {;}(...)
                        h = decHref(Ci(h,1));
                        if (Ci(h,0)==UNITs) {
                            Ci(h,0) = Ci(decHref(U),0);
                            U = encHref(h);
                        }
                    }*/
                    RETURNp; //{;}(...)
                }
                assert(unTAGD(Ci(decHref(T),1))!=EOFt,"Unexpected EOF in parse");
                error("What's all this then in parse (2)");
            case DONE:
                HUnsubscribe(&S,&H);
                TUnsubscribe(&T,&U,&X);
                return U;
            default:
            error("What's all this then in parse (3)");
        }
    }
}

/*****************************************\
|***               Init                ***|
\*****************************************/

char *nm[50];
char *dumpConst(tval t) {
    int x = unTAGD(t);
    tokenTs;
    pstateTs;
    if (x<MaxPstateT) return nm[x];
    if (x==1073741823) return ("BIGNEG");
    tval tt = get(rev_db,0,tvalKey,(key)(tval)((x<<2)|SYM));
    return tt ? (char *)c(decHref(tt)) : "%";
}

void init() {
    assert(sizeof(hdr)==16,"Bad sizeof hdr: %ld (!=16)\n", sizeof(hdr));

    memLo = bodiesHi = (byte *)malloc(MEMSIZE);
    memHi = hdrsLo = ((href)(memLo+MEMSIZE));
    freeHdrs = noh;
    resetBigNodes();
    anchdNodes = 0;
    growing = 0;

    assert(((ulong)memHi&3)==0,"Headers not on word-boundary: %lx\n",(ulong)memHi);

    db = noh; HSubscribe(&db);
    Builtins = noh; HSubscribe(&Builtins);
    Bag = noh; HSubscribe(&Bag);
    grCache = noh; HSubscribe(&grCache);

    //Stacks = noh; //  not subscribed, has own mark

    allocHdrs(NofAllocHdrs);

    Bag = newAnchrd(0,BAGSZ*sizeof(idx),1);
    Stacks = newAnchrd(0,STKSZ*sizeof(tval),1);

    db = new(10,0,1);
    // sym_db is an array of Poolbits^2 tables, each is a KV-store string(name) => sym
    Ci(db,0) = encHref(sym_db = new(pow2(POOLBITS),0,1));
    // all db's except sym_db are KV stores  sym => val except rdr_db which uses (reader) strings
    Ci(db,1) = encHref(rdr_db = mkTable(3,noh, tvalKey));
    Ci(db,2) = encHref(rev_db = mkTable(6,noh, tvalKey));
    Ci(db,6) = encHref(pt_db = mkTable(5,noh, tvalKey));
    Ci(db,3) = encHref(lo_db = mkTable(4,noh, tvalKey));
    Ci(db,4) = encHref(dlgt_db = mkTable(4,noh, tvalKey));
    Ci(db,5) = encHref(env_db = mkTable(4,noh, tvalKey));

    Ci(sym_db,BUILTINpool)  = encHref(mkTable(4,noh, strKey));
    Ci(sym_db,RDRpool)      = encHref(mkTable(4,noh, strKey));
    Ci(sym_db,PARSERpool)   = encHref(mkTable(4,noh, strKey));
    Ci(sym_db,LOpool)       = encHref(mkTable(4,noh, strKey));
    Ci(sym_db,DLGTpool)     = encHref(mkTable(4,noh, strKey));
    Ci(sym_db,OPpool)       = encHref(mkTable(4,noh, strKey));

    initBuiltins();
    initStacks();
    initScanner(&scanoptions);
    initParserHooks();
}
/*****************************************\
|***               Main                ***|
\*****************************************/

int main(int argc, char *argv[]) {
    //defaults
    MEMSIZE = 300*1024;
    BAGSZ = 512; // nodes
    STKSZ = 512; // nodes
    NofAllocHdrs = 50;

    int i=1;
    while (i<argc && argv[i][0]=='-') {
        switch (argv[i][1]) {
            case 'M':  sscanf(argv[++i], "%i", &MEMSIZE); MEMSIZE*=100*1024; i++; break;
            case 'B':  sscanf(argv[++i], "%i", &BAGSZ); i++; break;
            case 'S':  sscanf(argv[++i], "%i", &STKSZ); i++; break;
            case '?':
                printf(
                        "-M nnn       set memory size to nnn*100Kb\n"
                        "-S nn        set stacks (S+R) depth to nn\n"
                        "-B nn        set gc bag to nn elements (speeds up GC)\n"
                        "(file obj)*  read+scan/parse file then interpr named object\n"
                );
                exit(0);
        }
    }
    init();
    pushS 0;
    for (; i<argc;) { // => cli args
        topS = tNODEt(mkStrNd(argv[i++]), topS);
    }
    Fopen("boot");
    tval T; TSubscribe(&T);
    T = scan(&scanoptions);
    dumpLList(0,T,0);
    T = parse(T);
    dumpTree(T);
}
