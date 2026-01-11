# Current Version
This current version has three modules:
* the memory manager
* the scanner
* the parser

These  modules are the subject of three articles in preparation.

# HiLo
HiLo is a minimal general purpose programming language. It is minimal in that:

* HiLo has a single control structuring mechanism: the delegate. Delegates fulfill the role of control structures, functions and more.
* Apart from unstructured basic data types (integers, characters and symbols -- which one can think of as names), HiLo has a single data structuring mechanism: the node (also called object, although no object orientation is implied). 

A node (or object) is a data structure which contains zero or more bytes of data and zero or more 'values', where a **value** is an unstructured basic data type or a reference to a node. Nodes fulfill the role of arrays, `struct`'s, objects and other common data structures. Nodes are also used to represent delegates: HiLo is (partly) an interpreted language, using nodes as its internal representation.

Delegates are an extension of functions or macro's. A delegate has zero or more parameters and a body. When a delegate is 'called', its body is evaluated after which a value may be returned. Unlike functions, the arguments of a delegates are not evaluated beforehand: the body decides if and when arguments are evaluated. Delegates implement functions, but also control structures. For instance, the construct `if(<exp>, <statT>, <statE>)` evaluates the expression, and based upon the result decides to evaluate either `statT` or `statE` (as a function, all three arguments would be evaluated). If all arguments of a delegate are evaluated beforehand, the delegate is a function.

Broadly, HiLo's canonical implementation consists of the following components/aspects:

* A memory manager and garbage collector to offer nodes and other base infrastructure;
* A language processor which consists of a
	* a generic scanner that accepts two different regular languages, suitable for a wide range of subject languages;
	* a generic parser that accepts two different context-free languages  accepting the full HiLo source language, but also one or two more limited languages, as we will discuss;
* A few runtime modules to implement different aspects of HiLo.

Other than the few mentioned aspects, basic data types, nodes and delegates, HiLo has no built-ins. But clearly this is impossible: how can one define a delegate without any primitives!
To be precise, HiLo consists of two layers: Hi and Lo. Hi is the language of delegates, which has no presuppositions. Delegates are defined using Lo.

