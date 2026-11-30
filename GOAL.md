# Proof-Driven Development - Vision
I want to implement a way to drive "proof-driven development"
With AI producing more code than can be read and understood I would like to make a way to have the "spec/design" be the source of truth, a human readable but necessarily precise document in plain English. I envision a way where edits to this document automawtically produce a concrete, formal LEAN specification (we need to build this framework) and code that is proven against that specification. Ambiguities in the language get automatically flagged and elictate user disambiguation. This could eventually lead to english becoming a "programming language"

## Design as Source of Truth
Project will have a modular setup for designs, written as markdown documents in plain english, with embedded diagrams. These docuemnts declaratibely specifu the behavior of the matching components in the system. We will automatically derive a specification of the program in our custom LEAN framrwork, and attempt a proof that the source code (human or machine written) matches the spec.

## LEAN Framrwork# Proof-Driven Development - Vision
I want to implement a way to drive "proof-driven development"
With AI producing more code than can be read and understood I would like to make a way to have the "spec/design" be the source of truth, a human readable but necessarily precise document in plain English. I envision a way where edits to this document automawtically produce a concrete, formal LEAN specification (we need to build this framework) and code that is proven against that specification. Ambiguities in the language get automatically flagged and elictate user disambiguation. This could eventually lead to english becoming a "programming language"

## Design as Source of Truth
Project will have a modular setup for designs, written as markdown documents in plain english, with embedded diagrams. These docuemnts declaratibely specifu the behavior of the matching components in the system. We will automatically derive a specification of the program in our custom LEAN framrwork, and attempt a proof that the source code (human or machine written) matches the spec.

## LEAN Framrwork
WE shall use the LEAN theorem prover to specify the program's correctness. Part  of the deriverables of this project include the formal framework to 
WE shall use the LEAN theorem prover to specify the program's correctness. Part  of the deriverables of this project include the formal framework to _specify_ a program's correctness, proving should be done in standard LEAN. We can reuse/extend existing framerworks if applicble. Key design decsiions here nee to be clled out and approved my me.

## Programming Lanigage
I would like to start with Rust, we likely need a formal speficiation for any programming laguage we want to evrify against. Rust compiler guarantees are likely strong and suited for this type of task.

## Agentic Proof Development
Proofs are tedious to write but there's a mechanical way to develop them, so we will rely on agents to write and debug proofs of correctness, we should develop (enhancing on existing, if applicable) proof skills to optimize this. Will likely need a seaprate "Specification" skill that can write the theorems to prove

## Toy Examples
An easy toy example is the factorial program, tho this may be trivial. Let's come up with a set of known algorithms with relatvely easy implementaitons such as Djikstra, A*. WE should have specifications with varying levels of detail to test our generated specs and elicitation requirements when ambigous. I also want to start thinking of concurrency early, how to protect against race conditions, deadlocks. We can try implementing a matrix computation library where the spec contains linear algebra theorems (precise) to drill down the prooving part. We can think of more complicated software that uses this library but opens up to more ambigous spec (some robot simulator or something) "the robot will never move when X"
