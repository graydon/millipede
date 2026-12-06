# Open claims of linearize and the Lin semantics

The area of `Millipede/Compile/Linearize.lean`, `LinSem.lean` and `LinearizeCorrect.lean` has no
open claims. `Millipede.Linearize.correct` proves that when a Flat function returns, its
linearized code returns the same result words, memory, events and cost under the Lin semantics,
and `Millipede.Linearize.module_correct` gives the same for every function of a module. The tests
in `Millipede/Tests/LinLinearize.lean` evaluate the premise and the conclusion on six functions.
