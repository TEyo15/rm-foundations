# rm-foundations

Lean 4 formalization for the papers *Foundations of Relational Mathematics I: The Formal System* and *Foundations of Relational Mathematics II: Arithmetic at Closure*.

## What is formalized

The single file `RM_Foundations.lean` uses Lean's core language only, without Mathlib, and no `Classical.choice`.

For Paper I (Section 9), it checks the finitary part of the paper:

- `RMF.System` states the axioms Provenance (P) and Generation (G) for a type, with Lean's predicates in the role of relations. `RMF.model` proves them for the inductively generated type of transformations, so (P) and (G) are consistent relative to Lean's type theory.
- `RMF.read_inj` and `RMF.read_surj` prove the categoricity theorem: the reading of the generated type in any system is one-to-one and onto.
- `RMF.comm_iff`, `RMF.nowhere_assoc`, `RMF.nowhere_left_distrib`, `RMF.nowhere_right_distrib`, `RMF.nowhere_self_distrib`, `RMF.null_not_neutral` and `RMF.undoing_erases_nothing` prove the pre-closure laws for all five operations in an arbitrary system.
- `#print axioms` reports no axiom for the model, the two halves of the categoricity theorem, the failure of associativity and `undoing_erases_nothing`.

For Paper II (Section 9), the same file checks the core of the paper:

- `RMF.Closure` is the definition of a closure on the arithmetic sector `RMF.Ar`; `RMF.lawA` and `RMF.lawB` are the two laws of the shadow.
- `Closure.add`, `Closure.mul` and `Closure.to_rec` give the normal form; `shadow_closure` and `closure_least` prove that equality of shadows is a closure and is contained in every closure.
- `laws_together` proves that the laws come together in every closure, and `closure_periodic` proves the periodicity on which the classification of closures rests.
- `no_return` and `no_return_pos` prove part (1) of the one-way theorem.
- `ClosureZ` is the closure of the signed sector `RMF.Sg`. `ClosureZ.comm` derives commutativity of composition, `ClosureZ.to_sg` gives the normal form, and `shadowZ_closure` and `closureZ_least` prove that equality of integer shadows is a closure and is contained in every closure of the signed sector.
- The theorems on the least closure and the laws depend on the axiom `propext` only; the periodicity theorem and `no_return_pos` depend on no axiom. Neither excluded middle nor choice is used.

## What is not formalized

- Paper I: the schemes (S) and (L), the clause (C), and their consequences. Their consistency is proved on paper in Paper V. That the formal axioms state the Admissibility Axioms faithfully is argued in the paper; it is not a claim a proof checker can settle.
- Paper II: the classification of closures in full, part (2) of the one-way theorem, and the sections from arithmetic in the Exterior to closed number systems, except for the closure of the signed sector. The closure of the full sector is not formalized. The laws of Lean's natural numbers and integers are used as proved in Lean's library.

## Build

1. Install elan, the Lean version manager: https://github.com/leanprover/elan
2. In this folder, run:

```
lake build
```

`lean-toolchain` pins Lean 4.34.1, and elan fetches it. There are no dependencies.

## Checking the axioms

The file ends with `#print axioms` lines for the main results:

```
#print axioms RMF.model
#print axioms RMF.read_inj
#print axioms RMF.read_surj
#print axioms RMF.nowhere_assoc
#print axioms RMF.nowhere_self_distrib
#print axioms RMF.undoing_erases_nothing
#print axioms RMF.closure_least
#print axioms RMF.laws_together
#print axioms RMF.closure_periodic
#print axioms RMF.shadowZ_closure
#print axioms RMF.closureZ_least
#print axioms RMF.no_return_pos
```

`lake build` prints their output.

Checked: 23 December 2026, Lean 4.34.1. `lake build` completed with no errors and no warnings. `closure_least`, `laws_together`, `shadowZ_closure` and `closureZ_least` depend on `[propext]`; the other eight results above depend on no axioms.

## Papers

- T. Eyo, *Foundations of Relational Mathematics I: The Formal System*, doi:10.5281/zenodo.25592020
- T. Eyo, *Foundations of Relational Mathematics II: Arithmetic at Closure*, doi:10.5281/zenodo.25592153

## How to cite

T. Eyo, *rm-foundations: Lean 4 formalization for the Foundations of Relational Mathematics*, 2026, doi:10.5281/zenodo.25585750

## Licence

Copyright 2026 Timothy Eyo. Licensed under the Apache License, Version 2.0.

See `LICENSE`.
