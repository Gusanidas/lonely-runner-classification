# Source and release record

Alejandro Alvarez directed the work. Claude and Codex contributed to the mathematical development, Lean proofs, and prose. The session record does not assign every proof step to an individual agent.

This package starts from the Git tree of the registered version 1, commit **05bdb432f9f07084948ce632e833b5ee309d1049**. The version 2 candidate is a separate local tree. Its proposed existing-entry ID is **PALOMAR-2026-12-13-000014**. [Palomar v1 record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000014&version=1) · [Frozen Git tree](https://github.com/Gusanidas/lonely-runner-classification/tree/05bdb432f9f07084948ce632e833b5ee309d1049)

| Material | Research source | Here |
|---|---|---|
| Paired gcd theorem, one-in-256 reduction, two-prime criterion | Registered version 1 | [LonelyRunner.lean](LonelyRunner.lean), [Reduction/Bridge.lean](Reduction/Bridge.lean), [Reduction/TwoPrimes.lean](Reduction/TwoPrimes.lean) |
| Intermediate sparse theorem | reduction_lean/THIRD.md and reduction_lean/Reduction/Third/ | [Reduction/Third](Reduction/Third) |
| One-in-32 theorem | low_spectrum/RECTANGLES.md, spectrum_lean tasks 1, 2 and 3, and the Task 5 classification assembly | [Spectrum/Task5/Classification.lean](Spectrum/Task5/Classification.lean) and its imports |
| One-in-29 theorem | spectrum_lean/progress/29/integration.md and spectrum_lean/Spectrum/Task29/Complete.lean | [Spectrum/Task29/Complete.lean](Spectrum/Task29/Complete.lean) and its imports |
| Public version 2 types | Version 1 Challenge and the one-in-29 classification | [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) |

The research paths refer to the development workspace at packaging time. This package carries the local proof dependencies. Mathlib is the only direct external Lake dependency, pinned at **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**.

The Task 29 dependency closure was ported to Lean's module system, adding public imports and an exposed public section. Three ports make supporting definitions visible to the exposed bodies in the window table and the Euler tests. The local fixed-point fold proof treats the scale and update function as parameters to stay within the independent checker’s reduction budget. The test, data and theorem statements use the original numerical scale. The wheel’s prefix check uses 250-step segments with proved endpoint transitions. The original bounds, modulus and totient are used in the composed Lean theorem. The old bridge theorem is available as **Reduction.classification256**. The compared name **Reduction.classification** denotes the one-in-29 extension. **Reduction.strict_of_two_primes** retains the registered declaration and proof. The boundary witness at $N=8$ appears in Zhang's account of Wills's examples. [Zhang, v3, Section 1.2](https://arxiv.org/html/2608.13599v3#S1.SS2)
