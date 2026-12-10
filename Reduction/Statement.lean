module

public import Mathlib

/-! The five definitions used to state the classification.

This file and `Challenge.lean` have the same import and the same five
definitions, character for character. Comparator checks that they agree; the
rest of the development builds on this copy.

`N` counts all runners, including the one at rest. `V` is the set of the
`N - 1` moving speeds. -/

@[expose] public section

namespace Reduction

/-- `distance v t` is `‖v t‖`, the distance from the real number `v * t` to a
nearest integer. On a circular track of length 1 it is the distance at time `t`
between the runner at rest and the runner of speed `v`. (`round x` is a nearest
integer to `x`; the value of `|x - round x|` does not depend on how ties are
broken.) -/
noncomputable def distance (v : ℕ) (t : ℝ) : ℝ :=
  |(v : ℝ) * t - round ((v : ℝ) * t)|

/-- `Strict N V`: at some real time `t`, every speed in `V` is at distance
strictly greater than `1/N` from the runner at rest. With
`L(V) = max_t min_{v ∈ V} ‖v t‖`, this says `L(V) > 1/N`. -/
def Strict (N : ℕ) (V : Finset ℕ) : Prop :=
  ∃ t : ℝ, ∀ v ∈ V, 1 / (N : ℝ) < distance v t

/-- The inserted speeds: the members of `V` that are at least `N`. -/
def insertions (N : ℕ) (V : Finset ℕ) : Finset ℕ := V.filter (fun v => N ≤ v)

/-- Condition (G). A *hole* is a speed `N - d`, `0 < d < N`, missing from `V`.
(G) asks that every hole `N - d` has a partner in `V`: a multiple `k (N - d)`
with `k ≥ 2` and `2 k d < N`, such that `gcd(F, N - d) > 1` for every integer
`F` with `d ≤ F < k d`.

A partner is at least `N`, so it is an inserted speed. When `V` has `N - 1`
elements, distinct holes have distinct partners and the partners are all the
inserted speeds, so (G) pairs the holes with the insertions. -/
def GCondition (N : ℕ) (V : Finset ℕ) : Prop :=
  ∀ d, 0 < d → d < N → N - d ∉ V →
    ∃ k, 2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V ∧
      ∀ F, d ≤ F → F < k * d → 1 < Nat.gcd F (N - d)

/-- `TightSet N V`: some time keeps every speed at distance at least `1/N` from
the runner at rest, and no time keeps every speed strictly farther. This says
`L(V) = 1/N` exactly: the lonely runner bound holds for the runner at rest and
cannot be improved. -/
def TightSet (N : ℕ) (V : Finset ℕ) : Prop :=
  (∃ t : ℝ, ∀ v ∈ V, 1 / (N : ℝ) ≤ distance v t) ∧ ¬ Strict N V

end Reduction
