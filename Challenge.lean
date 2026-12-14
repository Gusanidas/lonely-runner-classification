module

public import Mathlib

/-!
# Tight lonely runner sets near the consecutive speeds

**AI-assisted work.** The mathematics and all the Lean code in this repository
were written by AI agents (Anthropic's Claude and OpenAI's Codex) directed by
the author. No human mathematician has refereed the statements or the proofs.
`README.md` and `formalization.yaml` give the details, sources and prior work.

`N ≥ 2` runners move on a circular track of length 1. One is at rest; the other
`N - 1` have distinct positive integer speeds, forming the set `V`. Write `‖x‖`
for the distance from `x` to the nearest integer, and
`L(V) = max_t min_{v ∈ V} ‖v t‖`. The lonely runner conjecture, for the runner
at rest, says `L(V) ≥ 1/N`. Call `V` *tight* if `L(V) = 1/N` and *strict* if
`L(V) > 1/N`. The consecutive speeds `{1, …, N - 1}` are tight.

## Main statement: `Reduction.classification`

Version 2 of PALOMAR-2026-12-13-000014 widens the allowance from
`256 r ≤ N` to `29 r ≤ N`. The equality test is the one from version 1.

Let `V` be a set of `N - 1` positive integers, `r` of them at least `N`. Then
exactly `r` of the speeds `1, …, N - 1` are missing from `V` (the *holes*): `V`
is the consecutive set with `r` speeds deleted and `r` speeds `≥ N` inserted.
If `29 r ≤ N`, then

* `V` is tight if and only if condition (G) holds, and
* otherwise `V` is strict.

(G): every hole `N - d` has a partner `k (N - d)` in `V` with `k ≥ 2` and
`2 k d < N`, and `gcd(F, N - d) > 1` for every integer `d ≤ F < k d`.

The inserted speeds may be arbitrarily large, and `r` may grow with `N`.

Degenerate cases. For `r = 0` the set is `{1, …, N - 1}`, (G) holds vacuously
and the theorem gives the classical fact that it is tight. For `N < 29` the
hypothesis forces `r = 0`, so the content is for `N ≥ 29`. Times range over all
real `t`; the speeds are integers, so this is the same as `t ∈ [0, 1]`.

## Second statement: `Reduction.strict_of_two_primes`

A separate and much shorter criterion for speeds below `2N`. Let `V` be a set of
`N - 1` positive integers, not `{1, …, N - 1}`, all at most `M`. If there are
primes `p < q < 2N` with `N + ⌊M/2⌋ ≤ p`, then `V` is strict. Its proof is
independent of the main statement, and it has no condition on `r`.

## Scope

The classification requires `29 r ≤ N`. The two-prime criterion can also prove
strictness outside that range. Nothing is claimed about the conjecture in
general.
-/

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

/-- **Classification of tight sets with `29 r ≤ N`.** Let `V` be a set of
`N - 1` positive integers, `r` of them at least `N`, with `29 r ≤ N`. Then `V`
is tight exactly when (G) holds, and every other such `V` is strict. -/
theorem classification {N : ℕ} (hN : 1 < N) (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 29 * (insertions N V).card ≤ N) :
    (TightSet N V ↔ GCondition N V) ∧ (¬ GCondition N V → Strict N V) := by
  sorry

/-- **Two-prime criterion.** Let `V` be a set of `N - 1` positive integers, all
at most `M`, other than `{1, …, N - 1}`. If `p < q < 2N` are primes with
`N + ⌊M/2⌋ ≤ p`, then `V` is strict. (`M / 2` is the integer quotient.) -/
theorem strict_of_two_primes {N M p q : ℕ} {V : Finset ℕ}
    (pos : ∀ v ∈ V, 0 < v) (card : V.card = N - 1)
    (nonbase : V ≠ Finset.Ico 1 N) (bound : ∀ v ∈ V, v ≤ M)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqN : q < 2 * N)
    (reach : N + M / 2 ≤ p) : Strict N V := by
  sorry

end Reduction
