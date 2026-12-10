module

public import Reduction.Basic
public import Mathlib

/-! Definitions for the range `N > 2^100` (classification paper, §§5–6). -/

@[expose] public section

namespace Reduction

/-- `A(q) = q / φ(q)`. -/
noncomputable def ratioA (q : ℕ) : ℝ := (q : ℝ) / (Nat.totient q : ℝ)

/-- `B(q)`: the part of `A(q)` coming from the primes above `100`. -/
noncomputable def ratioB (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors.filter (100 < ·), ((p : ℝ) / ((p : ℝ) - 1))

/-- A modulus is regular if `A(q) ≤ 8` and `B(q) ≤ 7/5` (§5). -/
def Regular (q : ℕ) : Prop := ratioA q ≤ 8 ∧ ratioB q ≤ 7 / 5

/-- `W`, the product of the primes below `100`. -/
def bigW : ℕ := ∏ p ∈ Nat.primesBelow 101, p

/-- `k` is the least multiplier of a small partner of the hole `N - d`. -/
def LeastPartner (N : ℕ) (V : Finset ℕ) (d k : ℕ) : Prop :=
  2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V ∧ ∀ j, 2 ≤ j → j < k → j * (N - d) ∉ V

/-- The holes: baseline speeds missing from `V`. -/
def holes (N : ℕ) (V : Finset ℕ) : Finset ℕ := (Finset.Ico 1 N).filter (· ∉ V)

/-- `c(n) = (n/(n-1))^160 - 1`: the coefficient at a prime in the expansion of the
160th power of `A` or `B` (§5). -/
noncomputable def cPow (n : ℕ) : ℝ := ((n : ℝ) / ((n : ℝ) - 1)) ^ 160 - 1

/-- The weight `u_d = min(1, (X/d)^2)` of §6, indexed by the modulus `q = N - d`. -/
noncomputable def wt (N X q : ℕ) : ℝ := min 1 (((X : ℝ) / ((N - q : ℕ) : ℝ)) ^ 2)

end Reduction
