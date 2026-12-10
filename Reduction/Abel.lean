module

public import Mathlib

/-! §4, "integrate that count over the initial intervals where `f_Y` exceeds a
level": Abel summation of a decreasing weight against a lower bound for the
counting function of a set of integers. -/

@[expose] public section

namespace Reduction

open Finset

/-- Abel-summation core, indexed from `0`: the partial-sum inequality
`(U(n+1) - ρ(n+1) + D) a n ≤ Sp(n+1) - ρ S(n+1) + D a 0`. -/
private lemma abel_range_aux (M : ℕ) (a e : ℕ → ℝ) (ρ D : ℝ)
    (ha : ∀ i j, i ≤ j → j < M → a j ≤ a i)
    (hcount : ∀ m, m ≤ M → ρ * m - D ≤ ∑ k ∈ range m, e k) :
    ∀ n, n < M → (∑ k ∈ range (n + 1), e k - ρ * ((n + 1 : ℕ) : ℝ) + D) * a n ≤
      ∑ k ∈ range (n + 1), e k * a k - ρ * ∑ k ∈ range (n + 1), a k + D * a 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [zero_add, sum_range_one, Nat.cast_one]
    linarith
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hC : 0 ≤ ∑ k ∈ range (n + 1), e k - ρ * ((n + 1 : ℕ) : ℝ) + D := by
      have := hcount (n + 1) (by omega)
      linarith
    have hmono : a (n + 1) ≤ a n := ha n (n + 1) (by omega) hn
    have key := mul_le_mul_of_nonneg_left hmono hC
    rw [sum_range_succ e (n + 1), sum_range_succ (fun k => e k * a k) (n + 1),
      sum_range_succ a (n + 1)]
    push_cast at ih' key ⊢
    linarith

/-- If every initial segment `[d, d + m)` of `[d, N)` contains at least `ρ m - D`
elements satisfying `p`, and `f` decreases on `[d, N)` with `f (N - 1) ≥ 0`, then
the sum of `f` over those elements is at least `ρ ∑ f - D f(d)`. -/
theorem sum_filter_ge_of_count {d N : ℕ} (hdN : d < N) (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → ℝ) (ρ D : ℝ)
    (hf : ∀ a b, d ≤ a → a ≤ b → b < N → f b ≤ f a)
    (hf0 : 0 ≤ f (N - 1))
    (hcount : ∀ m, m ≤ N - d → ρ * m - D ≤ (((Ico d (d + m)).filter p).card : ℝ)) :
    ρ * ∑ F ∈ Ico d N, f F - D * f d ≤ ∑ F ∈ (Ico d N).filter p, f F := by
  have h1 : ∑ F ∈ Ico d N, f F = ∑ k ∈ range (N - d), f (d + k) :=
    sum_Ico_eq_sum_range f d N
  have h2 : ∑ F ∈ (Ico d N).filter p, f F
      = ∑ k ∈ range (N - d), (if p (d + k) then (1 : ℝ) else 0) * f (d + k) := by
    rw [sum_filter, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have hcard : ∀ m, (((Ico d (d + m)).filter p).card : ℝ)
      = ∑ k ∈ range m, (if p (d + k) then (1 : ℝ) else 0) := by
    intro m
    rw [natCast_card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have key := abel_range_aux (N - d) (fun k => f (d + k))
    (fun k => if p (d + k) then (1 : ℝ) else 0) ρ D
    (fun i j hij hj => hf (d + i) (d + j) (by omega) (by omega) (by omega))
    (fun m hm => (hcount m hm).trans_eq (hcard m)) (N - d - 1) (by omega)
  have hMeq : N - d - 1 + 1 = N - d := by omega
  rw [hMeq] at key
  simp only [add_zero] at key
  have hlast : 0 ≤ (∑ k ∈ range (N - d), (if p (d + k) then (1 : ℝ) else 0)
      - ρ * ((N - d : ℕ) : ℝ) + D) * f (d + (N - d - 1)) := by
    apply mul_nonneg
    · have := (hcount (N - d) le_rfl).trans_eq (hcard (N - d))
      linarith
    · have : d + (N - d - 1) = N - 1 := by omega
      rw [this]
      exact hf0
  rw [h1, h2]
  linarith

end Reduction
