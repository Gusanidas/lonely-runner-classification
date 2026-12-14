module

public import Spectrum.Task29.Contracts

@[expose] public section

/-! The adaptive multiplier steps of ADAPTIVE §4. There are no finite
certificate or number-theoretic hypotheses beyond the displayed inequalities. -/
set_option autoImplicit false

namespace Spectrum.Work29
open Reduction

private theorem jump_index {M a : ℝ} (ap : 0 < a) {l h : ℕ}
    (lower : (l : ℝ)*a < M) (upper : M ≤ (h : ℝ)*a) :
    ∃ u : ℕ, l < u ∧ u ≤ h ∧ ((u : ℝ)-1)*a < M ∧ M ≤ (u : ℝ)*a := by
  let u := ⌈M/a⌉₊
  have lo : l < u := Nat.lt_ceil.mpr ((lt_div_iff₀ ap).mpr lower)
  have hi : u ≤ h := Nat.ceil_le.mpr ((div_le_iff₀ ap).mpr upper)
  have up : M ≤ (u : ℝ)*a := (div_le_iff₀ ap).mp (Nat.le_ceil (M/a))
  have prev : u-1 < u := by omega
  have lt := (lt_div_iff₀ ap).mp (Nat.lt_ceil.mp prev)
  rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one] at lt
  exact ⟨u, lo, hi, lt, up⟩

theorem eliminate29 {M β : ℝ} {T A : ℕ → ℝ} (pos : 0 < M)
    (h : DenseData29 M β T A) : False := by
  have lastA : 149 * A 149 < (14/25)*M := by
    have hl := h.higher 149 (by decide)
    norm_num at hl
    linarith
  have lastSmall : 15*(T 149 + β) < 3*M/50 := by
    linarith only [lastA, h.size 149 (by decide), h.small, pos]
  have lastSpan : ((149 : ℝ)-1)*A 149 < M := by
    linarith
  have lastStep := h.step 149 149 (by right; decide) (by decide) (by decide) lastSpan
  rw [min_le_iff] at lastStep
  have last : T 149 + β ≤ (149/59)*β := by
    have e := lastStep.resolve_right lastSmall.not_ge
    norm_num [LowSpectrum.Rectangles.factor] at e
    linarith only [e, h.size 149 (by decide)]
  have back (u : ℕ) (hu : 6 ≤ u) (hu' : u ≤ 149) (small : 148*A u < M) :
      (u : ℝ)*A u ≤ 90*(149/59)*β := by
    have e := h.step u 149 (Or.inr hu) (by decide) (by decide) (by norm_num; linarith)
    rw [min_le_iff] at e
    have f := e.resolve_right lastSmall.not_ge
    simp only [LowSpectrum.Rectangles.factor, ite_eq_right (by omega : u ≠ 2),
      ite_eq_right (by omega : u ≠ 3)] at f
    linarith
  have all : ∀ t : ℕ, (t = 3 ∨ 6 ≤ t) → t ≤ 149 → 148*A t < M := by
    suffices aux : ∀ n t : ℕ, 149-t = n → (t = 3 ∨ 6 ≤ t) → t ≤ 149 → 148*A t < M by
      exact fun t ht ht' => aux (149-t) t rfl ht ht'
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t tn ht ht'
      by_contra! bad
      have ap : 0 < A t := by linarith
      have high := h.higher t (by omega)
      have lt : (t : ℝ)*A t < M := by linarith
      have tR : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      have mul := mul_le_mul_of_nonneg_right tR ap.le
      have low : (5 : ℝ)*A t < M := by linarith
      obtain ⟨u, lu, uu, span, cap⟩ :=
        jump_index (M := M) ap (show ((max 5 t : ℕ) : ℝ)*A t < M by
          rcases max_choice 5 t with eq | eq
          · rw [eq]
            exact_mod_cast low
          · rwa [eq]) (h := 148) (by exact_mod_cast bad)
      have hu : 6 ≤ u := by omega
      have hus : 148*A u < M :=
        ih (149-u) (by have := le_max_right 5 t; omega) u rfl (Or.inr hu) (by omega)
      have b := back u hu (by omega) hus
      have uR : (6 : ℝ) ≤ u := by exact_mod_cast hu
      have up : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
      have uBound : A u ≤ 15*(149/59)*β := by
        by_contra! gt
        have posA : 0 ≤ A u := by linarith [h.nonneg]
        linarith only [b, mul_le_mul_of_nonneg_right uR posA, gt]
      have e := h.step t u ht (by omega) (by omega) span
      rw [min_le_iff] at e
      have step := e.resolve_right (by
        have := h.size u (by omega)
        linarith only [this, uBound, h.small, pos])
      have quarter : A t/4 ≤ LowSpectrum.Rectangles.factor t * A t := by
        rcases ht with rfl | ht
        · norm_num [LowSpectrum.Rectangles.factor]
          linarith
        have htR : (6 : ℝ) ≤ t := by exact_mod_cast ht
        simp only [LowSpectrum.Rectangles.factor, ite_eq_right (by omega : t ≠ 2),
          ite_eq_right (by omega : t ≠ 3)]
        nlinarith [mul_le_mul_of_nonneg_right htR ap.le]
      have scaled := mul_le_mul_of_nonneg_right (quarter.trans step) up.le
      have size := mul_le_mul_of_nonneg_left (h.size u (by omega)) up.le
      have ub : (u : ℝ) ≤ 148 := by exact_mod_cast uu
      have βb := mul_le_mul_of_nonneg_right ub h.nonneg
      nlinarith only [scaled, size, b, βb, cap, h.small, pos]
  have triple : T 3 ≤ 60*(149/59)*β := by
    have e := h.step 3 149 (by left; rfl) (by decide) (by decide)
      (by norm_num; linarith only [all 3 (Or.inl rfl) (by decide)])
    rw [min_le_iff] at e
    have f := e.resolve_right lastSmall.not_ge
    norm_num [LowSpectrum.Rectangles.factor] at f
    linarith only [f, last, h.size 3 (by decide)]
  have low : M/33 < A 2 := by
    linarith only [pos, h.small, h.many, h.size 2 (by decide)]
  by_cases small : A 2 < M/5
  · have ap : 0 < A 2 := by linarith
    obtain ⟨u, lu, uu, span, cap⟩ :=
      jump_index (M := M) ap (l := 5) (h := 33) (by norm_num; linarith) (by norm_num; linarith)
    have hu : 6 ≤ u := by omega
    have e := h.wideSmall small u hu uu span
    have b := back u hu (by omega) (all u (Or.inr hu) (by omega))
    have up : (0 : ℝ) ≤ u := by positivity
    have scaled := mul_le_mul_of_nonneg_right e up
    have size := mul_le_mul_of_nonneg_left (h.size u (by omega)) up
    have ub : (u : ℝ) ≤ 33 := by exact_mod_cast uu
    have βb := mul_le_mul_of_nonneg_right ub h.nonneg
    nlinarith only [scaled, size, b, βb, cap, h.small, pos]
  have nonneg : 0 ≤ 1-A 2/M := by
    have d := (div_le_iff₀ pos).mpr (show A 2 ≤ 1*M by linarith [h.double])
    linarith
  have wide {x mass : ℝ} (ax : x*M ≤ A 2) (xp : 0 ≤ 1-x) (mp : 0 ≤ mass)
      (test : mass * A 2 ≤ (139/25)*((8/7)*(1-A 2/M)*(T 3+β)+53*M/(2*10^6)))
      (fail : (139/25)*((8/7)*(1-x)*(60*(149/59)+1)*(42/10^6)+53/(2*10^6)) < mass*x) :
      False := by
    have xle := (le_div_iff₀ pos).mpr ax
    have βle : T 3 + β ≤ (60*(149/59)+1)*(42*M/10^6) := by
      linarith only [triple, h.small]
    have b := mul_le_mul_of_nonneg_left βle nonneg
    have c := mul_le_mul_of_nonneg_right (show 1-A 2/M ≤ 1-x by linarith)
      (show 0 ≤ (60*(149/59)+1)*(42*M/10^6) by positivity)
    have bound := b.trans c
    have left := mul_le_mul_of_nonneg_left ax mp
    have endpt := mul_lt_mul_of_pos_right fail pos
    linarith only [test, bound, left, endpt]
  by_cases mid : A 2 ≤ M/3
  · exact wide (x := 1/5) (mass := 19/100) (by linarith) (by norm_num) (by norm_num)
      (h.wideMiddle (le_of_not_gt small) mid) (by norm_num)
  exact wide (x := 1/3) (mass := 19/200) (by linarith) (by norm_num) (by norm_num)
    (h.wideLarge (lt_of_not_ge mid)) (by norm_num)

theorem denseImpossible (dense : DenseGoal29) :
    ∀ M V, Input29 M V → cutoff29 ≤ M → False := by
  intro M V inp big
  obtain ⟨β, T, A, data⟩ := dense M V inp big
  exact eliminate29 (Nat.cast_pos.mpr (by unfold cutoff29 at big; omega)) data

end Spectrum.Work29
