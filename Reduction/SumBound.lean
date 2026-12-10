module

public import Reduction.Basic

/-! The sum–integral comparison behind the overlap estimate. -/

@[expose] public section

namespace Reduction

/-- The potential `Φ(t) = ∫_t^∞ J`, where `J c = max 0 (min (2m) (a + 2m - c))`. -/
private noncomputable def pot (m a t : ℝ) : ℝ :=
  2 * m * max 0 (a - t) + (max 0 (a + 2 * m - max t a)) ^ 2 / 2

private lemma pot_nonneg {m a : ℝ} (hm : 0 ≤ m) (t : ℝ) : 0 ≤ pot m a t := by
  unfold pot
  have h1 : 0 ≤ max 0 (a - t) := le_max_left _ _
  positivity

private lemma pot_step {m a s δ : ℝ} (hm : 0 ≤ m) (hδ : 0 < δ) :
    δ * max 0 (min (2 * m) (a + 2 * m - (s + δ))) ≤ pot m a s - pot m a (s + δ) := by
  unfold pot
  rcases le_total (s + δ) a with h1 | h1
  · -- both in the linear part
    have hs : s ≤ a := by linarith
    rw [max_eq_right (by linarith : (0:ℝ) ≤ a - s), max_eq_right (by linarith : (0:ℝ) ≤ a - (s + δ)),
      max_eq_right hs, max_eq_right h1, min_eq_left (by linarith),
      max_eq_right (by linarith : (0:ℝ) ≤ 2 * m)]
    nlinarith
  · rw [max_eq_left (by linarith : a - (s + δ) ≤ 0), max_eq_left h1]
    rcases le_total s a with h2 | h2
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - s), max_eq_right h2,
        min_eq_right (by linarith)]
      rw [show a + 2 * m - a = 2 * m by ring, max_eq_right (by linarith : (0:ℝ) ≤ 2 * m)]
      rcases le_total 0 (a + 2 * m - (s + δ)) with h3 | h3
      · rw [max_eq_right h3]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s + δ - a) (by linarith : (0:ℝ) ≤ δ + a - s)]
      · rw [max_eq_left h3]
        nlinarith [mul_nonneg hm (by linarith : (0:ℝ) ≤ a - s), mul_nonneg hm hm]
    · rw [max_eq_left (by linarith : a - s ≤ 0), max_eq_left h2,
        min_eq_right (by linarith)]
      rcases le_total 0 (a + 2 * m - (s + δ)) with h3 | h3
      · rw [max_eq_right h3, max_eq_right (by linarith : (0:ℝ) ≤ a + 2 * m - s)]
        nlinarith [sq_nonneg δ]
      · rw [max_eq_left h3]
        have : 0 ≤ (max 0 (a + 2 * m - s)) ^ 2 / 2 := by positivity
        nlinarith

private lemma window_le {ρ C c : ℝ} (hC : 0 ≤ C) :
    max 0 (min (c + ρ) C - max (c - ρ) 0)
      ≤ max 0 (min (2 * min ρ C) (ρ + C - 2 * min ρ C + 2 * min ρ C - c)) := by
  apply max_le_max le_rfl
  apply le_min
  · rcases le_total ρ C with h | h
    · rw [min_eq_left h]
      have := min_le_left (c + ρ) C
      have := le_max_left (c - ρ) 0
      linarith
    · rw [min_eq_right h]
      have := min_le_right (c + ρ) C
      have := le_max_right (c - ρ) 0
      linarith
  · have := min_le_right (c + ρ) C
    have := le_max_left (c - ρ) 0
    linarith

/-- Intervals of radius `ρ` about `δ, 2δ, 3δ, …` meet `[0, C]` in total length
at most `2ρC/δ`. The `j`th summand is the length of
`[(j+1)δ - ρ, (j+1)δ + ρ] ∩ [0, C]`. -/
theorem sum_window_le {δ ρ C : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (n : ℕ) :
    ∑ j ∈ Finset.range n,
        max 0 (min (((j : ℝ) + 1) * δ + ρ) C - max (((j : ℝ) + 1) * δ - ρ) 0)
      ≤ 2 * ρ * C / δ := by
  set m := min ρ C with hm_def
  set a := ρ + C - 2 * m with ha_def
  have hm : 0 ≤ m := le_min hρ hC
  have ha : 0 ≤ a := by
    rcases le_total ρ C with h | h
    · rw [ha_def, hm_def, min_eq_left h]; linarith
    · rw [ha_def, hm_def, min_eq_right h]; linarith
  have key : ∀ k : ℕ, δ * ∑ j ∈ Finset.range k,
        max 0 (min (((j : ℝ) + 1) * δ + ρ) C - max (((j : ℝ) + 1) * δ - ρ) 0)
      ≤ pot m a 0 - pot m a ((k : ℝ) * δ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h1 := window_le (ρ := ρ) (c := ((k : ℝ) + 1) * δ) hC
      have h2 := pot_step (a := a) (s := (k : ℝ) * δ) hm hδ
      have e : (k : ℝ) * δ + δ = ((k : ℝ) + 1) * δ := by ring
      rw [e] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 hδ.le
      push_cast
      linarith
  have h0 : pot m a 0 = 2 * ρ * C := by
    unfold pot
    rw [sub_zero, max_eq_right ha, show a + 2 * m - a = 2 * m by ring,
      max_eq_right (by linarith : (0:ℝ) ≤ 2 * m)]
    rcases le_total ρ C with h | h
    · rw [ha_def, hm_def, min_eq_left h]; ring
    · rw [ha_def, hm_def, min_eq_right h]; ring
  rw [le_div_iff₀ hδ]
  have := key n
  have := pot_nonneg (a := a) hm ((n : ℝ) * δ)
  linarith

end Reduction
