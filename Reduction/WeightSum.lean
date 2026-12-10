module

public import Reduction.Basic
public import Mathlib

/-! §4, properties of the weights `f_Y` and the lower bound `0.064 q` for their
sum, with `Y = max(N/2, 2d)`. -/

@[expose] public section

namespace Reduction

open Finset

theorem weight_nonneg (Y z : ℝ) : 0 ≤ weight Y z := le_max_left _ _

theorem weight_le_half (Y z : ℝ) : weight Y z ≤ 1 / 2 :=
  max_le (by norm_num) (min_le_left _ _)

/-- `f_Y` decreases on `(0, ∞)` when `Y ≥ 0`. -/
theorem weight_anti {Y a b : ℝ} (hY : 0 ≤ Y) (ha : 0 < a) (hab : a ≤ b) :
    weight Y b ≤ weight Y a := by
  unfold weight
  have h : Y / b ≤ Y / a := div_le_div_of_nonneg_left hY ha hab
  have h' : min (1 / 2) ((Y / b - 1) / 2) ≤ min (1 / 2) ((Y / a - 1) / 2) :=
    min_le_min le_rfl (by linarith)
  exact max_le_max le_rfl h'

/-- If `3q ≤ N` for the hole `q = N - d`, every `F ∈ [d, N)` has weight at least `1/6`. -/
theorem sixth_le_weight {N d F : ℕ} (h3 : 3 * (N - d) ≤ N) (hdN : d < N) (hdF : d ≤ F)
    (hF : F < N) : 1 / 6 ≤ weight (max ((N : ℝ) / 2) (2 * d)) F := by
  have h3' : 2 * N ≤ 3 * d := by omega
  have hFpos : 0 < F := by omega
  have hF0 : (0 : ℝ) < F := by exact_mod_cast hFpos
  have h1 : (2 * N : ℝ) ≤ 3 * d := by exact_mod_cast h3'
  have h2 : (F : ℝ) < N := by exact_mod_cast hF
  have hY : (2 * d : ℝ) ≤ max ((N : ℝ) / 2) (2 * d) := le_max_right _ _
  have key : 4 / 3 ≤ max ((N : ℝ) / 2) (2 * d) / F := by
    rw [le_div_iff₀ hF0]; linarith
  unfold weight
  exact le_max_of_le_right (le_min (by norm_num) (by linarith))

/-! ### The sum bound -/

private lemma weight_eq_half {Y x : ℝ} (hx : 0 < x) (h : 2 * x ≤ Y) : weight Y x = 1 / 2 := by
  unfold weight
  have : 2 ≤ Y / x := by rw [le_div_iff₀ hx]; linarith
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private lemma weight_ge_lin {Y x : ℝ} (hx : 0 < x) (h : Y ≤ 2 * x) :
    (Y / x - 1) / 2 ≤ weight Y x := by
  unfold weight
  have : Y / x ≤ 2 := by rw [div_le_iff₀ hx]; linarith
  exact le_max_of_le_right (le_min (by linarith) le_rfl)

private lemma weight_antiOn {Y : ℝ} (hY : 0 ≤ Y) {s : Set ℝ} (hs : s ⊆ Set.Ioi 0) :
    AntitoneOn (weight Y) s :=
  fun _ ha _ _ hab => weight_anti hY (hs ha) hab

private lemma weight_intervalIntegrable {Y a b : ℝ} (hY : 0 ≤ Y) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (weight Y) MeasureTheory.volume a b := by
  apply AntitoneOn.intervalIntegrable
  apply weight_antiOn hY
  intro x hx
  rcases Set.mem_uIcc.1 hx with h | h
  · exact lt_of_lt_of_le ha h.1
  · exact lt_of_lt_of_le hb h.1

/-- On `[a, b]` with `Y ≤ 2a`, the weight is `Y/(2x) - 1/2` (or more), so its integral is
at least `(Y/2) log(b/a) - (b - a)/2`. -/
private lemma integral_log_piece {Y a b : ℝ} (hY : 0 ≤ Y) (ha : 0 < a) (hYa : Y ≤ 2 * a)
    (hab : a ≤ b) :
    Y / 2 * Real.log (b / a) - (b - a) / 2 ≤ ∫ x in a..b, weight Y x := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume a b := by
    apply intervalIntegral.intervalIntegrable_inv _ continuousOn_id
    intro x hx
    rcases Set.mem_uIcc.1 hx with h | h
    · exact (lt_of_lt_of_le ha h.1).ne'
    · exact (lt_of_lt_of_le hb h.1).ne'
  have hg : IntervalIntegrable (fun x : ℝ => Y / 2 * x⁻¹ - 1 / 2) MeasureTheory.volume a b :=
    (hinv.const_mul (Y / 2)).sub intervalIntegrable_const
  have key : ∫ x in a..b, (Y / 2 * x⁻¹ - 1 / 2) = Y / 2 * Real.log (b / a) - (b - a) / 2 := by
    rw [intervalIntegral.integral_sub (hinv.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← key]
  apply intervalIntegral.integral_mono_on hab hg (weight_intervalIntegrable hY ha hb)
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have h := weight_ge_lin hx0 (by linarith [hx.1] : Y ≤ 2 * x)
  calc Y / 2 * x⁻¹ - 1 / 2 = (Y / x - 1) / 2 := by ring
    _ ≤ weight Y x := h

/-- Chord bound from concavity of `log` on `[1, 2]`. -/
private lemma log_chord {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) : (t - 1) * Real.log 2 ≤ Real.log t := by
  have hc := strictConcaveOn_log_Ioi.concaveOn
  have h := hc.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 2 - t by linarith) (show (0 : ℝ) ≤ t - 1 by linarith) (by ring)
  have e : (2 - t) • (1 : ℝ) + (t - 1) • (2 : ℝ) = t := by simp only [smul_eq_mul]; ring
  rw [e, smul_eq_mul, smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  exact h

private lemma sum_weight_ge_aux {N d : ℕ} (hd : 0 < d) (hdN : d < N) {Y : ℝ}
    (hY : Y = max ((N : ℝ) / 2) (2 * d)) :
    643 / 10000 * ((N : ℝ) - d) ≤ ∑ F ∈ Ico d N, weight Y F := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdN' : (d : ℝ) < N := by exact_mod_cast hdN
  have hY1 : (N : ℝ) / 2 ≤ Y := by rw [hY]; exact le_max_left _ _
  have hY2 : 2 * (d : ℝ) ≤ Y := by rw [hY]; exact le_max_right _ _
  have hY0 : 0 ≤ Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hsum : ∫ x in (d : ℝ)..(N : ℝ), weight Y x ≤ ∑ F ∈ Ico d N, weight Y F :=
    AntitoneOn.integral_le_sum_Ico (f := weight Y) hdN.le
      (weight_antiOn hY0 (fun x hx => lt_of_lt_of_le hd' hx.1))
  refine le_trans ?_ hsum
  have hlog := Real.log_two_gt_d9
  rcases le_or_gt (2 * (d : ℝ)) N with h2 | h2
  · -- `d ≤ N/2`: split `[d, N]` at `Y/2` and `Y`.
    have hYN : Y ≤ N := by rw [hY]; exact max_le (by linarith) h2
    have i1 := weight_intervalIntegrable hY0 hd' (show 0 < Y / 2 by linarith)
    have i2 := weight_intervalIntegrable hY0 (show 0 < Y / 2 by linarith) hYpos
    have i3 := weight_intervalIntegrable hY0 hYpos (show (0 : ℝ) < N by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
      ← intervalIntegral.integral_add_adjacent_intervals i2 i3]
    have p1 : (Y / 2 - d) / 2 ≤ ∫ x in (d : ℝ)..Y / 2, weight Y x := by
      calc (Y / 2 - d) / 2 = ∫ _ in (d : ℝ)..Y / 2, (1 / 2 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ x in (d : ℝ)..Y / 2, weight Y x :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const i1
              (fun x hx => (weight_eq_half (by linarith [hx.1]) (by linarith [hx.2])).ge)
    have p2 := integral_log_piece hY0 (show 0 < Y / 2 by linarith) (by linarith)
      (show Y / 2 ≤ Y by linarith)
    have e2 : Y / (Y / 2) = 2 := by
      rw [eq_comm, eq_div_iff (show Y / 2 ≠ 0 by linarith)]; ring
    rw [e2] at p2
    have p3 : 0 ≤ ∫ x in Y..(N : ℝ), weight Y x :=
      intervalIntegral.integral_nonneg hYN (fun x _ => weight_nonneg _ _)
    nlinarith [mul_le_mul_of_nonneg_left hlog.le hY0]
  · -- `d > N/2`: here `Y = 2d` and the weight is `d/x - 1/2` on all of `[d, N]`.
    have hY2d : Y = 2 * d := by rw [hY]; exact max_eq_right (by linarith)
    have p := integral_log_piece hY0 hd' (le_of_eq hY2d) hdN'.le
    rw [hY2d] at p ⊢
    have ht1 : 1 ≤ (N : ℝ) / d := by rw [le_div_iff₀ hd']; linarith
    have ht2 : (N : ℝ) / d ≤ 2 := by rw [div_le_iff₀ hd']; linarith
    have hc := mul_le_mul_of_nonneg_left (log_chord ht1 ht2) hd'.le
    have hdd : (d : ℝ) * ((N : ℝ) / d) = N := by
      rw [mul_comm, div_mul_cancel₀ _ hd'.ne']
    have key : ((N : ℝ) - d) * Real.log 2 ≤ d * Real.log ((N : ℝ) / d) := by
      have e : ((N : ℝ) - d) * Real.log 2 = d * (((N : ℝ) / d - 1) * Real.log 2) := by
        linear_combination (-Real.log 2) * hdd
      rw [e]; exact hc
    have hq : (0 : ℝ) ≤ N - d := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog.le hq]

/-- The sum of the weights over `[d, N)` is at least `0.0643 q`, `q = N - d`. The paper
compares with the integral, `(Y log 2 - d)/2` or `d log(N/d) - q/2`, whose ratio to `q`
is smallest at `d = N/4`, where it equals `(log 2 - 1/2)/3 > 0.0643`. -/
theorem sum_weight_ge {N d : ℕ} (hd : 0 < d) (hdN : d < N) :
    643 / 10000 * ((N - d : ℕ) : ℝ) ≤ ∑ F ∈ Ico d N, weight (max ((N : ℝ) / 2) (2 * d)) F := by
  rw [Nat.cast_sub hdN.le]
  exact sum_weight_ge_aux hd hdN rfl

end Reduction
