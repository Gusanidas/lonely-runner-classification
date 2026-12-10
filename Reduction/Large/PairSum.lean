module

public import Reduction.WeightSum
public import Reduction.UnitCount
public import Reduction.Abel
public import Reduction.Large.Defs

/-! §5, inequality (4): the weights `f_Y` with `Y = k d` summed over `[d, kd)`.
The integral is `(Y log 2 - d)/2 = (k log 2 - 1) d / 2`. -/

@[expose] public section

namespace Reduction

open Finset

/-! Copies of the private helpers of `Reduction/WeightSum.lean`. -/

private lemma weight_eq_half' {Y x : ℝ} (hx : 0 < x) (h : 2 * x ≤ Y) : weight Y x = 1 / 2 := by
  unfold weight
  have : 2 ≤ Y / x := by rw [le_div_iff₀ hx]; linarith
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private lemma weight_ge_lin' {Y x : ℝ} (hx : 0 < x) (h : Y ≤ 2 * x) :
    (Y / x - 1) / 2 ≤ weight Y x := by
  unfold weight
  have : Y / x ≤ 2 := by rw [div_le_iff₀ hx]; linarith
  exact le_max_of_le_right (le_min (by linarith) le_rfl)

private lemma weight_antiOn' {Y : ℝ} (hY : 0 ≤ Y) {s : Set ℝ} (hs : s ⊆ Set.Ioi 0) :
    AntitoneOn (weight Y) s :=
  fun _ ha _ _ hab => weight_anti hY (hs ha) hab

private lemma weight_intervalIntegrable' {Y a b : ℝ} (hY : 0 ≤ Y) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (weight Y) MeasureTheory.volume a b := by
  apply AntitoneOn.intervalIntegrable
  apply weight_antiOn' hY
  intro x hx
  rcases Set.mem_uIcc.1 hx with h | h
  · exact lt_of_lt_of_le ha h.1
  · exact lt_of_lt_of_le hb h.1

/-- On `[a, b]` with `Y ≤ 2a`, the weight is `Y/(2x) - 1/2` (or more), so its integral is
at least `(Y/2) log(b/a) - (b - a)/2`. -/
private lemma integral_log_piece' {Y a b : ℝ} (hY : 0 ≤ Y) (ha : 0 < a) (hYa : Y ≤ 2 * a)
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
  apply intervalIntegral.integral_mono_on hab hg (weight_intervalIntegrable' hY ha hb)
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have h := weight_ge_lin' hx0 (by linarith [hx.1] : Y ≤ 2 * x)
  calc Y / 2 * x⁻¹ - 1 / 2 = (Y / x - 1) / 2 := by ring
    _ ≤ weight Y x := h

private lemma sum_weight_pair_ge_aux {d k : ℕ} (hd : 0 < d) (hk : 2 ≤ k) {Y : ℝ}
    (hY : Y = (k : ℝ) * d) :
    (3465 / 10000 * (k : ℝ) - 1 / 2) * d ≤ ∑ F ∈ Ico d (k * d), weight Y F := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hY2 : 2 * (d : ℝ) ≤ Y := by
    rw [hY]; exact mul_le_mul_of_nonneg_right hk' hd'.le
  have hY0 : 0 ≤ Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hdkd : d ≤ k * d := Nat.le_mul_of_pos_left d (by omega)
  have hcast : ((k * d : ℕ) : ℝ) = Y := by rw [hY]; push_cast; ring
  have hsum : ∫ x in (d : ℝ)..((k * d : ℕ) : ℝ), weight Y x
      ≤ ∑ F ∈ Ico d (k * d), weight Y F :=
    AntitoneOn.integral_le_sum_Ico (f := weight Y) hdkd
      (weight_antiOn' hY0 (fun x hx => lt_of_lt_of_le hd' hx.1))
  rw [hcast] at hsum
  refine le_trans ?_ hsum
  have hlog := Real.log_two_gt_d9
  -- split `[d, Y]` at `Y/2`
  have i1 := weight_intervalIntegrable' hY0 hd' (show 0 < Y / 2 by linarith)
  have i2 := weight_intervalIntegrable' hY0 (show 0 < Y / 2 by linarith) hYpos
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have p1 : (Y / 2 - d) / 2 ≤ ∫ x in (d : ℝ)..Y / 2, weight Y x := by
    calc (Y / 2 - d) / 2 = ∫ _ in (d : ℝ)..Y / 2, (1 / 2 : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in (d : ℝ)..Y / 2, weight Y x :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const i1
            (fun x hx => (weight_eq_half' (by linarith [hx.1]) (by linarith [hx.2])).ge)
  have p2 := integral_log_piece' hY0 (show 0 < Y / 2 by linarith) (by linarith)
    (show Y / 2 ≤ Y by linarith)
  have e2 : Y / (Y / 2) = 2 := by
    rw [eq_comm, eq_div_iff (show Y / 2 ≠ 0 by linarith)]; ring
  rw [e2] at p2
  have h3 : 3465 / 10000 * Y ≤ Y / 2 * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_left hlog.le hY0
    norm_num at h
    linarith
  have e : (3465 / 10000 * (k : ℝ) - 1 / 2) * d = 3465 / 10000 * Y - d / 2 := by
    rw [hY]; ring
  rw [e]
  linarith

/-- `∑_{d ≤ F < kd} f_{kd}(F) ≥ (0.3465 k - 1/2) d`. -/
theorem sum_weight_pair_ge {d k : ℕ} (hd : 0 < d) (hk : 2 ≤ k) :
    (3465 / 10000 * (k : ℝ) - 1 / 2) * d
      ≤ ∑ F ∈ Ico d (k * d), weight ((k : ℝ) * d) F :=
  sum_weight_pair_ge_aux hd hk rfl

/-- The same sum restricted to `F` coprime to `m`, with error `2^ω(m) / 2`. -/
theorem sum_weight_pair_coprime_ge {d k m : ℕ} (hd : 0 < d) (hk : 2 ≤ k) (hm : 0 < m) :
    (Nat.totient m : ℝ) / (m : ℝ) * ((3465 / 10000 * (k : ℝ) - 1 / 2) * d)
        - 2 ^ m.primeFactors.card / 2
      ≤ ∑ F ∈ (Ico d (k * d)).filter (fun F => Nat.Coprime F m), weight ((k : ℝ) * d) F := by
  have hY0 : (0 : ℝ) ≤ (k : ℝ) * d := by positivity
  have hdkd : d < k * d :=
    calc d < 2 * d := by omega
      _ ≤ k * d := Nat.mul_le_mul_right d hk
  have habel : (Nat.totient m : ℝ) / (m : ℝ) * ∑ F ∈ Ico d (k * d), weight ((k : ℝ) * d) F
      - 2 ^ m.primeFactors.card * weight ((k : ℝ) * d) d
      ≤ ∑ F ∈ (Ico d (k * d)).filter (fun F => Nat.Coprime F m), weight ((k : ℝ) * d) F :=
    sum_filter_ge_of_count hdkd (fun F => Nat.Coprime F m)
      (fun F : ℕ => weight ((k : ℝ) * d) F)
      ((Nat.totient m : ℝ) / (m : ℝ)) (2 ^ m.primeFactors.card)
      (fun a b hda hab _ => weight_anti hY0 (by exact_mod_cast (show 0 < a by omega))
        (by exact_mod_cast hab))
      (weight_nonneg _ _)
      (fun j _ => by
        have h := card_coprime_Ico_ge m d j hm
        calc (Nat.totient m : ℝ) / (m : ℝ) * (j : ℝ) - 2 ^ m.primeFactors.card
            = (j : ℝ) * (Nat.totient m : ℝ) / (m : ℝ) - 2 ^ m.primeFactors.card := by ring
          _ ≤ _ := h)
  have hsw := sum_weight_pair_ge hd hk
  have hρ : (0 : ℝ) ≤ (Nat.totient m : ℝ) / (m : ℝ) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hsw hρ
  have hD0 : (0 : ℝ) ≤ 2 ^ m.primeFactors.card := by positivity
  have e3 : (2 : ℝ) ^ m.primeFactors.card * weight ((k : ℝ) * d) d
      ≤ 2 ^ m.primeFactors.card * (1 / 2) :=
    mul_le_mul_of_nonneg_left (weight_le_half _ _) hD0
  linarith

end Reduction
