module

public import Reduction.Large.PairSum

@[expose] public section

/-! The first third of the inverse parameters already supplies 0.0643 q.
Compare each summand with three consecutive summands at the doubled
window of deficit q. This avoids a new numerical logarithm estimate. -/
namespace Reduction.Third
open Finset

private lemma weight_mono_ratio {Y F Z G : ℝ} (h : Y/F ≤ Z/G) :
    weight Y F ≤ weight Z G :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

private lemma triple {n : ℕ} (f g : ℕ → ℝ)
    (step : ∀ i j : ℕ, 3*i ≤ j → f j ≤ g i) :
    ∑ j ∈ range (3*n), f j ≤ 3 * ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ g]
    linarith [step n (3*n) le_rfl, step n (3*n+1) (by omega),
      step n (3*n+1+1) (by omega)]

theorem third_mass {N d : ℕ} (hd : 0 < d) (hdN : d < N) :
    643 / 10000 * ((N-d : ℕ) : ℝ) ≤
      ∑ F ∈ Ico d (d+((N-d)+2)/3), weight (max ((N : ℝ)/2) (2*d)) F := by
  obtain ⟨q, rfl⟩ : ∃ q, N = q+d := ⟨N-d, by omega⟩
  rw [Nat.add_sub_cancel]
  let f := fun j : ℕ => weight (2*q) (q+(j : ℝ))
  let g := fun i : ℕ => weight (max (((q+d : ℕ) : ℝ)/2) (2*d)) (d+(i : ℝ))
  have hq : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have step : ∀ i j : ℕ, 3*i ≤ j → f j ≤ g i := by
    intro i j hij
    by_cases hi : q ≤ i
    · have hu : (2:ℝ)*q / (q+(j:ℝ)) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        have : (q:ℝ) ≤ j := by exact_mod_cast (show q ≤ j by omega)
        linarith
      apply le_trans _ (weight_nonneg _ _)
      unfold f weight
      exact max_le le_rfl (min_le_of_right_le (by linarith))
    have hqi : (i:ℝ) ≤ q := by exact_mod_cast (show i ≤ q by omega)
    apply weight_mono_ratio
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hj : 3*(i : ℝ) ≤ j := by exact_mod_cast hij
    rcases le_total (3*(d : ℝ)) q with h | h
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      nlinarith [mul_nonneg (show 0 ≤ (q:ℝ)-3*d by linarith) hqR.le,
        mul_nonneg (show 0 ≤ (q:ℝ)-3*d by linarith) (sub_nonneg.mpr hqi),
        mul_le_mul_of_nonneg_left hj (show 0 ≤ (q:ℝ)+d by positivity)]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      nlinarith [mul_le_mul_of_nonneg_left hj hdR.le, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg i)]
  have h := sum_weight_pair_ge hq (show 2 ≤ 2 by omega)
  rw [sum_Ico_eq_sum_range, show 2*q-q=q by omega] at h
  push_cast at h
  have hsum : ∑ j ∈ range q, f j ≤ ∑ j ∈ range (3*((q+2)/3)), f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => weight_nonneg _ _)
  have hb := hsum.trans (triple f g step)
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [g, f, Nat.cast_add] at hb ⊢
  linarith

theorem long_mass {N d : ℕ} (hd : 0 < d) (hdN : d < N) :
    193 / 1000 * ((min d (N-d) : ℕ) : ℝ) ≤
      ∑ F ∈ Ico d N, weight (max ((N : ℝ)/2) (2*d)) F := by
  let m := min d (N-d)
  have hm : 0 < m := by unfold m; omega
  have hmd : m ≤ d := min_le_left _ _
  have h := sum_weight_pair_ge hm (show 2 ≤ 2 by omega)
  rw [sum_Ico_eq_sum_range, show 2*m-m=m by omega] at h
  push_cast at h
  rw [sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range m, weight (2*m) (m+(i:ℝ)) := by change 193/1000*(m:ℝ) ≤ _; linarith
    _ ≤ ∑ i ∈ range m, weight (max ((N:ℝ)/2) (2*d)) ((d+i:ℕ):ℝ) := by
      apply sum_le_sum
      intro i _
      apply weight_mono_ratio
      push_cast
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      have hle : (m : ℝ) ≤ d := by exact_mod_cast hmd
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      nlinarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg i)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right _ _))
        (fun _ _ _ => weight_nonneg _ _)

end Reduction.Third
