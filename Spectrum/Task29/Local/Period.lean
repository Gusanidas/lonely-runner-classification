module

public import Spectrum.Task29.Assembly
public import Spectrum.Task1.Main

@[expose] public section

namespace Spectrum.Work29.Local
open Reduction Finset Work1 MeasureTheory

variable {M a q : ℕ} {V : Speeds}

theorem eligible_cap29 (hq : 0 < q) (he : Eligible29 q) : ratioA (2*q) ≤ 139/25 := by
  rcases he with h | h
  · unfold cutoff29 at h
    exact (cap7 (show 0 < 2*q by omega) (by omega)).trans (by norm_num)
  · exact h

theorem full_length (h : Input29 M V) (hsize : 31 ≤ M) (hq : 0 < q) (he : Eligible29 q) (hf : 6*q ≤ M) :
    2 * ((insertions M V).card : ℝ) * q * (5/6) / M < (q.totient : ℝ) * (5/6 - 1/2) := by
  have hsub : insertions M V ⊆ insert M (insertions (M+1) V) := by
    intro v hv
    obtain ⟨hvV,hvM⟩ := mem_filter.mp hv
    rcases hvM.eq_or_lt with rfl | hvM
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hvV,hvM⟩)
  have hcard := (card_le_card hsub).trans (card_insert_le _ _)
  have hfew : 29*((insertions M V).card : ℝ) ≤ M+30 := by
    have := h.valid.2.2
    exact_mod_cast (show 29*(insertions M V).card ≤ M+30 by omega)
  have ht : 5*ratioA q*((M : ℝ)+30) < 29*M := by
    have hm : (31 : ℝ) ≤ M := by exact_mod_cast hsize
    by_cases tiny : M < 33
    · have hc : ratioA q ≤ 2 := by
        apply ratio_cap (k := 1) hq
        · norm_num [prim, prod_range_succ]
          omega
        · norm_num [ratio, prod_range_succ]
      nlinarith [mul_nonneg (show 0 ≤ 2-ratioA q by linarith) (show 0 ≤ (M:ℝ)-31 by linarith)]
    have hm0 : (33 : ℝ) ≤ M := by exact_mod_cast (show 33 ≤ M by omega)
    by_cases h1 : M < 63
    · have hc := cap2 hq (by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ (M:ℝ)-33 by linarith)]
    have hm' : (63 : ℝ) ≤ M := by exact_mod_cast (show 63 ≤ M by omega)
    by_cases h2 : M < 1000
    · have hc := cap3 hq (by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ (M:ℝ)-63 by linarith)]
    have hm'' : (1000 : ℝ) ≤ M := by exact_mod_cast (show 1000 ≤ M by omega)
    have hc : ratioA q ≤ 139/25 := by
      have hh := eligible_cap29 hq he
      rw [parity_ratio hq] at hh
      exact (le_mul_of_one_le_left (ratioA_pos hq).le
        (by linarith [Nat.cast_nonneg (α := ℝ) (q%2)])).trans hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ (M:ℝ)-1000 by linarith)]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hm0 : (0 : ℝ) < M := by positivity
  rw [ratioA, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hφ] at ht
  rw [div_lt_iff₀ hm0]
  linarith [mul_le_mul_of_nonneg_right hfew (Nat.cast_nonneg (α := ℝ) q)]

theorem full_period (h : Input29 M V) (hsize : 31 ≤ M) (ha : Hole M V a) (he : Eligible29 (M-a))
    (hf : 6*(M-a) ≤ M) : False := by
  obtain ⟨hd,hdM,hole⟩ := ha
  have hq : 0 < M-a := by omega
  obtain ⟨c,hc⟩ := centers hq
  have hmem : ∀ F ∈ units M a, a ≤ F ∧ F < M := fun F hF =>
    mem_Ico.mp (mem_filter.mp hF).1
  have hc' (F) (hF : F ∈ units M a) := hc F (mem_filter.mp hF).2
  apply h.notStrict
  refine strict_of_length (C := 5/6) V (insertions M V) h.valid.1 (filter_subset _ _)
    hq (by omega) (by norm_num) (units M a) c
    (fun F hF => ⟨(hc' F hF).1, coprime_of_dvd_succ (hc' F hF).2⟩) ?_
    (fun _ => Set.Icc (1/2) (5/6)) (fun _ _ _ hx => ⟨by linarith [hx.1],hx.2⟩) ?_ ?_ ?_
  · intro F hF G hG heq
    have hf' := hmem F hF
    have hg' := hmem G hG
    have d1 := (hc' F hF).2
    have d2 := (hc' G hG).2
    rw [heq] at d1
    have hm := (Nat.modEq_zero_iff_dvd.mpr d1).trans (Nat.modEq_zero_iff_dvd.mpr d2).symm
    have hmod : F ≡ G [MOD M-a] := Nat.ModEq.cancel_left_of_coprime
      (coprime_of_dvd_succ d2).symm (Nat.ModEq.add_right_cancel' 1 hm)
    have hz := Int.eq_zero_of_abs_lt_dvd (Nat.modEq_iff_dvd.mp hmod)
      (by rw [abs_lt]; constructor <;> omega)
    omega
  · intro v hv hvB F hF x hx
    have hvM : v < M := lt_of_not_ge fun hge => hvB (mem_filter.mpr ⟨hv,hge⟩)
    have hv0 := h.valid.1 v hv
    by_cases hqv : M-a ∣ v
    · obtain ⟨m,rfl⟩ := hqv
      have hm : 2 ≤ m := by
        rcases m with _ | _ | m
        · simp at hv0
        · simp [hole] at hv
        · omega
      rw [mul_comm (M-a)]
      exact retained_multiple_good hq hm (by rw [mul_comm]; exact hvM) hx.1 (by linarith [hx.2])
    apply retained_good hd hdM (hmem F hF).1 (hc' F hF).2 hv0 hvM hqv (by linarith [hx.1])
    have hfa : 5*(F : ℝ) ≤ 6*a := by
      have := hmem F hF
      exact_mod_cast (show 5*F ≤ 6*a by omega)
    linarith [mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) F)]
  · intro w hw _ F _ x hx
    have hwM := (mem_filter.mp hw).2
    have hwq : 2*((M-a : ℕ) : ℝ) ≤ w := by exact_mod_cast (show 2*(M-a) ≤ w by omega)
    linarith [mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg (α := ℝ) w)]
  · have hcU : (units M a).card = (M-a).totient := by
      have ht := Nat.filter_coprime_Ico_eq_totient (M-a) a
      rw [show a+(M-a) = M by omega] at ht
      rw [← ht]
      unfold units
      congr 1
      exact filter_congr fun _ _ => Nat.coprime_comm
    simp only [Real.volume_Icc, sum_const, nsmul_eq_mul,hcU]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    have hφ : (0 : ℝ) < (M-a).totient := by exact_mod_cast Nat.totient_pos.mpr hq
    rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hφ (by norm_num))]
    exact Local.full_length h hsize hq he hf

end Spectrum.Work29.Local
