module

public import Spectrum.Task3.Overlap
public import Spectrum.Task29.Contracts

@[expose] public section

namespace Spectrum.Work29.Dense
open Reduction MeasureTheory Finset Work3

-- Center and length identities from Reduction.Third.Window.
theorem exists_center {q F : ℕ} (hq : 0 < q) (h : F.Coprime q) :
    ∃ c, c < q ∧ q ∣ c * F + 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨(-((ZMod.unitOfCoprime F h)⁻¹ : (ZMod q)ˣ) : ZMod q).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have h1 : (((ZMod.unitOfCoprime F h)⁻¹ : (ZMod q)ˣ) : ZMod q) * (F : ZMod q) = 1 := by
    have := (ZMod.unitOfCoprime F h).inv_mul
    rwa [ZMod.coe_unitOfCoprime] at this
  rw [neg_mul, h1]; ring

theorem coprime_of_dvd_succ {q c F : ℕ} (h : q ∣ c * F + 1) : c.Coprime q := by
  have h1 : Nat.gcd c q ∣ c * F := Dvd.dvd.mul_right (Nat.gcd_dvd_left c q) F
  have h2 : Nat.gcd c q ∣ c * F + 1 := (Nat.gcd_dvd_right c q).trans h
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

theorem window_len {C Y d F : ℝ} (hd : 0 < d) (hF : d ≤ F) (hY : 2 * d ≤ Y)
    (hC : C = 2 * d / Y) :
    ENNReal.ofReal (min C (d / F) - C / 2) = ENNReal.ofReal (C * weight Y F) := by
  have hF0 : 0 < F := lt_of_lt_of_le hd hF
  have hY0 : 0 < Y := by linarith
  have hC0 : 0 < C := by rw [hC]; positivity
  have key : C * min (1 / 2) ((Y / F - 1) / 2) = min C (d / F) - C / 2 := by
    rw [← min_sub_sub_right, mul_min_of_nonneg _ _ hC0.le]
    congr 1
    · ring
    · rw [hC]; field_simp
  unfold weight
  rw [mul_max_of_nonneg _ _ hC0.le, key, mul_zero]
  rcases le_total (min C (d / F) - C / 2) 0 with h | h
  · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  · rw [max_eq_right h]

theorem third_cost :
  ∀ (M a k : ℕ) (V B I : Finset ℕ), Input29 M V → Hole M V a →
    2 ≤ k → 2*a < M → B ⊆ V → I ⊆ units M a →
    (∀ F ∈ I, 3*(F-a) < M-a) →
    (∀ v ∈ V, v ∉ B → ∀ F ∈ I, ∀ p : ℕ, M-a ∣ p*F+1 →
      ∀ x : ℝ, 1/(k : ℝ) ≤ x → x*F ≤ a →
        1/(M : ℝ) ≤ distance v (time M (M-a) p x)) →
    (∀ w ∈ B, M-a ∣ w → k*(M-a) ≤ w) →
    ∑ F ∈ I, weight (k*a) F ≤ (B.card : ℝ) := by
  intro N d k V B S h hole hk _ hB hsub hspan good center
  obtain ⟨hd,hdN,_⟩ := hole
  let Y := (k : ℝ)*d
  have hY : 2*(d : ℝ) ≤ Y := by unfold Y; exact_mod_cast Nat.mul_le_mul_right d hk
  classical
  have hq : 0 < N - d := Nat.sub_pos_of_lt hdN
  have hqN : N - d < N := Nat.sub_lt (by omega) hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hY0 : 0 < Y := by linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set C : ℝ := 2 * d / Y with hCdef
  have hC0 : 0 < C := by rw [hCdef]; positivity
  have hex : ∀ F : ℕ, ∃ c, F ∈ S → c < N - d ∧ (N - d) ∣ c * F + 1 := by
    intro F
    by_cases hF : F ∈ S
    · obtain ⟨c, h1, h2⟩ := exists_center hq (Finset.mem_filter.mp (hsub hF)).2
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hF⟩
  choose c hc using hex
  have hmem : ∀ F ∈ S, d ≤ F ∧ F < N := fun F hF =>
    Finset.mem_Ico.mp (Finset.mem_filter.mp (hsub hF)).1
  have hlen : ∀ F ∈ S,
      volume (Set.Icc (C / 2) (min C ((d : ℝ) / F))) = ENNReal.ofReal (C * weight Y F) := by
    intro F hF
    rw [Real.volume_Icc]
    exact window_len hdR (by exact_mod_cast (hmem F hF).1) hY hCdef
  have hw0 : ∀ F ∈ S, 0 ≤ C * weight Y F := fun F _ =>
    mul_nonneg hC0.le (le_max_left _ _)
  have inj : Set.InjOn c S := by
    intro F₁ h₁ F₂ h₂ he
    have hF₁ := hmem F₁ h₁
    have hF₂ := hmem F₂ h₂
    have d1 := (hc F₁ h₁).2
    have d2 := (hc F₂ h₂).2
    rw [he] at d1
    have hcop : Nat.gcd (N - d) (c F₂) = 1 := Nat.Coprime.symm (coprime_of_dvd_succ d2)
    have hmod : c F₂ * F₁ + 1 ≡ c F₂ * F₂ + 1 [MOD (N - d)] :=
      ((Nat.modEq_zero_iff_dvd).mpr d1).trans ((Nat.modEq_zero_iff_dvd).mpr d2).symm
    have hmod2 : F₁ ≡ F₂ [MOD (N - d)] :=
      Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 hmod)
    have hdvd : ((N - d : ℕ) : ℤ) ∣ (F₂ : ℤ) - F₁ := (Nat.modEq_iff_dvd).mp hmod2
    have hz : (F₂ : ℤ) - F₁ = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd
      rw [abs_lt]; constructor <;> omega
    omega
  let X := fun F : ℕ => Set.Icc (C/2) (min C ((d : ℝ)/F))
  let hit := fun F w => {x | x ∈ X F ∧ distance w (time N (N-d) (c F) x) ≤ 1/(N : ℝ)}
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have start : C/2 = 1/(k : ℝ) := by rw [hCdef]; unfold Y; field_simp
  have cover (F : ℕ) (hf : F ∈ S) : volume (X F) ≤ ∑ w ∈ B, volume (hit F w) := by
    apply le_trans _ (measure_biUnion_finset_le _ _)
    apply measure_mono
    intro x hx
    have bad : ¬ ∀ v ∈ V, 1/(N : ℝ) ≤ distance v (time N (N-d) (c F) x) :=
      fun g => h.low ⟨_,g⟩
    push Not at bad
    obtain ⟨v,hv,lt⟩ := bad
    have vb : v ∈ B := by
      by_contra out
      apply lt.not_ge
      apply good v hv out F hf (c F) (hc F hf).2 x (start ▸ hx.1)
      have fp : (0 : ℝ) < F := by exact_mod_cast hd.trans_le (hmem F hf).1
      exact (le_div_iff₀ fp).mp (hx.2.trans (min_le_right _ _))
    exact Set.mem_biUnion vb ⟨hx,lt.le⟩
  have upper (w : ℕ) (hw : w ∈ B) : ∑ F ∈ S, volume (hit F w) ≤ ENNReal.ofReal C := by
    refine short_cost hq hqN (h.valid.1 w (hB hw)) hC0.le S c
      (fun i hi => ⟨(hc i hi).1,coprime_of_dvd_succ (hc i hi).2⟩) inj
      (fun i hi => ⟨(hmem i hi).1,hspan i hi,(hc i hi).2⟩) X
      (fun i _ _ hx => ⟨hx.1,hx.2.trans (min_le_left _ _)⟩) ?_
    intro dv i _ x hx
    have lo : 1/(k : ℝ) ≤ x := start ▸ hx.1
    have wc : (k : ℝ)*↑(N-d) ≤ w := by exact_mod_cast center w hw dv
    have := (div_le_iff₀ kp).mp lo
    nlinarith only [mul_le_mul_of_nonneg_right wc ((by positivity : (0 : ℝ) ≤ 1/k).trans lo),
      mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) (N-d))]
  have total : ∑ F ∈ S, volume (X F) ≤ ENNReal.ofReal ((B.card : ℝ)*C) := by
    apply (sum_le_sum cover).trans
    rw [sum_comm]
    apply (sum_le_sum upper).trans
    rw [sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  change ∑ F ∈ S, volume (Set.Icc (C/2) (min C ((d : ℝ)/F))) ≤ _ at total
  rw [sum_congr rfl hlen,← ENNReal.ofReal_sum_of_nonneg hw0,← mul_sum] at total
  have le := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (B.card : ℝ)*C)).mp total
  rw [mul_comm (B.card : ℝ)] at le
  exact le_of_mul_le_mul_left le hC0

end Spectrum.Work29.Dense
