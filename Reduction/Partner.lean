module

public import Reduction.Window
public import Reduction.Cover

/-! §4, right-hand inequality of (3). The counting step is in `Reduction.Bounded`
and `Reduction.SmallPartner`. -/

@[expose] public section

namespace Reduction

open MeasureTheory

private lemma exists_center {q F : ℕ} (hq : 0 < q) (h : F.Coprime q) :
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

private lemma coprime_of_dvd_succ {q c F : ℕ} (h : q ∣ c * F + 1) : c.Coprime q := by
  have h1 : Nat.gcd c q ∣ c * F := Dvd.dvd.mul_right (Nat.gcd_dvd_left c q) F
  have h2 : Nat.gcd c q ∣ c * F + 1 := (Nat.gcd_dvd_right c q).trans h
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

private lemma window_len {C Y d F : ℝ} (hd : 0 < d) (hF : d ≤ F) (hY : 2 * d ≤ Y)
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

/-- Right half of (3). For a hole `N - d` and `Y ≥ 2d` such that every inserted
multiple `w` of the hole has `(w/q) d ≥ Y`, a non-strict set satisfies
`∑ f_Y(F) ≤ 2rq/N` over the units `F ∈ [d, N)`. If a baseline multiple of the hole
is present, only `Y = 2d` is allowed. -/
theorem weighted_units_le {N d : ℕ} {Y : ℝ} (V : Finset ℕ)
    (pos : ∀ v ∈ V, 0 < v)
    (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V)
    (hY : 2 * (d : ℝ) ≤ Y)
    (low : (∃ v ∈ V, v < N ∧ (N - d) ∣ v) → Y = 2 * d)
    (center : ∀ w ∈ V, N ≤ w → (N - d) ∣ w → Y * ((N - d : ℕ) : ℝ) ≤ w * d)
    (ns : ¬ Strict N V) :
    ∑ F ∈ units N d, weight Y F
      ≤ 2 * (insertions N V).card * ((N - d : ℕ) : ℝ) / N := by
  classical
  have hq : 0 < N - d := Nat.sub_pos_of_lt hdN
  have hqN : N - d < N := Nat.sub_lt (by omega) hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hY0 : 0 < Y := by linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set C : ℝ := 2 * d / Y with hCdef
  have hC0 : 0 < C := by rw [hCdef]; positivity
  have hex : ∀ F : ℕ, ∃ c, F ∈ units N d → c < N - d ∧ (N - d) ∣ c * F + 1 := by
    intro F
    by_cases hF : F ∈ units N d
    · obtain ⟨c, h1, h2⟩ := exists_center hq (Finset.mem_filter.mp hF).2
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hF⟩
  choose c hc using hex
  have hmem : ∀ F ∈ units N d, d ≤ F ∧ F < N := fun F hF =>
    Finset.mem_Ico.mp (Finset.mem_filter.mp hF).1
  have hlen : ∀ F ∈ units N d,
      volume (Set.Icc (C / 2) (min C ((d : ℝ) / F))) = ENNReal.ofReal (C * weight Y F) := by
    intro F hF
    rw [Real.volume_Icc]
    exact window_len hdR (by exact_mod_cast (hmem F hF).1) hY hCdef
  have hw0 : ∀ F ∈ units N d, 0 ≤ C * weight Y F := fun F _ =>
    mul_nonneg hC0.le (le_max_left _ _)
  by_contra hcon
  apply ns
  refine strict_of_length (ι := ℕ) (N := N) (q := N - d) (C := C) V (insertions N V) pos
    (Finset.filter_subset _ _) hq hqN hC0.le (units N d) c
    (fun F hF => ⟨(hc F hF).1, coprime_of_dvd_succ (hc F hF).2⟩) ?_
    (fun F => Set.Icc (C / 2) (min C ((d : ℝ) / F))) ?_ ?_ ?_ ?_
  · -- injectivity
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
  · -- windows inside [0, C]
    intro F _ x hx
    exact ⟨by linarith [hx.1], hx.2.trans (min_le_left _ _)⟩
  · -- good
    intro v hv hvB F hF x hx
    have hvN : v < N := by
      by_contra h
      exact hvB (Finset.mem_filter.mpr ⟨hv, not_lt.mp h⟩)
    have hv0 := pos v hv
    have hFd := (hmem F hF).1
    have hFR : (0 : ℝ) < F := by exact_mod_cast (by omega : 0 < F)
    by_cases hqv : (N - d) ∣ v
    · obtain ⟨m, rfl⟩ := hqv
      have hm : 2 ≤ m := by
        rcases m with _ | _ | m
        · simp at hv0
        · exact absurd (by simpa using hv) hole
        · omega
      have hYeq : Y = 2 * d := low ⟨_, hv, hvN, Dvd.intro _ rfl⟩
      have hC1 : C = 1 := by rw [hCdef, hYeq]; field_simp
      rw [mul_comm (N - d) m]
      apply retained_multiple_good hq hm (by rw [mul_comm]; exact hvN)
      · have := hx.1; rw [hC1] at this; exact this
      · have := hx.2.trans (min_le_left _ _); rw [hC1] at this; exact this
    · apply retained_good hd hdN hFd (hc F hF).2 hv0 hvN hqv
      · linarith [hx.1]
      · exact (le_div_iff₀ hFR).mp (hx.2.trans (min_le_right _ _))
  · -- center
    intro w hw hqw F _ x hx
    have hw' := Finset.mem_filter.mp hw
    have h1 := center w hw'.1 hw'.2 hqw
    have hx1 : (d : ℝ) / Y ≤ x := by
      have := hx.1; rw [hCdef] at this
      have e : 2 * (d : ℝ) / Y / 2 = d / Y := by ring
      rwa [e] at this
    calc (((N - d : ℕ)) : ℝ) = Y * ((N - d : ℕ) : ℝ) / Y := by field_simp
      _ ≤ w * d / Y := by gcongr
      _ = w * (d / Y) := by ring
      _ ≤ w * x := by gcongr
  · -- length
    rw [Finset.sum_congr rfl hlen, ← ENNReal.ofReal_sum_of_nonneg hw0, ← Finset.mul_sum]
    have hA : 0 ≤ 2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) * C / N := by positivity
    rcases hA.lt_or_eq with hA' | hA'
    swap
    · rw [← hA', ENNReal.ofReal_zero, ENNReal.ofReal_pos]
      by_contra h0
      apply hcon
      have : ∑ F ∈ units N d, weight Y F ≤ 0 := by
        by_contra h; exact h0 (mul_pos hC0 (not_le.mp h))
      have e : 2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N = 0 := by
        have : 2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) * C / N
            = (2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N) * C := by ring
        rw [this] at hA'
        rcases mul_eq_zero.mp hA'.symm with h | h
        · exact h
        · exact absurd h hC0.ne'
      linarith
    · have hpos : 0 < C * ∑ F ∈ units N d, weight Y F := by
        by_contra h0
        apply hcon
        have h1 : ∑ F ∈ units N d, weight Y F ≤ 0 := by
          by_contra h; exact h0 (mul_pos hC0 (not_le.mp h))
        have h2 : 0 ≤ 2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N := by positivity
        linarith
      rw [ENNReal.ofReal_lt_ofReal_iff hpos]
      by_contra h
      apply hcon
      have h := not_lt.mp h
      have e : 2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) * C / N
          = C * (2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N) := by ring
      rw [e] at h
      exact le_of_mul_le_mul_left h hC0

end Reduction
