module

public import Reduction.Partner
public import Reduction.Large.Defs

/-! Inequality (1) of the paper for a sub-family of windows and an arbitrary set
`B` of possible blockers (§6, "Only `T(t') + b_0` insertions can block").
`weighted_units_le` is the case `I = units N d`, `B = insertions N V`; the proof
below is the same argument. -/

@[expose] public section

namespace Reduction

open MeasureTheory

private lemma exists_center' {q F : ℕ} (hq : 0 < q) (h : F.Coprime q) :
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

private lemma coprime_of_dvd_succ' {q c F : ℕ} (h : q ∣ c * F + 1) : c.Coprime q := by
  have h1 : Nat.gcd c q ∣ c * F := Dvd.dvd.mul_right (Nat.gcd_dvd_left c q) F
  have h2 : Nat.gcd c q ∣ c * F + 1 := (Nat.gcd_dvd_right c q).trans h
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

private lemma window_len' {C Y d F : ℝ} (hd : 0 < d) (hF : d ≤ F) (hY : 2 * d ≤ Y)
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

/-- For a hole `N - d` and `Y ≥ 2d`, take the windows `d/Y ≤ x ≤ min(2d/Y, d/F)` at
the parameters `F ∈ I`. If every speed outside `B` is good on them and every
multiple `w ∈ B` of the hole has `(w/q) d ≥ Y`, a non-strict set satisfies
`∑_{F ∈ I} f_Y(F) ≤ 2 |B| q / N`. -/
theorem weighted_sub_le {N d : ℕ} {Y : ℝ} (V B I : Finset ℕ)
    (pos : ∀ v ∈ V, 0 < v) (hB : B ⊆ V)
    (hd : 0 < d) (hdN : d < N)
    (hY : 2 * (d : ℝ) ≤ Y)
    (hI : I ⊆ units N d)
    (good : ∀ v ∈ V, v ∉ B → ∀ F ∈ I, ∀ p : ℕ, (N - d) ∣ p * F + 1 →
      ∀ x : ℝ, (d : ℝ) / Y ≤ x → x * F ≤ d →
        1 / (N : ℝ) ≤ distance v (time N (N - d) p x))
    (center : ∀ w ∈ B, (N - d) ∣ w → Y * ((N - d : ℕ) : ℝ) ≤ w * d)
    (ns : ¬ Strict N V) :
    ∑ F ∈ I, weight Y F ≤ 2 * B.card * ((N - d : ℕ) : ℝ) / N := by
  classical
  have hq : 0 < N - d := Nat.sub_pos_of_lt hdN
  have hqN : N - d < N := Nat.sub_lt (by omega) hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hY0 : 0 < Y := by linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set C : ℝ := 2 * d / Y with hCdef
  have hC0 : 0 < C := by rw [hCdef]; positivity
  have hex : ∀ F : ℕ, ∃ c, F ∈ I → c < N - d ∧ (N - d) ∣ c * F + 1 := by
    intro F
    by_cases hF : F ∈ I
    · obtain ⟨c, h1, h2⟩ := exists_center' hq (Finset.mem_filter.mp (hI hF)).2
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hF⟩
  choose c hc using hex
  have hmem : ∀ F ∈ I, d ≤ F ∧ F < N := fun F hF =>
    Finset.mem_Ico.mp (Finset.mem_filter.mp (hI hF)).1
  have hlen : ∀ F ∈ I,
      volume (Set.Icc (C / 2) (min C ((d : ℝ) / F))) = ENNReal.ofReal (C * weight Y F) := by
    intro F hF
    rw [Real.volume_Icc]
    exact window_len' hdR (by exact_mod_cast (hmem F hF).1) hY hCdef
  have hw0 : ∀ F ∈ I, 0 ≤ C * weight Y F := fun F _ =>
    mul_nonneg hC0.le (le_max_left _ _)
  by_contra hcon
  apply ns
  refine strict_of_length (ι := ℕ) (N := N) (q := N - d) (C := C) V B pos
    hB hq hqN hC0.le I c
    (fun F hF => ⟨(hc F hF).1, coprime_of_dvd_succ' (hc F hF).2⟩) ?_
    (fun F => Set.Icc (C / 2) (min C ((d : ℝ) / F))) ?_ ?_ ?_ ?_
  · -- injectivity of the centers
    intro F₁ h₁ F₂ h₂ he
    have hF₁ := hmem F₁ h₁
    have hF₂ := hmem F₂ h₂
    have d1 := (hc F₁ h₁).2
    have d2 := (hc F₂ h₂).2
    rw [he] at d1
    have hcop : Nat.gcd (N - d) (c F₂) = 1 := Nat.Coprime.symm (coprime_of_dvd_succ' d2)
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
  · -- speeds outside `B` are good
    intro v hv hvB F hF x hx
    have hFd := (hmem F hF).1
    have hFR : (0 : ℝ) < F := by exact_mod_cast (by omega : 0 < F)
    refine good v hv hvB F hF (c F) (hc F hF).2 x ?_ ?_
    · have := hx.1; rw [hCdef] at this
      have e : 2 * (d : ℝ) / Y / 2 = d / Y := by ring
      rwa [e] at this
    · exact (le_div_iff₀ hFR).mp (hx.2.trans (min_le_right _ _))
  · -- common-center condition
    intro w hw hqw F _ x hx
    have h1 := center w hw hqw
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
    have hA : 0 ≤ 2 * (B.card : ℝ) * ((N - d : ℕ) : ℝ) * C / N := by positivity
    rcases hA.lt_or_eq with hA' | hA'
    swap
    · rw [← hA', ENNReal.ofReal_zero, ENNReal.ofReal_pos]
      by_contra h0
      apply hcon
      have : ∑ F ∈ I, weight Y F ≤ 0 := by
        by_contra h; exact h0 (mul_pos hC0 (not_le.mp h))
      have e : 2 * (B.card : ℝ) * ((N - d : ℕ) : ℝ) / N = 0 := by
        have : 2 * (B.card : ℝ) * ((N - d : ℕ) : ℝ) * C / N
            = (2 * (B.card : ℝ) * ((N - d : ℕ) : ℝ) / N) * C := by ring
        rw [this] at hA'
        rcases mul_eq_zero.mp hA'.symm with h | h
        · exact h
        · exact absurd h hC0.ne'
      linarith
    · have hpos : 0 < C * ∑ F ∈ I, weight Y F := by
        by_contra h0
        apply hcon
        have h1 : ∑ F ∈ I, weight Y F ≤ 0 := by
          by_contra h; exact h0 (mul_pos hC0 (not_le.mp h))
        have h2 : 0 ≤ 2 * (B.card : ℝ) * ((N - d : ℕ) : ℝ) / N := by positivity
        linarith
      rw [ENNReal.ofReal_lt_ofReal_iff hpos]
      by_contra h
      apply hcon
      have h := not_lt.mp h
      have e : 2 * (B.card : ℝ) * ((N - d : ℕ) : ℝ) * C / N
          = C * (2 * (B.card : ℝ) * ((N - d : ℕ) : ℝ) / N) := by ring
      rw [e] at h
      exact le_of_mul_le_mul_left h hC0

end Reduction
