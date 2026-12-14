module

public import Reduction.Third.Overlap
public import Reduction.Partner

@[expose] public section

/-! Specialize the covering and window arguments of Reduction.Cover and
Reduction.Partner to the new per-speed cost for a short interval of units. -/

namespace Reduction.Third
open MeasureTheory

private lemma eqSet_countable {N q p v : ℕ} (hq : 0 < q) (hN : 0 < N) (hv : 0 < v) :
    {x : ℝ | distance v (time N q p x) = 1 / (N : ℝ)}.Countable := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  refine (Set.countable_range (fun zb : ℤ × Bool =>
    ((((zb.1 : ℝ) + (if zb.2 then 1 else -1) / (N : ℝ)) / v) - (p : ℝ) / q) * ((q : ℝ) * N))).mono ?_
  intro x hx
  simp only [Set.mem_ofPred_eq, distance] at hx
  have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  rcases (abs_eq h0).1 hx with h | h
  · refine ⟨(round ((v : ℝ) * time N q p x), true), ?_⟩
    have ht : time N q p x = ((round ((v : ℝ) * time N q p x) : ℝ) + 1 / (N : ℝ)) / v := by
      rw [eq_div_iff hv'.ne']
      linarith
    simp only [ite_true]
    rw [← ht]
    unfold time
    field_simp
    ring
  · refine ⟨(round ((v : ℝ) * time N q p x), false), ?_⟩
    have ht : time N q p x = ((round ((v : ℝ) * time N q p x) : ℝ) + (-1) / (N : ℝ)) / v := by
      rw [eq_div_iff hv'.ne', neg_div]
      linarith
    simp only [Bool.false_eq_true, ite_false]
    rw [← ht]
    unfold time
    field_simp
    ring

/-- If every speed outside `B` is good on the windows and the windows are longer
than the speeds of `B` can block, some time is strict. -/
private theorem strict_of_third {d N q : ℕ} (he : 2 ∣ q) (hbig : N ≤ 2*q) {C : ℝ} (V B : Finset ℕ)
    (pos : ∀ v ∈ V, 0 < v) (hB : B ⊆ V)
    (hq : 0 < q) (hqN : q < N) (hC : 0 ≤ C)
    (S : Finset ℕ) (c : ℕ → ℕ) (hc : ∀ i ∈ S, c i < q ∧ (c i).Coprime q)
    (inj : Set.InjOn c S)
    (hF : ∀ i ∈ S, d ≤ i ∧ 3*(i-d) < q ∧ q ∣ c i*i+1)
    (X : ℕ → Set ℝ) (hX : ∀ i ∈ S, X i ⊆ Set.Icc (C/2) C)
    (good : ∀ v ∈ V, v ∉ B → ∀ i ∈ S, ∀ x ∈ X i,
      1 / (N : ℝ) ≤ distance v (time N q (c i) x))
    (center : ∀ w ∈ B, q ∣ w → ∀ i ∈ S, ∀ x ∈ X i, (q : ℝ) ≤ w * x)
    (len : ENNReal.ofReal (B.card * q * C / N) < ∑ i ∈ S, volume (X i)) :
    Strict N V := by
  by_contra hS
  unfold Strict at hS
  push Not at hS
  have hN : 0 < N := lt_trans hq hqN
  have key : ∀ i ∈ S, volume (X i) ≤
      ∑ w ∈ B, volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)} := by
    intro i hi
    have hsub : X i ⊆ (⋃ w ∈ B, {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)}) ∪
        (⋃ v ∈ (V : Set ℕ), {x : ℝ | distance v (time N q (c i) x) = 1 / (N : ℝ)}) := by
      intro x hx
      obtain ⟨v, hvV, hv⟩ := hS (time N q (c i) x)
      by_cases hvB : v ∈ B
      · left
        exact Set.mem_biUnion hvB ⟨hx, hv⟩
      · right
        exact Set.mem_biUnion (Finset.mem_coe.2 hvV) (le_antisymm hv (good v hvV hvB i hi x hx))
    have hnull : volume (⋃ v ∈ (V : Set ℕ),
        {x : ℝ | distance v (time N q (c i) x) = 1 / (N : ℝ)}) = 0 :=
      (Set.Countable.biUnion V.countable_toSet
        (fun v hv => eqSet_countable hq hN (pos v (Finset.mem_coe.1 hv)))).measure_zero _
    calc volume (X i) ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ = volume (⋃ w ∈ B, {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)}) := by
        rw [hnull, add_zero]
      _ ≤ _ := measure_biUnion_finset_le _ _
  have h1 : ∑ i ∈ S, volume (X i) ≤ ENNReal.ofReal (B.card * q * C / N) := by
    calc ∑ i ∈ S, volume (X i)
        ≤ ∑ i ∈ S, ∑ w ∈ B,
            volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)} :=
          Finset.sum_le_sum key
      _ = ∑ w ∈ B, ∑ i ∈ S,
            volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)} :=
          Finset.sum_comm
      _ ≤ ∑ _w ∈ B, ENNReal.ofReal (q * C / N) :=
          Finset.sum_le_sum (fun w hw =>
            blocked_third he hbig hq hqN (pos w (hB hw)) hC S c hc inj hF X hX (center w hw))
      _ = ENNReal.ofReal (B.card * q * C / N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : ((B.card : ℝ) * q * C / N) = (B.card : ℝ) * (q * C / N) := by ring
          rw [this, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact absurd len (not_lt.2 h1)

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

theorem weighted_third_le {N d : ℕ} {Y : ℝ} (V : Finset ℕ)
    (pos : ∀ v ∈ V, 0 < v)
    (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V)
    (he : 2 ∣ N-d) (hbig : N ≤ 2*(N-d))
    (S : Finset ℕ) (hsub : S ⊆ units N d) (hspan : ∀ F ∈ S, 3*(F-d)<N-d)
    (hY : 2 * (d : ℝ) ≤ Y)
    (low : (∃ v ∈ V, v < N ∧ (N - d) ∣ v) → Y = 2 * d)
    (center : ∀ w ∈ V, N ≤ w → (N - d) ∣ w → Y * ((N - d : ℕ) : ℝ) ≤ w * d)
    (ns : ¬ Strict N V) :
    ∑ F ∈ S, weight Y F
      ≤ ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N := by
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
  by_contra hcon
  apply ns
  refine strict_of_third (d := d) he hbig (N := N) (q := N - d) (C := C) V (insertions N V) pos
    (Finset.filter_subset _ _) hq hqN hC0.le S c
    (fun F hF => ⟨(hc F hF).1, coprime_of_dvd_succ (hc F hF).2⟩) ?_
    (fun F hF => ⟨(hmem F hF).1, hspan F hF, (hc F hF).2⟩)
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
    exact ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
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
    have hA : 0 ≤ ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) * C / N := by positivity
    rcases hA.lt_or_eq with hA' | hA'
    swap
    · rw [← hA', ENNReal.ofReal_zero, ENNReal.ofReal_pos]
      by_contra h0
      apply hcon
      have : ∑ F ∈ S, weight Y F ≤ 0 := by
        by_contra h; exact h0 (mul_pos hC0 (not_le.mp h))
      have e : ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N = 0 := by
        have : ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) * C / N
            = (((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N) * C := by ring
        rw [this] at hA'
        rcases mul_eq_zero.mp hA'.symm with h | h
        · exact h
        · exact absurd h hC0.ne'
      linarith
    · have hpos : 0 < C * ∑ F ∈ S, weight Y F := by
        by_contra h0
        apply hcon
        have h1 : ∑ F ∈ S, weight Y F ≤ 0 := by
          by_contra h; exact h0 (mul_pos hC0 (not_le.mp h))
        have h2 : 0 ≤ ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N := by positivity
        linarith
      rw [ENNReal.ofReal_lt_ofReal_iff hpos]
      by_contra h
      apply hcon
      have h := not_lt.mp h
      have e : ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) * C / N
          = C * (((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N) := by ring
      rw [e] at h
      exact le_of_mul_le_mul_left h hC0

end Reduction.Third
