module

public import Reduction.Window

@[expose] public section

/-! Auxiliary results for the 56r proof in DENSITY.md. -/

namespace Reduction.LowSpectrum
open Finset

/-- A single displacement on any fraction 1/D of a period. -/
theorem short_period_count {q w m d D : ℕ} (hD : 0 < D) (hq : 0 < q) (S : Finset ℕ) (p : ℕ → ℕ)
    (hF : ∀ F ∈ S, d ≤ F ∧ D * (F-d) < q ∧ q ∣ p F * F + 1) :
    (S.filter (fun F => q ∣ p F * w + m)).card ≤ (Nat.gcd q w + D - 1) / D := by
  let g := Nat.gcd q w
  let L := q / g
  have lg : L * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q w)
  have hL : 0 < L := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q w))
    (Nat.gcd_pos_of_pos_left w hq)
  rw [← card_range ((Nat.gcd q w + D - 1) / D)]
  apply card_le_card_of_injOn (fun F => (F-d)/L)
  · intro F h
    obtain ⟨hs, -⟩ := mem_filter.mp h
    have half := (hF F hs).2.1
    rw [Finset.mem_coe, mem_range, Nat.div_lt_iff_lt_mul hL]
    have hceil : g ≤ D * ((Nat.gcd q w + D - 1) / D) := by
      unfold g
      have := Nat.div_add_mod (Nat.gcd q w + D - 1) D
      have := Nat.mod_lt (Nat.gcd q w + D - 1) hD
      omega
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le D)
    calc
      D * (F-d) < q := half
      _ = L * g := lg.symm
      _ ≤ L * (D * ((Nat.gcd q w + D - 1) / D)) := Nat.mul_le_mul_left L hceil
      _ = _ := by ring
  · intro F h G h' heq
    obtain ⟨hs, hm⟩ := mem_filter.mp h
    obtain ⟨hs', hm'⟩ := mem_filter.mp h'
    have hmod : p F * w + m ≡ p G * w + m [MOD q] :=
      (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr hm').symm
    have hp : p F ≡ p G [MOD L] :=
      Nat.ModEq.cancel_right_div_gcd hq (Nat.ModEq.add_right_cancel' m hmod)
    have hdiv : L ∣ q := ⟨g, lg.symm⟩
    have hf := (hF F hs).2.2
    have hg := (hF G hs').2.2
    have hcop : Nat.gcd L (p G) = 1 := by
      have h₁ : Nat.gcd L (p G) ∣ p G * G := (Nat.gcd_dvd_right _ _).mul_right _
      have h₂ := (Nat.gcd_dvd_left L (p G)).trans (hdiv.trans hg)
      exact Nat.dvd_one.mp ((Nat.dvd_add_right h₁).mp h₂)
    have he : p G * F + 1 ≡ p G * G + 1 [MOD L] :=
      ((hp.symm.mul_right F).add_right 1).trans
        ((Nat.modEq_zero_iff_dvd.mpr (hdiv.trans hf)).trans
          (Nat.modEq_zero_iff_dvd.mpr (hdiv.trans hg)).symm)
    have hfg := Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 he)
    have hfg' : F-d ≡ G-d [MOD L] := by
      apply Nat.ModEq.add_right_cancel' d
      rw [Nat.sub_add_cancel (hF F hs).1, Nat.sub_add_cancel (hF G hs').1]
      exact hfg
    have h₁ := Nat.div_add_mod (F-d) L
    have h₂ := Nat.div_add_mod (G-d) L
    have hmEq : (F-d)%L = (G-d)%L := hfg'
    change (F-d)/L = (G-d)/L at heq
    rw [heq, hmEq] at h₁
    have := (hF F hs).1
    have := (hF G hs').1
    omega

/-- The largest tail cost is at the first jump from one to two lifts. -/
theorem lift_cost {g d m : ℕ} (hd : 2 ≤ d) (hg : d < g)
    (hm : m = (g+d-1)/d) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (2*m : ℝ)/(g+b) ≤ 4/(d+1+b) := by
  have hd' : 0 < d := by omega
  have hg' : 0 < g := by omega
  have h2 : 2 ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le hd']
    omega
  have hmul : m*d ≤ g+d-1 := hm ▸ Nat.div_mul_le_self _ _
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast h2
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hrel : (m : ℝ)*d + 1 ≤ g+d := by
    exact_mod_cast (show m*d+1 ≤ g+d by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (m : ℝ)-2 by linarith)
    (show 0 ≤ (d : ℝ)-1-b by linarith)]

/-- At the double wrap, the quotient must be one. This also handles
equality at the upper endpoint if F > a. -/
theorem double_quotient {M a e F j : ℕ} (ha : a ≤ F)
    (hcap : M < 2*e+F ∨ (M ≤ 2*e+F ∧ a < F))
    (hpos : 2*e < M) (heq : j*F + 2*e = M+a) :
    j = 1 ∧ F + 2*e = M+a := by
  have hj : j < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_right F h
    omega
  have hj' : j = 1 := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, zero_mul] at heq
      omega
    · omega
  simp [hj'] at heq
  exact ⟨hj', heq⟩

/-- Neither the largest-deficit test nor the later, shorter tests can
have a wrap from a double. At the prime test F is strictly above a. -/
theorem double_exclusion {M a e F j : ℕ} (ha : a ≤ F)
    (hcap : M < 2*e+F ∨ (M ≤ 2*e+F ∧ a < F))
    (he : 200*e < 83*M)
    (htrial : (e ≤ a ∧ F+a < M) ∨ 6*F ≤ 6*a+M)
    (heq : j*F + 2*e = M+a) : False := by
  have := (double_quotient ha hcap (by omega) heq).2
  omega

/-- From the modular equation and the real-window upper bound (cleared
of denominators), no positive displacement can be a hit by a double. -/
theorem no_double_hit {q a e F j : ℕ} (ha : a ≤ F)
    (ha' : a < q) (he : 200*e < 83*(q+a)) (he' : 0 < e)
    (hj : 0 < j) (hc : F.Coprime 2)
    (htrial : (e ≤ a ∧ F < q) ∨ 6*F ≤ 6*a+(q+a))
    (hmod : j*F+2*e ≡ 2*a [MOD q])
    (hhit : (j*F+2*e)*(q+a) < 2*a*(q+a)+q*(2*e+F)) : False := by
  have hlow : a ≤ j*F := le_trans ha (Nat.le_mul_of_pos_left _ hj)
  by_cases hsmall : j*F + 2*e < 2*a+q
  · have hd := Nat.modEq_iff_dvd.mp hmod
    have hz := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    have heq : j*F + 2*e = 2*a := by omega
    have hd' : F ∣ a-e := by
      apply hc.dvd_of_dvd_mul_left
      rw [Nat.mul_sub, ← heq, Nat.add_sub_cancel]
      exact dvd_mul_left _ _
    have := Nat.eq_zero_of_dvd_of_lt hd' (by omega)
    omega
  have hcap : q+a < 2*e+F := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    have := Nat.mul_le_mul_right (q+a) (le_of_not_gt hsmall)
    nlinarith
  have hub : j*F+2*e < 2*a+2*q := by
    have hu : 2*e+F < 2*(q+a) := by omega
    have := Nat.mul_le_mul_left q hu.le
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (q+a))
    nlinarith
  have hadd : 2*a+q ≡ 2*a [MOD q] := by simp [Nat.ModEq]
  have hd := Nat.modEq_iff_dvd.mp (hmod.trans hadd.symm)
  have hz := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  exact double_exclusion (M := q+a) (j := j) ha (Or.inl hcap) he (by omega) (by omega)

/-- The retained M is harmless on the open interval F > a.
The phase condition supplies M ≡ j F modulo q. -/
theorem retained_boundary {M a q F j : ℕ} (hq : M = q+a)
    (ha : a < F) (hj : 0 < j) (hmod : M ≡ j*F [MOD q]) : M ≤ j*F := by
  by_contra! hlt
  have hpos : a < j*F := lt_of_lt_of_le ha (Nat.le_mul_of_pos_left _ hj)
  have hd : q ∣ M-j*F := Nat.modEq_iff_dvd' hlt.le |>.mp hmod.symm
  have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

theorem dense_contradiction {s b t2 t3 t7 t15 t31 t63 t79 : ℝ}
    (hs : 0 < s) (herr : 10^9*b ≤ 6*s) (h2 : s-b ≤ t2)
    (a2 : t2/15 ≤ 64/5*(t3+b))
    (a3 : t3/4 ≤ 64/5*(t7+b))
    (a7 : 7*t7/6 ≤ 64/5*(t15+b))
    (a15 : 15*t15/6 ≤ 64/5*(t31+b))
    (a31 : 31*t31/6 ≤ 64/5*(t63+b))
    (a63 : 63*t63/6 ≤ 64/5*(t79+b))
    (a79 : 79*t79/6 ≤ 64/5*(t79+b)) : False := by
  linarith

end Reduction.LowSpectrum

#print axioms Reduction.LowSpectrum.short_period_count
#print axioms Reduction.LowSpectrum.lift_cost
#print axioms Reduction.LowSpectrum.double_quotient
#print axioms Reduction.LowSpectrum.double_exclusion
#print axioms Reduction.LowSpectrum.no_double_hit
#print axioms Reduction.LowSpectrum.retained_boundary
#print axioms Reduction.LowSpectrum.dense_contradiction
