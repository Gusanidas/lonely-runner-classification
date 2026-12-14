module

public import Spectrum.Task3.NonBlock

@[expose] public section

namespace Spectrum.Work29.Dense
open Reduction Work3

theorem no_hit {M a e F l j : ℕ} (ha : 0 < a) (he : 0 < e) (ab : 100*a < 44*M)
    (b : PreliminaryBound M e l) (reach : l*a < M) (af : a ≤ F)
    (ea : e ≤ a) (short : F < M-a) (higher : 3 ≤ l → 100*F < 40*M) (hj : 0 < j) (cop : F.Coprime l)
    (cong : j*F+l*e ≡ l*a [MOD M-a])
    (hit : (j*F+l*e)*M < l*a*M+(M-a)*(l*e+F)) : False := by
  have low := af.trans (Nat.le_mul_of_pos_left F hj)
  by_cases small : j*F+l*e < l*a+(M-a)
  · have eq : j*F+l*e = l*a := by
      have := Int.eq_zero_of_abs_lt_dvd (Nat.modEq_iff_dvd.mp cong)
        (by rw [abs_lt]; omega)
      omega
    have dvd : F ∣ a-e := by
      apply cop.dvd_of_dvd_mul_left
      rw [Nat.mul_sub, ← eq, Nat.add_sub_cancel]
      exact dvd_mul_left _ _
    have := Nat.eq_zero_of_dvd_of_lt dvd (by omega)
    have := Nat.mul_le_mul_left l (by omega : a ≤ e)
    omega
  have cap : M < l*e+F := by
    by_contra! h
    have := Nat.mul_le_mul_left (M-a) h
    have := Nat.mul_le_mul_right M (le_of_not_gt small)
    nlinarith
  have upper : j*F+l*e < l*a+2*(M-a) := by
    have ub : l*e+F < 2*M := by
      have := (preliminary_bounds b).2.2
      omega
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le M)
    nlinarith [Nat.mul_le_mul_left (M-a) ub.le]
  have add : l*a+(M-a) ≡ l*a [MOD M-a] := by simp [Nat.ModEq]
  have := Int.eq_zero_of_abs_lt_dvd (Nat.modEq_iff_dvd.mp (cong.trans add.symm))
    (by rw [abs_lt]; omega)
  have eq : j*F+l*e = M-a+l*a := by omega
  rcases b with ⟨rfl,h⟩ | ⟨hl,h⟩
  · have one := (LowSpectrum.double_quotient (M := M) (j := j) af (.inl cap)
      (by omega) (by omega)).2
    have : F ≥ M-a := by omega
    omega
  have lt := higher hl
  rw [mul_assoc] at h
  omega

theorem wide_partner_window {M a e F p l : ℕ} {x : ℝ}
    (ha : 0 < a) (he : 0 < e) (ab : 100*a < 44*M)
    (b : PreliminaryBound M e l) (reach : l*a < M) (af : a ≤ F)
    (ea : e ≤ a) (short : F < M-a) (higher : 3 ≤ l → 100*F < 40*M) (cop : F.Coprime l)
    (hp : M-a ∣ p*F+1) (hx : 0 ≤ x) (xf : x*F ≤ a)
    (center : M-a ∣ l*(M-e) → (↑(M-a) : ℝ) ≤ ↑(l*(M-e))*x) :
    1/(M : ℝ) ≤ distance (l*(M-e)) (time M (M-a) p x) := by
  by_contra! bad
  obtain ⟨j,hj,cong,h⟩ := displacement (by omega) (Nat.sub_le _ _) hx hp center bad
  have em : e ≤ M := by have := (preliminary_bounds b).2.1; omega
  have am : a ≤ M := by omega
  apply no_hit (j := j) ha he ab b reach af ea short higher hj cop
  · have eq : l*(M-e)+l*e = l*(M-a)+l*a := by
      rw [← mul_add,← mul_add,Nat.sub_add_cancel em,Nat.sub_add_cancel am]
    apply (cong.symm.add_right (l*e)).trans
    rw [eq]
    exact (Nat.modEq_mul_modulus_add_iff.mpr (Nat.ModEq.refl _)).symm
  have h1 := mul_lt_mul_of_pos_right h (show (0 : ℝ) < F by exact_mod_cast ha.trans_le af)
  have h2 := mul_le_mul_of_nonneg_left xf (Nat.cast_nonneg (α := ℝ) (l*(M-e)))
  rw [Nat.cast_mul,Nat.cast_sub em,Nat.cast_sub am] at h1
  rw [Nat.cast_mul,Nat.cast_sub em] at h2
  suffices ((j : ℝ)*F+l*e)*M < l*a*(M : ℝ)+((M : ℝ)-a)*(l*e+F) by
    rw [← Nat.cast_sub am] at this
    exact_mod_cast this
  linarith only [h1,h2]

end Spectrum.Work29.Dense
