module

public import Spectrum.Task3.Rows
public import Density
public import HalfPeriod

@[expose] public section

namespace Spectrum.Work3
open Reduction

/-- The first trial uses the largest deficit. Later trials cap the
width at 12 percent of M, independently of the blocking multiplier. -/
def Trial (M a e F : ℕ) : Prop :=
  (e ≤ a ∧ 5*F < 6*a) ∨ (300*a < 56*M ∧ 100*F < 100*a+12*M)

theorem no_wrap {M a e F l j : ℕ} (ab : 100*a < 44*M)
    (b : PreliminaryBound M e l) (reach : l*a < M) (af : a ≤ F)
    (trial : Trial M a e F) (hit : M < l*e+F)
    (eq : j*F+l*e = M-a+l*a) : False := by
  unfold Trial at trial
  rcases b with ⟨rfl,h⟩ | ⟨hl,h⟩
  · have := (LowSpectrum.double_quotient (M := M) (j := j) af (.inl hit)
      (by omega) (by omega)).2
    omega
  rw [mul_assoc] at h
  have := Nat.mul_le_mul_right a hl
  omega

theorem no_hit {M a e F l j : ℕ} (ha : 0 < a) (he : 0 < e) (ab : 100*a < 44*M)
    (b : PreliminaryBound M e l) (reach : l*a < M) (af : a ≤ F)
    (trial : Trial M a e F) (hj : 0 < j) (cop : F.Coprime l)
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
      unfold Trial at trial
      omega
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le M)
    nlinarith [Nat.mul_le_mul_left (M-a) ub.le]
  have add : l*a+(M-a) ≡ l*a [MOD M-a] := by simp [Nat.ModEq]
  have := Int.eq_zero_of_abs_lt_dvd (Nat.modEq_iff_dvd.mp (cong.trans add.symm))
    (by rw [abs_lt]; omega)
  exact no_wrap (j := j) ab b reach af trial cap (by omega)

/-- Turn a real hit into a positive integer displacement. At zero
displacement the center hypothesis alone rules out a hit. -/
theorem displacement {M q F p v : ℕ} {x : ℝ}
    (hq : 0 < q) (hm : q ≤ M) (hx : 0 ≤ x) (hp : q ∣ p*F+1)
    (center : q ∣ v → (q : ℝ) ≤ v*x)
    (bad : distance v (time M q p x) < 1/(M : ℝ)) :
    ∃ j : ℕ, 0 < j ∧ v ≡ j*F [MOD q] ∧ (j : ℝ)*M < v*x+q := by
  have qr : (0 : ℝ) < q := by exact_mod_cast hq
  have mr : (q : ℝ) ≤ M := by exact_mod_cast hm
  have mp : (0 : ℝ) < M := qr.trans_le mr
  let z := round ((v : ℝ)*time M q p x)
  let n : ℤ := z*q-p*(v : ℤ)
  have eq : (v : ℝ)*time M q p x - z = (v*x-(n : ℝ)*M)/(q*M) := by
    unfold time
    dsimp only [n]
    push_cast
    field_simp
    ring
  change |(v : ℝ)*time M q p x-z| < _ at bad
  rw [eq,abs_div,abs_of_pos (by positivity : (0 : ℝ) < q*M),
    div_lt_iff₀ (by positivity), show 1/(M : ℝ)*(q*M) = q by field_simp,abs_lt] at bad
  have nn : 0 ≤ n := by
    by_contra! neg
    have nr : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right nr mp.le, show 0 ≤ (v : ℝ)*x by positivity]
  obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le nn
  have dj : q ∣ p*v+j := by
    have : (q : ℤ) ∣ ↑(p*v+j) := by
      refine ⟨z,?_⟩
      push_cast
      rw [← hj]
      unfold n
      ring
    exact_mod_cast this
  have cong := LowSpectrum.hit_modEq hp dj
  rw [mul_comm F] at cong
  rw [hj,Int.cast_natCast] at bad
  refine ⟨j,?_,cong,by linarith⟩
  by_contra! zero
  have jz : j = 0 := by omega
  rw [jz,zero_mul] at cong
  have := center (Nat.modEq_zero_iff_dvd.mp cong)
  rw [jz,Nat.cast_zero] at bad
  linarith

theorem partner_window {M a e F p l : ℕ} {x : ℝ}
    (ha : 0 < a) (he : 0 < e) (ab : 100*a < 44*M)
    (b : PreliminaryBound M e l) (reach : l*a < M) (af : a ≤ F)
    (trial : Trial M a e F) (cop : F.Coprime l)
    (hp : M-a ∣ p*F+1) (hx : 0 ≤ x) (xf : x*F ≤ a)
    (center : M-a ∣ l*(M-e) → (↑(M-a) : ℝ) ≤ ↑(l*(M-e))*x) :
    1/(M : ℝ) ≤ distance (l*(M-e)) (time M (M-a) p x) := by
  by_contra! bad
  obtain ⟨j,hj,cong,h⟩ := displacement (by omega) (Nat.sub_le _ _) hx hp center bad
  have em : e ≤ M := by have := (preliminary_bounds b).2.1; omega
  have am : a ≤ M := by omega
  apply no_hit (j := j) ha he ab b reach af trial hj cop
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

end Spectrum.Work3
