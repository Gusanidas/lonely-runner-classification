module

public import Spectrum.Task29.Sieve.Wheel

@[expose] public section

namespace Spectrum.Work29.Sieve
open Reduction Finset Work3

private theorem lift_units {M a : ℕ} {E : ℝ} (_ha : 0 < a) (ham : a < M)
    (estimate : ∀ m : ℕ, (m : ℝ)/13 - E ≤ (sift (primes (M-a)) a m 1).card) :
    UnitEstimate M a E := by
  classical
  intro H hn hh
  have hq : 0 < M-a := by omega
  let m := ⌈H⌉₊
  have sub : sift (primes (M-a)) a m 1 ⊆ trials M a H := by
    intro F hf
    obtain ⟨i,_,s⟩ := mem_sift.mp hf
    obtain ⟨af,fm⟩ := mem_Ico.mp i
    have lt : (↑(F-a) : ℝ) < H := Nat.lt_ceil.mp (by omega : F-a < m)
    have fm' : F-a < M-a := by
      have : (↑(F-a) : ℝ) < ↑(M-a) := by linarith
      exact_mod_cast this
    have cp : F.Coprime (M-a) := by
      apply Nat.coprime_of_dvd
      intro p hp pf pq
      refine s p ?_ pf
      by_cases small : p < 149
      · exact mem_union_left _ (Nat.mem_primesBelow.mpr ⟨small,hp⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hp.mem_primeFactors pq hq.ne',by omega⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨af,by omega⟩,cp⟩,?_,?_⟩
    · rw [Nat.cast_sub af] at lt
      linarith
    intro l hl lim
    apply Nat.coprime_of_dvd
    intro p hp pf pl
    have := Nat.le_of_dvd (by omega : 0 < l) pl
    exact s p (mem_union_left _ (Nat.mem_primesBelow.mpr ⟨by omega,hp⟩)) pf
  have ceil : H ≤ (m : ℝ) := Nat.le_ceil H
  apply le_trans _ ((estimate m).trans
    (Nat.cast_le.mpr (card_le_card sub)))
  linarith

private theorem extras_lt {q n : ℕ} (hq : 0 < q) (bound : q < 149^n) :
    (extra q).card < n := by
  by_contra! ge
  exact bound.not_ge ((Nat.pow_le_pow_right (by decide) ge).trans (extra_bound hq))

private theorem error_small (M : ℕ) (big : cutoff29 ≤ M) :
    0 ≤ unitError29 M ∧ 18*(M : ℝ)/10^6 + 1 + unitError29 M/2 < 42*M/10^6 := by
  by_cases small : M < 149^4
  · rw [unitError29, ite_eq_left small]
    have hm : (4849845 : ℝ) ≤ M := by exact_mod_cast big
    constructor <;> linarith
  by_cases mid : M < 2^63
  · rw [unitError29, ite_eq_right small, ite_eq_left mid]
    have hm : (149 : ℝ)^4 ≤ M := by exact_mod_cast (not_lt.mp small)
    constructor <;> linarith
  rw [unitError29, ite_eq_right small, ite_eq_right mid]
  have hm : (2 : ℝ)^63 ≤ M := by exact_mod_cast (not_lt.mp mid)
  have one : (1 : ℝ) ≤ (M : ℝ)/2^63 := (one_le_div (by positivity)).mpr hm
  have pw : ((M : ℝ)/2^63)^(1/6 : ℝ) ≤ (M : ℝ)/2^63 := by
    convert Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1/6:ℝ) ≤ 1) using 1
    rw [Real.rpow_one]
  constructor
  · positivity
  · linarith [mul_le_mul_of_nonneg_left pw (by positivity : 0 ≤ (2 : ℝ)^43)]

theorem units : UnitsGoal29 := by
  refine ⟨?_,error_small⟩
  intro M a big ha ham reg
  let q := M-a
  have qp : 0 < q := by omega
  have qM : q < M := by omega
  by_cases sm : M < 149^4
  · rw [unitError29, ite_eq_left sm]
    apply lift_units ha ham
    intro m
    have e3 := extras_lt qp (qM.trans sm)
    have eR : ((extra q).card : ℝ) ≤ 3 := by exact_mod_cast (show (extra q).card ≤ 3 by omega)
    exact (by linarith : (m : ℝ)/13 - 228 ≤ _).trans (wheel_units (q := q) (by omega) a m)
  by_cases mid : M < 2^63
  · rw [unitError29, ite_eq_right sm, ite_eq_left mid]
    apply lift_units ha ham
    intro m
    have e8 := extras_lt qp (show q < 149^9 from qM.trans (mid.trans (by decide)))
    have eR : ((extra q).card : ℝ) ≤ 8 := by exact_mod_cast (show (extra q).card ≤ 8 by omega)
    exact (by linarith : (m : ℝ)/13 - 263 ≤ _).trans (wheel_units (q := q) (by omega) a m)
  simpa only [unitError29, paperError, ite_eq_right sm, ite_eq_right mid, Nat.cast_ofNat, one_div]
    using interval_units ha ham reg.2

end Spectrum.Work29.Sieve
