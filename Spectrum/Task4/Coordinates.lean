module

public import Spectrum.Contracts

@[expose] public section

/-! Farey coordinates shared by the threshold and peak arguments.
The inverse and reflection proofs adapt LonelyRunner.Tight to arbitrary sets. -/
namespace Spectrum.Work4
open Reduction

variable {M q F k v : ℕ} {p z : ℤ} {t y L : ℝ}

/-- Place the negative inverse in the unique interval [d,d+q). -/
theorem inverse_window {p : ℤ} (hq : 0 < q) (cop : IsCoprime p (q : ℤ)) (d : ℕ) :
    ∃ F : ℕ, d ≤ F ∧ F < d+q ∧ F.Coprime q ∧ ∃ z : ℤ, (F : ℤ)*p + 1 = z*q := by
  obtain ⟨a,b,hab⟩ := cop
  let w : ℤ := -a - d
  let F : ℕ := d + (w % (q : ℤ)).toNat
  let z : ℤ := b - (w / (q : ℤ))*p
  have pos : (0 : ℤ) < q := by omega
  have lo := Int.emod_nonneg w pos.ne'
  have hi := Int.emod_lt_of_pos w pos
  have rep : (F : ℤ) = d + w % (q : ℤ) := by
    unfold F
    rw [Nat.cast_add, Int.toNat_of_nonneg lo]
  have eq : (F : ℤ)*p + 1 = z*q := by
    rw [rep]
    unfold z
    have hw := Int.emod_add_mul_ediv w (q : ℤ)
    unfold w at *
    linear_combination p * hw - hab
  have fc : IsCoprime (F : ℤ) (q : ℤ) := by
    refine ⟨-p,z,?_⟩
    linear_combination -eq
  exact ⟨F, by omega, by omega, Nat.isCoprime_iff_coprime.mp fc, z, eq⟩

theorem orient (hM : 0 < M) (t : ℝ) :
    ∃ (s : ℝ) (p : ℤ) (q : ℕ), (∀ v z, distance v t ≤ |(v : ℝ)*s - (z : ℤ)|) ∧
      0 < q ∧ q ≤ M ∧ IsCoprime p (q : ℤ) ∧ 0 ≤ (q : ℝ)*s - p ∧
      ((q : ℝ)*s - p)*(M+1) ≤ 1 := by
  obtain ⟨r, approx, den⟩ := Real.exists_rat_abs_sub_le_and_den_le t hM
  have hq := r.den_pos
  have red : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact r.reduced
  rw [Rat.cast_def] at approx
  have eq : ((r.den : ℝ)*t - r.num)*(M+1) =
      (t - (r.num : ℝ)/r.den)*((M+1) * (r.den : ℝ)) := by field_simp
  have bd : |((r.den : ℝ)*t - r.num)*(M+1)| ≤ 1 := by
    rw [eq, abs_mul, abs_of_pos (by positivity : 0 < ((M : ℝ)+1)*r.den)]
    exact (le_div_iff₀ (by positivity)).mp approx
  rcases le_total 0 ((r.den : ℝ)*t - r.num) with pos | neg
  · exact ⟨t, r.num, r.den, fun v z => round_le _ z, hq, den, red, pos, (abs_le.mp bd).2⟩
  · refine ⟨-t, -r.num, r.den, ?_, hq, den, red.neg_left, ?_, ?_⟩
    · intro v z
      have gg := round_le ((v : ℝ)*t) (-z)
      rw [Int.cast_neg] at gg
      rw [mul_neg, ← abs_neg, neg_sub, sub_neg_eq_add, add_comm]
      simpa only [distance, sub_neg_eq_add] using gg
    · rw [Int.cast_neg]; linarith
    · rw [Int.cast_neg]; linarith [(abs_le.mp bd).1]

theorem forward_gap (hq : 0 < q) (inv : (F : ℤ)*p + 1 = z*q)
    (hy : (q : ℝ)*t - p = y) (hF : (F : ℝ)*y ≤ 1) :
    |(F : ℝ)*t - z| * q = 1 - F*y := by
  have hi : (F : ℝ)*p + 1 = (z : ℝ)*q := by exact_mod_cast inv
  have eq : ((F : ℝ)*t - z)*q = F*y - 1 := by linear_combination F * hy + hi
  rw [← abs_of_pos (by positivity : 0 < (q : ℝ)), ← abs_mul, eq,
    abs_of_nonpos (sub_nonpos.mpr hF)]
  ring

theorem partner_gap (hy : (q : ℝ)*t - p = y) (pos : 0 ≤ y) (k : ℕ) :
    |((k*q : ℕ) : ℝ)*t - ((k : ℤ)*p : ℤ)| = k*y := by
  push_cast
  rw [mul_assoc, ← mul_sub, hy, abs_of_nonneg (by positivity)]

/-- A retained speed is safe throughout the interval cut out by the
inverse F. The signed gap j to any integer satisfies v ≡ jF mod q. -/
theorem retained_gap (hq : 0 < q) (inv : (F : ℤ)*p + 1 = z*q)
    (hy : (q : ℝ)*t - p = y) (pos : 0 ≤ y) (hL : 0 ≤ L)
    (bound : (F : ℝ)*y + q*L ≤ 1)
    (hv : 0 < v) (cap : v < q+F) (nd : ¬q ∣ v) :
    L ≤ distance v t := by
  let w := round ((v : ℝ)*t)
  let j : ℤ := w*q - v*p
  have dvd : (q : ℤ) ∣ j*F - v := by
    refine ⟨w*F - v*z, ?_⟩
    unfold j
    linear_combination -(v : ℤ)*inv
  have nz : j ≠ 0 := by
    intro h
    simp [h] at dvd
    exact nd (by exact_mod_cast dvd)
  have eq : ((v : ℝ)*t - w)*q = v*y - j := by
    unfold j
    push_cast
    linear_combination (v : ℝ)*hy
  change L ≤ |(v : ℝ)*t - w|
  rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (q : ℝ))]
  conv_rhs => rw [← abs_of_pos (by positivity : 0 < (q : ℝ)), ← abs_mul, eq]
  rcases lt_or_gt_of_ne nz with neg | hj
  · have h : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    exact le_trans (by nlinarith [show 0 ≤ (v : ℝ)*y by positivity,
      show 0 ≤ (F : ℝ)*y by positivity] : L*q ≤ v*y-j) (le_abs_self _)
  · have h : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have vle : (v : ℤ) ≤ j*F := by
      obtain ⟨c,hc⟩ := dvd
      have hf := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by omega) (Int.natCast_nonneg F)
      by_contra! lt
      have cn : c ≤ -1 := by
        by_contra! g
        have := mul_nonneg (Int.natCast_nonneg q) (show 0 ≤ c by omega)
        omega
      have := mul_le_mul_of_nonneg_left cn (Int.natCast_nonneg q)
      linarith [show (v : ℤ) < q+F by omega]
    have vr : (v : ℝ) ≤ j*F := by exact_mod_cast vle
    apply le_trans _ (neg_le_abs _)
    nlinarith only [mul_le_mul_of_nonneg_right vr pos,
      mul_le_mul_of_nonneg_left bound (by linarith : (0 : ℝ) ≤ j),
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (q : ℝ)*L)]

end Spectrum.Work4
