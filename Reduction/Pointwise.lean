module

public import Reduction.Basic

/-! Pointwise form of the overlap estimate: where a bad point of the speed `w`
can sit relative to a unit center `p/q`. -/

@[expose] public section

namespace Reduction

/-- If `x ≥ 0` is bad for `w` at the center `p/q` (`p` a unit mod `q`, `q < N`),
and the common-center condition holds, then either `x` is the single endpoint
`q/w`, or `x` is within `q/w` of `m N / w` for a positive `m = g (j+1)`,
`g = gcd q w`, with `q ∣ p w + m`. -/
theorem bad_point {N q w p : ℕ} {x : ℝ}
    (hq : 0 < q) (hqN : q < N) (hw : 0 < w) (hp : p.Coprime q)
    (hx0 : 0 ≤ x) (center : q ∣ w → (q : ℝ) ≤ w * x)
    (bad : distance w (time N q p x) ≤ 1 / (N : ℝ)) :
    (w : ℝ) * x = q ∨
      ∃ j : ℕ, q ∣ p * w + Nat.gcd q w * (j + 1) ∧
        |x - ((Nat.gcd q w * (j + 1) : ℕ) : ℝ) * N / w| ≤ (q : ℝ) / w := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hNR : (0:ℝ) < N := by exact_mod_cast (lt_trans hq hqN)
  unfold distance at bad
  set a : ℤ := round ((w:ℝ) * time N q p x) with ha
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = a * q - p * w := ⟨_, rfl⟩
  have key : |x * w - (M:ℝ) * N| ≤ q := by
    have h : x * w - (M:ℝ) * N = ((w:ℝ) * time N q p x - a) * (q * N) := by
      rw [hM]; unfold time; push_cast; field_simp; ring
    rw [h, abs_mul, abs_of_pos (mul_pos hqR hNR)]
    calc _ ≤ 1/(N:ℝ) * (q*N) := mul_le_mul_of_nonneg_right bad (by positivity)
      _ = q := by field_simp
  obtain ⟨k1, k2⟩ := abs_le.mp key
  rcases lt_trichotomy M 0 with hneg | hzero | hpos
  · exfalso
    have h1 : (M:ℝ) ≤ -1 := by
      have : M ≤ -1 := by omega
      exact_mod_cast this
    have hqN' : (q:ℝ) < N := by exact_mod_cast hqN
    nlinarith [mul_nonneg hx0 hwR.le, mul_nonneg (sub_nonneg.mpr h1) hNR.le]
  · left
    have hdiv : q ∣ w := by
      have h1 : (q:ℤ) ∣ (p:ℤ) * w := ⟨a, by rw [hM] at hzero; linarith⟩
      have h2 : q ∣ p * w := by exact_mod_cast h1
      exact hp.symm.dvd_of_dvd_mul_left h2
    have := center hdiv
    rw [hzero] at k2
    simp at k2
    linarith
  · have hg : ((Nat.gcd q w : ℕ):ℤ) ∣ M := by
      rw [hM]
      exact dvd_sub
        (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q w)) a)
        (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q w)) p)
    obtain ⟨k, hk⟩ := hg
    have hgpos : (0:ℤ) < (Nat.gcd q w : ℕ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left w hq
    have hkpos : 0 < k := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k = j + 1 := ⟨(k-1).toNat, by omega⟩
    right
    refine ⟨j, ?_, ?_⟩
    · have : (q:ℤ) ∣ ((p * w + Nat.gcd q w * (j+1) : ℕ) : ℤ) :=
        ⟨a, by push_cast; rw [← hj, ← hk, hM]; ring⟩
      exact_mod_cast this
    · have hG : (((Nat.gcd q w * (j+1) : ℕ)) : ℝ) = (M:ℝ) := by
        rw [hk, hj]; push_cast; ring
      rw [hG]
      have : x - (M:ℝ) * N / w = (x * w - M * N) / w := by field_simp
      rw [this, abs_div, abs_of_pos hwR]
      exact div_le_div_of_nonneg_right key hwR.le

end Reduction
