module

public import Reduction.Basic
public import Mathlib.Tactic

/-! §1, "The retained speeds". -/

@[expose] public section

namespace Reduction

private theorem le_distance_of_forall {v : ℕ} {t c : ℝ}
    (h : ∀ z : ℤ, c ≤ |(v : ℝ) * t - z|) : c ≤ distance v t := by
  unfold distance
  exact h _

/-- A baseline speed that is not a multiple of the hole `q = N - d` stays good on
`0 ≤ x ≤ d/F` after the center `p/q`, where `pF ≡ -1 (mod q)`. -/
theorem retained_good {N d F p v : ℕ} {x : ℝ}
    (hd : 0 < d) (hdN : d < N) (hF : d ≤ F)
    (hp : (N - d) ∣ p * F + 1)
    (hv : 0 < v) (hvN : v < N) (hq : ¬ (N - d) ∣ v)
    (hx0 : 0 ≤ x) (hx : x * F ≤ d) :
    1 / (N : ℝ) ≤ distance v (time N (N - d) p x) := by
  obtain ⟨q, rfl⟩ : ∃ q, N = q + d := ⟨N - d, by omega⟩
  simp only [Nat.add_sub_cancel] at hp hq ⊢
  have hq0 : 0 < q := by omega
  -- q does not divide v * p
  have hnd : ¬ q ∣ v * p := by
    intro h
    apply hq
    have h1 : q ∣ v * (p * F + 1) := Dvd.dvd.mul_left hp v
    have h2 : q ∣ v * p * F := Dvd.dvd.mul_right h F
    have h3 : v * (p * F + 1) = v * p * F + v := by ring
    rw [h3] at h1
    exact (Nat.dvd_add_right h2).mp h1
  have hr0 : 0 < (v * p) % q := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hrq : (v * p) % q < q := Nat.mod_lt _ hq0
  obtain ⟨j, hj⟩ : ∃ j, j + (v * p) % q = q := ⟨q - (v * p) % q, by omega⟩
  have hj1 : 1 ≤ j := by omega
  have hjq : j + 1 ≤ q := by omega
  -- v * p + j = q * A
  obtain ⟨A, hA⟩ : ∃ A, v * p + j = q * A := by
    refine ⟨v * p / q + 1, ?_⟩
    have := Nat.div_add_mod (v * p) q
    rw [mul_add, mul_one]
    omega
  -- v ≤ j * F
  have hvj : v ≤ j * F := by
    obtain ⟨c, hc⟩ := hp
    have hdiv : (q : ℤ) ∣ (j : ℤ) * F - v := by
      refine ⟨(A : ℤ) * F - (v : ℤ) * c, ?_⟩
      have hA' : (v : ℤ) * p + j = q * A := by exact_mod_cast hA
      have hc' : (p : ℤ) * F + 1 = q * c := by exact_mod_cast hc
      linear_combination (F : ℤ) * hA' - (v : ℤ) * hc'
    obtain ⟨k, hk⟩ := hdiv
    have hjF : (d : ℤ) ≤ (j : ℤ) * F := by
      have : d ≤ j * F := le_trans hF (Nat.le_mul_of_pos_left F hj1)
      exact_mod_cast this
    have hvN' : (v : ℤ) < q + d := by exact_mod_cast hvN
    have hq0' : (0 : ℤ) < q := by exact_mod_cast hq0
    have hk1 : -1 < k := by
      by_contra hcon
      have hk' : k ≤ -1 := by omega
      have : (q : ℤ) * k ≤ q * (-1) := mul_le_mul_of_nonneg_left hk' hq0'.le
      linarith
    have hk0 : 0 ≤ k := by omega
    have : (0 : ℤ) ≤ (q : ℤ) * k := mul_nonneg hq0'.le hk0
    have : (v : ℤ) ≤ (j : ℤ) * F := by linarith
    exact_mod_cast this
  -- real part
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < ((q + d : ℕ) : ℝ) := by push_cast; linarith
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjqR : (j : ℝ) + 1 ≤ q := by exact_mod_cast hjq
  have hvjR : (v : ℝ) ≤ (j : ℝ) * F := by exact_mod_cast hvj
  have hvp : (v : ℝ) * p = q * A - j := by
    have : (v : ℝ) * p + j = q * A := by exact_mod_cast hA
    linarith
  set e : ℝ := (v : ℝ) * x / ((q : ℝ) * ((q + d : ℕ) : ℝ)) with he
  have hqN : (0 : ℝ) < (q : ℝ) * ((q + d : ℕ) : ℝ) := mul_pos hqR hNR
  have he0 : 0 ≤ e := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hx0) hqN.le
  have hnum : (v : ℝ) * x ≤ (j : ℝ) * d := by
    calc (v : ℝ) * x ≤ (j : ℝ) * F * x := mul_le_mul_of_nonneg_right hvjR hx0
      _ = (j : ℝ) * (x * F) := by ring
      _ ≤ (j : ℝ) * d := mul_le_mul_of_nonneg_left hx (by linarith)
  have he1 : e ≤ (j : ℝ) * d / ((q : ℝ) * ((q + d : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right hnum hqN.le
  have hid : (j : ℝ) / q - (j : ℝ) * d / ((q : ℝ) * ((q + d : ℕ) : ℝ))
      = (j : ℝ) / ((q + d : ℕ) : ℝ) := by
    push_cast
    have : (q : ℝ) + d ≠ 0 := by linarith
    field_simp
    ring
  have h1N : 1 / ((q + d : ℕ) : ℝ) ≤ (j : ℝ) / ((q + d : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hjR hNR.le
  have h1q : 1 / (q : ℝ) ≤ 1 - (j : ℝ) / q := by
    have : 1 - (j : ℝ) / q = ((q : ℝ) - j) / q := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hqR.le
  have hqN' : 1 / ((q + d : ℕ) : ℝ) ≤ 1 / (q : ℝ) := by
    apply one_div_le_one_div_of_le hqR
    push_cast; linarith
  have key : (v : ℝ) * time (q + d) q p x = A - (j : ℝ) / q + e := by
    unfold time
    have : (v : ℝ) * ((p : ℝ) / q + x / ((q : ℝ) * ((q + d : ℕ) : ℝ)))
        = ((v : ℝ) * p) / q + e := by rw [he]; ring
    rw [this, hvp]
    field_simp
  apply le_distance_of_forall
  intro z
  rw [key]
  rcases le_or_gt (A : ℤ) z with hz | hz
  · have hzR : (A : ℝ) ≤ z := by exact_mod_cast hz
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith
  · have hz' : z + 1 ≤ (A : ℤ) := hz
    have hzR : (z : ℝ) + 1 ≤ A := by exact_mod_cast hz'
    refine le_trans ?_ (le_abs_self _)
    linarith

/-- A baseline multiple `m q`, `m ≥ 2`, is good on `1/2 ≤ x ≤ 1` after any center `p/q`. -/
theorem retained_multiple_good {N q m p : ℕ} {x : ℝ}
    (hq : 0 < q) (hm : 2 ≤ m) (hmq : m * q < N)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    1 / (N : ℝ) ≤ distance (m * q) (time N q p x) := by
  have hmN : m + 1 ≤ N := by
    have : m ≤ m * q := Nat.le_mul_of_pos_right m hq
    omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmNR : (m : ℝ) + 1 ≤ N := by exact_mod_cast hmN
  have hNR : (0 : ℝ) < N := by linarith
  have key : ((m * q : ℕ) : ℝ) * time N q p x = (m : ℝ) * p + (m : ℝ) * x / N := by
    unfold time
    push_cast
    field_simp
  have hlo : 1 / (N : ℝ) ≤ (m : ℝ) * x / N :=
    div_le_div_of_nonneg_right (by nlinarith) hNR.le
  have hhi : (m : ℝ) * x / N ≤ 1 - 1 / (N : ℝ) := by
    have : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / N := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by nlinarith) hNR.le
  apply le_distance_of_forall
  intro z
  rw [key]
  rcases le_or_gt z ((m : ℤ) * p) with hz | hz
  · have hzR : (z : ℝ) ≤ (m : ℝ) * p := by exact_mod_cast hz
    refine le_trans ?_ (le_abs_self _)
    linarith
  · have hz' : (m : ℤ) * p + 1 ≤ z := hz
    have hzR : (m : ℝ) * p + 1 ≤ z := by exact_mod_cast hz'
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith
end Reduction
