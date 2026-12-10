module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! An exact integer test at the time in note 23, equation (2).
Use the signed numerator a of a Bézout identity, without reducing time modulo one. -/

@[expose] public section

namespace LonelyRunner

noncomputable def distance (v : ℕ) (t : ℝ) : ℝ :=
  |(v : ℝ) * t - round ((v : ℝ) * t)|

noncomputable def endpoint (N F : ℕ) (a : ℤ) : ℝ :=
  ((a : ℝ) * N - 1 - 1 / (N : ℝ)^2) / (N * (F : ℝ))

/-- After moving one tick left, a phase can lie within the closed bad arc
exactly when its signed integer numerator is in (-F,F]. -/
theorem grid_iff {N F v : ℕ} (hN : 0 < N) (hF : 0 < F) (hv : 0 < v)
    (hv' : v < N^2) (a z : ℤ) :
    |(v : ℝ) * endpoint N F a - z| ≤ 1 / (N : ℝ) ↔
    -(F : ℤ) < N * (a * v - z * F) - v ∧
      (N : ℤ) * (a * v - z * F) - v ≤ F := by
  let R : ℤ := N * (a * v - z * F) - v
  have hn : 0 < (N : ℝ) := by positivity
  have hf : 0 < (F : ℝ) := by positivity
  have hsmall : (v : ℝ) / (N : ℝ)^2 < 1 :=
    (div_lt_one (by positivity)).2 (by exact_mod_cast hv')
  have hpos : 0 < (v : ℝ) / (N : ℝ)^2 := by positivity
  have scale : ((v : ℝ) * endpoint N F a - z) * (N * (F : ℝ)) =
      (R : ℝ) - v / (N : ℝ)^2 := by
    unfold endpoint R
    push_cast
    field_simp
    ring
  change _ ↔ -(F : ℤ) < R ∧ R ≤ F
  have hnf : 0 < (N : ℝ) * F := by positivity
  rw [← mul_le_mul_iff_left₀ hnf]
  conv_lhs => rw [← abs_of_pos hnf, ← abs_mul, scale]
  rw [abs_le]
  have cancel : 1 / (N : ℝ) * (N * (F : ℝ)) = F := by field_simp
  rw [abs_of_pos hnf, cancel]
  constructor
  · rintro ⟨hl, hu⟩
    have low : -(F : ℝ) < R := by linarith
    have high : (R : ℝ) < F + 1 := by linarith
    have high' : R < (F : ℤ) + 1 := by exact_mod_cast high
    exact ⟨by exact_mod_cast low, by omega⟩
  · rintro ⟨hl, hu⟩
    have low : -(F : ℝ) + 1 ≤ R := by
      exact_mod_cast (show -(F : ℤ) + 1 ≤ R by omega)
    have high : (R : ℝ) ≤ F := by exact_mod_cast hu
    constructor <;> linarith

/-- The small-product hypothesis is only needed for accelerated rows.
Unchanged rows can have e close to N. -/
def Admissible (N e k : ℕ) : Prop :=
  0 < e ∧ e < N ∧ 0 < k ∧ (k = 1 ∨ 2*k*e < N)

lemma Admissible.speed {N e k : ℕ} (h : Admissible N e k) :
    0 < k*(N-e) ∧ k*(N-e) < N^2 := by
  obtain ⟨he, heN, hk, hsmall⟩ := h
  have hkn : k ≤ N := by rcases hsmall with h | h <;> nlinarith
  have hne : 0 < N-e := by omega
  exact ⟨by positivity, by rw [sq]; exact Nat.mul_lt_mul_of_le_of_lt hkn (by omega) (by omega)⟩

/-- Recover a congruence on speeds by multiplying through by the inverse of a. -/
private lemma unscale {q F : ℕ} {a b v k z : ℤ}
    (hab : a * q + b * F = 1) (hz : a*v - z*F = k) :
    (F : ℤ) ∣ v - k*q := by
  refine ⟨b*v + z*q, ?_⟩
  linear_combination -v * hab + (q : ℤ) * hz

/-- Exact blocker test. This version uses a signed difference and works for
unchanged rows too. The numerator a is any inverse of N-d modulo F. -/
theorem blocked_iff {N F d e k : ℕ} {a b : ℤ}
    (hd : d < N) (hF : 0 < F) (hFN : 2*F < N)
    (hab : a * ((N-d : ℕ) : ℤ) + b * F = 1) (row : Admissible N e k) :
    distance (k*(N-e)) (endpoint N F a) ≤ 1 / (N : ℝ) ↔
      k*e ≤ F ∧ (F : ℤ) ∣ (k : ℤ) * ((d : ℤ) - e) := by
  obtain ⟨hv, hv'⟩ := row.speed
  obtain ⟨he, heN, hk, hs⟩ := row
  let v := k*(N-e)
  have hn : 0 < N := by omega
  have vcast : (v : ℤ) = (k : ℤ) * (N-e : ℤ) := by
    unfold v
    rw [Nat.cast_mul, Nat.cast_sub heN.le]
  have diff : (v : ℤ) - (k : ℤ) * ((N-d : ℕ) : ℤ) = (k : ℤ) * ((d : ℤ) - e) := by
    rw [vcast, Nat.cast_sub hd.le]
    ring
  have key (z : ℤ) : (N : ℤ) * (a * v - z * F) - v =
      (N : ℤ) * (a * v - z * F - k) + (k : ℤ)*e := by
    rw [vcast]
    ring
  constructor
  · intro hbad
    let z := round ((v : ℝ) * endpoint N F a)
    obtain ⟨lo, hi⟩ := (grid_iff hn hF hv hv' a z).mp hbad
    change -(F : ℤ) < (N : ℤ) * (a * v - z * F) - v at lo
    change (N : ℤ) * (a * v - z * F) - v ≤ F at hi
    rw [key] at lo hi
    have eq : a * v - z * F = k := by
      rcases lt_trichotomy (a * v - z * F) (k : ℤ) with lt | eq | gt
      · have low : (N : ℤ) * (a * v - z * F - k) ≤ -(N : ℤ) := by
          simpa using mul_le_mul_of_nonneg_left
            (show a * v - z * F - k ≤ -1 by omega) (Int.natCast_nonneg N)
        rcases hs with rfl | hs
        · have zero : a * v - z * F = 0 := by
            by_contra h
            have low' := mul_le_mul_of_nonneg_left
              (show a * v - z * F - (↑(1:ℕ) : ℤ) ≤ -2 by omega) (Int.natCast_nonneg N)
            push_cast at *
            linarith
          have dvd := unscale hab zero
          simp only [zero_mul, sub_zero, Int.ofNat_dvd] at dvd
          have hle := Nat.le_of_dvd hv dvd
          change F ≤ v at hle
          rw [← key] at lo
          rw [zero, mul_zero] at lo
          omega
        · have hs' : 2 * (k : ℤ) * e < N := by exact_mod_cast hs
          linarith
      · exact eq
      · have high := mul_le_mul_of_nonneg_left
          (show 1 ≤ a * v - z * F - k by omega) (Int.natCast_nonneg N)
        have hke : 0 ≤ (k : ℤ)*e := by positivity
        linarith
    have dvd := unscale hab eq
    rw [diff] at dvd
    rw [eq, sub_self, mul_zero, zero_add] at hi
    exact ⟨by exact_mod_cast hi, dvd⟩
  · rintro ⟨hke, dvd⟩
    rw [← diff] at dvd
    obtain ⟨w, hw⟩ := dvd
    let z := a*w - b*k
    have hz : a * v - z * F = k := by
      unfold z
      linear_combination a * hw + (k : ℤ) * hab
    apply le_trans (round_le ((v : ℝ) * endpoint N F a) z)
    apply (grid_iff hn hF hv hv' a z).mpr
    rw [show (↑(k*(N-e)) : ℤ) = v from rfl, key, hz, sub_self, mul_zero, zero_add]
    exact ⟨by have : 0 ≤ (k : ℤ)*e := by positivity
              omega, by exact_mod_cast hke⟩

end LonelyRunner
