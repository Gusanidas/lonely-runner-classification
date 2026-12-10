module

public import Reduction.Large.BigW

/-! §5, the two bounds (5) on the 160th moments, with the finite products cut at
`100` instead of `1024`. For `n > 100`, `c(n) ≤ 800/(n-1)` because
`(101/100)^159 < 5`; the tails are then sums over all integers:
`∑_{n > 100} 800/((n-1) n) = 8` and `∑_{n > 100} 800/((n-1) √n) ≤ 240`. -/

@[expose] public section

namespace Reduction

open Finset

theorem one_add_cPow (n : ℕ) : 1 + cPow n = ((n : ℝ) / ((n : ℝ) - 1)) ^ 160 := by
  unfold cPow
  ring

theorem cPow_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ cPow n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h3 := one_le_pow₀ (n := 160) h1
  unfold cPow
  exact sub_nonneg.mpr h3

/-- `(1+x)^(m+1) - 1 ≤ (m+1) x (1+x)^m` for `x ≥ 0`. -/
private lemma one_add_pow_sub_one_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1 + x) ^ (m + 1) - 1 ≤ ((m : ℝ) + 1) * x * (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h2 : (1 : ℝ) ≤ (1 + x) ^ (k + 1) := one_le_pow₀ (by linarith)
    have h3 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + x)
    have h4 := mul_le_mul_of_nonneg_left h2 hx
    push_cast
    calc (1 + x) ^ (k + 1 + 1) - 1 = (1 + x) * ((1 + x) ^ (k + 1) - 1) + x := by ring
      _ ≤ (1 + x) * (((k : ℝ) + 1) * x * (1 + x) ^ k) + x * (1 + x) ^ (k + 1) := by
          linarith
      _ = ((k : ℝ) + 1 + 1) * x * (1 + x) ^ (k + 1) := by ring

theorem cPow_le {n : ℕ} (hn : 101 ≤ n) : cPow n ≤ 800 / ((n : ℝ) - 1) := by
  have hn' : (101 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hx0 : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) := (one_div_pos.mpr hpos).le
  have hx1 : 1 / ((n : ℝ) - 1) ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have heq : (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n : ℝ) - 1) := by
    field_simp
    ring
  have h1 : (1 + 1 / ((n : ℝ) - 1)) ^ 160 - 1 ≤
      160 * (1 / ((n : ℝ) - 1)) * (1 + 1 / ((n : ℝ) - 1)) ^ 159 := by
    have h := one_add_pow_sub_one_le hx0 159
    have e : ((159 : ℕ) : ℝ) + 1 = 160 := by norm_num
    rw [e] at h
    exact h
  have h2 : (1 + 1 / ((n : ℝ) - 1)) ^ 159 ≤ 5 := by
    calc (1 + 1 / ((n : ℝ) - 1)) ^ 159 ≤ (1 + 1 / 100 : ℝ) ^ 159 := by gcongr
      _ ≤ 5 := by norm_num
  have h3 : 800 / ((n : ℝ) - 1) = 800 * (1 / ((n : ℝ) - 1)) := by ring
  have h4 := mul_le_mul_of_nonneg_left h2 hx0
  unfold cPow
  rw [heq, h3]
  generalize (1 + 1 / ((n : ℝ) - 1)) ^ 160 = Z at h1 ⊢
  generalize (1 + 1 / ((n : ℝ) - 1)) ^ 159 = Y at h1 h4
  generalize 1 / ((n : ℝ) - 1) = x at h1 h4 ⊢
  linarith

theorem exp_eight_le : Real.exp 8 ≤ 2981 := by
  have h : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h]
  calc Real.exp 1 ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 := by
        gcongr
        exact Real.exp_one_lt_d9.le
    _ ≤ 2981 := by norm_num

theorem exp_240_le : Real.exp 240 ≤ 2 ^ 347 := by
  have h : Real.exp 240 = Real.exp 8 ^ 30 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have e : (2 : ℝ) ^ 347 = 2 ^ 200 * 2 ^ 147 := pow_add 2 200 147
  rw [h, e]
  calc Real.exp 8 ^ 30 ≤ (2981 : ℝ) ^ 30 := by
        gcongr
        exact exp_eight_le
    _ ≤ 2 ^ 200 * 2 ^ 147 := by norm_num

/-- The finite part of the first bound in (5): `∏_{p ≤ 100} (1 + c(p)/p) < 7·10^-24 · 8^160`. -/
theorem prod_small_le :
    ∏ p ∈ Nat.primesBelow 101, (1 + cPow p / (p : ℝ)) ≤ 7 / 10 ^ 24 * 8 ^ 160 := by
  rw [primesBelow_101]
  simp only [cPow]
  norm_num [Finset.prod_insert]

/-- `∏_{p ≤ 100} (1 + c(p)) = A(W)^160 ≤ (60/7)^160`. -/
theorem prod_small_one_le :
    ∏ p ∈ Nat.primesBelow 101, (1 + cPow p) ≤ (60 / 7) ^ 160 := by
  simp_rw [one_add_cPow]
  rw [Finset.prod_pow]
  refine pow_le_pow_left₀ ?_ prod_ratio_bigW_le 160
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesBelow hp).two_le
  have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  apply div_nonneg <;> linarith

/-- Telescoping sum over an initial segment of the integers above `100`. -/
private lemma sum_Ioc_telescope (g : ℕ → ℝ) (k : ℕ) :
    ∑ p ∈ Finset.Ioc 100 (100 + k), (g (p - 1) - g p) = g 100 - g (100 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

/-- A sum of differences `g (p-1) - g p` of a nonnegative nonincreasing sequence over a
finite set of integers above `100` is at most `g 100`. -/
private lemma sum_telescope_le (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hanti : ∀ n, 100 ≤ n → g (n + 1) ≤ g n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, 101 ≤ p) :
    ∑ p ∈ P, (g (p - 1) - g p) ≤ g 100 := by
  have hsub : P ⊆ Finset.Ioc 100 (100 + P.sup id) := by
    intro p hp
    have h1 := hP p hp
    have h2 : p ≤ P.sup id := Finset.le_sup (f := id) hp
    rw [Finset.mem_Ioc]
    omega
  calc ∑ p ∈ P, (g (p - 1) - g p)
      ≤ ∑ p ∈ Finset.Ioc 100 (100 + P.sup id), (g (p - 1) - g p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        rw [Finset.mem_Ioc] at hp
        have h := hanti (p - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h
        linarith
    _ = g 100 - g (100 + P.sup id) := sum_Ioc_telescope g _
    _ ≤ g 100 := by linarith [hg (100 + P.sup id)]

/-- `∏ (1 + f p) ≤ exp (∑ f p)` when `f ≥ 0` on the index set. -/
private lemma prod_one_add_le_exp_sum_on (P : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    ∏ p ∈ P, (1 + f p) ≤ Real.exp (∑ p ∈ P, f p) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    linarith [hf p hp]
  · intro p _
    linarith [Real.add_one_le_exp (f p)]

/-- Tail of the first bound in (5). -/
theorem prod_tail_le (P : Finset ℕ) (hP : ∀ p ∈ P, 101 ≤ p) :
    ∏ p ∈ P, (1 + cPow p / (p : ℝ)) ≤ 2981 := by
  have hnn : ∀ p ∈ P, 0 ≤ cPow p / (p : ℝ) := by
    intro p hp
    have h101 := hP p hp
    exact div_nonneg (cPow_nonneg (by omega)) (Nat.cast_nonneg p)
  have hterm : ∀ p ∈ P, cPow p / (p : ℝ) ≤ 800 / ((p - 1 : ℕ) : ℝ) - 800 / (p : ℝ) := by
    intro p hp
    have h101 := hP p hp
    have hp' : (101 : ℝ) ≤ p := by exact_mod_cast h101
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast]
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpos' : (0 : ℝ) < (p : ℝ) := by linarith
    have hne : (p : ℝ) - 1 ≠ 0 := hpos.ne'
    have hne' : (p : ℝ) ≠ 0 := hpos'.ne'
    have e : 800 / ((p : ℝ) - 1) - 800 / (p : ℝ) = (800 / ((p : ℝ) - 1)) / (p : ℝ) := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (cPow_le h101) hpos'.le
  have hg : ∀ n : ℕ, (0 : ℝ) ≤ 800 / (n : ℝ) := fun n => by positivity
  have hanti : ∀ n : ℕ, 100 ≤ n → (800 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 800 / (n : ℝ) := by
    intro n hn
    have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
    push_cast
    linarith
  have hsum : ∑ p ∈ P, cPow p / (p : ℝ) ≤ 8 := by
    calc ∑ p ∈ P, cPow p / (p : ℝ)
        ≤ ∑ p ∈ P, (800 / ((p - 1 : ℕ) : ℝ) - 800 / (p : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ 800 / ((100 : ℕ) : ℝ) :=
          sum_telescope_le (fun n : ℕ => 800 / (n : ℝ)) hg hanti P hP
      _ = 8 := by norm_num
  calc ∏ p ∈ P, (1 + cPow p / (p : ℝ))
      ≤ Real.exp (∑ p ∈ P, cPow p / (p : ℝ)) :=
        prod_one_add_le_exp_sum_on P (fun p : ℕ => cPow p / (p : ℝ)) hnn
    _ ≤ Real.exp 8 := Real.exp_le_exp.mpr hsum
    _ ≤ 2981 := exp_eight_le

/-- With `a = √(n-1)`, `b = √n`: `800/((n-1)√n) ≤ 2400 (1/√(n-1) - 1/√n)` when `n ≤ 4(n-1)`. -/
private lemma sqrt_aux {a b : ℝ} (ha : 0 < a) (hab : a < b) (h1 : b * b - a * a = 1)
    (h2 : b * b ≤ 4 * (a * a)) :
    800 / (a * a) * (1 / b) ≤ 2400 / a - 2400 / b := by
  have hb : 0 < b := ha.trans hab
  have hb2a : b ≤ 2 * a := by
    by_contra hcon
    have hcon' : 2 * a < b := not_le.mp hcon
    have h4 : (2 * a) * (2 * a) < b * b := mul_self_lt_mul_self (by positivity) hcon'
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right (show b + a ≤ 3 * a by linarith) (sub_pos.mpr hab).le
  have key : 1 ≤ 3 * a * (b - a) := by nlinarith
  have h6 : 2400 / a - 2400 / b - 800 / (a * a) * (1 / b) =
      800 * (3 * a * (b - a) - 1) / (a * a * b) := by
    field_simp
    ring
  have h7 : 0 ≤ 800 * (3 * a * (b - a) - 1) / (a * a * b) := by
    apply div_nonneg
    · linarith
    · positivity
  linarith

private lemma sqrt_term_le {p : ℕ} (h101 : 101 ≤ p) :
    cPow p * (1 / Real.sqrt p) ≤
      2400 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 2400 / Real.sqrt (p : ℝ) := by
  have hp' : (101 : ℝ) ≤ p := by exact_mod_cast h101
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [hcast]
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpos' : (0 : ℝ) < (p : ℝ) := by linarith
  have ha : 0 < Real.sqrt ((p : ℝ) - 1) := Real.sqrt_pos.mpr hpos
  have ha2 : Real.sqrt ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1) = (p : ℝ) - 1 :=
    Real.mul_self_sqrt hpos.le
  have hb2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hpos'.le
  have hab : Real.sqrt ((p : ℝ) - 1) < Real.sqrt (p : ℝ) :=
    Real.sqrt_lt_sqrt hpos.le (by linarith)
  have hsq1 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) -
      Real.sqrt ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1) = 1 := by
    rw [ha2, hb2]
    ring
  have hsq2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) ≤
      4 * (Real.sqrt ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1)) := by
    rw [ha2, hb2]
    linarith
  have h5 : cPow p * (1 / Real.sqrt (p : ℝ)) ≤
      800 / (Real.sqrt ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1)) * (1 / Real.sqrt (p : ℝ)) := by
    rw [ha2]
    exact mul_le_mul_of_nonneg_right (cPow_le h101) (by positivity)
  exact h5.trans (sqrt_aux ha hab hsq1 hsq2)

/-- Tail of the second bound in (5). -/
theorem prod_tail_sqrt_le (P : Finset ℕ) (hP : ∀ p ∈ P, 101 ≤ p) :
    ∏ p ∈ P, (1 + cPow p * (1 / Real.sqrt p)) ≤ 2 ^ 347 := by
  have hnn : ∀ p ∈ P, 0 ≤ cPow p * (1 / Real.sqrt p) := by
    intro p hp
    have h101 := hP p hp
    exact mul_nonneg (cPow_nonneg (by omega)) (by positivity)
  have h100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hg : ∀ n : ℕ, (0 : ℝ) ≤ 2400 / Real.sqrt (n : ℝ) := fun n => by positivity
  have hanti : ∀ n : ℕ, 100 ≤ n →
      (2400 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2400 / Real.sqrt (n : ℝ) := by
    intro n hn
    have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith))
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have hsum : ∑ p ∈ P, cPow p * (1 / Real.sqrt p) ≤ 240 := by
    calc ∑ p ∈ P, cPow p * (1 / Real.sqrt p)
        ≤ ∑ p ∈ P, (2400 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 2400 / Real.sqrt (p : ℝ)) :=
          Finset.sum_le_sum (fun p hp => sqrt_term_le (hP p hp))
      _ ≤ 2400 / Real.sqrt ((100 : ℕ) : ℝ) :=
          sum_telescope_le (fun n : ℕ => 2400 / Real.sqrt (n : ℝ)) hg hanti P hP
      _ = 240 := by
          rw [Nat.cast_ofNat, h100]
          norm_num
  calc ∏ p ∈ P, (1 + cPow p * (1 / Real.sqrt p))
      ≤ Real.exp (∑ p ∈ P, cPow p * (1 / Real.sqrt p)) :=
        prod_one_add_le_exp_sum_on P (fun p : ℕ => cPow p * (1 / Real.sqrt p)) hnn
    _ ≤ Real.exp 240 := Real.exp_le_exp.mpr hsum
    _ ≤ 2 ^ 347 := exp_240_le

end Reduction
