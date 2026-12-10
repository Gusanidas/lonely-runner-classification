module

import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! An explicit short-interval estimate via the classical Chebyshev
combination of five log-factorials. -/

@[expose] public section
namespace LonelyRunner.ShortInterval

open Finset Real Chebyshev
open ArithmeticFunction hiding log id

noncomputable def S (n : ℕ) := ∑ j ∈ Ioc 0 n, log (j : ℝ)
noncomputable def T (n : ℕ) := S n - S (n/2) - S (n/3) - S (n/5) + S (n/30)

private lemma expand (n m : ℕ) (le : m ≤ n) :
    S m = ∑ d ∈ Ioc 0 n, (↑(m/d) : ℝ) * Λ d := by
  unfold S
  calc
    _ = ∑ j ∈ Ioc 0 m, ∑ d ∈ Ioc 0 n, if d ∣ j then Λ d else 0 := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨jp,jm⟩ := mem_Ioc.mp hj
      rw [← vonMangoldt_sum, ← sum_filter]
      have eq : j.divisors = (Ioc 0 n).filter (· ∣ j) := by
        ext d
        rw [Nat.mem_divisors, mem_filter, mem_Ioc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 jp,
          (Nat.le_of_dvd jp h.1).trans (jm.trans le)⟩, h.1⟩, fun h => ⟨h.2,jp.ne'⟩⟩
      rw [eq]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]

private noncomputable def weight (j : ℕ) : ℝ :=
  (j : ℝ) - ↑(j/2) - ↑(j/3) - ↑(j/5) + ↑(j/30)

private lemma weight_bounds (j : ℕ) :
    0 ≤ weight j ∧ weight j ≤ 1 ∧ (0 < j → j < 6 → weight j = 1) := by
  have a : j/2 + j/3 + j/5 ≤ j + j/30 := by omega
  have b : j + j/30 ≤ j/2 + j/3 + j/5 + 1 := by omega
  have a' : (↑(j/2) : ℝ) + ↑(j/3) + ↑(j/5) ≤ (j : ℝ) + ↑(j/30) := by exact_mod_cast a
  have b' : (j : ℝ) + ↑(j/30) ≤ (↑(j/2) : ℝ) + ↑(j/3) + ↑(j/5) + 1 := by exact_mod_cast b
  unfold weight
  refine ⟨by linarith, by linarith, ?_⟩
  intro hj hj'
  have c : j + j/30 = j/2 + j/3 + j/5 + 1 := by omega
  have c' : (j : ℝ) + ↑(j/30) = (↑(j/2) : ℝ) + ↑(j/3) + ↑(j/5) + 1 := by exact_mod_cast c
  linarith

private lemma expand_T (n : ℕ) : T n = ∑ d ∈ Ioc 0 n, weight (n/d) * Λ d := by
  unfold T
  rw [expand n n le_rfl, expand n _ (Nat.div_le_self n 2),
    expand n _ (Nat.div_le_self n 3), expand n _ (Nat.div_le_self n 5),
    expand n _ (Nat.div_le_self n 30), ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  have sw (k : ℕ) : n/k/d = n/d/k := by rw [Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, mul_comm k]
  unfold weight
  rw [sw 2, sw 3, sw 5, sw 30]
  ring

theorem sandwich (n : ℕ) : T n ≤ ψ n ∧ ψ n ≤ T n + ψ ((n : ℝ)/6) := by
  rw [expand_T, psi, psi, Nat.floor_natCast,
    show ⌊(n : ℝ)/6⌋₊ = n/6 by simpa using Nat.floor_div_natCast (n : ℝ) 6]
  constructor
  · exact sum_le_sum fun i _ => mul_le_of_le_one_left vonMangoldt_nonneg
      (weight_bounds (n/i)).2.1
  · have eq : Ioc 0 (n/6) = (Ioc 0 n).filter (· ≤ n/6) := by
      ext d
      simp only [mem_filter,mem_Ioc]
      omega
    rw [eq, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    obtain ⟨dp, dn⟩ := mem_Ioc.mp hd
    split
    · exact le_add_of_nonneg_left (mul_nonneg (weight_bounds _).1 vonMangoldt_nonneg)
    · have lo : 0 < n/d := (Nat.le_div_iff_mul_le dp).mpr (by simpa using dn)
      have hi : n/d < 6 := by
        by_contra! h
        have := (Nat.le_div_iff_mul_le dp).mp h
        omega
      rw [(weight_bounds _).2.2 lo hi, one_mul, add_zero]

private noncomputable def mainTerm (x k : ℝ) := x/k*(log x - log k) - x/k

private lemma S_est {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    |S (n/k) - mainTerm n k| ≤ log n + 1 := by
  have kp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have kn : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have ha : (1 : ℝ) ≤ n / (k : ℝ) := (one_le_div (by linarith)).mpr kn
  have hl := Real.le_sum_log ha
  have hu := Real.sum_log_le ha
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hl hu
  have lk := log_le_log (by linarith : 0 < (n : ℝ)/k)
    (div_le_self (by linarith : (0 : ℝ) ≤ n) kp)
  unfold S mainTerm
  rw [← log_div (by linarith : (n : ℝ) ≠ 0) (by linarith : (k : ℝ) ≠ 0)]
  rw [abs_le]
  constructor <;> linarith

noncomputable def slope := log 2/2 + log 3/3 + log 5/5 - log 30/30

theorem T_est {n : ℕ} (hn : 30 ≤ n) :
    |T n - slope*n| ≤ 5*(log n + 1) := by
  have A := abs_le.mp (S_est (k := 1) (n := n) (by decide) (by omega))
  have B := abs_le.mp (S_est (k := 2) (n := n) (by decide) (by omega))
  have C := abs_le.mp (S_est (k := 3) (n := n) (by decide) (by omega))
  have D := abs_le.mp (S_est (k := 5) (n := n) (by decide) (by omega))
  have E := abs_le.mp (S_est (k := 30) (n := n) (by decide) hn)
  norm_num [mainTerm] at A B C D E
  unfold T slope
  rw [abs_le]
  constructor <;> linarith

theorem constants : 1/2 ≤ log 2 ∧ log 2 ≤ 1 ∧ 6/5 * log 2 ≤ slope := by
  have low := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at low
  have high := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have t := log_le_log (show (0:ℝ) < 2^3 by norm_num) (show (2:ℝ)^3 ≤ 3^2 by norm_num)
  have f := log_le_log (show (0:ℝ) < 2^2 by norm_num) (show (2:ℝ)^2 ≤ 5 by norm_num)
  rw [log_pow, log_pow] at t
  rw [log_pow] at f
  norm_num at t f
  unfold slope
  rw [show (30:ℝ) = 2*3*5 by norm_num, log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  exact ⟨by linarith, by linarith, by linarith⟩

end LonelyRunner.ShortInterval
