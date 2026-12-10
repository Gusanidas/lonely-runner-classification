module

public import LonelyRunner.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A factor 7/5 for every integer from eight onwards. -/

@[expose] public section
namespace LonelyRunner.ShortInterval

open Finset Real Chebyshev

private lemma log_bound {x : ℝ} (hx : 16777216 ≤ x) :
    4096 ≤ √x ∧ log (2*x) ≤ √x / 150 := by
  have xp : 0 < x := by linarith
  have sq := Real.sq_sqrt xp.le
  have lo : 4096 ≤ √x := by nlinarith [Real.sqrt_nonneg x]
  have est := log_le_sub_one_of_pos (show 0 < √x / 4096 by positivity)
  rw [log_div (by positivity) (by norm_num), log_sqrt xp.le,
    show (4096 : ℝ) = 2^12 by norm_num, log_pow] at est
  rw [log_mul (by norm_num) xp.ne']
  norm_num at est
  exact ⟨lo, by linarith [constants.2.1]⟩

private lemma error_bounds {x y : ℝ} (hx : 16777216 ≤ x) (hy : 1 ≤ y) (hy' : y ≤ 2*x) :
    2*√y*log y ≤ x/40 ∧ 5*(log y+1) ≤ x/1000 := by
  obtain ⟨lo, hi⟩ := log_bound hx
  have lg := (log_le_log (by linarith : 0 < y) hy').trans hi
  have sq := Real.sq_sqrt (by linarith : 0 ≤ x)
  have rt : √y ≤ 3/2 * √x := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ y), Real.sqrt_nonneg y]
  constructor
  · calc
      _ ≤ 2*(3/2 * √x)*(√x/150) := by
        have := log_nonneg hy
        gcongr
      _ ≤ x/40 := by nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right lo (Real.sqrt_nonneg x)]

private lemma theta_growth {n m : ℕ} (hn : 16777216 ≤ n)
    (lo : 139*n ≤ 100*m) (hi : m ≤ 2*n) : θ n < θ m := by
  have x : (16777216 : ℝ) ≤ n := by exact_mod_cast hn
  have y : 139*(n : ℝ) ≤ 100*m := by exact_mod_cast lo
  have z : (m : ℝ) ≤ 2*n := by exact_mod_cast hi
  have e1 := error_bounds x (by linarith : 1 ≤ (n : ℝ)) (by linarith)
  have e2 := error_bounds x (by linarith : 1 ≤ (m : ℝ)) z
  have e3 := error_bounds x (by linarith : 1 ≤ (n : ℝ)/6) (by linarith)
  have a := psi_le (by linarith : 1 ≤ (n : ℝ)/6)
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  have b := psi_sub_theta_le (by linarith : 1 ≤ (m : ℝ))
  have c := theta_le_psi (n : ℝ)
  have d := (sandwich n).2
  have f := (sandwich m).1
  have g := (abs_le.mp (T_est (show 30 ≤ n by omega))).2
  have h := (abs_le.mp (T_est (show 30 ≤ m by omega))).1
  have gain : (6/5*log 2) * (39/100 * n) ≤ slope * ((m : ℝ)-n) := by
    have lp := constants.1
    exact mul_le_mul constants.2.2 (by linarith) (by positivity) (by linarith [constants.2.2])
  have base := mul_le_mul_of_nonneg_right constants.1 (Nat.cast_nonneg (α := ℝ) n)
  linarith only [a,b,c,d,f,g,h,gain,base,x,e1.2,e2.1,e2.2,e3.1]

private theorem large (n : ℕ) (hn : 16777216 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5*p ≤ 7*n := by
  let m := 7*n/5
  have lt := theta_growth (m := m) hn (by unfold m; omega) (by unfold m; omega)
  by_contra! none
  have eq : (Ioc 0 n).filter Nat.Prime = (Ioc 0 m).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Ioc]
    have := none p
    unfold m
    grind
  rw [theta, theta, Nat.floor_natCast, Nat.floor_natCast, eq] at lt
  exact (lt_irrefl _) lt

/-- A prime certificate covers the entire range from the previous
prime up to (but excluding) the next prime. -/
private theorem step {n a p : ℕ} (ha : a ≤ n) (hp : p.Prime) (bd : 5*p ≤ 7*a)
    (more : p ≤ n → ∃ q : ℕ, q.Prime ∧ n < q ∧ 5*q ≤ 7*n) :
    ∃ q : ℕ, q.Prime ∧ n < q ∧ 5*q ≤ 7*n := by
  rcases lt_or_ge n p with lt | ge
  · exact ⟨p,hp,lt,by omega⟩
  · exact more ge

set_option maxHeartbeats 4000000 in
theorem gap (n : ℕ) (hn : 8 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5*p ≤ 7*n := by
  revert hn
  refine fun h => step (p := 11) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 13) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 17) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 23) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 31) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 43) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 59) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 79) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 109) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 151) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 211) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 293) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 409) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 571) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 797) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 1109) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 1549) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 2161) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 3023) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 4231) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 5923) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 8291) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 11597) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 16231) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 22721) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 31799) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 44507) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 62303) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 87223) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 122099) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 170927) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 239297) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 335009) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 469009) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 656609) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 919249) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 1286941) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 1801717) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 2522393) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 3531347) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 4943843) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 6921353) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 9689891) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 13565833) h (by norm_num) (by decide) ?_
  refine fun h => step (p := 18992161) h (by norm_num) (by decide) ?_
  exact fun h => large n (by omega)

end LonelyRunner.ShortInterval
