module

public import Spectrum.Task29.Contracts
public import Spectrum.Task3.Moment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Spectrum.Work29.Sieve
open Reduction Finset

noncomputable def coeff (k p : ℕ) : ℝ := ((p : ℝ)/(p-1))^k - 1

theorem coeff_nonneg (k : ℕ) {p : ℕ} (hp : 2 ≤ p) : 0 ≤ coeff k p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold coeff
  exact sub_nonneg.mpr (one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith)))

private theorem exp_linear {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    Real.exp x ≤ 1+2*x := by
  apply (Real.exp_le_two_add_div_two_sub lo (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]

private theorem coeff_tail {k p : ℕ} (hk : k ≤ 160) (hp : 1024 < p) :
    coeff k p / p ≤ 2*(k : ℝ)*(1/((p : ℝ)-1) - 1/p) := by
  have hkr : (k : ℝ) ≤ 160 := by exact_mod_cast hk
  have hpr : (1025 : ℝ) ≤ p := by exact_mod_cast (show 1025 ≤ p by omega)
  have pp : (0 : ℝ) < p := by linarith
  have po : (0 : ℝ) < (p : ℝ)-1 := by linarith
  have eq : (p : ℝ)/(p-1) = 1+1/(p-1) := by field_simp; ring
  have base := Real.add_one_le_exp (1/((p : ℝ)-1))
  rw [add_comm] at base
  have pow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+1/((p : ℝ)-1)) base k
  rw [← Real.exp_nat_mul, ← mul_div_assoc, mul_one] at pow
  have high : (k : ℝ)/((p : ℝ)-1) ≤ 1 := by rw [div_le_one po]; linarith
  have le := pow.trans (exp_linear (by positivity) high)
  unfold coeff
  rw [eq]
  apply (div_le_div_of_nonneg_right (show (1+1/((p : ℝ)-1))^k-1 ≤ 2*(k/((p : ℝ)-1)) by linarith) pp.le).trans_eq
  field_simp
  ring

private theorem telescoping (n : ℕ) (hn : 1024 ≤ n) :
    (∑ p ∈ Ico 1025 (n+1), (1/((p : ℝ)-1) - 1/p)) =
      1/1024 - 1/(n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Ico_succ_top (by omega : 1025 ≤ n+1), ih]
    push_cast
    rw [add_sub_cancel_right]
    ring

theorem moment_tail (P : Finset ℕ) {k : ℕ} (hk : k ≤ 160) (hp : ∀ p ∈ P, 1024 < p) :
    ∏ p ∈ P, (1+coeff k p / (p : ℝ)) ≤ 1+4*(k : ℝ)/1024 := by
  let n := max 1024 (P.sup id)
  have hsub : P ⊆ Ico 1025 (n+1) := by
    intro p h
    exact mem_Ico.mpr ⟨hp p h,lt_of_le_of_lt
      ((le_sup (f := id) h).trans (le_max_right _ _)) (Nat.lt_succ_self _)⟩
  have sum : ∑ p ∈ P, coeff k p / (p : ℝ) ≤ 2*(k : ℝ)/1024 := by
    refine (sum_le_sum (fun p h => coeff_tail hk (hp p h))).trans ?_
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub ?_) (by positivity)).trans
    · rw [telescoping n (le_max_left _ _)]
      linarith [mul_nonneg (show 0 ≤ 2*(k : ℝ) by positivity)
        (show 0 ≤ 1/(n : ℝ) by positivity)]
    · intro p hm _
      have pmin : (1025 : ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hm).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hkr : (k : ℝ) ≤ 160 := by exact_mod_cast hk
  calc
    _ ≤ ∏ p ∈ P, Real.exp (coeff k p / (p : ℝ)) := by
      apply prod_le_prod₀
      · exact fun p h => add_nonneg zero_le_one (div_nonneg (coeff_nonneg k (by have := hp p h; omega)) (by positivity))
      · intro p _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ ≤ Real.exp (2*(k : ℝ)/1024) := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr sum
    _ ≤ _ := by
      have ex := exp_linear (show 0 ≤ 2*(k : ℝ)/1024 by positivity)
        (show 2*(k : ℝ)/1024 ≤ 1 by linarith)
      linarith

noncomputable def score (P : Finset ℕ) (k q : ℕ) : ℝ :=
  ∏ p ∈ P.filter (· ∣ q), (1+coeff k p)

private theorem multiples {d : ℕ} (N : ℕ) (hd : 0 < d) :
    (((Ico 1 N).filter (d ∣ ·)).card : ℝ) ≤ N/(d : ℝ) := by
  have le : ((Ico 1 N).filter (d ∣ ·)).card ≤ (Icc 1 (N/d)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨i,h⟩ := mem_filter.mp hn
      obtain ⟨pos,lt⟩ := mem_Ico.mp i
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos h) hd,Nat.div_le_div_right lt.le⟩
    intro x hx y hy eq
    change x/d = y/d at eq
    exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
      ((congrArg (· * d) eq).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at le
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right d le).trans (Nat.div_mul_le_self N d)

theorem conditioned_score (P : Finset ℕ) (k N d : ℕ) (hd : 0 < d)
    (prime : ∀ p ∈ P, p.Prime) (cop : ∀ p ∈ P, d.Coprime p) :
    ∑ q ∈ (Ico 1 N).filter (d ∣ ·), score P k q ≤
      N/(d : ℝ)*(∏ p ∈ P, (1+coeff k p/(p : ℝ))) := by
  classical
  have eq (q : ℕ) : score P k q = ∑ S ∈ P.powerset,
      if (∏ p ∈ S, p) ∣ q then ∏ p ∈ S, coeff k p else 0 := by
    have f : P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ q) = (P.filter (· ∣ q)).powerset := by
      ext S
      simp only [mem_filter,mem_powerset,Finset.subset_iff]
      constructor
      · exact fun h p hp => ⟨h.1 hp,(dvd_prod_of_mem _ hp).trans h.2⟩
      · exact fun h => ⟨fun _ hp => (h hp).1,prod_primes_dvd q
          (fun _ hp => (prime _ (h hp).1).prime) (fun _ hp => (h hp).2)⟩
    rw [← sum_filter,f,score,prod_one_add]
  rw [sum_congr rfl (fun q _ => eq q),sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro S hs
  let h := ∏ p ∈ S, p
  have pr := fun p hp => prime p (mem_powerset.mp hs hp)
  have cp : d.Coprime h := by
    unfold h
    exact Nat.coprime_prod_right_iff.mpr (fun p hp => cop p (mem_powerset.mp hs hp))
  have pos : 0 < h := prod_pos fun p hp => (pr p hp).pos
  have sieve : ((Ico 1 N).filter (d ∣ ·)).filter (h ∣ ·) = (Ico 1 N).filter (d*h ∣ ·) := by
    ext q
    simp only [mem_filter]
    exact ⟨fun ⟨⟨mem,dd⟩,dh⟩ => ⟨mem,cp.mul_dvd_of_dvd_of_dvd dd dh⟩,
      fun ⟨mem,dh⟩ => ⟨⟨mem,dvd_of_mul_right_dvd dh⟩,dvd_of_mul_left_dvd dh⟩⟩
  rw [← sum_filter,sieve,sum_const,nsmul_eq_mul,prod_div_distrib,← Nat.cast_prod]
  have low : 0 ≤ ∏ p ∈ S, coeff k p := prod_nonneg fun p hp => coeff_nonneg k (pr p hp).two_le
  apply (mul_le_mul_of_nonneg_right (multiples N (Nat.mul_pos hd pos)) low).trans_eq
  rw [Nat.cast_mul]
  ring

end Spectrum.Work29.Sieve
