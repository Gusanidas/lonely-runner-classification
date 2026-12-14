module

public import Spectrum.Task3.Moduli

@[expose] public section

/-! The 78th moment of the odd part of A(2q). The Euler product is
evaluated up to 148, then bounded in the two prime residue classes
modulo six. On an initial segment multiples have no rounding loss. -/
namespace Spectrum.Work3
open Reduction Finset

noncomputable def coeff (p : ℕ) : ℝ := ((p : ℝ)/(p-1))^78 - 1

theorem one_add_coeff (n : ℕ) : 1 + coeff n = ((n : ℝ) / ((n : ℝ) - 1)) ^ 78 := by
  unfold coeff
  ring

theorem coeff_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ coeff n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
    rw [one_le_div (by linarith)]
    linarith
  exact sub_nonneg.mpr (one_le_pow₀ h1)

theorem coeff_le {p : ℕ} (hp : 149 ≤ p) :
    coeff p / p ≤ (35/2)/((p : ℝ)-6) - (35/2)/(p : ℝ) := by
  have pr : (149 : ℝ) ≤ p := by exact_mod_cast hp
  have pp : (0 : ℝ) < p := by linarith
  have po : (0 : ℝ) < (p : ℝ)-1 := by linarith
  have ps : (0 : ℝ) < (p : ℝ)-6 := by linarith
  have lo : 1 ≤ (p : ℝ)/(p-1) := (one_le_div po).mpr (by linarith)
  have hi : (p : ℝ)/(p-1) ≤ 149/148 := by rw [div_le_div_iff₀ po (by norm_num)]; linarith
  have sum : ∑ i ∈ range 78, ((p : ℝ)/(p-1))^i ≤ 105 := by
    refine le_trans (b := ∑ i ∈ range 78, (149/148 : ℝ)^i) (sum_le_sum ?_) ?_
    · exact fun i _ => pow_le_pow_left₀ (by positivity) hi i
    · have h := geom_sum_mul (149/148 : ℝ) 78
      linarith only [h]
  have b : coeff p ≤ 105/((p : ℝ)-1) := by
    unfold coeff
    rw [← geom_sum_mul]
    apply le_trans (mul_le_mul_of_nonneg_right sum (sub_nonneg.mpr lo))
    exact le_of_eq (by field_simp; ring)
  apply (div_le_div_of_nonneg_right b pp.le).trans
  field_simp
  linarith

private theorem residue_bound (P : Finset ℕ) (a : ℕ)
    (hp : ∀ p ∈ P, 149 ≤ p ∧ p % 6 = a) :
    ∑ p ∈ P, coeff p / (p : ℝ) ≤ (35/2)/143 := by
  suffices ∀ s : Finset ℕ, s ⊆ P → ∀ b : ℕ, 149 ≤ b → (∀ p ∈ s, b ≤ p) →
      ∑ p ∈ s, coeff p / (p : ℝ) ≤ (35/2)/((b : ℝ)-6) by
    simpa only [Nat.cast_ofNat,show (149 : ℝ)-6 = 143 by norm_num] using this P (Subset.refl _) 149 le_rfl (fun p h => (hp _ h).1)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro sub b hb hmin
    have br : (149 : ℝ) ≤ b := by exact_mod_cast hb
    rcases s.eq_empty_or_nonempty with empty | ne
    · rw [empty,sum_empty]
      exact div_nonneg (by norm_num) (by linarith)
    let p := s.min' ne
    have mem : p ∈ s := s.min'_mem ne
    have bp := hmin p mem
    have pr : (b : ℝ) ≤ p := by exact_mod_cast bp
    have small := ih (s.erase p) (erase_ssubset mem) ((erase_subset _ _).trans sub) (p+6)
      (by omega) (by
        intro r hr
        obtain ⟨neq,rs⟩ := mem_erase.mp hr
        have le : p ≤ r := s.min'_le r rs
        have := (hp p (sub mem)).2
        have := (hp r (sub rs)).2
        omega)
    rw [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right] at small
    rw [← add_sum_erase _ _ mem]
    apply (add_le_add (coeff_le (hp p (sub mem)).1) small).trans
    rw [sub_add_cancel]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem euler_tail (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 149 ≤ p) :
    ∏ p ∈ P, (1 + coeff p / (p : ℝ)) ≤ 13/10 := by
  have h1 := residue_bound (P.filter fun p => p%6 = 1) 1 (by
    intro p h
    obtain ⟨h,e⟩ := mem_filter.mp h
    exact ⟨(hp _ h).2,e⟩)
  have h5 := residue_bound (P.filter fun p => ¬p%6 = 1) 5 (by
    intro p h
    obtain ⟨h,e⟩ := mem_filter.mp h
    obtain ⟨prime,large⟩ := hp p h
    have d2 : ¬ 2 ∣ p := fun d => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp d; omega)
    have d3 : ¬ 3 ∣ p := fun d => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d; omega)
    exact ⟨large,by omega⟩)
  have sum : ∑ p ∈ P, coeff p / (p : ℝ) ≤ 35/143 := by
    rw [← sum_filter_add_sum_filter_not P (fun p => p%6 = 1)]
    linarith only [h1,h5]
  have ex : Real.exp (35/143) ≤ 13/10 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
    rw [← Real.exp_nat_mul]
    exact (Real.exp_le_exp.mpr (by norm_num : (↑(4 : ℕ) : ℝ)*(35/143) ≤ 1)).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  refine le_trans ?_ ((Real.exp_le_exp.mpr sum).trans ex)
  rw [Real.exp_sum]
  apply prod_le_prod₀
  · exact fun p h => add_nonneg zero_le_one (div_nonneg (coeff_nonneg (hp p h).1.two_le) (by positivity))
  · intro p _
    rw [add_comm]
    exact Real.add_one_le_exp _

def oddPrimes (N : ℕ) := (Nat.primesBelow N).erase 2

set_option maxHeartbeats 3000000 in
theorem finite_moment :
    ∏ p ∈ oddPrimes 149, (1 + coeff p / (p : ℝ)) ≤ 107*(153/50)^78 / 10^9 := by
  have e : oddPrimes 149 =
      {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
       101,103,107,109,113,127,131,137,139} := by
    rw [oddPrimes,split_primes]
    decide
  rw [e]
  norm_num [coeff,Finset.prod_insert]

theorem euler_bound {N : ℕ} (hn : 149 ≤ N) :
    ∏ p ∈ oddPrimes N, (1 + coeff p / (p : ℝ)) ≤ 13/10*(107*(153/50)^78 / 10^9) := by
  have sub : oddPrimes 149 ⊆ oddPrimes N := by
    intro p h
    simp only [oddPrimes,mem_erase,Nat.mem_primesBelow] at h ⊢
    exact ⟨h.1,h.2.1.trans_le hn,h.2.2⟩
  have tail := euler_tail (oddPrimes N \ oddPrimes 149) (by
    intro p hp
    simp only [mem_sdiff,oddPrimes,mem_erase,Nat.mem_primesBelow] at hp
    exact ⟨hp.1.2.2,le_of_not_gt fun h => hp.2 ⟨hp.1.1,h,hp.1.2.2⟩⟩)
  rw [← prod_sdiff sub]
  refine mul_le_mul tail finite_moment (prod_nonneg ?_) (by norm_num)
  intro p hp
  have := Nat.prime_of_mem_primesBelow (mem_of_mem_erase hp)
  exact add_nonneg zero_le_one (div_nonneg (coeff_nonneg this.two_le) (Nat.cast_nonneg p))

noncomputable def score (N q : ℕ) : ℝ :=
  ∏ p ∈ (oddPrimes N).filter (· ∣ q), (1+coeff p)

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
  exact_mod_cast (Nat.mul_le_mul_right d le).trans
    (Nat.div_mul_le_self N d)

theorem score_bound {N : ℕ} (hn : 149 ≤ N) :
    ∑ q ∈ Ico 1 N, score N q ≤ N*(13/10*(107*(153/50)^78 / 10^9)) := by
  classical
  let P := oddPrimes N
  have prime : ∀ p ∈ P, p.Prime :=
    fun _ hp => Nat.prime_of_mem_primesBelow (mem_of_mem_erase hp)
  have eq (q : ℕ) : score N q = ∑ S ∈ P.powerset,
      if (∏ p ∈ S, p) ∣ q then ∏ p ∈ S, coeff p else 0 := by
    have f : P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ q) = (P.filter (· ∣ q)).powerset := by
      ext S
      simp only [mem_filter,mem_powerset,Finset.subset_iff]
      constructor
      · exact fun h p hp => ⟨h.1 hp,(dvd_prod_of_mem _ hp).trans h.2⟩
      · exact fun h => ⟨fun _ hp => (h hp).1,prod_primes_dvd q
          (fun _ hp => (prime _ (h hp).1).prime) (fun _ hp => (h hp).2)⟩
    rw [← sum_filter,f,score,prod_one_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (euler_bound hn) (Nat.cast_nonneg _))
  rw [sum_congr rfl (fun q _ => eq q),sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro S hs
  have pr := fun p h => prime p (mem_powerset.mp hs h)
  rw [← sum_filter,sum_const,nsmul_eq_mul,prod_div_distrib,← Nat.cast_prod]
  have low : 0 ≤ ∏ p ∈ S, coeff p := prod_nonneg fun p h => coeff_nonneg (pr p h).two_le
  apply (mul_le_mul_of_nonneg_right (multiples N (prod_pos fun p h => (pr p h).pos)) low).trans_eq
  ring

theorem score_eq {N q : ℕ} (hq : 0 < q) (lt : q < N) :
    score N q = (ratioA (2*q)/2)^78 := by
  have eq : (2*q).primeFactors = insert 2 ((oddPrimes N).filter (· ∣ q)) := by
    rw [Nat.primeFactors_mul (by decide) hq.ne',Nat.prime_two.primeFactors]
    ext p
    simp only [mem_union,mem_singleton,mem_insert,mem_filter,oddPrimes,mem_erase,
      Nat.mem_primeFactors,Nat.mem_primesBelow]
    by_cases e : p = 2
    · simp [e]
    simp only [e,false_or]
    exact ⟨fun h => ⟨⟨e,(Nat.le_of_dvd hq h.2.1).trans_lt lt,h.1⟩,h.2.1⟩,
      fun h => ⟨h.1.2.2,h.2,hq.ne'⟩⟩
  rw [ratioA_eq_prod (by positivity),eq,prod_insert (by simp [oddPrimes])]
  rw [show (↑(2 : ℕ) : ℝ)/(↑(2 : ℕ)-1) = 2 by norm_num,mul_div_cancel_left₀ _ (by norm_num)]
  unfold score
  rw [← prod_pow]
  exact prod_congr rfl fun p _ => one_add_coeff p

theorem rare_ratio {N : ℕ} (hn : 149 ≤ N) (A : Finset ℕ)
    (bad : ∀ q ∈ A, 0 < q ∧ q < N ∧ ¬ ratioA (2*q) ≤ 153/25) :
    10^8*(A.card : ℝ) ≤ 14*N := by
  have sub : A ⊆ Ico 1 N := fun q h => mem_Ico.mpr ⟨(bad q h).1,(bad q h).2.1⟩
  have lo : ∑ _q ∈ A, (153/50 : ℝ)^78 ≤ ∑ q ∈ A, score N q := by
    refine sum_le_sum fun q h => ?_
    obtain ⟨hq,lt,ne⟩ := bad q h
    rw [score_eq hq lt]
    have high : 153/25 < ratioA (2*q) := lt_of_not_ge ne
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hi := lo.trans ((sum_le_sum_of_subset_of_nonneg sub (f := score N) (by
    intro q h _
    obtain ⟨pos,lt⟩ := mem_Ico.mp h
    rw [score_eq pos lt]
    exact Even.pow_nonneg (by decide : Even 78) _)).trans (score_bound hn))
  rw [sum_const,nsmul_eq_mul] at hi
  linarith only [hi,Nat.cast_nonneg (α := ℝ) N]

end Spectrum.Work3
