module

public import Spectrum.Task29.Sieve.Moment

@[expose] public section

namespace Spectrum.Work29.Sieve
open Reduction Finset

def shortPrimeList : List ℕ := [
  29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
  103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,
  193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,
  283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,
  397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,
  499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,
  613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,
  727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,
  839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,
  967,971,977,983,991,997,1009,1013,1019,1021]

theorem shortPrimeList_nodup : shortPrimeList.Nodup := by decide +kernel

def shortPrimes : Finset ℕ := ⟨shortPrimeList, shortPrimeList_nodup⟩

private abbrev trialWheel : ℕ := 200560490130

private def trialPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}

private theorem trialProduct : (∏ p ∈ trialPrimes, p) = trialWheel := by decide +kernel

private theorem small_divisor {q : ℕ} (hq : q ≤ 32) (hp : q.Prime) : q ∣ trialWheel := by
  have check : ∀ p : Fin 33, p.val.Prime → p.val ∣ trialWheel := by decide +kernel
  exact check ⟨q,by omega⟩ hp

private theorem prime_trial {p : ℕ} (lo : 32 ≤ p) (hi : p < 1025) :
    p.Prime ↔ p.Coprime trialWheel := by
  constructor
  · intro prime
    rw [← trialProduct]
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hq' : 0 < q ∧ q ≤ 31 := by simp [trialPrimes] at hq; omega
    exact prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq'.1 (by omega))
  · intro co
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro d dl dh dp
    have ds : d ≤ 32 := by
      have root : p.sqrt ≤ 32 := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by omega : p < 33*33))
      exact dh.trans root
    obtain ⟨q,pp,qd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have qle : q ≤ 32 := (Nat.le_of_dvd (by omega) qd).trans ds
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,pp,qd.trans dp,small_divisor qle pp⟩ co

private def trialTest (p : ℕ) : Bool :=
  decide (p = 29 ∨ p = 31 ∨ 32 ≤ p ∧ p.Coprime trialWheel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem shortPrimeList_eq :
    shortPrimeList = (List.range 1025).filter trialTest := by
  decide +kernel

private theorem trialTest_sound {p : ℕ} (hi : p < 1025) :
    trialTest p = true ↔ p.Prime ∧ 29 ≤ p := by
  simp only [trialTest,decide_eq_true_eq]
  constructor
  · rintro (rfl | rfl | ⟨lo,cp⟩)
    · exact ⟨by decide,by decide⟩
    · exact ⟨by decide,by decide⟩
    · exact ⟨(prime_trial lo hi).mpr cp,by omega⟩
  · rintro ⟨prime,lo⟩
    by_cases ge : 32 ≤ p
    · exact Or.inr (Or.inr ⟨ge,(prime_trial ge hi).mp prime⟩)
    · interval_cases p
      · exact Or.inl rfl
      · exact False.elim ((by decide : ¬Nat.Prime 30) prime)
      · exact Or.inr (Or.inl rfl)

theorem shortPrimes_eq : shortPrimes = (Nat.primesBelow 1025).filter (29 ≤ ·) := by
  ext p
  change p ∈ shortPrimeList ↔ p ∈ (Nat.primesBelow 1025).filter (29 ≤ ·)
  simp only [shortPrimeList_eq,List.mem_filter,List.mem_range,mem_filter,Nat.mem_primesBelow,
    and_assoc]
  exact and_congr_right trialTest_sound

abbrev scale : ℕ := 10^16

def rounded (k p : ℕ) : ℕ :=
  let den := p*(p-1)^k
  (scale*((p-1)^(k+1)+p^k)+den-1)/den

def eulerCheckOn (small : Finset ℕ) (k cap : ℕ) : Bool :=
  decide ((1024+4*k)*scale*(∏ p ∈ small, rounded k p) ≤
    1024*cap*scale^small.card)

def eulerTest (k cap : ℕ) : Bool := eulerCheckOn shortPrimes k cap

private theorem rounded_factor (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1+coeff k p/(p : ℝ) ≤ rounded k p/(scale : ℝ) := by
  have p1 : 0 < p-1 := by omega
  have p0 : 0 < p := by omega
  have hden : 0 < p*(p-1)^k := Nat.mul_pos p0 (pow_pos p1 _)
  have h (x d : ℕ) (hd : 0 < d) : x ≤ ((x+d-1)/d)*d := by
    have lt := Nat.mod_lt (x+d-1) hd
    have eq := Nat.div_add_mod (x+d-1) d
    rw [mul_comm] at eq
    omega
  have calcN := h (scale*((p-1)^(k+1)+p^k)) (p*(p-1)^k) hden
  change scale*((p-1)^(k+1)+p^k) ≤ rounded k p*(p*(p-1)^k) at calcN
  have calcR : (scale : ℝ)*(((p : ℝ)-1)^(k+1)+p^k) ≤
      rounded k p*((p : ℝ)*((p : ℝ)-1)^k) := by
    have h := ((Nat.cast_le (α := ℝ)).mpr) calcN
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at h
    simpa only [scale,Nat.cast_pow,Nat.cast_ofNat] using h
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hdR : 0 < (p : ℝ)*((p : ℝ)-1)^k := mul_pos (by linarith) (pow_pos (by linarith) _)
  have eq : 1+coeff k p/(p : ℝ) =
      (((p : ℝ)-1)^(k+1)+p^k)/((p : ℝ)*((p : ℝ)-1)^k) := by
    have pd : (p : ℝ)-1 ≠ 0 := by linarith
    unfold coeff
    rw [div_pow, pow_succ]
    field_simp [pow_ne_zero k pd]
    ring
  rw [eq, div_le_div_iff₀ hdR (by positivity), mul_comm _ (scale : ℝ)]
  exact calcR

private theorem euler_sound_on {k cap : ℕ} (hk : k ≤ 160) (P small : Finset ℕ)
    (test : eulerCheckOn small k cap = true) (hp : ∀ p ∈ P, p.Prime ∧ 29 ≤ p)
    (ps : ∀ p ∈ small, p.Prime) (sub : P.filter (· < 1025) ⊆ small) :
    ∏ p ∈ P, (1+coeff k p/(p : ℝ)) ≤ cap/(scale : ℝ) := by
  let S := P.filter (· < 1025)
  let T := P.filter (fun p => ¬p < 1025)
  let f := fun p => 1+coeff k p/(p : ℝ)
  have one (p : ℕ) (h : p.Prime) : 1 ≤ f p :=
    le_add_of_nonneg_right (div_nonneg (coeff_nonneg k h.two_le) (by positivity))
  have hS : ∏ p ∈ S, f p ≤ (∏ p ∈ small, (rounded k p : ℝ))/(scale : ℝ)^small.card := by
    apply (prod_le_prod_of_subset_of_one_le₀ sub (fun p hm => zero_le_one.trans (one p
      (hp _ (mem_filter.mp hm).1).1)) (fun p hm _ => one p
        (ps p hm))).trans
    rw [← prod_const, ← prod_div_distrib]
    apply prod_le_prod₀
    · exact fun p hm => zero_le_one.trans (one p (ps p hm))
    · exact fun p hm => rounded_factor k (ps p hm).two_le
  have hT : ∏ p ∈ T, f p ≤ 1+4*(k : ℝ)/1024 :=
    moment_tail T hk (fun p hm => by have := (mem_filter.mp hm).2; omega)
  change ∏ p ∈ P, f p ≤ _
  rw [← prod_filter_mul_prod_filter_not P (fun p => p < 1025)]
  apply (mul_le_mul hS hT (prod_nonneg fun p h => zero_le_one.trans (one p
    (hp _ (mem_filter.mp h).1).1)) (by positivity)).trans
  simp only [eulerCheckOn, decide_eq_true_eq] at test
  have cert : (1024+4*(k : ℝ))*(scale : ℝ)*(∏ p ∈ small, (rounded k p : ℝ)) ≤
      1024*(cap : ℝ)*(scale : ℝ)^small.card := by exact_mod_cast test
  rw [show 1+4*(k : ℝ)/1024 = (1024+4*k)/1024 by ring,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (le_of_eq (by ring)).trans (cert.trans_eq (by ring))

theorem euler_sound {k cap : ℕ} (hk : k ≤ 160) (test : eulerTest k cap = true)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 29 ≤ p) :
    ∏ p ∈ P, (1+coeff k p/(p : ℝ)) ≤ cap/(scale : ℝ) := by
  apply euler_sound_on hk P shortPrimes test hp
  · rw [shortPrimes_eq]
    exact fun _ hm => Nat.prime_of_mem_primesBelow (mem_filter.mp hm).1
  rw [shortPrimes_eq]
  intro p hm
  obtain ⟨inP,sm⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨sm,(hp _ inP).1⟩,(hp _ inP).2⟩

end Spectrum.Work29.Sieve
