module

public import Spectrum.Task29.Sieve.MomentTest

@[expose] public section

namespace Spectrum.Work29.Sieve
open Reduction Finset

def tailPrimes (M : ℕ) := (Nat.primesBelow M).filter (29 ≤ ·)

def selected (q : ℕ) := smallPrimes.filter (· ∣ q)

noncomputable def baseRatio (D : Finset ℕ) : ℝ :=
  2 * ∏ p ∈ D, (p : ℝ)/(p-1)

private theorem positive_base {D : Finset ℕ} (sub : D ⊆ smallPrimes) : 0 < baseRatio D := by
  apply mul_pos (by norm_num)
  refine prod_pos fun p h => ?_
  have hm := sub h
  rw [smallPrimes_ident] at hm
  have tp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow (mem_of_mem_erase hm)).two_le
  exact div_pos (by linarith) (by linarith)

private theorem ratio_split {M q : ℕ} (qp : 0 < q) (qm : q < M) :
    ratioA (2*q) = baseRatio (selected q) *
      ∏ p ∈ (tailPrimes M).filter (· ∣ q), (p : ℝ)/(p-1) := by
  have eq : (2*q).primeFactors = insert 2 (selected q ∪ (tailPrimes M).filter (· ∣ q)) := by
    rw [Nat.primeFactors_mul (by decide) qp.ne',Nat.prime_two.primeFactors]
    ext p
    simp only [selected,smallPrimes_ident,tailPrimes,mem_union,mem_insert,mem_singleton,
      mem_erase,mem_filter,Nat.mem_primesBelow,Nat.mem_primeFactors]
    by_cases two : p = 2
    · simp [two]
    simp [two]
    constructor
    · intro ⟨prime,dvd,_⟩
      by_cases low : p < 29
      · exact Or.inl ⟨⟨low,prime⟩,dvd⟩
      · exact Or.inr ⟨⟨⟨(Nat.le_of_dvd qp dvd).trans_lt qm,prime⟩,by omega⟩,dvd⟩
    · rintro (⟨⟨_,prime⟩,dvd⟩ | ⟨⟨⟨_,prime⟩,_⟩,dvd⟩) <;> exact ⟨prime,dvd,qp.ne'⟩
  have dis : Disjoint (selected q) ((tailPrimes M).filter (· ∣ q)) := by
    apply disjoint_left.mpr
    intro p h g
    have hm := (mem_filter.mp h).1
    rw [smallPrimes_ident] at hm
    exact (Nat.lt_of_mem_primesBelow (mem_of_mem_erase hm)).not_ge
      (mem_filter.mp (mem_filter.mp g).1).2
  have out : 2 ∉ selected q ∪ (tailPrimes M).filter (· ∣ q) := by
    simp [selected,smallPrimes,tailPrimes]
  rw [ratioA_eq_prod (by omega),eq,prod_insert out,prod_union dis,baseRatio,mul_assoc]
  norm_num

theorem conditioned_count {M k cap : ℕ} {D I : Finset ℕ}
    (sub : D ⊆ smallPrimes) (hk : k ≤ 160) (test : eulerTest k cap = true)
    (bad : ∀ q ∈ I, 0 < q ∧ q < M ∧ selected q = D ∧ 139/25 < ratioA (2*q)) :
    (I.card : ℝ) ≤ (M : ℝ) * (cap/(scale : ℝ)) *
      (baseRatio D/(139/25))^k / (∏ p ∈ D, p : ℕ) := by
  let P := tailPrimes M
  let d := ∏ p ∈ D, p
  have primeD (p : ℕ) (hp : p ∈ D) : p.Prime := by
    have h := sub hp
    rw [smallPrimes_ident] at h
    exact Nat.prime_of_mem_primesBelow (mem_of_mem_erase h)
  have dp : 0 < d := prod_pos fun p h => (primeD p h).pos
  have primeP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 29 ≤ p :=
    ⟨Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have cop : ∀ p ∈ P, d.Coprime p := by
    intro p hp
    unfold d
    refine Nat.coprime_prod_left_iff.mpr (fun z hz => (Nat.coprime_primes (primeD z hz) (primeP p hp).1).mpr ?_)
    have h := sub hz
    rw [smallPrimes_ident] at h
    exact ((Nat.lt_of_mem_primesBelow (mem_of_mem_erase h)).trans_le (primeP p hp).2).ne
  have inside : I ⊆ (Ico 1 M).filter (d ∣ ·) := by
    intro q hq
    obtain ⟨qp,qm,eq,_⟩ := bad q hq
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨qp,qm⟩,prod_primes_dvd q (fun p h => (primeD p h).prime) ?_⟩
    intro p h
    rw [← eq] at h
    exact (mem_filter.mp h).2
  let c := ((139/25 : ℝ)/baseRatio D)^k
  have bp := positive_base sub
  have cp : 0 < c := by unfold c; positivity
  have lo : ∑ _q ∈ I, c ≤ ∑ q ∈ I, score P k q := by
    apply sum_le_sum
    intro q hq
    obtain ⟨qp,qm,eq,high⟩ := bad q hq
    rw [ratio_split qp qm,eq] at high
    have factor (p : ℕ) : 1+coeff k p = ((p : ℝ)/(p-1))^k := by unfold coeff; ring
    unfold c score
    simp_rw [factor]
    rw [prod_pow]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ bp).mpr (by linarith)) _
  have middle := sum_le_sum_of_subset_of_nonneg inside (f := score P k) (by
    intro q hq _
    refine prod_nonneg fun p hm => ?_
    exact add_nonneg zero_le_one (coeff_nonneg k (primeP p (mem_filter.mp hm).1).1.two_le))
  have high := (conditioned_score P k M d dp (fun p h => (primeP p h).1) cop).trans
    (mul_le_mul_of_nonneg_left (euler_sound hk test P primeP) (by positivity : 0 ≤ (M : ℝ)/d))
  have combined := lo.trans (middle.trans high)
  rw [sum_const,nsmul_eq_mul] at combined
  have bound : (I.card : ℝ) ≤ ((M : ℝ)/d*(cap/(scale : ℝ)))/c :=
    (le_div_iff₀ cp).mpr combined
  convert bound using 1
  change (M : ℝ) * (cap/(scale : ℝ)) * (baseRatio D/(139/25))^k / d =
    ((M : ℝ)/d*(cap/(scale : ℝ)))/c
  have frac : baseRatio D/(139/25) = ((139/25 : ℝ)/baseRatio D)⁻¹ := by rw [inv_div]
  have eqRecip : (baseRatio D/(139/25))^k = c⁻¹ := by rw [frac,inv_pow]
  rw [eqRecip]
  ring

end Spectrum.Work29.Sieve
