module

public import Reduction.Large.Defs
public import Reduction.Primes

/-! §6: the modulus `W = ∏_{p ≤ 100} p`. It has 25 prime factors and
`A(W) < 60/7`, so `A(qW) = A(W) B(q) < 12` when `B(q) ≤ 7/5`. -/

@[expose] public section

namespace Reduction

open Finset

theorem primesBelow_101 : Nat.primesBelow 101 =
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
      89, 97} := by
  decide +kernel

theorem bigW_pos : 0 < bigW := by
  unfold bigW
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesBelow hp).pos

theorem primeFactors_bigW : bigW.primeFactors = Nat.primesBelow 101 := by
  unfold bigW
  exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primesBelow hp

private lemma card_primesBelow_101 : (Nat.primesBelow 101).card = 25 := by
  rw [primesBelow_101]
  decide

theorem card_primeFactors_mul_bigW {q : ℕ} (hq : 0 < q) :
    (q * bigW).primeFactors.card ≤ q.primeFactors.card + 25 := by
  rw [Nat.primeFactors_mul hq.ne' bigW_pos.ne', primeFactors_bigW]
  exact (card_union_le _ _).trans_eq (by rw [card_primesBelow_101])

/-- `A(W) < 60/7`. -/
theorem prod_ratio_bigW_le :
    ∏ p ∈ Nat.primesBelow 101, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 60 / 7 := by
  rw [primesBelow_101]
  iterate 24 rw [Finset.prod_insert]
  rw [Finset.prod_singleton]
  · norm_num
  all_goals decide

/-- The density of integers coprime to `qW` is at least `1/12` when `B(q) ≤ 7/5`. -/
theorem totient_mul_bigW_ge {q : ℕ} (hq : 0 < q) (hB : ratioB q ≤ 7 / 5) :
    (1 : ℝ) / 12 ≤ (Nat.totient (q * bigW) : ℝ) / ((q * bigW : ℕ) : ℝ) := by
  have hm0 : q * bigW ≠ 0 := Nat.mul_ne_zero hq.ne' bigW_pos.ne'
  -- the prime factors of `qW` are the primes below `101` and the prime factors of `q` above `100`
  have hpf : (q * bigW).primeFactors =
      Nat.primesBelow 101 ∪ q.primeFactors.filter (100 < ·) := by
    rw [Nat.primeFactors_mul hq.ne' bigW_pos.ne', primeFactors_bigW]
    ext p
    simp only [mem_union, mem_filter, Nat.mem_primesBelow, Nat.mem_primeFactors]
    constructor
    · rintro (⟨hp, hpq, hq0⟩ | h)
      · by_cases h100 : 100 < p
        · exact Or.inr ⟨⟨hp, hpq, hq0⟩, h100⟩
        · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inl h
    · rintro (h | ⟨h, _⟩)
      · exact Or.inr h
      · exact Or.inl h
  have hdisj : Disjoint (Nat.primesBelow 101) (q.primeFactors.filter (100 < ·)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 : p < 101 := Nat.lt_of_mem_primesBelow hp
    have h2 : 100 < p := (mem_filter.mp hp').2
    omega
  have hB' : ∏ p ∈ q.primeFactors.filter (100 < ·), ((p : ℝ) / ((p : ℝ) - 1)) ≤ 7 / 5 := hB
  have hB0 : 0 ≤ ∏ p ∈ q.primeFactors.filter (100 < ·), ((p : ℝ) / ((p : ℝ) - 1)) := by
    refine prod_nonneg fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
    exact div_nonneg (by linarith) (by linarith)
  -- `A(qW) = A(W) B(q) ≤ (60/7)(7/5) = 12`
  have hA : ((q * bigW : ℕ) : ℝ) / (Nat.totient (q * bigW) : ℝ) ≤ 12 := by
    rw [div_totient_eq_prod hm0, hpf, prod_union hdisj]
    calc _ ≤ (60 / 7 : ℝ) * (7 / 5) :=
          mul_le_mul prod_ratio_bigW_le hB' hB0 (by norm_num)
      _ = 12 := by norm_num
  have hφ : (0 : ℝ) < (Nat.totient (q * bigW) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hm : (0 : ℝ) < ((q * bigW : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hm0
  rw [div_le_iff₀ hφ] at hA
  rw [le_div_iff₀ hm]
  linarith

/-- An integer coprime to `qW` is coprime to every `ℓ ≤ 100`. -/
theorem coprime_of_coprime_mul_bigW {F q l : ℕ} (h : Nat.Coprime F (q * bigW))
    (hl : 0 < l) (hl100 : l ≤ 100) : Nat.Coprime F l := by
  apply Nat.coprime_of_dvd
  intro p hp hpF hpl
  have hple : p ≤ l := Nat.le_of_dvd hl hpl
  have hmem : p ∈ Nat.primesBelow 101 := Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
  have hpW : p ∣ bigW := by
    unfold bigW
    exact Finset.dvd_prod_of_mem (fun p => p) hmem
  have hpm : p ∣ q * bigW := Dvd.dvd.mul_left hpW q
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hpF hpm)

end Reduction
