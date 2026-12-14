module

public import Spectrum.Task3.Wheel

@[expose] public section

namespace Spectrum.Work3
open Reduction Finset

def wheel : Finset ℕ := {2,3,5,7,11,13}
def rest : Finset ℕ :=
  {17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113,127,131,137,139}
def extra (q : ℕ) := q.primeFactors.filter (149 ≤ ·)
def primes (q : ℕ) := Nat.primesBelow 149 ∪ extra q

set_option maxHeartbeats 800000 in
theorem split_primes : Nat.primesBelow 149 = wheel ∪ rest := by decide +kernel

theorem wheel_rest : Disjoint wheel rest := by decide

theorem rest_sum : (∑ p ∈ rest, 1/(p : ℝ)) ≤ 537/1000 := by
  norm_num [rest,sum_insert]

theorem wheel_density : 191/1000 ≤ density wheel := by
  norm_num [density,wheel,prod_insert]

theorem prime_density : 7/65 ≤ density (Nat.primesBelow 149) := by
  rw [split_primes,density,prod_union wheel_rest]
  norm_num [wheel,rest,prod_insert]

variable {q M : ℕ}

theorem all_prime (q : ℕ) : ∀ p ∈ primes q, p.Prime := by
  intro p hp
  rcases mem_union.mp hp with h | h
  · exact Nat.prime_of_mem_primesBelow h
  · exact Nat.prime_of_mem_primeFactors (mem_filter.mp h).1

theorem disjoint_extra (q : ℕ) : Disjoint (Nat.primesBelow 149) (extra q) :=
  disjoint_left.mpr fun _ h g => (Nat.lt_of_mem_primesBelow h).not_ge (mem_filter.mp g).2

theorem extra_bound (hq : 0 < q) : 149^(extra q).card ≤ q := by
  have le : 149^(extra q).card ≤ ∏ p ∈ extra q, p := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p h => (mem_filter.mp h).2)
  apply le.trans
  exact Nat.le_of_dvd hq (prod_primes_dvd q
    (fun _ h => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).prime)
    (fun _ h => Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1))

theorem extra_density (hb : ratioB q ≤ 7/5) : 5/7 ≤ density (extra q) := by
  let f := fun p : ℕ => (p : ℝ)/(p-1)
  have hp {p : ℕ} (h : p ∈ q.primeFactors) : (2 : ℝ) ≤ p :=
    by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have one (p : ℕ) (h : p ∈ q.primeFactors) : 1 ≤ f p := by
    have := hp h
    unfold f
    rw [le_div_iff₀ (by linarith)]
    linarith
  have sub : extra q ⊆ q.primeFactors.filter (100 < ·) := by
    intro p h
    obtain ⟨h,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h,by omega⟩
  have up : ∏ p ∈ extra q, f p ≤ 7/5 :=
    (prod_le_prod_of_subset_of_one_le₀ sub
      (fun p h => zero_le_one.trans (one p (mem_filter.mp h).1))
      (fun p h _ => one p (mem_filter.mp h).1)).trans hb
  have lo : 0 ≤ density (extra q) := by
    apply prod_nonneg
    intro p h
    have := hp (mem_filter.mp h).1
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  have eq : density (extra q) * ∏ p ∈ extra q, f p = 1 := by
    rw [density,← prod_mul_distrib]
    refine prod_eq_one fun p h => ?_
    have := hp (mem_filter.mp h).1
    have h1 : (0 : ℝ) < p := by linarith
    have h2 : (0 : ℝ) < (p : ℝ)-1 := by linarith
    unfold f
    field_simp
  linarith [mul_le_mul_of_nonneg_left up lo]

theorem lower_sieve (a m : ℕ) (hq : 0 < q) (sm : q < 2^63) :
    (m : ℝ)/13 - 2368 ≤ (sift (primes q) a m 1).card := by
  have size : (extra q).card ≤ 8 := by
    by_contra! h
    have := (Nat.pow_le_pow_right (by decide : 0 < 149) (show 9 ≤ (extra q).card by omega)).trans
      (extra_bound hq)
    omega
  have dis := disjoint_extra q
  rw [split_primes,disjoint_union_left] at dis
  have union : primes q = wheel ∪ (rest ∪ extra q) := by rw [primes,split_primes,union_assoc]
  have sum : (∑ p ∈ rest ∪ extra q, 1/(p : ℝ)) ≤ 537/1000+8/149 := by
    rw [sum_union dis.2]
    apply add_le_add rest_sum
    have s : (∑ p ∈ extra q, 1/(p : ℝ)) ≤ ∑ _p ∈ extra q, (1 : ℝ)/149 := by
      refine sum_le_sum fun p h => one_div_le_one_div_of_le (by norm_num) ?_
      exact_mod_cast (mem_filter.mp h).2
    rw [sum_const,nsmul_eq_mul] at s
    have : ((extra q).card : ℝ) ≤ 8 := by exact_mod_cast size
    linarith
  have den : (1 : ℝ)/13 ≤ density wheel*(1-∑ p ∈ rest ∪ extra q, 1/(p : ℝ)) := by
    refine le_trans (b := (191/1000 : ℝ)*(1-(537/1000+8/149))) (by norm_num) ?_
    exact mul_le_mul wheel_density (by linarith) (by norm_num) (by linarith [wheel_density])
  have size' : ((rest ∪ extra q).card : ℝ) ≤ 36 := by
    rw [card_union_of_disjoint dis.2,show rest.card = 28 by decide]
    exact_mod_cast (show 28+(extra q).card ≤ 36 by omega)
  rw [union]
  apply le_trans _ (sieve_lower wheel (rest ∪ extra q) a m (union ▸ all_prime q)
    (disjoint_union_right.mpr ⟨wheel_rest,dis.1⟩))
  rw [show wheel.card = 6 by decide]
  linarith only [mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (α := ℝ) m),size']

end Spectrum.Work3
