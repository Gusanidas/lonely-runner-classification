module

public import Spectrum.Task29.Contracts

@[expose] public section

namespace Spectrum.Work29.Finite
open Finset Reduction

private lemma nth_eq {i p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  rw [← hc]; exact Nat.nth_count hp

private lemma np5 : Nat.nth Nat.Prime 5 = 13 := nth_eq (by norm_num) (by decide +kernel)
private lemma np6 : Nat.nth Nat.Prime 6 = 17 := nth_eq (by norm_num) (by decide +kernel)

/-- Applying the primorial bounds to an even modulus makes the same
calculation work for both parities of the original denominator. -/
theorem even_bound {n : ℕ} (hn : 0 < n) (hu : n < 100000)
    (test : 29*(19*n.totient) ≤ 29*101*2^n.primeFactors.card + 99*(n+2)) :
    n < 6200 := by
  have primes : ∀ p ∈ n.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have lb := (prod_nth_prime_le _ primes).trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have le : n.primeFactors.card ≤ 6 := by
    by_contra! big
    have mul := prod_range_mul_prod_Ico (f := Nat.nth Nat.Prime)
      (show 7 ≤ n.primeFactors.card by omega)
    have pos : 0 < ∏ i ∈ Ico 7 n.primeFactors.card, Nat.nth Nat.Prime i :=
      prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
    rw [← mul] at lb
    norm_num [prod_range_succ, np5, np6] at lb
    omega
  have ratio := (div_totient_eq_prod hn.ne').trans_le (prod_ratio_le_nth_prime _ primes)
  rw [div_le_iff₀ (show (0:ℝ) < n.totient by exact_mod_cast Nat.totient_pos.mpr hn)] at ratio
  have cmp : 29*(19*(n.totient : ℝ)) ≤
      29*101*2^n.primeFactors.card + 99*((n : ℝ)+2) := by exact_mod_cast test
  have lower : (↑(∏ i ∈ range n.primeFactors.card, Nat.nth Nat.Prime i) : ℝ) ≤ n :=
    by exact_mod_cast lb
  suffices (n : ℝ) < 6200 by exact_mod_cast this
  generalize n.primeFactors.card = k at ratio cmp lower le
  interval_cases k <;>
    norm_num [prod_range_succ, np5] at ratio cmp lower <;> try linarith
  · have h : (n : ℝ) ≤ n.totient := by exact_mod_cast ratio
    linarith
  · have h : (30030 : ℝ) ≤ n := by exact_mod_cast lower
    linarith

theorem filter_bound {q : ℕ} (hq : 0 < q) (hu : q < 50000)
    (test : 29*(19*q.totient) ≤ 29*101*2^q.primeFactors.card + 99*(1+q%2)*(q+1)) :
    q < 6200 := by
  by_cases h : 2 ∣ q
  · rw [Nat.mod_eq_zero_of_dvd h] at test
    exact even_bound hq (by omega) (by omega)
  have odd : q%2 = 1 := by omega
  have hc : (2*q).primeFactors.card = q.primeFactors.card + 1 := by
    have no : 2 ∉ q.primeFactors := fun hm => h (Nat.dvd_of_mem_primeFactors hm)
    rw [Nat.primeFactors_mul (by decide) hq.ne', Nat.prime_two.primeFactors,
      singleton_union, card_insert_of_notMem no]
  have : 2*q < 6200 := by
    apply even_bound (by omega) (by omega)
    rw [Third.odd_totient h, hc, pow_succ]
    rw [odd] at test
    omega
  omega

end Spectrum.Work29.Finite
