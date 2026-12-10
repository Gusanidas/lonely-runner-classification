module

public import Mathlib

/-! Sets of primes compared with the first primes, and `q / φ(q)` as a product
over prime factors. Used in §4 to bound `A(q) = q/φ(q)` and `S(q) = 2^ω(q)`
in terms of `ω(q)` alone. -/

@[expose] public section

namespace Reduction

open Finset

/-- If `insert a s` consists of primes and every element of `s` is below `a`, then the
`#s`-th prime (0-indexed) is at most `a`. -/
private lemma nth_prime_card_le (s : Finset ℕ) (a : ℕ) (hs : ∀ x ∈ s, x < a)
    (hP : ∀ p ∈ insert a s, p.Prime) : Nat.nth Nat.Prime s.card ≤ a := by
  have hsub : insert a s ⊆ (range (a + 1)).filter Nat.Prime := by
    intro x hx
    rw [mem_filter, mem_range]
    refine ⟨?_, hP x hx⟩
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · have := hs x hx; omega
  have hcard : (insert a s).card = s.card + 1 :=
    card_insert_of_notMem (fun h => lt_irrefl a (hs a h))
  have hcount : s.card < Nat.count Nat.Prime (a + 1) := by
    rw [Nat.count_eq_card_filter_range]
    calc s.card < (insert a s).card := by rw [hcard]; omega
      _ ≤ _ := card_le_card hsub
  have := Nat.nth_lt_of_lt_count hcount
  omega

/-- `x ↦ x/(x-1)` is antitone on `[2, ∞)`. -/
private lemma ratio_anti {m a : ℝ} (hm : 2 ≤ m) (hma : m ≤ a) :
    a / (a - 1) ≤ m / (m - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma ratio_nonneg {m : ℝ} (hm : 2 ≤ m) : 0 ≤ m / (m - 1) :=
  div_nonneg (by linarith) (by linarith)

/-- A set of `k` primes has product at least the product of the first `k` primes. -/
theorem prod_nth_prime_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ i ∈ range P.card, Nat.nth Nat.Prime i ≤ ∏ p ∈ P, p := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hn : Nat.nth Nat.Prime s.card ≤ a := nth_prime_card_le s a hlt hP
    rw [card_insert_of_notMem ha, prod_range_succ, prod_insert ha]
    exact (Nat.mul_le_mul (ih hs) hn).trans_eq (mul_comm _ _)

/-- For a set of `k` primes, `∏ p/(p-1)` is at most the same product over the
first `k` primes. -/
theorem prod_ratio_le_nth_prime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ i ∈ range P.card, ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1)) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hn : Nat.nth Nat.Prime s.card ≤ a := nth_prime_card_le s a hlt hP
    have h2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime s.card : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime _).two_le
    have hna : (Nat.nth Nat.Prime s.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hn
    rw [card_insert_of_notMem ha, prod_range_succ, prod_insert ha]
    refine (mul_le_mul (ratio_anti h2 hna) (ih hs) ?_ (ratio_nonneg h2)).trans_eq (mul_comm _ _)
    exact prod_nonneg fun p hp => ratio_nonneg (by exact_mod_cast (hs p hp).two_le)

/-- `q / φ(q)` as a product over the prime factors of `q`. -/
theorem div_totient_eq_prod {q : ℕ} (hq : q ≠ 0) :
    (q : ℝ) / (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors q
  have hsub : ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) =
      ((∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hcast : (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
      (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    simp only [Nat.cast_mul, Nat.cast_prod] at h'
    rw [hsub, Nat.cast_prod]
    exact h'
  have hφ : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
  have hprod : (0 : ℝ) < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    refine prod_pos fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [prod_div_distrib, div_eq_div_iff hφ.ne' hprod.ne']
  linear_combination (-1 : ℝ) * hcast

end Reduction
