module

public import Reduction.Primes

/-! §4, the range `N ≤ 2^100`: the analytic test with error `S(q)/2 = 2^(ω(q)-1)`.

Write `k = ω(q)`. By `Reduction.Primes`, `q` is at least the product of the
first `k` primes and `q/φ(q)` is at most `∏ p/(p-1)` over them. For each
`k ≤ 21` this gives the inequality of `band` once `q` is large enough for that
`k`. The excluded moduli are handled by the computed discrepancy in
`Reduction.Disc`. -/

@[expose] public section

namespace Reduction

open Finset

/-! ### The primes `p_5, …, p_21` (the first five are in Mathlib) -/

private lemma nth_eq_of_count {i p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  rw [← hc]; exact Nat.nth_count hp

private lemma np5 : Nat.nth Nat.Prime 5 = 13 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np6 : Nat.nth Nat.Prime 6 = 17 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np7 : Nat.nth Nat.Prime 7 = 19 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np8 : Nat.nth Nat.Prime 8 = 23 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np9 : Nat.nth Nat.Prime 9 = 29 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np10 : Nat.nth Nat.Prime 10 = 31 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np11 : Nat.nth Nat.Prime 11 = 37 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np12 : Nat.nth Nat.Prime 12 = 41 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np13 : Nat.nth Nat.Prime 13 = 43 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np14 : Nat.nth Nat.Prime 14 = 47 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np15 : Nat.nth Nat.Prime 15 = 53 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np16 : Nat.nth Nat.Prime 16 = 59 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np17 : Nat.nth Nat.Prime 17 = 61 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np18 : Nat.nth Nat.Prime 18 = 67 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np19 : Nat.nth Nat.Prime 19 = 71 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np20 : Nat.nth Nat.Prime 20 = 73 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np21 : Nat.nth Nat.Prime 21 = 79 := nth_eq_of_count (by norm_num) (by decide +kernel)

/-- The first 22 primes. -/
theorem nth_prime_table : (List.range 22).map (Nat.nth Nat.Prime) =
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] := by
  rw [show List.range 22 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21] by decide]
  simp only [List.map_cons, List.map_nil, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
    np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15, np16, np17, np18, np19, np20, np21]

private lemma prod_range_four : ∏ i ∈ range 4, Nat.nth Nat.Prime i = 210 := by
  simp [Finset.prod_range_succ]

private lemma prod_range_22 :
    ∏ i ∈ range 22, Nat.nth Nat.Prime i = 3217644767340672907899084554130 := by
  simp [Finset.prod_range_succ, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15, np16,
    np17, np18, np19, np20, np21]

/-- `∏_{i<k} p_i/(p_i-1)` is monotone in `k`. -/
private lemma prod_ratio_mono {m n : ℕ} (h : m ≤ n) :
    ∏ i ∈ range m, ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1)) ≤
      ∏ i ∈ range n, ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1)) := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    rw [Finset.prod_range_succ]
    have h2 : ∀ j, (2 : ℝ) ≤ Nat.nth Nat.Prime j := fun j => by
      exact_mod_cast (Nat.prime_nth_prime j).two_le
    have hr : 1 ≤ (Nat.nth Nat.Prime n : ℝ) / ((Nat.nth Nat.Prime n : ℝ) - 1) := by
      have := h2 n
      rw [le_div_iff₀ (by linarith)]; linarith
    have hpos : 0 ≤ ∏ i ∈ range n, ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1)) :=
      Finset.prod_nonneg (fun i _ => by
        have := h2 i
        apply div_nonneg <;> linarith)
    exact ih.trans (le_mul_of_one_le_right hpos hr)

/-- `q/φ(q)` is at most the product of `p/(p-1)` over the first `ω(q)` primes. -/
private lemma ratio_bound {q : ℕ} (hq0 : q ≠ 0) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤
      ∏ i ∈ range q.primeFactors.card,
        ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1)) :=
  (div_totient_eq_prod hq0).trans_le
    (prod_ratio_le_nth_prime _ (fun _ hp => Nat.prime_of_mem_primeFactors hp))

private lemma prod_ratio_21 :
    ∏ i ∈ range 21, ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1)) < 8 := by
  norm_num [Finset.prod_range_succ, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15,
    np16, np17, np18, np19, np20]

/-- Below `2^100` there are at most 21 distinct prime factors. -/
theorem card_primeFactors_le {q : ℕ} (hq0 : q ≠ 0) (hq : q < 2 ^ 100) :
    q.primeFactors.card ≤ 21 := by
  by_contra h
  have h1 := prod_nth_prime_le q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have h2 : ∏ p ∈ q.primeFactors, p ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) (Nat.prod_primeFactors_dvd q)
  have h3 : (∏ i ∈ range 22, Nat.nth Nat.Prime i) *
      (∏ i ∈ Ico 22 q.primeFactors.card, Nat.nth Nat.Prime i) =
      ∏ i ∈ range q.primeFactors.card, Nat.nth Nat.Prime i :=
    Finset.prod_range_mul_prod_Ico _ (by omega)
  have h4 : 0 < ∏ i ∈ Ico 22 q.primeFactors.card, Nat.nth Nat.Prime i :=
    Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
  rw [prod_range_22] at h3
  have h5 : 3217644767340672907899084554130 ≤
      ∏ i ∈ range q.primeFactors.card, Nat.nth Nat.Prime i := by
    rw [← h3]; exact Nat.le_mul_of_pos_right _ h4
  have h6 : q < 1267650600228229401496703205376 := lt_of_lt_of_eq hq (by norm_num)
  omega

/-- `A(q) = q/φ(q) < 8` below `2^100`. -/
theorem lt_eight_mul_totient {q : ℕ} (hq0 : q ≠ 0) (hq : q < 2 ^ 100) :
    (q : ℝ) < 8 * (Nat.totient q : ℝ) := by
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
  have h := lt_of_le_of_lt ((ratio_bound hq0).trans (prod_ratio_mono (card_primeFactors_le hq0 hq)))
    prod_ratio_21
  rw [div_lt_iff₀ hφ] at h
  linarith

/-- Five distinct prime factors and `q < 3000` force `q = 2·3·5·7·11` or `2·3·5·7·13`. -/
theorem eq_of_card_primeFactors_eq_five {q : ℕ} (hq0 : q ≠ 0) (h5 : q.primeFactors.card = 5)
    (hq : q < 3000) : q = 2310 ∨ q = 2730 := by
  have hPp : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdvd : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
  have hle : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdvd
  have hsub : q.primeFactors ⊆ {2, 3, 5, 7, 11, 13} := by
    intro p hp
    have hcard : (q.primeFactors.erase p).card = 4 := by
      rw [Finset.card_erase_of_mem hp, h5]
    have h1 := prod_nth_prime_le (q.primeFactors.erase p)
      (fun x hx => hPp x (Finset.mem_of_mem_erase hx))
    rw [hcard, prod_range_four] at h1
    have h2 : p * ∏ x ∈ q.primeFactors.erase p, x = ∏ x ∈ q.primeFactors, x :=
      Finset.mul_prod_erase _ (fun x => x) hp
    have hp14 : p ≤ 14 := by
      by_contra hc
      have hc' : 15 ≤ p := by omega
      have := Nat.mul_le_mul hc' h1
      linarith
    have hpp := hPp p hp
    interval_cases p <;> first | (simp; done) | (norm_num at hpp)
  have hP5 : q.primeFactors ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).powersetCard 5 :=
    Finset.mem_powersetCard.mpr ⟨hsub, h5⟩
  have key : ∀ S ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).powersetCard 5,
      ∏ p ∈ S, p < 3000 → ∏ p ∈ S, p = 2310 ∨ ∏ p ∈ S, p = 2730 := by
    decide +kernel
  have hlt : ∏ p ∈ q.primeFactors, p < 3000 := by omega
  obtain ⟨c, hc⟩ := hdvd
  rcases key _ hP5 hlt with h | h <;> rw [h] at hc <;> omega

/-- The case analysis on `k = ω(q) ≤ 21` behind `band`, with `x = q` and `y = φ(q)`. -/
private lemma band_aux (k : ℕ) (hk : k ≤ 21) (x y : ℝ) (hy : 0 < y)
    (hA : x / y ≤ ∏ i ∈ range k, ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1)))
    (hL : ∏ i ∈ range k, (Nat.nth Nat.Prime i : ℝ) ≤ x)
    (h1 : 1163 ≤ x) (h5 : k = 5 → 3000 ≤ x) :
    x / 128 < 643 / 10000 * y - 2 ^ k / 2 := by
  rw [div_le_iff₀ hy] at hA
  interval_cases k <;>
    norm_num [Finset.prod_range_succ, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14,
      np15, np16, np17, np18, np19, np20] at hA hL ⊢ <;>
    first | linarith | linarith [h5 rfl]

/-- The missing-partner test of §4 with error `2^ω(q)/2`, outside the computed range. -/
theorem band {q : ℕ} (h1 : 1163 ≤ q) (hq : q < 2 ^ 100) (h2 : q ≠ 2310) (h3 : q ≠ 2730) :
    (q : ℝ) / 128 < 643 / 10000 * (Nat.totient q : ℝ) - 2 ^ q.primeFactors.card / 2 := by
  have hq0 : q ≠ 0 := by omega
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hP : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hL : ∏ i ∈ range q.primeFactors.card, (Nat.nth Nat.Prime i : ℝ) ≤ q := by
    have := (prod_nth_prime_le _ hP).trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))
    exact_mod_cast this
  have h5 : q.primeFactors.card = 5 → (3000 : ℝ) ≤ q := by
    intro h
    by_contra hc
    have : q < 3000 := by exact_mod_cast (not_le.mp hc)
    rcases eq_of_card_primeFactors_eq_five hq0 h this with h' | h' <;> contradiction
  exact band_aux _ (card_primeFactors_le hq0 hq) _ _ hφ (ratio_bound hq0) hL
    (by exact_mod_cast h1) h5

end Reduction
