module

public import Reduction.Third.Discrepancy
public import Reduction.Bounded
public import Reduction.Large.Defs

@[expose] public section

/-! Even moduli use the original discrepancy bound. Odd moduli have
φ(2q) = φ(q), with one extra prime at 2. -/
namespace Reduction.Third
open Finset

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

private lemma prod_range_22 :
    ∏ i ∈ range 22, Nat.nth Nat.Prime i = 3217644767340672907899084554130 := by
  simp [Finset.prod_range_succ, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15, np16,
    np17, np18, np19, np20, np21]

private lemma ratio_bound {q : ℕ} (hq0 : q ≠ 0) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤
      ∏ i ∈ range q.primeFactors.card,
        ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1)) :=
  (div_totient_eq_prod hq0).trans_le
    (prod_ratio_le_nth_prime _ (fun _ hp => Nat.prime_of_mem_primeFactors hp))

theorem bounded_factors {q : ℕ} (hq0 : q ≠ 0) (hq : q < 2 ^ 101) :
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
  have h6 : q < 2535301200456458802993406410752 := lt_of_lt_of_eq hq (by norm_num)
  omega

private lemma odd_bound (k : ℕ) (hk : k ≤ 21) (x y : ℝ) (hy : 0 < y)
    (hA : x / y ≤ ∏ i ∈ range k, ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1)))
    (hL : ∏ i ∈ range k, (Nat.nth Nat.Prime i : ℝ) ≤ x)
    (h1 : 582 ≤ x) :
    x / 128 < 643 / 10000 * y - 2 ^ k / 4 := by
  rw [div_le_iff₀ hy] at hA
  interval_cases k <;>
    norm_num [Finset.prod_range_succ, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14,
      np15, np16, np17, np18, np19, np20] at hA hL ⊢ <;>
    linarith

theorem odd_totient {q : ℕ} (ho : ¬2 ∣ q) : (2*q).totient = q.totient := by
  have hp : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  rw [Nat.totient_mul hp]
  norm_num

private theorem odd_band {q : ℕ} (h1 : 291 ≤ q) (hu : q < 2^100) (ho : ¬2 ∣ q) :
    (q : ℝ) / 64 < 643/10000 * (Nat.totient q : ℝ) - 2 ^ q.primeFactors.card/2 := by
  have hq : 0 < q := by omega
  have ht : 0 < 2*q := by omega
  have hφ : (0:ℝ) < Nat.totient (2*q) := by exact_mod_cast Nat.totient_pos.mpr ht
  have hL : (∏ i ∈ range (2*q).primeFactors.card, (Nat.nth Nat.Prime i : ℝ)) ≤
      ((2*q : ℕ) : ℝ) := by
    have hPp : ∀ p ∈ (2*q).primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
    have := (prod_nth_prime_le _ hPp).trans (Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd _))
    exact_mod_cast this
  have hcard : (2*q).primeFactors.card = q.primeFactors.card+1 := by
    have h2 : 2 ∉ q.primeFactors := fun h => ho (Nat.dvd_of_mem_primeFactors h)
    rw [Nat.primeFactors_mul (by decide) hq.ne', Nat.prime_two.primeFactors,
      Finset.singleton_union, Finset.card_insert_of_notMem h2]
  have hh := odd_bound _ (bounded_factors ht.ne' (by omega)) _ _ hφ
    (ratio_bound ht.ne') hL (by exact_mod_cast (show 582 ≤ 2*q by omega))
  rw [odd_totient ho, hcard, pow_succ] at hh
  push_cast at hh
  linarith

theorem boundedPass {q : ℕ} (h1 : 86 ≤ q) (hu : q < 2^100) :
    Pass q (643/10000) (if 2 ∣ q then 1/128 else 1/64) := by
  have hq : 0 < q := by omega
  split
  · unfold Pass
    rw [← div_eq_mul_one_div]
    by_cases hs : (86 ≤ q ∧ q < 1163) ∨ q = 2310 ∨ q = 2730
    · exact disc_small hs
    · exact ⟨2^q.primeFactors.card, fun a m => card_coprime_Ico_ge q a m hq,
        band (by omega) hu (by omega) (by omega)⟩
  · rename_i ho
    by_cases hs : q < 291
    · exact oddDisc h1 hs ho
    · unfold Pass
      rw [← div_eq_mul_one_div]
      exact ⟨2^q.primeFactors.card, fun a m => card_coprime_Ico_ge q a m hq,
        odd_band (by omega) hu ho⟩

end Reduction.Third
