module

public import Mathlib

/-! §4, left half of (3): units modulo `q` in an interval. The number of
integers in `[a, a + m)` coprime to `q` differs from `m φ(q)/q` by at most
`S(q) = 2^ω(q)`. Only the lower bound is needed. -/

@[expose] public section

namespace Reduction

open Finset

/-- The number of multiples of `d` in `[a, a + m)` is within `1` of `m / d`. -/
private lemma card_dvd_Ico_bound (a m d : ℕ) (hd : 0 < d) :
    |(((Ico a (a + m)).filter (fun F => d ∣ F)).card : ℝ) - (m : ℝ) / d| ≤ 1 := by
  have h := Nat.Ico_filter_modEq_card a (a + m) hd 0
  have e : (Ico a (a + m)).filter (fun F => d ∣ F) =
      (Ico a (a + m)).filter (fun x => x ≡ 0 [MOD d]) := by
    ext x; simp [Nat.modEq_zero_iff_dvd]
  rw [e]
  set N := ((Ico a (a + m)).filter (fun x => x ≡ 0 [MOD d])).card
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add] at h
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have h1 := Int.le_ceil (((a : ℚ) + m) / d)
  have h2 := Int.ceil_lt_add_one (((a : ℚ) + m) / d)
  have h3 := Int.le_ceil ((a : ℚ) / d)
  have h4 := Int.ceil_lt_add_one ((a : ℚ) / d)
  have hmono : ⌈(a : ℚ) / d⌉ ≤ ⌈((a : ℚ) + m) / d⌉ := by
    apply Int.ceil_mono
    apply div_le_div_of_nonneg_right _ hdq.le
    have : (0 : ℚ) ≤ m := by positivity
    linarith
  rw [max_eq_left (by omega)] at h
  have hsplit : ((a : ℚ) + m) / d = a / d + m / d := add_div _ _ _
  have hq : |(N : ℚ) - (m : ℚ) / d| ≤ 1 := by
    have hN : (N : ℚ) = ((⌈((a : ℚ) + m) / d⌉ - ⌈(a : ℚ) / d⌉ : ℤ) : ℚ) := by
      exact_mod_cast h
    rw [hN, abs_le]
    push_cast
    constructor <;> linarith
  have hcast : ((N : ℝ) - (m : ℝ) / d) = (((N : ℚ) - (m : ℚ) / d : ℚ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  exact_mod_cast hq

/-- Inclusion–exclusion over the prime factors of `q` for the indicator of `gcd(F, q) = 1`. -/
private lemma coprime_indicator (F q : ℕ) (hq : q ≠ 0) :
    (if Nat.Coprime F q then (1 : ℝ) else 0) =
      ∑ S ∈ q.primeFactors.powerset,
        (-1 : ℝ) ^ S.card * (if (∏ p ∈ S, p) ∣ F then 1 else 0) := by
  set T := q.primeFactors.filter (fun p => p ∣ F) with hTdef
  have hfilt : q.primeFactors.powerset.filter (fun S => (∏ p ∈ S, p) ∣ F) = T.powerset := by
    ext S
    simp only [mem_filter, mem_powerset, hTdef, Finset.subset_iff]
    constructor
    · rintro ⟨hS, hd⟩ p hp
      exact ⟨hS hp, (Finset.dvd_prod_of_mem _ hp).trans hd⟩
    · intro h
      refine ⟨fun p hp => (h hp).1, ?_⟩
      exact Finset.prod_primes_dvd F
        (fun p hp => (Nat.prime_of_mem_primeFactors (h hp).1).prime) (fun p hp => (h hp).2)
  have hsum : ∑ S ∈ q.primeFactors.powerset,
        (-1 : ℝ) ^ S.card * (if (∏ p ∈ S, p) ∣ F then 1 else 0)
      = ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, hfilt]
  rw [hsum]
  have hint := Finset.sum_powerset_neg_one_pow_card (x := T)
  have hcast : ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card =
      ((∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hint]
  have hT : T = ∅ ↔ Nat.Coprime F q := by
    constructor
    · intro hT
      by_contra hc
      obtain ⟨p, hp, hpF, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hpT : p ∈ T := by
        rw [hTdef, mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨hp, hpq, hq⟩, hpF⟩
      rw [hT] at hpT
      exact absurd hpT (Finset.notMem_empty p)
    · intro hc
      apply Finset.eq_empty_of_forall_notMem
      intro p hpT
      rw [hTdef, mem_filter, Nat.mem_primeFactors] at hpT
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpT.1.1, hpT.2, hpT.1.2.1⟩ hc
  by_cases hc : Nat.Coprime F q
  · simp [hc, hT.mpr hc]
  · have hT' : ¬ T = ∅ := fun h => hc (hT.mp h)
    simp [hc, hT']

/-- An interval of length `m` contains at least `m φ(q)/q - 2^ω(q)` units modulo `q`. -/
theorem card_coprime_Ico_ge (q a m : ℕ) (hq : 0 < q) :
    (m : ℝ) * (Nat.totient q : ℝ) / q - 2 ^ q.primeFactors.card ≤
      (((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card : ℝ) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hcount : (((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card : ℝ) =
      ∑ S ∈ q.primeFactors.powerset, (-1 : ℝ) ^ S.card *
        (((Ico a (a + m)).filter (fun F => (∏ p ∈ S, p) ∣ F)).card : ℝ) := by
    rw [Finset.natCast_card_filter]
    simp_rw [coprime_indicator _ _ hq0]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, Finset.natCast_card_filter]
  have htot : (Nat.totient q : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors q
    have h' : ((Nat.totient q : ℚ) : ℝ) =
        (((q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by rw [h]
    push_cast at h'
    exact h'
  have hmain : (m : ℝ) * (Nat.totient q : ℝ) / q =
      ∑ S ∈ q.primeFactors.powerset,
        (-1 : ℝ) ^ S.card * ((m : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) := by
    rw [htot]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    have h1 : (m : ℝ) * (q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) / q =
        m * ∏ p ∈ q.primeFactors, (1 + (-(p : ℝ)⁻¹)) := by
      rw [mul_left_comm, mul_div_cancel_left₀ _ hqR]
      simp only [sub_eq_add_neg]
    rw [h1, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_neg, Finset.prod_inv_distrib, Nat.cast_prod]
    ring
  rw [hcount, hmain]
  have hcard : (2 : ℝ) ^ q.primeFactors.card = ∑ S ∈ q.primeFactors.powerset, (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_powerset]; simp
  rw [hcard, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S hS => ?_
  have hd : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp)).pos
  have hb := card_dvd_Ico_bound a m (∏ p ∈ S, p) hd
  rw [abs_le] at hb
  obtain ⟨hb1, hb2⟩ := hb
  rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h] <;> linarith

end Reduction
