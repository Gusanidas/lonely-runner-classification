module

public import Reduction.Large.Direct
public import Reduction.Large.Arith

/-! §5: a regular hole has a small partner, and every hole has `d ≤ 33 r A(q)`. -/

@[expose] public section

namespace Reduction

open Finset

theorem exists_leastPartner {N : ℕ} {V : Finset ℕ} {d : ℕ}
    (h : ∃ k, 2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V) : ∃ k, LeastPartner N V d k := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2, ?_⟩
  intro j hj2 hjk hjV
  refine Nat.find_min h hjk ⟨hj2, ?_, hjV⟩
  have h1 : 2 * Nat.find h * d < N := (Nat.find_spec h).2.1
  have h2 : 2 * j * d ≤ 2 * Nat.find h * d :=
    Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hjk.le)
  exact lt_of_le_of_lt h2 h1

/-! Real-arithmetic cores. Here `φ = φ(q)`, `S = 2^ω(q)`, `r` the number of insertions. -/

/-- Regular, case `3q ≤ N`: `N φ ≤ 12 r q ≤ 96 r φ` contradicts `256 r ≤ N`. -/
private lemma holes_regular_aux1 {N φ q r : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hq8 : q ≤ 8 * φ)
    (few : 256 * r ≤ N) (h : N * φ ≤ 12 * r * q) : False := by
  have h1 : 256 * r * φ ≤ N * φ := mul_le_mul_of_nonneg_right few hφ.le
  have h2 : r * q ≤ r * (8 * φ) := mul_le_mul_of_nonneg_left hq8 hr.le
  have h3 : 0 < r * φ := mul_pos hr hφ
  nlinarith [h1, h2, h3]

/-- Regular, case `N < 3q`. -/
private lemma holes_regular_aux2 {N φ q r S : ℝ} (hq : 0 < q) (hN : 0 < N) (hq8 : q ≤ 8 * φ)
    (few : 256 * r ≤ N) (hS : 3355443200000 * S ≤ r) (h3 : N < 3 * q)
    (h : 643 / 10000 * φ - S / 2 ≤ 2 * r * q / N) : False := by
  have h1 : 2 * r * q / N ≤ q / 128 := by
    rw [div_le_div_iff₀ hN (by norm_num)]
    have h2 : q * (256 * r) ≤ q * N := mul_le_mul_of_nonneg_left few hq.le
    nlinarith [h2]
  linarith

/-- Paired hole: `0.193 d φ / q ≤ 2 r + S / 2`. -/
private lemma holes_deficit_paired {N φ q r S d k : ℝ} (hφ : 0 < φ) (hq : 0 < q) (hN : 0 < N)
    (hd : 0 < d) (hr : 0 < r) (hqN : q ≤ N) (hk : 2 ≤ k) (hS : 3355443200000 * S ≤ r)
    (h : φ / q * ((3465 / 10000 * k - 1 / 2) * d) - S / 2 ≤ 2 * r * q / N) :
    d * φ ≤ 33 * r * q := by
  have h1 : 2 * r * q / N ≤ 2 * r := by
    rw [div_le_iff₀ hN]
    have h0 : r * q ≤ r * N := mul_le_mul_of_nonneg_left hqN hr.le
    nlinarith [h0]
  have h2 : φ / q * (193 / 1000 * d) ≤ φ / q * ((3465 / 10000 * k - 1 / 2) * d) := by
    apply mul_le_mul_of_nonneg_left _ (div_pos hφ hq).le
    have h0 : 2 * d ≤ k * d := mul_le_mul_of_nonneg_right hk hd.le
    nlinarith [h0]
  have h3 : φ / q * (193 / 1000 * d) ≤ 5 / 2 * r := by linarith
  have h4 : φ / q * (193 / 1000 * d) = (193 / 1000 * (d * φ)) / q := by ring
  rw [h4, div_le_iff₀ hq] at h3
  have h5 : 0 < r * q := mul_pos hr hq
  nlinarith [h3, h5]

/-- Unpaired hole, case `3q ≤ N`. -/
private lemma holes_deficit_unpaired1 {N φ q r d : ℝ} (hφ : 0 < φ) (hq : 0 < q) (hr : 0 < r)
    (hdN : d ≤ N) (h : N * φ ≤ 12 * r * q) : d * φ ≤ 33 * r * q := by
  have h1 : d * φ ≤ N * φ := mul_le_mul_of_nonneg_right hdN hφ.le
  have h2 : 0 < r * q := mul_pos hr hq
  nlinarith [h1, h2]

/-- Unpaired hole, case `N < 3q`. -/
private lemma holes_deficit_unpaired2 {N φ q r S d : ℝ} (hφ : 0 < φ) (hq : 0 < q) (hN : 0 < N)
    (hr : 0 < r) (hS0 : 0 ≤ S) (hdN : d ≤ N) (hS : 3355443200000 * S ≤ r) (h3 : N < 3 * q)
    (h : 643 / 10000 * φ - S / 2 ≤ 2 * r * q / N) : d * φ ≤ 33 * r * q := by
  rw [le_div_iff₀ hN] at h
  have h1 : S * N ≤ S * (3 * q) := mul_le_mul_of_nonneg_left h3.le hS0
  have h2 : 3355443200000 * S * q ≤ r * q := mul_le_mul_of_nonneg_right hS hq.le
  have h4 : d * φ ≤ N * φ := mul_le_mul_of_nonneg_right hdN hφ.le
  have h5 : 0 < r * q := mul_pos hr hq
  have h6 : 0 ≤ S * q := mul_nonneg hS0 hq.le
  nlinarith [h, h1, h2, h4, h5, h6]

/-- The cast of `err_small`: `2^25 · 10^5 · 2^ω(q) ≤ r` over the reals. -/
private lemma holes_err_cast {q r : ℕ} (herr : 2 ^ 25 * 10 ^ 5 * 2 ^ q.primeFactors.card ≤ r) :
    3355443200000 * (2 : ℝ) ^ q.primeFactors.card ≤ (r : ℝ) := by
  have e : (3355443200000 : ℝ) = 2 ^ 25 * 10 ^ 5 := by norm_num
  rw [e]
  exact_mod_cast herr

/-- §5, "A regular hole has a small partner". -/
theorem regular_paired {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (few : 256 * (insertions N V).card ≤ N) (hN : 2 ^ 100 < N) (ns : ¬ Strict N V)
    (dense : N < 100 * (Nat.log 2 N + 1) * (insertions N V).card)
    {d : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V) (hreg : Regular (N - d)) :
    ∃ k, LeastPartner N V d k := by
  apply exists_leastPartner
  by_contra hcon
  have hno : ∀ k, 2 ≤ k → 2 * k * d < N → k * (N - d) ∉ V :=
    fun k hk2 hkd hkV => hcon ⟨k, hk2, hkd, hkV⟩
  have hq : 0 < N - d := Nat.sub_pos_of_lt hdN
  have hqN : N - d < N := Nat.sub_lt (lt_trans hd hdN) hd
  have herr := err_small (r := (insertions N V).card) hN hq hqN dense
  have hφ : (0 : ℝ) < (Nat.totient (N - d) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < ((N - d : ℕ) : ℝ) := by exact_mod_cast hq
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_trans hd hdN
  have hS0 : (0 : ℝ) < (2 : ℝ) ^ (N - d).primeFactors.card := by positivity
  have hS : 3355443200000 * (2 : ℝ) ^ (N - d).primeFactors.card
      ≤ ((insertions N V).card : ℝ) := holes_err_cast herr
  have hr : (0 : ℝ) < ((insertions N V).card : ℝ) := by linarith
  have hfew : 256 * ((insertions N V).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast few
  have hq8 : ((N - d : ℕ) : ℝ) ≤ 8 * (Nat.totient (N - d) : ℝ) := by
    have h8 := hreg.1
    rw [ratioA, div_le_iff₀ hφ] at h8
    exact h8
  rcases unpaired_bound V pos ns hd hdN hole hno with ⟨_, h⟩ | ⟨h3, h⟩
  · exact holes_regular_aux1 hφ hr hq8 hfew h
  · have h3R : (N : ℝ) < 3 * ((N - d : ℕ) : ℝ) := by exact_mod_cast h3
    exact holes_regular_aux2 hqR hNR hq8 hfew hS h3R h

/-- §5, "In particular `d ≤ 33 r A(q)`. This last bound also holds for every
unpaired hole." -/
theorem hole_deficit_le {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (hN : 2 ^ 100 < N) (ns : ¬ Strict N V)
    (dense : N < 100 * (Nat.log 2 N + 1) * (insertions N V).card)
    {d : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V) :
    (d : ℝ) ≤ 33 * ((insertions N V).card : ℝ) * ratioA (N - d) := by
  have hq : 0 < N - d := Nat.sub_pos_of_lt hdN
  have hqN : N - d < N := Nat.sub_lt (lt_trans hd hdN) hd
  have herr := err_small (r := (insertions N V).card) hN hq hqN dense
  have hφ : (0 : ℝ) < (Nat.totient (N - d) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < ((N - d : ℕ) : ℝ) := by exact_mod_cast hq
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_trans hd hdN
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdNR : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN.le
  have hqNR : ((N - d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN.le
  have hS0 : (0 : ℝ) < (2 : ℝ) ^ (N - d).primeFactors.card := by positivity
  have hS : 3355443200000 * (2 : ℝ) ^ (N - d).primeFactors.card
      ≤ ((insertions N V).card : ℝ) := holes_err_cast herr
  have hr : (0 : ℝ) < ((insertions N V).card : ℝ) := by linarith
  suffices hmain : (d : ℝ) * (Nat.totient (N - d) : ℝ)
      ≤ 33 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) by
    rw [ratioA, ← mul_div_assoc, le_div_iff₀ hφ]
    exact hmain
  by_cases hp : ∃ k, 2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V
  · obtain ⟨k, hk⟩ := exists_leastPartner hp
    have hb := paired_bound V pos ns hd hdN hole hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    exact holes_deficit_paired hφ hqR hNR hdR hr hqNR hk2 hS hb
  · have hno : ∀ k, 2 ≤ k → 2 * k * d < N → k * (N - d) ∉ V :=
      fun k hk2 hkd hkV => hp ⟨k, hk2, hkd, hkV⟩
    rcases unpaired_bound V pos ns hd hdN hole hno with ⟨_, h⟩ | ⟨h3, h⟩
    · exact holes_deficit_unpaired1 hφ hqR hr hdNR h
    · have h3R : (N : ℝ) < 3 * ((N - d : ℕ) : ℝ) := by exact_mod_cast h3
      exact holes_deficit_unpaired2 hφ hqR hNR hr hS0.le hdNR hS h3R h

end Reduction
