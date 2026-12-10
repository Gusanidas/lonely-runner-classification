module

public import Reduction.Large.Direct
public import Reduction.Large.Arith

/-! §5, first paragraph: if `r ≤ N / (100 (1 + s))` the missing-partner test of §4
works with `A(q) ≤ 1 + s` and `2^ω(q) ≤ 64 N^{1/4}`. -/

@[expose] public section

namespace Reduction

/-- Case `3q ≤ N`: `100 L r φ ≤ N φ ≤ 12 r q ≤ 12 r L φ` is impossible. -/
private lemma sparse_aux1 {N φ q r L : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hL : 0 < L)
    (hqL : q ≤ L * φ) (sparse : 100 * L * r ≤ N) (h : N * φ ≤ 12 * r * q) : False := by
  have h1 : 100 * L * r * φ ≤ N * φ := mul_le_mul_of_nonneg_right sparse hφ.le
  have h2 : r * q ≤ r * (L * φ) := mul_le_mul_of_nonneg_left hqL hr.le
  have h3 : 0 < L * r * φ := mul_pos (mul_pos hL hr) hφ
  nlinarith [h1, h2, h3]

/-- Case `N < 3q`, real part: `0.0443 φ ≤ S / 2`, so `φ ≤ 12 S` (and `S > 0`). -/
private lemma sparse_aux2 {N φ q r L S : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hN : 0 < N)
    (hqL : q ≤ L * φ) (sparse : 100 * L * r ≤ N)
    (h : 643 / 10000 * φ - S / 2 ≤ 2 * r * q / N) : φ ≤ 12 * S := by
  have h1 : 2 * r * q / N ≤ φ / 50 := by
    rw [div_le_div_iff₀ hN (by norm_num)]
    have h2 : 100 * L * r * φ ≤ N * φ := mul_le_mul_of_nonneg_right sparse hφ.le
    have h3 : r * q ≤ r * (L * φ) := mul_le_mul_of_nonneg_left hqL hr.le
    nlinarith [h2, h3]
  linarith

/-- Case `N < 3q`, integer part: `q ≤ 12 L S` with `L^12 ≤ N < 3q` and `S^4 ≤ 2^24 q`
forces `q^8 ≤ 3 · 12^12 · 2^72 < 2^120`, while `q > 2^98`. -/
private lemma sparse_nat {N q L S : ℕ} (hN : 2 ^ 100 < N) (h3 : N < 3 * q)
    (hqLS : q ≤ 12 * L * S) (hL : L ^ 12 ≤ N) (hS : S ^ 4 ≤ 2 ^ 24 * q) : False := by
  have hq15 : 2 ^ 15 ≤ q := by
    norm_num at hN ⊢
    omega
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq15
  have h1 : q ^ 12 ≤ (12 * L * S) ^ 12 := Nat.pow_le_pow_left hqLS 12
  have h2 : (12 * L * S) ^ 12 = 12 ^ 12 * L ^ 12 * (S ^ 4) ^ 3 := by ring
  have h3' : (S ^ 4) ^ 3 ≤ (2 ^ 24 * q) ^ 3 := Nat.pow_le_pow_left hS 3
  have h4 : 12 ^ 12 * L ^ 12 * (S ^ 4) ^ 3 ≤ 12 ^ 12 * N * (2 ^ 24 * q) ^ 3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) h3'
  have h5 : 12 ^ 12 * N * (2 ^ 24 * q) ^ 3 ≤ 12 ^ 12 * (3 * q) * (2 ^ 24 * q) ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3.le)
  have h6 : 12 ^ 12 * (3 * q) * (2 ^ 24 * q) ^ 3 = (3 * 12 ^ 12 * 2 ^ 72) * q ^ 4 := by ring
  have h7 : q ^ 8 * q ^ 4 = q ^ 12 := by ring
  have hq4 : 0 < q ^ 4 := pow_pos hq0 4
  have h8 : q ^ 8 ≤ 3 * 12 ^ 12 * 2 ^ 72 := by
    have h9 : q ^ 8 * q ^ 4 ≤ (3 * 12 ^ 12 * 2 ^ 72) * q ^ 4 := by
      calc q ^ 8 * q ^ 4 = q ^ 12 := h7
        _ ≤ (12 * L * S) ^ 12 := h1
        _ = 12 ^ 12 * L ^ 12 * (S ^ 4) ^ 3 := h2
        _ ≤ 12 ^ 12 * N * (2 ^ 24 * q) ^ 3 := h4
        _ ≤ 12 ^ 12 * (3 * q) * (2 ^ 24 * q) ^ 3 := h5
        _ = (3 * 12 ^ 12 * 2 ^ 72) * q ^ 4 := h6
    exact Nat.le_of_mul_le_mul_right h9 hq4
  have h10 : (2 ^ 15) ^ 8 ≤ q ^ 8 := Nat.pow_le_pow_left hq15 8
  have h11 : 3 * 12 ^ 12 * 2 ^ 72 < (2 ^ 15) ^ 8 := by norm_num
  exact absurd (lt_of_le_of_lt (le_trans h10 h8) h11) (lt_irrefl _)

theorem small_partner_sparse {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (hN : 2 ^ 100 < N) (hr : 0 < (insertions N V).card)
    (sparse : 100 * (Nat.log 2 N + 1) * (insertions N V).card ≤ N)
    (ns : ¬ Strict N V) {d : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V) :
    ∃ k, 2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V := by
  by_contra hcon
  have hno : ∀ k, 2 ≤ k → 2 * k * d < N → k * (N - d) ∉ V :=
    fun k hk2 hkd hkV => hcon ⟨k, hk2, hkd, hkV⟩
  have hq : 0 < N - d := Nat.sub_pos_of_lt hdN
  have hqN : N - d < N := Nat.sub_lt (lt_trans hd hdN) hd
  have hφ : (0 : ℝ) < (Nat.totient (N - d) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_trans hd hdN
  have hrR : (0 : ℝ) < ((insertions N V).card : ℝ) := by exact_mod_cast hr
  have hLR : (0 : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (Nat.log 2 N)
  have hsparse : 100 * ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((insertions N V).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast sparse
  have hqL : ((N - d : ℕ) : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * (Nat.totient (N - d) : ℝ) := by
    have hA := ratioA_le_log hq hqN
    rw [ratioA, div_le_iff₀ hφ] at hA
    exact hA
  rcases unpaired_bound V pos ns hd hdN hole hno with ⟨_, h⟩ | ⟨h3, h⟩
  · exact sparse_aux1 hφ hrR hLR hqL hsparse h
  · have hφS : (Nat.totient (N - d) : ℝ) ≤ 12 * (2 : ℝ) ^ (N - d).primeFactors.card :=
      sparse_aux2 hφ hrR hNR hqL hsparse h
    have hφSn : Nat.totient (N - d) ≤ 12 * 2 ^ (N - d).primeFactors.card := by
      exact_mod_cast hφS
    have hqLn : N - d ≤ (Nat.log 2 N + 1) * Nat.totient (N - d) := by
      exact_mod_cast hqL
    have hqLS : N - d ≤ 12 * (Nat.log 2 N + 1) * 2 ^ (N - d).primeFactors.card := by
      calc N - d ≤ (Nat.log 2 N + 1) * Nat.totient (N - d) := hqLn
        _ ≤ (Nat.log 2 N + 1) * (12 * 2 ^ (N - d).primeFactors.card) :=
            Nat.mul_le_mul_left _ hφSn
        _ = 12 * (Nat.log 2 N + 1) * 2 ^ (N - d).primeFactors.card := by ring
    exact sparse_nat hN h3 hqLS (log_pow_le hN) (two_pow_card_pow_four_le hq)

end Reduction
