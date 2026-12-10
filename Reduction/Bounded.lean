module

public import Reduction.Partner
public import Reduction.Band
public import Reduction.UnitCount
public import Reduction.Abel
public import Reduction.WeightSum
public import Reduction.Disc

/-! §4: `small_partner` for `N ≤ 2^100`.

Suppose the hole `q = N - d` has no small partner and take `Y = max(N/2, 2d)`.
Then `weighted_units_le` bounds the weighted unit sum by `2rq/N ≤ q/128`. Since
the hole forces an insertion, `N ≥ 256`.

* If `3q ≤ N`, all weights are at least `1/6` and `[d, N)` is a full period, so
  the sum is at least `φ(q)/6 > q/48`.
* Otherwise `q ≥ 86`. Abel summation against an interval-count error `D` gives
  at least `0.0643 φ(q) - D/2`, which exceeds `q/128` with `D` from
  `Reduction.Disc` for the computed moduli and `D = 2^ω(q)` from `band` for the rest.

The split differs from the paper (`q ≤ N/4`, then a finite check of 81,993
pairs) but uses the same inequality (3). -/

@[expose] public section

namespace Reduction

open Finset

/-- `[d, N)` is one full period modulo the hole `N - d`. -/
private lemma units_card {N d : ℕ} (hdN : d < N) :
    (units N d).card = Nat.totient (N - d) := by
  have h := Nat.filter_coprime_Ico_eq_totient (N - d) d
  rw [show d + (N - d) = N by omega] at h
  rw [← h]
  unfold units
  congr 1
  exact Finset.filter_congr fun x _ => Nat.coprime_comm

/-- The hole forces an insertion. -/
private lemma one_le_insertions {N : ℕ} (V : Finset ℕ)
    (pos : ∀ v ∈ V, 0 < v) (hcard : V.card = N - 1) {d : ℕ} (hd : 0 < d) (hdN : d < N)
    (hole : N - d ∉ V) : 1 ≤ (insertions N V).card := by
  have hsub : V.filter (· < N) ⊆ ((range N).erase 0).erase (N - d) := by
    intro v hv
    rw [mem_filter] at hv
    rw [mem_erase, mem_erase, mem_range]
    exact ⟨fun h => hole (by rw [← h]; exact hv.1), (pos v hv.1).ne', hv.2⟩
  have hc : (((range N).erase 0).erase (N - d)).card = N - 2 := by
    rw [card_erase_of_mem, card_erase_of_mem (mem_range.mpr (show 0 < N by omega)), card_range]
    · omega
    · rw [mem_erase, mem_range]
      exact ⟨by omega, by omega⟩
  have hV : V ⊆ V.filter (· < N) ∪ insertions N V := by
    intro v hv
    rcases lt_or_ge v N with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hv, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv, h⟩)
  have h1 := card_le_card hV
  have h2 := card_union_le (V.filter (· < N)) (insertions N V)
  have h3 := card_le_card hsub
  omega

/-- With `256 r ≤ N ≤ 2^100`, a non-strict edit of the baseline has a small partner
at every hole. -/
theorem small_partner_bounded {N : ℕ} (V : Finset ℕ)
    (pos : ∀ v ∈ V, 0 < v) (card : V.card = N - 1)
    (few : 256 * (insertions N V).card ≤ N) (hN : N ≤ 2 ^ 100)
    (ns : ¬ Strict N V) {d : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V) :
    ∃ k, 2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V := by
  by_contra hno
  push Not at hno
  have hr := one_le_insertions V pos card hd hdN hole
  have h256 : 256 ≤ N := by omega
  have hq0 : 0 < N - d := by omega
  have hqN : N - d < 2 ^ 100 := lt_of_lt_of_le (by omega) hN
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = max ((N : ℝ) / 2) (2 * d) := ⟨_, rfl⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqR : (0 : ℝ) < ((N - d : ℕ) : ℝ) := Nat.cast_pos.mpr hq0
  have hqne : ((N - d : ℕ) : ℝ) ≠ 0 := hqR.ne'
  have h2dY : 2 * (d : ℝ) ≤ Y := by rw [hYdef]; exact le_max_right _ _
  have hY0 : 0 ≤ Y := by linarith
  -- a baseline multiple of the hole forces `Y = 2d`
  have low : (∃ v ∈ V, v < N ∧ (N - d) ∣ v) → Y = 2 * d := by
    rintro ⟨v, hv, hvN, m, rfl⟩
    have hm2 : 2 ≤ m := by
      by_contra hm
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · have h0 := pos _ hv
        rw [mul_zero] at h0
        exact lt_irrefl 0 h0
      · rw [mul_one] at hv
        exact hole hv
    have h2 : (N - d) * 2 ≤ (N - d) * m := Nat.mul_le_mul (le_refl _) hm2
    have h4 : (N - d) * 2 < N := lt_of_le_of_lt h2 hvN
    have hN2 : N < 2 * d := by omega
    have hN2R : (N : ℝ) < 2 * d := by exact_mod_cast hN2
    rw [hYdef]
    exact max_eq_right (by linarith)
  -- without a small partner every inserted multiple is centred beyond `Y`
  have center : ∀ w ∈ V, N ≤ w → (N - d) ∣ w → Y * ((N - d : ℕ) : ℝ) ≤ w * d := by
    rintro w hw hNw ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hk
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · rw [mul_zero] at hNw
        omega
      · rw [mul_one] at hNw
        omega
    have hkV : k * (N - d) ∈ V := by rw [mul_comm]; exact hw
    have hNk : N ≤ 2 * k * d := by
      by_contra h
      exact hno k hk2 (not_le.mp h) hkV
    have hNkR : (N : ℝ) ≤ 2 * k * d := by exact_mod_cast hNk
    have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hYk : Y ≤ k * d := by
      rw [hYdef]
      exact max_le (by linarith) (mul_le_mul_of_nonneg_right hk2R hdR.le)
    rw [Nat.cast_mul]
    calc Y * ((N - d : ℕ) : ℝ) ≤ (k * d) * ((N - d : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hYk (Nat.cast_nonneg _)
      _ = ((N - d : ℕ) : ℝ) * (k : ℝ) * (d : ℝ) := by ring
  have hsum := weighted_units_le V pos hd hdN hole h2dY low center ns
  have hfewR : (256 : ℝ) * (insertions N V).card ≤ N := by exact_mod_cast few
  have hrq : 2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N
      ≤ ((N - d : ℕ) : ℝ) / 128 := by
    rw [div_le_div_iff₀ hNR (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hfewR hqR.le]
  have hup : ∑ F ∈ units N d, weight Y F ≤ ((N - d : ℕ) : ℝ) / 128 := hsum.trans hrq
  have h8 := lt_eight_mul_totient (q := N - d) (by omega) hqN
  rcases le_or_gt (3 * (N - d)) N with h3 | h3
  · -- every weight is at least `1/6` and `[d, N)` is a full period
    have hsix : ∀ F ∈ units N d, (1 : ℝ) / 6 ≤ weight Y F := by
      intro F hF
      have hm := mem_Ico.mp (mem_filter.mp hF).1
      rw [hYdef]
      exact sixth_le_weight h3 hdN hm.1 hm.2
    have hlow := card_nsmul_le_sum (units N d) (fun F : ℕ => weight Y F) (1 / 6) hsix
    rw [units_card hdN, nsmul_eq_mul] at hlow
    linarith
  · -- Abel summation against the interval-count error `D`
    have h86 : 86 ≤ N - d := by omega
    obtain ⟨D, hcount, hband⟩ : ∃ D : ℝ, (∀ a m : ℕ,
        (m : ℝ) * (Nat.totient (N - d) : ℝ) / ((N - d : ℕ) : ℝ) - D ≤
          (((Ico a (a + m)).filter (fun F => Nat.Coprime F (N - d))).card : ℝ)) ∧
        ((N - d : ℕ) : ℝ) / 128 < 643 / 10000 * (Nat.totient (N - d) : ℝ) - D / 2 := by
      by_cases hs : (86 ≤ N - d ∧ N - d < 1163) ∨ N - d = 2310 ∨ N - d = 2730
      · exact disc_small hs
      · have h1 : 1163 ≤ N - d := by
          by_contra h
          exact hs (Or.inl ⟨h86, by omega⟩)
        have h2 : N - d ≠ 2310 := fun h => hs (Or.inr (Or.inl h))
        have h3' : N - d ≠ 2730 := fun h => hs (Or.inr (Or.inr h))
        exact ⟨2 ^ (N - d).primeFactors.card, fun a m => card_coprime_Ico_ge (N - d) a m hq0,
          band h1 hqN h2 h3'⟩
    have hD0 : 0 ≤ D := by
      have h00 := hcount d 0
      simp only [add_zero, Ico_self, filter_empty, card_empty, Nat.cast_zero, zero_mul,
        zero_div, zero_sub] at h00
      linarith
    have habel : (Nat.totient (N - d) : ℝ) / ((N - d : ℕ) : ℝ) * ∑ F ∈ Ico d N, weight Y F
        - D * weight Y d ≤ ∑ F ∈ units N d, weight Y F :=
      sum_filter_ge_of_count hdN (fun F => Nat.Coprime F (N - d)) (fun F : ℕ => weight Y F)
        ((Nat.totient (N - d) : ℝ) / ((N - d : ℕ) : ℝ)) D
        (fun a b hda hab _ => weight_anti hY0 (by exact_mod_cast (show 0 < a by omega))
          (by exact_mod_cast hab))
        (weight_nonneg _ _)
        (fun m _ => by
          have h := hcount d m
          calc (Nat.totient (N - d) : ℝ) / ((N - d : ℕ) : ℝ) * (m : ℝ) - D
              = (m : ℝ) * (Nat.totient (N - d) : ℝ) / ((N - d : ℕ) : ℝ) - D := by ring
            _ ≤ _ := h)
    have hsw := sum_weight_ge hd hdN
    rw [← hYdef] at hsw
    have hρ : (0 : ℝ) ≤ (Nat.totient (N - d) : ℝ) / ((N - d : ℕ) : ℝ) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hsw hρ
    have e2 : (Nat.totient (N - d) : ℝ) / ((N - d : ℕ) : ℝ) * (643 / 10000 * ((N - d : ℕ) : ℝ))
        = 643 / 10000 * (Nat.totient (N - d) : ℝ) := by
      rw [mul_left_comm, div_mul_cancel₀ _ hqne]
    have e3 : D * weight Y d ≤ D * (1 / 2) := mul_le_mul_of_nonneg_left (weight_le_half _ _) hD0
    linarith

end Reduction
