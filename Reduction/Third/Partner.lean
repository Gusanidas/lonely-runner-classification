module

public import Reduction.Third.Weight
public import Reduction.Third.Window
public import Reduction.Third.Arithmetic
public import Reduction.Bounded

@[expose] public section

/-! A partner criterion separating the weighted covering argument from the
arithmetic input. For even moduli in the upper half, restrict to one third
of the period. For odd moduli use the whole period and stronger unit density. -/

namespace Reduction.Third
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


private lemma beat {q d b : ℕ} {h c Y : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hde : d < b) (hY0 : 0 ≤ Y) (pass : Pass q h c)
    (mass : h * (q : ℝ) ≤ ∑ F ∈ Ico d b, weight Y F)
    (hup : ∑ F ∈ (Ico d b).filter (fun F => Nat.Coprime F q), weight Y F ≤ (q : ℝ)*c) :
    False := by
    have hqne : (q : ℝ) ≠ 0 := by positivity
    obtain ⟨D, hcount, hband⟩ := pass
    have hD0 : 0 ≤ D := by
      have h00 := hcount d 0
      simp only [add_zero, Ico_self, filter_empty, card_empty, Nat.cast_zero, zero_mul,
        zero_div, zero_sub] at h00
      linarith
    have habel : (Nat.totient (q) : ℝ) / ((q : ℕ) : ℝ) * ∑ F ∈ Ico d b, weight Y F
        - D * weight Y d ≤ ∑ F ∈ (Ico d b).filter (fun F => Nat.Coprime F q), weight Y F :=
      sum_filter_ge_of_count hde (fun F => Nat.Coprime F (q)) (fun F : ℕ => weight Y F)
        ((Nat.totient (q) : ℝ) / ((q : ℕ) : ℝ)) D
        (fun a b hda hab _ => weight_anti hY0 (by exact_mod_cast (show 0 < a by omega))
          (by exact_mod_cast hab))
        (weight_nonneg _ _)
        (fun m _ => by
          have h := hcount d m
          calc (Nat.totient (q) : ℝ) / ((q : ℕ) : ℝ) * (m : ℝ) - D
              = (m : ℝ) * (Nat.totient (q) : ℝ) / ((q : ℕ) : ℝ) - D := by ring
            _ ≤ _ := h)
    have hsw := mass
    have hρ : (0 : ℝ) ≤ (Nat.totient (q) : ℝ) / ((q : ℕ) : ℝ) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hsw hρ
    have e2 : (Nat.totient (q) : ℝ) / ((q : ℕ) : ℝ) * (h * ((q : ℕ) : ℝ))
        = h * (Nat.totient (q) : ℝ) := by
      rw [mul_left_comm, div_mul_cancel₀ _ hqne]
    have e3 : D * weight Y d ≤ D * (1 / 2) := mul_le_mul_of_nonneg_left (weight_le_half _ _) hD0
    linarith


theorem partner_core {N : ℕ} (V : Finset ℕ)
    (pos : ∀ v ∈ V, 0 < v) (few : 128 * (insertions N V).card ≤ N)
    (hN : 128 ≤ N) (ns : ¬ Strict N V) {d : ℕ}
    (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V)
    (h8 : ((N-d : ℕ) : ℝ) ≤ 8*(Nat.totient (N-d) : ℝ))
    (pass : N < 3*(N-d) → 86 ≤ N-d →
      Pass (N-d) (643/10000) (if 2 ∣ N-d then 1/128 else 1/64)) :
    ∃ k, 2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V := by
  by_contra hno
  push Not at hno
  have hq0 : 0 < N - d := by omega
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = max ((N : ℝ) / 2) (2 * d) := ⟨_, rfl⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqR : (0 : ℝ) < ((N - d : ℕ) : ℝ) := Nat.cast_pos.mpr hq0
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
  have hfewR : (128 : ℝ) * (insertions N V).card ≤ N := by exact_mod_cast few
  have hrq : 2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N
      ≤ ((N - d : ℕ) : ℝ) / 64 := by
    rw [div_le_div_iff₀ hNR (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hfewR hqR.le]
  have hup : ∑ F ∈ units N d, weight Y F ≤ ((N - d : ℕ) : ℝ) / 64 := hsum.trans hrq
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

  have upper : ∑ F ∈ (Ico d N).filter (fun F => Nat.Coprime F (N-d)), weight Y F
      ≤ ((N-d : ℕ) : ℝ)*(1/64) := by
    rw [← div_eq_mul_one_div]
    exact hup
  by_cases hs : N-d < 86
  · refine beat hq0 hd hdN hY0 (smallDisc (by omega) hs) ?_ upper
    rw [hYdef]
    apply le_trans _ (long_mass hd hdN)
    split
    · have hm : 2 * ((N-d : ℕ) : ℝ) ≤ 3 * ((min d (N-d) : ℕ) : ℝ) := by
        exact_mod_cast (show 2*(N-d) ≤ 3*min d (N-d) by omega)
      linarith
    · have hm : 43 * ((N-d : ℕ) : ℝ) ≤ 85 * ((min d (N-d) : ℕ) : ℝ) := by
        exact_mod_cast (show 43*(N-d) ≤ 85*min d (N-d) by omega)
      linarith
  have pp := pass h3 (by omega)
  by_cases hbig : N ≤ 2*(N-d)
  · by_cases he : 2 ∣ N-d
    · rw [ite_eq_left he] at pp
      refine beat hq0 hd (show d < d+((N-d)+2)/3 by omega) hY0 pp ?_ ?_
      · rw [hYdef]; exact third_mass hd hdN
      let S := (Ico d (d+((N-d)+2)/3)).filter (fun F => Nat.Coprime F (N-d))
      have hsub : S ⊆ units N d := by
        intro F hF
        simp only [S, units, mem_filter, mem_Ico] at hF ⊢
        exact ⟨⟨hF.1.1, by omega⟩, hF.2⟩
      have hspan : ∀ F ∈ S, 3*(F-d)<N-d := by
        intro F hF
        simp only [S, mem_filter, mem_Ico] at hF
        omega
      apply le_trans (weighted_third_le V pos hd hdN hole he hbig S hsub hspan h2dY low center ns)
      rw [div_le_iff₀ hNR]
      nlinarith [mul_le_mul_of_nonneg_right hfewR hqR.le]
    · rw [ite_eq_right he] at pp
      refine beat hq0 hd hdN hY0 pp ?_ upper
      rw [hYdef]
      exact sum_weight_ge hd hdN
  · have pl : Pass (N-d) (193/1000) (1/64) := by
      obtain ⟨D, hcount, hband⟩ := pp
      refine ⟨D, hcount, ?_⟩
      have h00 := hcount d 0
      simp at h00
      split at hband <;> linarith
    refine beat hq0 hd hdN hY0 pl ?_ upper
    rw [hYdef]
    have hm := long_mass hd hdN
    rw [min_eq_right (by omega : N-d ≤ d)] at hm
    exact hm

end Reduction.Third
