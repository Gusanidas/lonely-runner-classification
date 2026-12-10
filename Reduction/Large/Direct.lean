module

public import Reduction.Bounded
public import Reduction.Large.Cost
public import Reduction.Large.NonBlock
public import Reduction.Large.PairSum
public import Reduction.Large.BigW

/-! §§4–6: the three uses of inequality (3) at one hole `q = N - d`.

* `unpaired_bound`: no small partner, `Y = max(N/2, 2d)` (§4).
* `paired_bound`: least multiplier `k`, `Y = kd`, all insertions may block (§5, (4)).
* `restricted_bound`: the same windows at parameters coprime to `qW`, with only the
  insertions in `B` able to block (§6). -/

@[expose] public section

namespace Reduction

open Finset

/-- `[d, N)` is one full period modulo the hole `N - d`. -/
private lemma units_card_totient {N d : ℕ} (hdN : d < N) :
    (units N d).card = Nat.totient (N - d) := by
  have h := Nat.filter_coprime_Ico_eq_totient (N - d) d
  rw [show d + (N - d) = N by omega] at h
  rw [← h]
  unfold units
  congr 1
  exact Finset.filter_congr fun x _ => Nat.coprime_comm

/-- A multiple of the hole in `V` has multiplier at least the least partner multiplier. -/
private lemma multiplier_ge {N : ℕ} {V : Finset ℕ} (pos : ∀ v ∈ V, 0 < v) {d k : ℕ}
    (hole : N - d ∉ V) (hk : LeastPartner N V d k) {m : ℕ} (hm : (N - d) * m ∈ V) :
    k ≤ m := by
  obtain ⟨_, _, _, hleast⟩ := hk
  by_contra hlt
  have hlt' : m < k := not_le.mp hlt
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · have h01 : m = 0 ∨ m = 1 := by omega
    rcases h01 with rfl | rfl
    · have h0 := pos _ hm
      rw [mul_zero] at h0
      exact lt_irrefl 0 h0
    · rw [mul_one] at hm
      exact hole hm
  · exact hleast m h2 hlt' (by rw [mul_comm]; exact hm)

/-- A hole with a small partner has `4d < N`. -/
private lemma four_mul_lt_of_least {N : ℕ} {V : Finset ℕ} {d k : ℕ}
    (hk : LeastPartner N V d k) : 4 * d < N := by
  obtain ⟨hk2, hkd, _, _⟩ := hk
  have h : 2 * 2 * d ≤ 2 * k * d := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hk2) le_rfl
  omega

/-- With a small partner, no baseline speed in `V` is a multiple of the hole. -/
private lemma not_dvd_of_lt_of_least {N : ℕ} {V : Finset ℕ} (pos : ∀ v ∈ V, 0 < v) {d k : ℕ}
    (hole : N - d ∉ V) (hk : LeastPartner N V d k) {v : ℕ} (hv : v ∈ V) (hvN : v < N) :
    ¬ (N - d) ∣ v := by
  rintro ⟨m, rfl⟩
  have hkm := multiplier_ge pos hole hk hv
  have h4 := four_mul_lt_of_least hk
  have hm2 : 2 ≤ m := le_trans hk.1 hkm
  have h2 : (N - d) * 2 ≤ (N - d) * m := Nat.mul_le_mul le_rfl hm2
  omega

/-- Every multiple of the hole in `V` is centred at or beyond `Y = k d`. -/
private lemma center_of_least {N : ℕ} {V : Finset ℕ} (pos : ∀ v ∈ V, 0 < v) {d k : ℕ}
    (hole : N - d ∉ V) (hk : LeastPartner N V d k) {w : ℕ} (hw : w ∈ V)
    (hqw : (N - d) ∣ w) :
    (k : ℝ) * d * ((N - d : ℕ) : ℝ) ≤ w * d := by
  obtain ⟨m, rfl⟩ := hqw
  have hkm := multiplier_ge pos hole hk hw
  have hkmR : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hq : (0 : ℝ) ≤ ((N - d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  rw [Nat.cast_mul]
  calc (k : ℝ) * d * ((N - d : ℕ) : ℝ) = (k : ℝ) * (((N - d : ℕ) : ℝ) * d) := by ring
    _ ≤ (m : ℝ) * (((N - d : ℕ) : ℝ) * d) :=
        mul_le_mul_of_nonneg_right hkmR (mul_nonneg hq hdR)
    _ = ((N - d : ℕ) : ℝ) * (m : ℝ) * (d : ℝ) := by ring

/-- A hole without a small partner: either `3q ≤ N` and `N φ(q) ≤ 12 r q`, or
`0.0643 φ(q) - 2^ω(q)/2 ≤ 2rq/N`. -/
theorem unpaired_bound {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v) (ns : ¬ Strict N V)
    {d : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V)
    (hno : ∀ k, 2 ≤ k → 2 * k * d < N → k * (N - d) ∉ V) :
    (3 * (N - d) ≤ N ∧
      (N : ℝ) * (Nat.totient (N - d) : ℝ)
        ≤ 12 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ)) ∨
    (N < 3 * (N - d) ∧
      643 / 10000 * (Nat.totient (N - d) : ℝ) - 2 ^ (N - d).primeFactors.card / 2
        ≤ 2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N) := by
  have hq0 : 0 < N - d := by omega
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
  rcases le_or_gt (3 * (N - d)) N with h3 | h3
  · -- every weight is at least `1/6` and `[d, N)` is a full period
    left
    refine ⟨h3, ?_⟩
    have hsix : ∀ F ∈ units N d, (1 : ℝ) / 6 ≤ weight Y F := by
      intro F hF
      have hm := mem_Ico.mp (mem_filter.mp hF).1
      rw [hYdef]
      exact sixth_le_weight h3 hdN hm.1 hm.2
    have hlow := card_nsmul_le_sum (units N d) (fun F : ℕ => weight Y F) (1 / 6) hsix
    rw [units_card_totient hdN, nsmul_eq_mul] at hlow
    have h := hlow.trans hsum
    rw [le_div_iff₀ hNR] at h
    linarith
  · -- Abel summation against the interval-count error `D = 2^ω(q)`
    right
    refine ⟨h3, ?_⟩
    obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 2 ^ (N - d).primeFactors.card := ⟨_, rfl⟩
    have hcount : ∀ a m : ℕ,
        (m : ℝ) * (Nat.totient (N - d) : ℝ) / ((N - d : ℕ) : ℝ) - D ≤
          (((Ico a (a + m)).filter (fun F => Nat.Coprime F (N - d))).card : ℝ) := by
      intro a m
      rw [hDdef]
      exact card_coprime_Ico_ge (N - d) a m hq0
    have hD0 : 0 ≤ D := by rw [hDdef]; positivity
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
    rw [← hDdef]
    linarith

/-- Inequality (4): a hole whose least small-partner multiplier is `k`. -/
theorem paired_bound {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v) (ns : ¬ Strict N V)
    {d k : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V) (hk : LeastPartner N V d k) :
    (Nat.totient (N - d) : ℝ) / ((N - d : ℕ) : ℝ) * ((3465 / 10000 * (k : ℝ) - 1 / 2) * d)
        - 2 ^ (N - d).primeFactors.card / 2
      ≤ 2 * ((insertions N V).card : ℝ) * ((N - d : ℕ) : ℝ) / N := by
  have hq0 : 0 < N - d := by omega
  have hk2 : 2 ≤ k := hk.1
  have h2kd : 2 * (k * d) < N := by rw [← mul_assoc]; exact hk.2.1
  have hkdN : k * d < N := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hY : 2 * (d : ℝ) ≤ (k : ℝ) * d := mul_le_mul_of_nonneg_right hk2R hdR.le
  have low : (∃ v ∈ V, v < N ∧ (N - d) ∣ v) → (k : ℝ) * d = 2 * d := by
    rintro ⟨v, hv, hvN, hdv⟩
    exact absurd hdv (not_dvd_of_lt_of_least pos hole hk hv hvN)
  have center : ∀ w ∈ V, N ≤ w → (N - d) ∣ w →
      (k : ℝ) * d * ((N - d : ℕ) : ℝ) ≤ w * d :=
    fun w hw _ hqw => center_of_least pos hole hk hw hqw
  have hsum := weighted_units_le V pos hd hdN hole hY low center ns
  have hsub : (Ico d (k * d)).filter (fun F => Nat.Coprime F (N - d)) ⊆ units N d := by
    intro F hF
    rw [mem_filter, mem_Ico] at hF
    unfold units
    rw [mem_filter, mem_Ico]
    exact ⟨⟨hF.1.1, by omega⟩, hF.2⟩
  have hle : ∑ F ∈ (Ico d (k * d)).filter (fun F => Nat.Coprime F (N - d)),
        weight ((k : ℝ) * d) F ≤ ∑ F ∈ units N d, weight ((k : ℝ) * d) F :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun F _ _ => weight_nonneg _ _)
  have hlow := sum_weight_pair_coprime_ge (m := N - d) hd hk2 hq0
  exact hlow.trans (hle.trans hsum)

/-- §6: the windows at parameters coprime to `qW`. Every insertion outside `B` is a
small partner `ℓ (N - e)` with `ℓ ≤ 100` and `ℓ d < q`, so it cannot block. -/
theorem restricted_bound {N : ℕ} (V B : Finset ℕ) (pos : ∀ v ∈ V, 0 < v) (hB : B ⊆ V)
    (ns : ¬ Strict N V)
    {d k : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V) (hk : LeastPartner N V d k)
    (hfree : ∀ v ∈ V, N ≤ v → v ∉ B → ∃ l e, v = l * (N - e) ∧ 0 < e ∧ e < N ∧ 0 < l ∧
      l ≤ 100 ∧ 2 * l * e < N ∧ l * d < N - d) :
    (Nat.totient ((N - d) * bigW) : ℝ) / (((N - d) * bigW : ℕ) : ℝ)
          * ((3465 / 10000 * (k : ℝ) - 1 / 2) * d)
        - 2 ^ ((N - d) * bigW).primeFactors.card / 2
      ≤ 2 * (B.card : ℝ) * ((N - d : ℕ) : ℝ) / N := by
  have hq0 : 0 < N - d := by omega
  have hk2 : 2 ≤ k := hk.1
  have h2kd : 2 * (k * d) < N := by rw [← mul_assoc]; exact hk.2.1
  have hkdN : k * d < N := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkR : (0 : ℝ) < k := by linarith
  have hY : 2 * (d : ℝ) ≤ (k : ℝ) * d := mul_le_mul_of_nonneg_right hk2R hdR.le
  have hY0 : (0 : ℝ) < (k : ℝ) * d := mul_pos hkR hdR
  have hImem : ∀ F ∈ (Ico d (k * d)).filter (fun F => Nat.Coprime F ((N - d) * bigW)),
      d ≤ F ∧ F < k * d ∧ Nat.Coprime F ((N - d) * bigW) := by
    intro F hF
    rw [mem_filter, mem_Ico] at hF
    exact ⟨hF.1.1, hF.1.2, hF.2⟩
  have hI : (Ico d (k * d)).filter (fun F => Nat.Coprime F ((N - d) * bigW)) ⊆ units N d := by
    intro F hF
    obtain ⟨h1, h2, h3⟩ := hImem F hF
    unfold units
    rw [mem_filter, mem_Ico]
    exact ⟨⟨h1, by omega⟩, Nat.Coprime.coprime_mul_right_right h3⟩
  have good : ∀ v ∈ V, v ∉ B →
      ∀ F ∈ (Ico d (k * d)).filter (fun F => Nat.Coprime F ((N - d) * bigW)),
      ∀ p : ℕ, (N - d) ∣ p * F + 1 →
      ∀ x : ℝ, (d : ℝ) / ((k : ℝ) * d) ≤ x → x * F ≤ d →
        1 / (N : ℝ) ≤ distance v (time N (N - d) p x) := by
    intro v hv hvB F hF p hp x hx hxF
    obtain ⟨hdF, hFk, hFcop⟩ := hImem F hF
    have hdY : (0 : ℝ) < (d : ℝ) / ((k : ℝ) * d) := div_pos hdR hY0
    have hx0 : 0 ≤ x := by linarith
    rcases lt_or_ge v N with hvN | hNv
    · exact retained_good hd hdN hdF hp (pos v hv) hvN
        (not_dvd_of_lt_of_least pos hole hk hv hvN) hx0 hxF
    · obtain ⟨l, e, rfl, he, heN, hl, hl100, hle, hld⟩ := hfree v hv hNv hvB
      refine partner_good hd hdN he heN hl hle hld hdF (by omega)
        (coprime_of_coprime_mul_bigW hFcop hl hl100) hp hx0 hxF ?_
      intro hed
      rw [hed] at hv
      have hkl : k ≤ l := multiplier_ge pos hole hk (m := l) (by rw [mul_comm]; exact hv)
      have hklR : (k : ℝ) ≤ l := by exact_mod_cast hkl
      have h1 : (k : ℝ) * ((d : ℝ) / ((k : ℝ) * d)) = 1 := by
        have hkne : (k : ℝ) ≠ 0 := hkR.ne'
        have hdne : (d : ℝ) ≠ 0 := hdR.ne'
        field_simp
      calc (1 : ℝ) = (k : ℝ) * ((d : ℝ) / ((k : ℝ) * d)) := h1.symm
        _ ≤ (k : ℝ) * x := mul_le_mul_of_nonneg_left hx hkR.le
        _ ≤ (l : ℝ) * x := mul_le_mul_of_nonneg_right hklR hx0
  have center : ∀ w ∈ B, (N - d) ∣ w → (k : ℝ) * d * ((N - d : ℕ) : ℝ) ≤ w * d :=
    fun w hw hqw => center_of_least pos hole hk (hB hw) hqw
  have hsum := weighted_sub_le V B
    ((Ico d (k * d)).filter (fun F => Nat.Coprime F ((N - d) * bigW)))
    pos hB hd hdN hY hI good center ns
  have hlow := sum_weight_pair_coprime_ge (m := (N - d) * bigW) hd hk2
    (Nat.mul_pos hq0 bigW_pos)
  exact hlow.trans hsum

end Reduction
