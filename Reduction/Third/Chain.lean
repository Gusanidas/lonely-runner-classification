module

public import Reduction.Large.Chain

@[expose] public section

/-! In the new range N < 256r the sieve error is small enough for a
doubling sequence of multipliers. The reach condition follows directly
from the inequality defining a partner. -/

namespace Reduction.Third
open Finset

theorem tiny {N q r : ℕ} (hN : 2 ^ 100 < N) (hq : 0 < q) (hqN : q < N)
    (dense : N < 256*r) : 2 ^ 25 * 10 ^ 9 * 2 ^ q.primeFactors.card ≤ r := by
  have h4 : (2 ^ q.primeFactors.card) ^ 4 ≤ 2 ^ 24 * N :=
    (two_pow_card_pow_four_le hq).trans (Nat.mul_le_mul_left _ hqN.le)
  let C : ℕ := 256 * (2 ^ 25 * 10 ^ 9)
  have hC : C ^ 4 * 2 ^ 24 ≤ N ^ 3 :=
    le_trans (by decide : C ^ 4 * 2 ^ 24 ≤ (2 ^ 100) ^ 3) (Nat.pow_le_pow_left hN.le 3)
  have hx : (C * 2 ^ q.primeFactors.card) ^ 4 ≤ N ^ 4 := by
    rw [mul_pow]
    calc _ ≤ C ^ 4 * (2 ^ 24 * N) := Nat.mul_le_mul_left _ h4
      _ = C ^ 4 * 2 ^ 24 * N := (Nat.mul_assoc _ _ _).symm
      _ ≤ N ^ 3 * N := Nat.mul_le_mul_right _ hC
      _ = N ^ 4 := by ring
  have hx' : C * 2 ^ q.primeFactors.card ≤ N :=
    (Nat.pow_le_pow_iff_left (by norm_num)).mp hx
  unfold C at hx'
  rw [Nat.mul_assoc 256] at hx'
  exact (Nat.lt_of_mul_lt_mul_left (hx'.trans_lt dense)).le

private theorem chain_mem_insertions {N v : ℕ} {V : Finset ℕ} :
    v ∈ insertions N V ↔ v ∈ V ∧ N ≤ v := by
  unfold insertions
  exact Finset.mem_filter

/-- Step (ii): a set of `T` integers below `N` contains one with `N - q ≥ T`. -/
private theorem chain_exists_large_deficit {N : ℕ} (S : Finset ℕ) (hS : ∀ q ∈ S, q < N)
    (hne : S.Nonempty) : ∃ q ∈ S, S.card ≤ N - q := by
  refine ⟨S.min' hne, S.min'_mem hne, ?_⟩
  have hsub : S ⊆ Finset.Ico (S.min' hne) N := by
    intro x hx
    exact Finset.mem_Ico.2 ⟨S.min'_le x hx, hS x hx⟩
  have hcard := Finset.card_le_card hsub
  rwa [Nat.card_Ico] at hcard

/-- Step (i): the insertions that are not partners with multiplier `< t'` of holes in `H`. -/
private theorem chain_block_set {N : ℕ} (V : Finset ℕ) (H : Finset ℕ) (K : ℕ → ℕ) (t' : ℕ)
    (hins : ∀ q ∈ H, K q * q ∈ insertions N V)
    (hinj : Set.InjOn (fun q => K q * q) (H : Set ℕ)) :
    ∃ B : Finset ℕ, B ⊆ V ∧
      (B.card : ℝ) = ((insertions N V).card : ℝ) - ((H.filter (fun q => K q < t')).card : ℝ) ∧
      (H.filter (fun q => K q < t')).card ≤ (insertions N V).card ∧
      ∀ v ∈ V, N ≤ v → v ∉ B → ∃ q ∈ H, K q < t' ∧ v = K q * q := by
  have hPsub : (H.filter (fun q => K q < t')).image (fun q => K q * q) ⊆ insertions N V := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
    exact hins q (Finset.mem_filter.1 hq).1
  have hPcard : ((H.filter (fun q => K q < t')).image (fun q => K q * q)).card
      = (H.filter (fun q => K q < t')).card :=
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
  have hle : (H.filter (fun q => K q < t')).card ≤ (insertions N V).card := by
    rw [← hPcard]; exact Finset.card_le_card hPsub
  refine ⟨insertions N V \ (H.filter (fun q => K q < t')).image (fun q => K q * q),
    ?_, ?_, hle, ?_⟩
  · intro v hv
    exact (chain_mem_insertions.1 (Finset.mem_sdiff.1 hv).1).1
  · rw [Finset.card_sdiff_of_subset hPsub, Nat.cast_sub (Finset.card_le_card hPsub), hPcard]
  · intro v hvV hNv hvB
    have hvins : v ∈ insertions N V := chain_mem_insertions.2 ⟨hvV, hNv⟩
    have hvP : v ∈ (H.filter (fun q => K q < t')).image (fun q => K q * q) := by
      by_contra hvP
      exact hvB (Finset.mem_sdiff.2 ⟨hvins, hvP⟩)
    obtain ⟨q, hq, hqv⟩ := Finset.mem_image.1 hvP
    exact ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2, hqv.symm⟩

/-- Steps (v)–(vi), real arithmetic. -/
private theorem chain_final_arith {ρ ck ct d T S S' r b q N : ℝ}
    (hρ : 1 / 12 ≤ ρ) (hct : 0 < ct) (hck : ct ≤ ck) (hT0 : 0 ≤ T) (hTd : T ≤ d)
    (hS' : S' ≤ 2 ^ 25 * S) (hS : 2 ^ 25 * 10 ^ 9 * S ≤ r)
    (hN : 0 < N) (hqN : q ≤ N) (hb : 0 ≤ b)
    (hres : ρ * (ck * d) - S' / 2 ≤ 2 * b * q / N) :
    ct * T ≤ 24 * b + 6 * r / 10 ^ 9 := by
  have hd : 0 ≤ d := le_trans hT0 hTd
  have hckd : 0 ≤ ck * d := mul_nonneg (hct.le.trans hck) hd
  have h1 : 1 / 12 * (ck * d) ≤ ρ * (ck * d) := mul_le_mul_of_nonneg_right hρ hckd
  have h2 : 2 * b * q / N ≤ 2 * b := by
    rw [div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left hqN (by linarith)
  have h3 : ct * T ≤ ck * d := mul_le_mul hck hTd hT0 (hct.le.trans hck)
  generalize 2 * b * q / N = X at hres h2
  have h10 : (6 : ℝ) * r / 10 ^ 9 = 6 * r / 1000000000 := by norm_num
  have hS2 : (2 : ℝ) ^ 25 * 10 ^ 9 * S = 33554432000000000 * S := by norm_num
  have hS3 : (2 : ℝ) ^ 25 * S = 33554432 * S := by norm_num
  rw [hS2] at hS
  rw [hS3] at hS'
  rw [h10]
  linarith

/-- Recursion (6). `H` is a set of regular holes with least multipliers `K`.
A target with `K ≥ t` has `(t' - 1) d < q`, so the partners with `K < t'` of the
holes in `H` cannot block its windows; the other `r - #{K < t'}` insertions can.
The target with the largest deficit has `d ≥ #{K ≥ t}`. -/
theorem chain_step {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (hN : 2 ^ 100 < N) (ns : ¬ Strict N V)
    (dense : N < 256 * (insertions N V).card)
    (H : Finset ℕ) (K : ℕ → ℕ)
    (hH : ∀ q ∈ H, 0 < q ∧ q < N ∧ q ∉ V ∧ Regular q ∧ LeastPartner N V (N - q) (K q))
    {t t' : ℕ} (ht : 2 ≤ t) (ht' : t' ≤ 101)
    (reach : t' ≤ 2*t) :
    (3465 / 10000 * (t : ℝ) - 1 / 2) * ((H.filter (fun q => t ≤ K q)).card : ℝ)
      ≤ 24 * (((insertions N V).card : ℝ) - ((H.filter (fun q => K q < t')).card : ℝ))
        + 6 * ((insertions N V).card : ℝ) / 10 ^ 9 := by
  -- basic facts about the holes in `H`
  have hfact : ∀ q ∈ H, 2 ≤ K q ∧ 2 * K q * (N - q) < N ∧ 4 * (N - q) < N ∧
      K q * q ∈ insertions N V := by
    intro q hq
    obtain ⟨-, hqN, -, -, hk2, hkd, hkV, -⟩ := hH q hq
    rw [Nat.sub_sub_self hqN.le] at hkV
    have h4 : 4 * (N - q) < N := by
      have h5 : 2 * 2 * (N - q) ≤ 2 * K q * (N - q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk2)
      omega
    refine ⟨hk2, hkd, h4, ?_⟩
    have h6 : 2 * q ≤ K q * q := Nat.mul_le_mul_right q hk2
    exact chain_mem_insertions.2 ⟨hkV, by omega⟩
  have hinj : Set.InjOn (fun q => K q * q) (H : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a ∈ H := Finset.mem_coe.1 ha
    have hb' : b ∈ H := Finset.mem_coe.1 hb
    exact partner_injective (hH a ha').2.1 (hH b hb').2.1 (hfact a ha').1 (hfact b hb').1
      (hfact a ha').2.1 (hfact b hb').2.1 hab
  -- (i) the blocking set
  obtain ⟨B, hBV, hBcard, hle, hBfree⟩ :=
    chain_block_set (N := N) V H K t' (fun q hq => (hfact q hq).2.2.2) hinj
  have hrR : (0 : ℝ) ≤ ((insertions N V).card : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤
      ((insertions N V).card : ℝ) - ((H.filter (fun q => K q < t')).card : ℝ) := by
    have hleR : ((H.filter (fun q => K q < t')).card : ℝ) ≤ ((insertions N V).card : ℝ) := by
      exact_mod_cast hle
    linarith
  -- (ii) the target
  rcases Finset.eq_empty_or_nonempty (H.filter (fun q => t ≤ K q)) with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
    have h6 : (0 : ℝ) ≤ 6 * ((insertions N V).card : ℝ) / 10 ^ 9 := by positivity
    exact add_nonneg (mul_nonneg (by norm_num) hb0) h6
  · obtain ⟨q, hqHt, hTq⟩ := chain_exists_large_deficit (N := N) (H.filter (fun q => t ≤ K q))
      (fun q hq => (hH q (Finset.mem_filter.1 hq).1).2.1) hne
    have hqH : q ∈ H := (Finset.mem_filter.1 hqHt).1
    have htk : t ≤ K q := (Finset.mem_filter.1 hqHt).2
    obtain ⟨hq0, hqN, hqV, ⟨-, hBq⟩, hLP⟩ := hH q hqH
    obtain ⟨hk2, hkd, h4, -⟩ := hfact q hqH
    have hN0 : 0 < N := by omega
    have hd0 : 0 < N - q := Nat.sub_pos_of_lt hqN
    have hdN : N - q < N := Nat.sub_lt hN0 hq0
    have hNd : N - (N - q) = q := Nat.sub_sub_self hqN.le
    have hole : N - (N - q) ∉ V := by rw [hNd]; exact hqV
    -- real casts
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hct : (0 : ℝ) < 3465 / 10000 * (t : ℝ) - 1 / 2 := by linarith
    have htkR : (t : ℝ) ≤ (K q : ℝ) := by exact_mod_cast htk
    have hck : 3465 / 10000 * (t : ℝ) - 1 / 2 ≤ 3465 / 10000 * (K q : ℝ) - 1 / 2 := by
      linarith
    -- (iii) the error term
    have herr := tiny hN hq0 hqN dense
    have herrR : (2 : ℝ) ^ 25 * 10 ^ 9 * (2 : ℝ) ^ q.primeFactors.card
        ≤ ((insertions N V).card : ℝ) := by exact_mod_cast herr
    -- (iv) reach, using 2 K(q) (N-q) < N
    have hreachN : (t' - 1) * (N - q) < q := by
      have h := Nat.mul_le_mul_right (N-q) (show t'-1+1 ≤ 2*K q by omega)
      rw [Nat.add_mul, one_mul] at h
      omega
    -- (v) the restricted windows
    have hfree : ∀ v ∈ V, N ≤ v → v ∉ B → ∃ l e, v = l * (N - e) ∧ 0 < e ∧ e < N ∧ 0 < l ∧
        l ≤ 100 ∧ 2 * l * e < N ∧ l * (N - q) < N - (N - q) := by
      intro v hvV hNv hvB
      obtain ⟨q', hq'H, hq't, hvq'⟩ := hBfree v hvV hNv hvB
      obtain ⟨hq'0, hq'N, -⟩ := hH q' hq'H
      obtain ⟨hk2', hkd', -, -⟩ := hfact q' hq'H
      have hl : K q' ≤ t' - 1 := by omega
      refine ⟨K q', N - q', ?_, Nat.sub_pos_of_lt hq'N, Nat.sub_lt hN0 hq'0, by omega,
        by omega, hkd', ?_⟩
      · rw [Nat.sub_sub_self hq'N.le]; exact hvq'
      · rw [hNd]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right (N - q) hl) hreachN
    have hres := restricted_bound V B pos hBV ns hd0 hdN hole hLP hfree
    rw [hNd, hBcard] at hres
    have hρ' := totient_mul_bigW_ge hq0 hBq
    have hω := card_primeFactors_mul_bigW hq0
    have hS' : (2 : ℝ) ^ (q * bigW).primeFactors.card ≤ 2 ^ 25 * 2 ^ q.primeFactors.card := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hT0 : (0 : ℝ) ≤ ((H.filter (fun q => t ≤ K q)).card : ℝ) := Nat.cast_nonneg _
    have hTR : ((H.filter (fun q => t ≤ K q)).card : ℝ) ≤ ((N - q : ℕ) : ℝ) := by
      exact_mod_cast hTq
    have hqNR : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN.le
    -- (vi)
    exact chain_final_arith hρ' hct hck hT0 hTR hS' herrR hNR hqNR hb0 hres

end Reduction.Third
