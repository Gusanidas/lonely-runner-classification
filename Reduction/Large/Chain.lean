module

public import Reduction.Large.Direct
public import Reduction.Large.Arith

/-! §6, "Counting the remaining multipliers": one step of the recursion (6). -/

@[expose] public section

namespace Reduction

open Finset

/-- A small partner determines its hole: `k = 1 + ⌊w/N⌋`. -/
theorem partner_injective {N q q' k k' : ℕ} (hq : q < N) (hq' : q' < N)
    (hk2 : 2 ≤ k) (hk2' : 2 ≤ k')
    (hk : 2 * k * (N - q) < N) (hk' : 2 * k' * (N - q') < N)
    (h : k * q = k' * q') : q = q' := by
  obtain ⟨d, hd⟩ : ∃ d, q + d = N := ⟨N - q, by omega⟩
  obtain ⟨d', hd'⟩ : ∃ d', q' + d' = N := ⟨N - q', by omega⟩
  have e1 : N - q = d := by omega
  have e2 : N - q' = d' := by omega
  rw [e1] at hk
  rw [e2] at hk'
  have h1 : k * q + k * d = k * N := by rw [← hd]; ring
  have h2 : k' * q' + k' * d' = k' * N := by rw [← hd']; ring
  have a1 : k * q ≤ k * N := Nat.mul_le_mul_left k hq.le
  have a2 : k' * q' ≤ k' * N := Nat.mul_le_mul_left k' hq'.le
  have hkk : k = k' := by
    rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
    · exfalso
      have h3 : (k + 1) * N ≤ k' * N := Nat.mul_le_mul_right N hlt
      nlinarith [h1, h2, h3, a1, a2, hk, hk', h]
    · exact heq
    · exfalso
      have h3 : (k' + 1) * N ≤ k * N := Nat.mul_le_mul_right N hgt
      nlinarith [h1, h2, h3, a1, a2, hk, hk', h]
  subst hkk
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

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

/-- Step (iv), real arithmetic: the reach of the windows of the target. -/
private theorem chain_reach_arith {ρ ck ct d S r q N τ : ℝ}
    (hρ : 1 / 8 ≤ ρ) (hct : 0 < ct) (hck : ct ≤ ck) (hd : 0 < d)
    (hS : 2 ^ 25 * 10 ^ 5 * S ≤ r) (hS0 : 0 ≤ S)
    (hN : 0 < N) (hqd : q + d = N) (h4 : 4 * d < N) (hfew : 256 * r ≤ N) (hr : 0 ≤ r)
    (hpaired : ρ * (ck * d) - S / 2 ≤ 2 * r * q / N)
    (reach : 1601 / 100 * τ < 256 * ct) : τ * d < q := by
  have hckd : 0 ≤ ck * d := mul_nonneg (hct.le.trans hck) hd.le
  have h1 : 1 / 8 * (ck * d) ≤ ρ * (ck * d) := mul_le_mul_of_nonneg_right hρ hckd
  have hq : 3 / 4 * N ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hx1 : 3 / 4 * r ≤ r * q / N := by
    rw [le_div_iff₀ hN]
    have := mul_le_mul_of_nonneg_left hq hr
    linarith
  have hx2 : r * q / N ≤ q / 256 := by
    rw [div_le_iff₀ hN]
    have := mul_le_mul_of_nonneg_right hfew hq0
    linarith
  have h2 : 2 * r * q / N = 2 * (r * q / N) := by ring
  rw [h2] at hpaired
  generalize r * q / N = x at hx1 hx2 hpaired
  have hSr : S ≤ r / (2 ^ 25 * 10 ^ 5) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hSr' : r / (2 ^ 25 * 10 ^ 5) = r / 3355443200000 := by norm_num
  rw [hSr'] at hSr
  have h3 : ck * d ≤ 1601 / 100 * x := by linarith
  have h4' : ct * d ≤ ck * d := mul_le_mul_of_nonneg_right hck hd.le
  have h6 : 1601 / 100 * τ * d < 256 * ct * d := mul_lt_mul_of_pos_right reach hd
  have h7 : 256 * ct * d = 256 * (ct * d) := by ring
  have h8 : 1601 / 100 * τ * d = 1601 / 100 * (τ * d) := by ring
  rw [h7, h8] at h6
  linarith

/-- Steps (v)–(vi), real arithmetic. -/
private theorem chain_final_arith {ρ ck ct d T S S' r b q N : ℝ}
    (hρ : 1 / 12 ≤ ρ) (hct : 0 < ct) (hck : ct ≤ ck) (hT0 : 0 ≤ T) (hTd : T ≤ d)
    (hS' : S' ≤ 2 ^ 25 * S) (hS : 2 ^ 25 * 10 ^ 5 * S ≤ r)
    (hN : 0 < N) (hqN : q ≤ N) (hb : 0 ≤ b)
    (hres : ρ * (ck * d) - S' / 2 ≤ 2 * b * q / N) :
    ct * T ≤ 24 * b + 6 * r / 10 ^ 5 := by
  have hd : 0 ≤ d := le_trans hT0 hTd
  have hckd : 0 ≤ ck * d := mul_nonneg (hct.le.trans hck) hd
  have h1 : 1 / 12 * (ck * d) ≤ ρ * (ck * d) := mul_le_mul_of_nonneg_right hρ hckd
  have h2 : 2 * b * q / N ≤ 2 * b := by
    rw [div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left hqN (by linarith)
  have h3 : ct * T ≤ ck * d := mul_le_mul hck hTd hT0 (hct.le.trans hck)
  generalize 2 * b * q / N = X at hres h2
  have h10 : (6 : ℝ) * r / 10 ^ 5 = 6 * r / 100000 := by norm_num
  have hS2 : (2 : ℝ) ^ 25 * 10 ^ 5 * S = 3355443200000 * S := by norm_num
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
    (few : 256 * (insertions N V).card ≤ N) (hN : 2 ^ 100 < N) (ns : ¬ Strict N V)
    (dense : N < 100 * (Nat.log 2 N + 1) * (insertions N V).card)
    (H : Finset ℕ) (K : ℕ → ℕ)
    (hH : ∀ q ∈ H, 0 < q ∧ q < N ∧ q ∉ V ∧ Regular q ∧ LeastPartner N V (N - q) (K q))
    {t t' : ℕ} (ht : 2 ≤ t) (ht' : t' ≤ 101)
    (reach : (1601 : ℝ) / 100 * ((t' : ℝ) - 1) < 256 * (3465 / 10000 * (t : ℝ) - 1 / 2)) :
    (3465 / 10000 * (t : ℝ) - 1 / 2) * ((H.filter (fun q => t ≤ K q)).card : ℝ)
      ≤ 24 * (((insertions N V).card : ℝ) - ((H.filter (fun q => K q < t')).card : ℝ))
        + 6 * ((insertions N V).card : ℝ) / 10 ^ 5 := by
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
    have h6 : (0 : ℝ) ≤ 6 * ((insertions N V).card : ℝ) / 10 ^ 5 := by positivity
    exact add_nonneg (mul_nonneg (by norm_num) hb0) h6
  · obtain ⟨q, hqHt, hTq⟩ := chain_exists_large_deficit (N := N) (H.filter (fun q => t ≤ K q))
      (fun q hq => (hH q (Finset.mem_filter.1 hq).1).2.1) hne
    have hqH : q ∈ H := (Finset.mem_filter.1 hqHt).1
    have htk : t ≤ K q := (Finset.mem_filter.1 hqHt).2
    obtain ⟨hq0, hqN, hqV, ⟨hA, hBq⟩, hLP⟩ := hH q hqH
    obtain ⟨hk2, hkd, h4, -⟩ := hfact q hqH
    have hN0 : 0 < N := by omega
    have hd0 : 0 < N - q := Nat.sub_pos_of_lt hqN
    have hdN : N - q < N := Nat.sub_lt hN0 hq0
    have hNd : N - (N - q) = q := Nat.sub_sub_self hqN.le
    have hole : N - (N - q) ∉ V := by rw [hNd]; exact hqV
    -- real casts
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hdR : (0 : ℝ) < ((N - q : ℕ) : ℝ) := by exact_mod_cast hd0
    have hqd : (q : ℝ) + ((N - q : ℕ) : ℝ) = (N : ℝ) := by
      rw [Nat.cast_sub hqN.le]; ring
    have h4R : 4 * ((N - q : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast h4
    have hfewR : 256 * ((insertions N V).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast few
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hct : (0 : ℝ) < 3465 / 10000 * (t : ℝ) - 1 / 2 := by linarith
    have htkR : (t : ℝ) ≤ (K q : ℝ) := by exact_mod_cast htk
    have hck : 3465 / 10000 * (t : ℝ) - 1 / 2 ≤ 3465 / 10000 * (K q : ℝ) - 1 / 2 := by
      linarith
    -- (iii) the error term
    have herr := err_small hN hq0 hqN dense
    have herrR : (2 : ℝ) ^ 25 * 10 ^ 5 * (2 : ℝ) ^ q.primeFactors.card
        ≤ ((insertions N V).card : ℝ) := by exact_mod_cast herr
    have hS0 : (0 : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := by positivity
    -- regularity
    have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq0
    have hρ : (1 : ℝ) / 8 ≤ (Nat.totient q : ℝ) / (q : ℝ) := by
      have h8 : (q : ℝ) / (Nat.totient q : ℝ) ≤ 8 := hA
      rw [div_le_iff₀ hφ] at h8
      rw [le_div_iff₀ hqR]; linarith
    -- (iv) reach
    have hpaired := paired_bound V pos ns hd0 hdN hole hLP
    rw [hNd] at hpaired
    have hreachR : ((t' : ℝ) - 1) * ((N - q : ℕ) : ℝ) < (q : ℝ) :=
      chain_reach_arith hρ hct hck hdR herrR hS0 hNR hqd h4R hfewR hrR hpaired reach
    have hreachN : (t' - 1) * (N - q) < q := by
      rcases Nat.eq_zero_or_pos t' with h0 | h1
      · have h00 : t' - 1 = 0 := by omega
        rw [h00, Nat.zero_mul]; exact hq0
      · have h1' : 1 ≤ t' := h1
        have h2 : (((t' - 1) * (N - q) : ℕ) : ℝ) < (q : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub h1', Nat.cast_one]; exact hreachR
        exact_mod_cast h2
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

end Reduction
