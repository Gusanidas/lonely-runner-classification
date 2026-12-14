module

public import Reduction.Third.Partner
public import Reduction.Third.Chain
public import Reduction.Third.Rare
public import Reduction.Large.Holes

@[expose] public section

/-! Above 2^100 the entire extra range N/256 < r ≤ N/128 is strict.
Almost all holes are regular at both q and 2q, hence have a least partner.
Iterating the restricted-window bound rules out so many partners. -/

namespace Reduction.Third
open Finset

private lemma regular_eight {q : ℕ} (hq : 0 < q) (hg : Regular q) :
    (q : ℝ) ≤ 8 * (Nat.totient q : ℝ) :=
  (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq : (0 : ℝ) < Nat.totient q)).mp hg.1

private theorem paired {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (few : 128 * (insertions N V).card ≤ N) (hN : 2 ^ 100 < N) (ns : ¬ Strict N V)
    (dense : N < 256 * (insertions N V).card)
    {d : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V) (hreg : Both (N - d)) :
    ∃ k, LeastPartner N V d k := by
  apply exists_leastPartner
  have hq : 0 < N-d := by omega
  have h8 := regular_eight hq hreg.1
  refine partner_core V pos few (by omega) ns hd hdN hole h8 ?_
  intro h3 _
  have ht := tiny hN hq (by omega) dense
  have hdsc : 10^8 * (2 : ℝ) ^ (N-d).primeFactors.card ≤ ((N-d : ℕ) : ℝ) := by
    exact_mod_cast (show 10^8 * 2 ^ (N-d).primeFactors.card ≤ N-d by omega)
  have hqR : (0 : ℝ) < ((N-d : ℕ) : ℝ) := by exact_mod_cast hq
  refine ⟨2^(N-d).primeFactors.card, fun a m => card_coprime_Ico_ge (N-d) a m hq, ?_⟩
  split
  · linarith
  · rename_i ho
    have h2 := regular_eight (by omega : 0 < 2*(N-d)) hreg.2
    rw [odd_totient ho, Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith

theorem dense_false {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v) (card : V.card = N - 1)
    (few : 128 * (insertions N V).card ≤ N) (hN : 2 ^ 100 < N) (ns : ¬ Strict N V)
    (dense : N < 256 * (insertions N V).card) : False := by
  classical
  -- `r ≥ 1`
  have hr : 0 < (insertions N V).card := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, Nat.mul_zero] at dense
    exact Nat.not_lt_zero _ dense
  -- the holes
  have hholes : (holes N V).card = (insertions N V).card := card_holes V pos card
  have hmem : ∀ q ∈ holes N V, 0 < q ∧ q < N ∧ q ∉ V := by
    intro q hq
    unfold holes at hq
    rw [Finset.mem_filter, Finset.mem_Ico] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2⟩
  -- regular and irregular holes
  obtain ⟨H, hHdef⟩ : ∃ H : Finset ℕ, H = (holes N V).filter (fun q => Both q) :=
    ⟨_, rfl⟩
  obtain ⟨I, hIdef⟩ : ∃ I : Finset ℕ, I = (holes N V).filter (fun q => ¬ Both q) :=
    ⟨_, rfl⟩
  have hHI : H.card + I.card = (insertions N V).card := by
    rw [hHdef, hIdef, ← hholes]
    exact Finset.card_filter_add_card_filter_not (s := holes N V) (fun q => Both q)
  have hHmem : ∀ q ∈ H, 0 < q ∧ q < N ∧ q ∉ V ∧ Both q := by
    intro q hq
    rw [hHdef, Finset.mem_filter] at hq
    obtain ⟨h0, hlt, hV⟩ := hmem q hq.1
    exact ⟨h0, hlt, hV, hq.2⟩
  have hImem : ∀ q ∈ I, 0 < q ∧ q < N ∧ q ∉ V ∧ ¬ Both q := by
    intro q hq
    rw [hIdef, Finset.mem_filter] at hq
    obtain ⟨h0, hlt, hV⟩ := hmem q hq.1
    exact ⟨h0, hlt, hV, hq.2⟩
  -- the irregular holes are few
  have hirr := exceptions (by omega) dense I (by
    intro q hq
    obtain ⟨h0, hlt, _, hn⟩ := hImem q hq
    exact ⟨h0, hlt, hn⟩)
  -- the least multipliers of the regular holes
  have hex : ∀ q : ℕ, ∃ k, q ∈ H → LeastPartner N V (N - q) k := by
    intro q
    by_cases hq : q ∈ H
    · obtain ⟨h0, hlt, hV, hreg⟩ := hHmem q hq
      have hqq : N - (N - q) = q := Nat.sub_sub_self (le_of_lt hlt)
      have hd0 : 0 < N - q := by omega
      have hdN : N - q < N := by omega
      have hole : N - (N - q) ∉ V := by rw [hqq]; exact hV
      have hreg' : Both (N - (N - q)) := by rw [hqq]; exact hreg
      obtain ⟨k, hk⟩ := paired V pos few hN ns dense hd0 hdN hole hreg'
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose K hK using hex
  have hH : ∀ q ∈ H, 0 < q ∧ q < N ∧ q ∉ V ∧ Regular q ∧
      LeastPartner N V (N - q) (K q) := by
    intro q hq
    obtain ⟨h0, hlt, hV, hreg⟩ := hHmem q hq
    exact ⟨h0, hlt, hV, hreg.1, hK q hq⟩
  have c1 := chain_step V pos hN ns dense H K hH (t := 2) (t' := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have c2 := chain_step V pos hN ns dense H K hH (t := 4) (t' := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have c3 := chain_step V pos hN ns dense H K hH (t := 8) (t' := 16)
    (by norm_num) (by norm_num) (by norm_num)
  have c4 := chain_step V pos hN ns dense H K hH (t := 16) (t' := 32)
    (by norm_num) (by norm_num) (by norm_num)
  have c5 := chain_step V pos hN ns dense H K hH (t := 32) (t' := 64)
    (by norm_num) (by norm_num) (by norm_num)
  have c6 := chain_step V pos hN ns dense H K hH (t := 64) (t' := 100)
    (by norm_num) (by norm_num) (by norm_num)
  have c7 := chain_step V pos hN ns dense H K hH (t := 100) (t' := 100)
    (by norm_num) (by norm_num) (by norm_num)
  -- every regular hole has multiplier `≥ 2`
  have hT2 : H.filter (fun q => 2 ≤ K q) = H := by
    apply Finset.filter_true_of_mem
    intro q hq
    have hlp := (hH q hq).2.2.2.2
    unfold LeastPartner at hlp
    exact hlp.1
  rw [hT2] at c1
  -- `n_s + T_s = h`
  have part : ∀ s : ℕ, ((H.filter (fun q => K q < s)).card : ℝ)
      + ((H.filter (fun q => s ≤ K q)).card : ℝ) = (H.card : ℝ) := by
    intro s
    have h := Finset.card_filter_add_card_filter_not (s := H) (fun q => K q < s)
    have h2 : H.filter (fun q => ¬ K q < s) = H.filter (fun q => s ≤ K q) :=
      Finset.filter_congr (fun q _ => not_lt)
    rw [h2] at h
    exact_mod_cast h
  have hr' : (1 : ℝ) ≤ ((insertions N V).card : ℝ) := by exact_mod_cast hr
  have hhb : (H.card : ℝ) + (I.card : ℝ) = ((insertions N V).card : ℝ) := by
    exact_mod_cast hHI
  norm_num at c1 c2 c3 c4 c5 c6 c7
  linarith only [c1, c2, c3, c4, c5, c6, c7, hirr, hhb, hr',
    part 4, part 8, part 16, part 32, part 64, part 100]

end Reduction.Third
