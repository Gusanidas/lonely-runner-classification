module

public import Spectrum.Contracts

@[expose] public section

/-! Shift the two existing dense-range arguments in Reduction.Large.Dense
and Reduction.Third.Dense from N-1 speeds to N speeds. The chain steps
are unchanged. The count of discarded rows increases by exactly one. -/
namespace Spectrum.Work3
open Reduction Finset

theorem shifted_holes {N : ℕ} (V : Speeds) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N) (hN : 0 < N) :
    (holes N V).card + 1 = (insertions N V).card := by
  unfold holes insertions
  have h1 : (V.filter (fun v => N ≤ v)).card + (V.filter (fun v => ¬ N ≤ v)).card = V.card :=
    card_filter_add_card_filter_not (fun v => N ≤ v)
  have h2 : ((Ico 1 N).filter (fun v => v ∈ V)).card +
      ((Ico 1 N).filter (fun v => ¬ v ∈ V)).card = (Ico 1 N).card :=
    card_filter_add_card_filter_not (fun v => v ∈ V)
  have h3 : V.filter (fun v => ¬ N ≤ v) = (Ico 1 N).filter (fun v => v ∈ V) := by
    ext v
    rw [mem_filter, mem_filter, mem_Ico]
    constructor
    · rintro ⟨hv, hlt⟩
      have := pos v hv
      exact ⟨⟨by omega, by omega⟩, hv⟩
    · rintro ⟨⟨_, hlt⟩, hv⟩
      exact ⟨hv, by omega⟩
  have h4 : (Ico 1 N).card = N - 1 := Nat.card_Ico 1 N
  rw [h3] at h1
  omega

private theorem partition {N : ℕ} (V : Speeds) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N) (hN : 0 < N) (P : ℕ → Prop) :
    ∃ H I : Finset ℕ, (H.card : ℝ) + (I.card : ℝ) + 1 = ((insertions N V).card : ℝ) ∧
      (∀ q ∈ H, 0 < q ∧ q < N ∧ q ∉ V ∧ P q) ∧
      (∀ q ∈ I, 0 < q ∧ q < N ∧ q ∉ V ∧ ¬ P q) := by
  classical
  refine ⟨(holes N V).filter P, (holes N V).filter (fun q => ¬ P q), ?_, ?_, ?_⟩
  · have parts := card_filter_add_card_filter_not (s := holes N V) P
    exact_mod_cast (congrArg (· + 1) parts).trans (shifted_holes V pos card hN)
  all_goals
    intro q hq
    simp only [holes, mem_filter, mem_Ico] at hq
    exact ⟨hq.1.1.1, hq.1.1.2, hq.1.2, hq.2⟩

private theorem counts (H : Finset ℕ) (K : ℕ → ℕ) (s : ℕ) :
    ((H.filter (fun q => K q < s)).card : ℝ) +
      ((H.filter (fun q => s ≤ K q)).card : ℝ) = (H.card : ℝ) := by
  have h := card_filter_add_card_filter_not (s := H) (fun q => K q < s)
  simp only [not_lt] at h
  exact_mod_cast h

private theorem lower {N r : ℕ} (hN : 2 ^ 100 < N)
    (dense : N < 100 * (Nat.log 2 N + 1) * r) : (10 : ℝ)^12 ≤ r := by
  have h := err_small hN (by decide : 0 < 1) (by omega) dense
  have k : 0 < 2 ^ (Nat.primeFactors 1).card := by positivity
  exact_mod_cast (show 10^12 ≤ r by omega)

private theorem lower_case {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v) (card : V.card = N)
    (few : 256 * (insertions N V).card ≤ N) (hN : 2 ^ 100 < N) (ns : ¬ Strict N V)
    (dense : N < 100 * (Nat.log 2 N + 1) * (insertions N V).card) : False := by
  classical
  -- `r ≥ 1`
  have hr : 0 < (insertions N V).card := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, Nat.mul_zero] at dense
    exact Nat.not_lt_zero _ dense
  have hr' := lower hN dense
  obtain ⟨H,I,hhb,hHmem,hImem⟩ := partition V pos card (by omega) Regular
  -- the irregular holes are few
  have hDcard : (I.image (fun q => N - q)).card = I.card := by
    apply Finset.card_image_of_injOn
    intro q hq q' hq' hqq'
    have h1 := (hImem q (Finset.mem_coe.mp hq)).2.1
    have h2 := (hImem q' (Finset.mem_coe.mp hq')).2.1
    have h3 : N - q = N - q' := hqq'
    omega
  have hD : ∀ d ∈ I.image (fun q => N - q), 0 < d ∧ d < N ∧ ¬ Regular (N - d) ∧
      (d : ℝ) ≤ 33 * ((insertions N V).card : ℝ) * ratioA (N - d) := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨h0, hlt, hV, hnreg⟩ := hImem q hq
    have hqq : N - (N - q) = q := Nat.sub_sub_self (le_of_lt hlt)
    have hd0 : 0 < N - q := by omega
    have hdN : N - q < N := by omega
    have hole : N - (N - q) ∉ V := by rw [hqq]; exact hV
    refine ⟨hd0, hdN, ?_, hole_deficit_le V pos hN ns dense hd0 hdN hole⟩
    rw [hqq]; exact hnreg
  have hirr : 200000 * ((I.image (fun q => N - q)).card : ℝ)
      ≤ ((insertions N V).card : ℝ) :=
    card_irregular_le hN hr dense (I.image (fun q => N - q)) hD
  rw [hDcard] at hirr
  -- the least multipliers of the regular holes
  have hex : ∀ q : ℕ, ∃ k, q ∈ H → LeastPartner N V (N - q) k := by
    intro q
    by_cases hq : q ∈ H
    · obtain ⟨h0, hlt, hV, hreg⟩ := hHmem q hq
      have hqq : N - (N - q) = q := Nat.sub_sub_self (le_of_lt hlt)
      have hd0 : 0 < N - q := by omega
      have hdN : N - q < N := by omega
      have hole : N - (N - q) ∉ V := by rw [hqq]; exact hV
      have hreg' : Regular (N - (N - q)) := by rw [hqq]; exact hreg
      obtain ⟨k, hk⟩ := regular_paired V pos few hN ns dense hd0 hdN hole hreg'
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose K hK using hex
  have hH : ∀ q ∈ H, 0 < q ∧ q < N ∧ q ∉ V ∧ Regular q ∧
      LeastPartner N V (N - q) (K q) := by
    intro q hq
    obtain ⟨h0, hlt, hV, hreg⟩ := hHmem q hq
    exact ⟨h0, hlt, hV, hreg, hK q hq⟩
  -- the five steps of the recursion
  have c1 := chain_step V pos few hN ns dense H K hH (t := 2) (t' := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have c2 := chain_step V pos few hN ns dense H K hH (t := 4) (t' := 14)
    (by norm_num) (by norm_num) (by norm_num)
  have c3 := chain_step V pos few hN ns dense H K hH (t := 14) (t' := 69)
    (by norm_num) (by norm_num) (by norm_num)
  have c4 := chain_step V pos few hN ns dense H K hH (t := 69) (t' := 100)
    (by norm_num) (by norm_num) (by norm_num)
  have c5 := chain_step V pos few hN ns dense H K hH (t := 100) (t' := 100)
    (by norm_num) (by norm_num) (by norm_num)
  -- every regular hole has multiplier `≥ 2`
  have hT2 : H.filter (fun q => 2 ≤ K q) = H := by
    apply Finset.filter_true_of_mem
    intro q hq
    have hlp := (hH q hq).2.2.2.2
    unfold LeastPartner at hlp
    exact hlp.1
  rw [hT2] at c1
  norm_num at c1 c2 c3 c4 c5
  linarith only [c1, c2, c3, c4, c5, hirr, hhb, hr',
    counts H K 4, counts H K 14, counts H K 69, counts H K 100]

section
open Reduction.Third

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

private theorem upper {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v) (card : V.card = N)
    (few : 128 * (insertions N V).card ≤ N) (hN : 2 ^ 100 < N) (ns : ¬ Strict N V)
    (dense : N < 256 * (insertions N V).card) : False := by
  classical
  have hr : (10 : ℝ)^12 ≤ ((insertions N V).card : ℝ) := by
    exact_mod_cast (show 10^12 ≤ (insertions N V).card by omega)
  obtain ⟨H,I,hhb,hHmem,hImem⟩ := partition V pos card (by omega) Both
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
  have c1 := Third.chain_step V pos hN ns dense H K hH (t := 2) (t' := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have c2 := Third.chain_step V pos hN ns dense H K hH (t := 4) (t' := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have c3 := Third.chain_step V pos hN ns dense H K hH (t := 8) (t' := 16)
    (by norm_num) (by norm_num) (by norm_num)
  have c4 := Third.chain_step V pos hN ns dense H K hH (t := 16) (t' := 32)
    (by norm_num) (by norm_num) (by norm_num)
  have c5 := Third.chain_step V pos hN ns dense H K hH (t := 32) (t' := 64)
    (by norm_num) (by norm_num) (by norm_num)
  have c6 := Third.chain_step V pos hN ns dense H K hH (t := 64) (t' := 100)
    (by norm_num) (by norm_num) (by norm_num)
  have c7 := Third.chain_step V pos hN ns dense H K hH (t := 100) (t' := 100)
    (by norm_num) (by norm_num) (by norm_num)
  -- every regular hole has multiplier `≥ 2`
  have hT2 : H.filter (fun q => 2 ≤ K q) = H := by
    apply Finset.filter_true_of_mem
    intro q hq
    have hlp := (hH q hq).2.2.2.2
    unfold LeastPartner at hlp
    exact hlp.1
  rw [hT2] at c1
  norm_num at c1 c2 c3 c4 c5 c6 c7
  linarith only [c1, c2, c3, c4, c5, c6, c7, hirr, hhb, hr,
    counts H K 4, counts H K 8, counts H K 16, counts H K 32, counts H K 64, counts H K 100]

end

theorem middle : MiddleGoal := by
  intro N V h hN few dense
  rcases le_or_gt (256 * (insertions N V).card) N with small | big
  · exact lower_case V h.valid.1 h.valid.2.1 small hN h.notStrict dense
  exact upper V h.valid.1 h.valid.2.1 few hN h.notStrict big

end Spectrum.Work3
