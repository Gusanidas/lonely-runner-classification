module

public import Reduction.Large.Holes
public import Reduction.Large.Irregular
public import Reduction.Large.Chain

/-! §6, conclusion: in the dense range `r > N / (100 (1 + s))` no set is non-strict.
Nearly all holes are regular, so nearly all insertions are their partners; the
recursion (6) along `(2,4), (4,14), (14,69), (69,100), (100,100)` then bounds the
number of regular holes by `86167 (b_0 + r/400000) < r - b_0`. -/

@[expose] public section

namespace Reduction

open Finset

/-- The linear system produced by the five applications of the recursion (6) is
infeasible. Here `h` counts the regular holes, `b` the irregular ones, `T_s` the
regular holes with multiplier `≥ s` and `n_s` those with multiplier `< s`. -/
private theorem dense_arith {r h b T4 T14 T69 T100 n4 n14 n69 n100 : ℝ}
    (hr : 1 ≤ r) (hbr : 200000 * b ≤ r) (hhb : h + b = r)
    (p4 : n4 + T4 = h) (p14 : n14 + T14 = h) (p69 : n69 + T69 = h)
    (p100 : n100 + T100 = h)
    (c1 : (3465 / 10000 * ((2 : ℕ) : ℝ) - 1 / 2) * h ≤ 24 * (r - n4) + 6 * r / 10 ^ 5)
    (c2 : (3465 / 10000 * ((4 : ℕ) : ℝ) - 1 / 2) * T4 ≤ 24 * (r - n14) + 6 * r / 10 ^ 5)
    (c3 : (3465 / 10000 * ((14 : ℕ) : ℝ) - 1 / 2) * T14
      ≤ 24 * (r - n69) + 6 * r / 10 ^ 5)
    (c4 : (3465 / 10000 * ((69 : ℕ) : ℝ) - 1 / 2) * T69
      ≤ 24 * (r - n100) + 6 * r / 10 ^ 5)
    (c5 : (3465 / 10000 * ((100 : ℕ) : ℝ) - 1 / 2) * T100
      ≤ 24 * (r - n100) + 6 * r / 10 ^ 5) : False := by
  norm_num at c1 c2 c3 c4 c5
  -- `β = b + r / 400000`; eliminate `T_100, T_69, T_14, T_4` in turn.
  have e100 : T100 ≤ 2365 / 1000 * (b + r / 400000) := by linarith
  have e69 : T69 ≤ 345 / 100 * (b + r / 400000) := by linarith
  have e14 : T14 ≤ 2455 / 100 * (b + r / 400000) := by linarith
  have e4 : T4 ≤ 692 * (b + r / 400000) := by linarith
  have e2 : h ≤ 86167 * (b + r / 400000) := by linarith
  linarith

theorem dense_false {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v) (card : V.card = N - 1)
    (few : 256 * (insertions N V).card ≤ N) (hN : 2 ^ 100 < N) (ns : ¬ Strict N V)
    (dense : N < 100 * (Nat.log 2 N + 1) * (insertions N V).card) : False := by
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
  obtain ⟨H, hHdef⟩ : ∃ H : Finset ℕ, H = (holes N V).filter (fun q => Regular q) :=
    ⟨_, rfl⟩
  obtain ⟨I, hIdef⟩ : ∃ I : Finset ℕ, I = (holes N V).filter (fun q => ¬ Regular q) :=
    ⟨_, rfl⟩
  have hHI : H.card + I.card = (insertions N V).card := by
    rw [hHdef, hIdef, ← hholes]
    exact Finset.card_filter_add_card_filter_not (s := holes N V) (fun q => Regular q)
  have hHmem : ∀ q ∈ H, 0 < q ∧ q < N ∧ q ∉ V ∧ Regular q := by
    intro q hq
    rw [hHdef, Finset.mem_filter] at hq
    obtain ⟨h0, hlt, hV⟩ := hmem q hq.1
    exact ⟨h0, hlt, hV, hq.2⟩
  have hImem : ∀ q ∈ I, 0 < q ∧ q < N ∧ q ∉ V ∧ ¬ Regular q := by
    intro q hq
    rw [hIdef, Finset.mem_filter] at hq
    obtain ⟨h0, hlt, hV⟩ := hmem q hq.1
    exact ⟨h0, hlt, hV, hq.2⟩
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
  exact dense_arith hr' hirr hhb (part 4) (part 14) (part 69) (part 100) c1 c2 c3 c4 c5

end Reduction
