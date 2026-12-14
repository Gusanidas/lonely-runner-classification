module

public import Reduction.Large.Moments

@[expose] public section

/-! Global count of irregular moduli. With X = N all moment weights equal
one on [1,N). We only need this bound when N < 256r. -/

namespace Reduction.Third
open Finset

def Both (q : ℕ) : Prop := Regular q ∧ Regular (2*q)

/-- The Markov majorant of the indicator of an irregular modulus `q`. -/
private noncomputable def markovTerm (N X q : ℕ) : ℝ :=
  wt N X q * ((ratioA q / 8) ^ 160 + (ratioB q / (7 / 5)) ^ 160)

private lemma markovTerm_nonneg (N X q : ℕ) : 0 ≤ markovTerm N X q := by
  have hA : 0 ≤ ratioA q := div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg _)
  have hB : 0 ≤ ratioB q := le_trans zero_le_one (one_le_ratioB q)
  unfold markovTerm
  exact mul_nonneg (wt_nonneg _ _ _)
    (add_nonneg (pow_nonneg (div_nonneg hA (by norm_num)) _)
      (pow_nonneg (div_nonneg hB (by norm_num)) _))


private lemma one_le_markov {N q : ℕ} (hq : 0 < q) (hlt : q < N)
    (hreg : ¬ Regular q) : 1 ≤ markovTerm N N q := by
  have hw : wt N N q = 1 := by
    have hpos : (0 : ℝ) < ((N-q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    apply min_eq_left
    exact one_le_pow₀ ((one_le_div hpos).mpr (by exact_mod_cast Nat.sub_le N q))
  have hA1 := one_le_ratioA hq
  have hB1 := one_le_ratioB q
  unfold markovTerm
  rw [hw, one_mul]
  unfold Regular at hreg
  generalize ratioA q = A at hA1 hreg ⊢
  generalize ratioB q = B at hB1 hreg ⊢
  have hPA : 0 ≤ (A / 8) ^ 160 := pow_nonneg (by linarith) _
  have hPB : 0 ≤ (B / (7 / 5)) ^ 160 := pow_nonneg (by linarith) _
  have hS1 : 1 ≤ (A / 8) ^ 160 + (B / (7 / 5)) ^ 160 := by
    rcases not_and_or.mp hreg with h | h
    · have h1 : 1 ≤ A / 8 := by rw [le_div_iff₀ (by norm_num)]; linarith [not_le.mp h]
      have := one_le_pow₀ (n := 160) h1
      linarith
    · have h1 : 1 ≤ B / (7 / 5) := by rw [le_div_iff₀ (by norm_num)]; linarith [not_le.mp h]
      have := one_le_pow₀ (n := 160) h1
      linarith
  exact hS1

private lemma sum_markov_eq (N X : ℕ) :
    ∑ q ∈ Ico 1 N, markovTerm N X q
      = (1 / 8 : ℝ) ^ 160 * ∑ q ∈ Ico 1 N, wt N X q * ratioA q ^ 160
        + (5 / 7 : ℝ) ^ 160 * ∑ q ∈ Ico 1 N, wt N X q * ratioB q ^ 160 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold markovTerm
  have e1 : ratioA q / 8 = (1 / 8) * ratioA q := by ring
  have e2 : ratioB q / (7 / 5) = (5 / 7) * ratioB q := by ring
  rw [e1, e2, mul_pow, mul_pow]
  generalize (1 / 8 : ℝ) ^ 160 = a
  generalize (5 / 7 : ℝ) ^ 160 = b
  ring


private lemma final_count {card SA SB N a b MA K1 K2 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hN0 : 0 ≤ N)
    (hc : card ≤ a * SA + b * SB)
    (hA : SA ≤ 2 * N * MA + min (N * MA) K1)
    (hB : SB ≤ 2 * N * 2981 + min (N * 2981) K2)
    (ca : a * MA ≤ 1 / 10 ^ 19) (cb : b * 2981 ≤ 1 / 10 ^ 19) :
    10 ^ 15 * card ≤ N := by
  have hA' : SA ≤ (2 * N + N) * MA := by
    have := min_le_left (N * MA) K1
    linarith
  have hB' : SB ≤ (2 * N + N) * 2981 := by
    have := min_le_left (N * 2981) K2
    linarith
  have hXN : 0 ≤ 2 * N + N := by linarith
  have e1 : a * SA ≤ (2 * N + N) * (1 / 10 ^ 19) := by
    calc a * SA ≤ a * ((2 * N + N) * MA) := mul_le_mul_of_nonneg_left hA' ha
      _ = (2 * N + N) * (a * MA) := by ring
      _ ≤ (2 * N + N) * (1 / 10 ^ 19) := mul_le_mul_of_nonneg_left ca hXN
  have e2 : b * SB ≤ (2 * N + N) * (1 / 10 ^ 19) := by
    calc b * SB ≤ b * ((2 * N + N) * 2981) := mul_le_mul_of_nonneg_left hB' hb
      _ = (2 * N + N) * (b * 2981) := by ring
      _ ≤ (2 * N + N) * (1 / 10 ^ 19) := mul_le_mul_of_nonneg_left cb hXN
  linarith


private lemma rare {N : ℕ} (hN : 1 ≤ N) (D : Finset ℕ)
    (hD : ∀ q ∈ D, 0 < q ∧ q < N ∧ ¬ Regular q) :
    10 ^ 15 * (D.card : ℝ) ≤ N := by
  have hsub : D ⊆ Ico 1 N := fun q hq => mem_Ico.mpr ⟨(hD q hq).1, (hD q hq).2.1⟩
  have hcard : (D.card : ℝ) ≤ ∑ q ∈ Ico 1 N, markovTerm N N q := by
    calc (D.card : ℝ) = ∑ _q ∈ D, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ D, markovTerm N N q := by
        apply sum_le_sum
        intro q hq
        obtain ⟨h0, hlt, hn⟩ := hD q hq
        exact one_le_markov h0 hlt hn
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => markovTerm_nonneg N N q
  rw [sum_markov_eq] at hcard
  have hA := moment_A (N := N) hN
  have hB := moment_B (N := N) hN
  have ha : (0 : ℝ) ≤ (1 / 8) ^ 160 := by positivity
  have hb : (0 : ℝ) ≤ (5 / 7) ^ 160 := by positivity
  have ca : (1 / 8 : ℝ) ^ 160 * (7 / 10 ^ 24 * 8 ^ 160 * 2981) ≤ 1 / 10 ^ 19 := by norm_num
  have cb : (5 / 7 : ℝ) ^ 160 * 2981 ≤ 1 / 10 ^ 19 := by norm_num

  exact final_count ha hb (Nat.cast_nonneg N) hcard hA hB ca cb

theorem exceptions {N r : ℕ} (hN : 0 < N) (dense : N < 256*r) (I : Finset ℕ)
    (hI : ∀ q ∈ I, 0 < q ∧ q < N ∧ ¬ Both q) : 10 ^ 9 * (I.card : ℝ) ≤ r := by
  classical
  let A := I.filter (fun q => ¬ Regular q)
  let B := I.filter (fun q => Regular q)
  have hAB : A.card + B.card = I.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (s := I) Regular
  have hA := rare (N := N) hN A (by
    intro q hq
    obtain ⟨hi, hn⟩ := mem_filter.mp hq
    exact ⟨(hI q hi).1, (hI q hi).2.1, hn⟩)
  have hB := rare (N := 2*N) (by omega) (B.image (fun q => 2*q)) (by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hm
    obtain ⟨hi, hg⟩ := mem_filter.mp hq
    obtain ⟨h0, hlt, hn⟩ := hI q hi
    exact ⟨by omega, by omega, fun hh => hn ⟨hg, hh⟩⟩)
  have hi : (B.image (fun q => 2*q)).card = B.card := by
    apply card_image_of_injOn
    intro a _ b _ he
    change 2*a = 2*b at he
    omega
  rw [hi] at hB
  push_cast at hB
  have hd : (N : ℝ) < 256*r := by exact_mod_cast dense
  rw [← hAB, Nat.cast_add]
  linarith [Nat.cast_nonneg (α := ℝ) r]

end Reduction.Third
