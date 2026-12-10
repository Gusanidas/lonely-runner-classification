module

public import Reduction.Overlap

/-! Inequality (1) of the paper, in contrapositive form. -/

@[expose] public section

namespace Reduction

open MeasureTheory

private lemma eqSet_countable {N q p v : ℕ} (hq : 0 < q) (hN : 0 < N) (hv : 0 < v) :
    {x : ℝ | distance v (time N q p x) = 1 / (N : ℝ)}.Countable := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  refine (Set.countable_range (fun zb : ℤ × Bool =>
    ((((zb.1 : ℝ) + (if zb.2 then 1 else -1) / (N : ℝ)) / v) - (p : ℝ) / q) * ((q : ℝ) * N))).mono ?_
  intro x hx
  simp only [Set.mem_ofPred_eq, distance] at hx
  have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  rcases (abs_eq h0).1 hx with h | h
  · refine ⟨(round ((v : ℝ) * time N q p x), true), ?_⟩
    have ht : time N q p x = ((round ((v : ℝ) * time N q p x) : ℝ) + 1 / (N : ℝ)) / v := by
      rw [eq_div_iff hv'.ne']
      linarith
    simp only [ite_true]
    rw [← ht]
    unfold time
    field_simp
    ring
  · refine ⟨(round ((v : ℝ) * time N q p x), false), ?_⟩
    have ht : time N q p x = ((round ((v : ℝ) * time N q p x) : ℝ) + (-1) / (N : ℝ)) / v := by
      rw [eq_div_iff hv'.ne', neg_div]
      linarith
    simp only [Bool.false_eq_true, ite_false]
    rw [← ht]
    unfold time
    field_simp
    ring

/-- If every speed outside `B` is good on the windows and the windows are longer
than the speeds of `B` can block, some time is strict. -/
theorem strict_of_length {ι : Type*} {N q : ℕ} {C : ℝ} (V B : Finset ℕ)
    (pos : ∀ v ∈ V, 0 < v) (hB : B ⊆ V)
    (hq : 0 < q) (hqN : q < N) (hC : 0 ≤ C)
    (S : Finset ι) (c : ι → ℕ) (hc : ∀ i ∈ S, c i < q ∧ (c i).Coprime q)
    (inj : Set.InjOn c S)
    (X : ι → Set ℝ) (hX : ∀ i ∈ S, X i ⊆ Set.Icc 0 C)
    (good : ∀ v ∈ V, v ∉ B → ∀ i ∈ S, ∀ x ∈ X i,
      1 / (N : ℝ) ≤ distance v (time N q (c i) x))
    (center : ∀ w ∈ B, q ∣ w → ∀ i ∈ S, ∀ x ∈ X i, (q : ℝ) ≤ w * x)
    (len : ENNReal.ofReal (2 * B.card * q * C / N) < ∑ i ∈ S, volume (X i)) :
    Strict N V := by
  by_contra hS
  unfold Strict at hS
  push Not at hS
  have hN : 0 < N := lt_trans hq hqN
  have key : ∀ i ∈ S, volume (X i) ≤
      ∑ w ∈ B, volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)} := by
    intro i hi
    have hsub : X i ⊆ (⋃ w ∈ B, {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)}) ∪
        (⋃ v ∈ (V : Set ℕ), {x : ℝ | distance v (time N q (c i) x) = 1 / (N : ℝ)}) := by
      intro x hx
      obtain ⟨v, hvV, hv⟩ := hS (time N q (c i) x)
      by_cases hvB : v ∈ B
      · left
        exact Set.mem_biUnion hvB ⟨hx, hv⟩
      · right
        exact Set.mem_biUnion (Finset.mem_coe.2 hvV) (le_antisymm hv (good v hvV hvB i hi x hx))
    have hnull : volume (⋃ v ∈ (V : Set ℕ),
        {x : ℝ | distance v (time N q (c i) x) = 1 / (N : ℝ)}) = 0 :=
      (Set.Countable.biUnion V.countable_toSet
        (fun v hv => eqSet_countable hq hN (pos v (Finset.mem_coe.1 hv)))).measure_zero _
    calc volume (X i) ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ = volume (⋃ w ∈ B, {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)}) := by
        rw [hnull, add_zero]
      _ ≤ _ := measure_biUnion_finset_le _ _
  have h1 : ∑ i ∈ S, volume (X i) ≤ ENNReal.ofReal (2 * B.card * q * C / N) := by
    calc ∑ i ∈ S, volume (X i)
        ≤ ∑ i ∈ S, ∑ w ∈ B,
            volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)} :=
          Finset.sum_le_sum key
      _ = ∑ w ∈ B, ∑ i ∈ S,
            volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)} :=
          Finset.sum_comm
      _ ≤ ∑ _w ∈ B, ENNReal.ofReal (2 * q * C / N) :=
          Finset.sum_le_sum (fun w hw =>
            blocked_le hq hqN (pos w (hB hw)) hC S c hc inj X hX (center w hw))
      _ = ENNReal.ofReal (2 * B.card * q * C / N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : (2 * (B.card : ℝ) * q * C / N) = (B.card : ℝ) * (2 * q * C / N) := by ring
          rw [this, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact absurd len (not_lt.2 h1)

end Reduction
