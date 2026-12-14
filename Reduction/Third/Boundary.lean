module

public import Reduction.Third.Classification

@[expose] public section

/-! The upper obstruction for the strict product condition. At N = 8,
replacing 6 by 12 gives a tight set with 2kd = N. -/

namespace Reduction
open Finset

def boundarySet : Finset ℕ := {1, 2, 3, 4, 5, 7, 12}

private lemma boundary_weak : ∃ t : ℝ, ∀ v ∈ boundarySet, 1/(8 : ℝ) ≤ distance v t := by
  refine ⟨1/8, ?_⟩
  intro v hv
  simp only [boundarySet, mem_insert, mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [distance, round_eq]

private lemma boundary_not_strict : ¬ Strict 8 boundarySet := by
  rintro ⟨t, ht⟩
  let x := |t - round t|
  have lower : 0 ≤ x := abs_nonneg _
  have upper : x ≤ 1/2 := abs_sub_round _
  -- Any strict point to the right of the left endpoint of a closed
  -- forbidden interval must also be to the right of its right endpoint.
  have step (v : ℕ) (z : ℤ) (hv : v ∈ boundarySet)
      (left : 8*(z : ℝ)-1 ≤ 8*v*x) : 8*(z : ℝ)+1 < 8*v*x := by
    by_contra! right
    apply not_le.mpr (ht v hv)
    unfold distance
    rcases le_or_gt 0 (t - (round t : ℝ)) with h | h
    · unfold x at left right
      rw [abs_of_nonneg h] at left right
      apply le_trans (round_le _ ((v : ℤ)*round t+z))
      push_cast
      rw [abs_le]
      constructor <;> linarith only [left, right]
    · unfold x at left right
      rw [abs_of_neg h] at left right
      apply le_trans (round_le _ ((v : ℤ)*round t-z))
      push_cast
      rw [abs_le]
      constructor <;> linarith only [left, right]
  have h1 := step 1 0 (by decide) (by norm_num; linarith only [lower])
  norm_num at h1
  have h2 := step 7 1 (by decide) (by norm_num; linarith only [h1])
  norm_num at h2
  have h3 := step 12 2 (by decide) (by norm_num; linarith only [h2])
  norm_num at h3
  have h4 := step 5 1 (by decide) (by norm_num; linarith only [h3])
  norm_num at h4
  have h5 := step 4 1 (by decide) (by norm_num; linarith only [h4])
  norm_num at h5
  have h6 := step 7 2 (by decide) (by norm_num; linarith only [h5])
  norm_num at h6
  have h7 := step 3 1 (by decide) (by norm_num; linarith only [h6])
  norm_num at h7
  have h8 := step 5 2 (by decide) (by norm_num; linarith only [h7])
  norm_num at h8
  have h9 := step 7 3 (by decide) (by norm_num; linarith only [h8])
  norm_num at h9
  have h10 := step 2 1 (by decide) (by norm_num; linarith only [h9])
  norm_num at h10
  linarith only [h10, upper]

theorem boundary_example : TightSet 8 boundarySet ∧ ¬ GCondition 8 boundarySet := by
  refine ⟨⟨boundary_weak, boundary_not_strict⟩, ?_⟩
  intro hg
  obtain ⟨k, hk, hkd, -⟩ := hg 2 (by decide) (by decide) (by decide)
  omega

/-- Universal replacement density for the specific criterion (G). -/
def AdmissibleDensity (c : ℝ) : Prop :=
  ∀ N : ℕ, 1 < N → ∀ V : Finset ℕ, (∀ v ∈ V, 0 < v) → V.card = N-1 →
    ((insertions N V).card : ℝ) ≤ c*N →
      (TightSet N V ↔ GCondition N V) ∧ (¬ GCondition N V → Strict N V)

theorem density_bounds : AdmissibleDensity (1/128) ∧ ∀ c, AdmissibleDensity c → c < 1/8 := by
  constructor
  · intro N hN V pos card few
    apply classification128 hN V pos card
    have h : (128 : ℝ)*((insertions N V).card : ℝ) ≤ N := by linarith
    exact_mod_cast h
  · intro c hc
    by_contra! h
    have hi : (insertions 8 boundarySet).card = 1 := by decide
    have hpos : ∀ v ∈ boundarySet, 0 < v := by decide
    have hset := hc 8 (by decide) boundarySet hpos (by decide) (by rw [hi]; push_cast; linarith)
    exact boundary_example.2 (hset.1.mp boundary_example.1)

end Reduction
