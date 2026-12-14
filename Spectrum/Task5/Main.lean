module

public import Spectrum.Task5.Classification
public import Spectrum.Task3.Main
public import Spectrum.Task4.Dyadic

@[expose] public section

/-! The one-in-32 inverse theorem uses only the dyadic primes from task 4.
The exact spectrum and the per-set peak rule are independent of this assembly. -/
set_option autoImplicit false

namespace Spectrum.Work5
open Reduction Finset

/-- Every edited low set has a partner family with the original product
bound at all deficits d ≥ 2. There is no cap on the top multiplier. -/
theorem inverse : InverseGoal :=
  inverse32 Work1.result Work2.result Work3.result Work4.dyadic

theorem result : ClassificationGoal ∧ InverseGoal := ⟨classification, inverse⟩

/-- Restrict the full family to the missing baseline speeds. Every insertion
has a preimage, which cannot be a retained speed. Equal counts then give
a bijection, including for the empty matching. -/
theorem matching {M : ℕ} {V : Speeds} {K : ℕ → ℕ}
    (valid : Valid M V) (pair : Paired M V K) :
    Set.BijOn (fun q => K (M+1-q) * q) (holes (M+1) V) (insertions (M+1) V) := by
  have count := card_holes (N := M+1) V valid.1 valid.2.1
  apply (image_eq_iff_bijOn_of_card count.le).mp
  symm
  refine eq_of_subset_of_card_le ?_ (card_image_le.trans count.le)
  intro v hv
  obtain ⟨mem, large⟩ := mem_filter.mp hv
  rw [pair.image] at mem
  obtain ⟨d, hd, rfl⟩ := mem_image.mp mem
  obtain ⟨lo, hi⟩ := mem_Ico.mp hd
  have missing : M+1-d ∉ V := by
    intro h
    rw [(pair.retained d lo (by omega)).mp h, one_mul] at large
    omega
  refine mem_image.mpr ⟨M+1-d, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, missing⟩, ?_⟩
  rw [show M+1-(M+1-d) = d by omega]

/-- Paper form with M = N-1. This also covers a low set with no insertions. -/
theorem low_matching {M : ℕ} {V : Speeds} (valid : Valid M V) (low : Low M V) :
    ∃ K, Paired M V K ∧
      Set.BijOn (fun q => K (M+1-q) * q) (holes (M+1) V) (insertions (M+1) V) := by
  have pairs : ∃ K, Paired M V K := by
    rcases Nat.eq_zero_or_pos (insertions (M+1) V).card with none | edited
    · exact ⟨_, baseline valid none⟩
    exact inverse M V ⟨valid, edited, low⟩
  obtain ⟨K, pair⟩ := pairs
  exact ⟨K, pair, matching valid pair⟩

end Spectrum.Work5
