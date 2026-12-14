module

public import Spectrum.Task5.Main
public import Spectrum.Task4.Main

@[expose] public section

namespace Spectrum.Work5

/-- The exact spectrum below `1/M` in the one-in-32 range, including
the zero-edit case. `Realized` and `Level` both use `M = N - 1`. -/
theorem exactSpectrum : SpectrumGoal :=
  spectrum32 Work1.result Work2.result Work3.result Work4.result

/-- Every level occurs with at most one edit. Thus the original edit
budget and its restriction to at most one edit give the same values. -/
theorem realized_iff_at_most_one_edit {M : ℕ} (hm : 31 ≤ M) (x : ℝ) :
    Realized M x ↔ ∃ V, Valid M V ∧ (Reduction.insertions (M+1) V).card ≤ 1 ∧
      Low M V ∧ Peak V x := by
  constructor
  · exact fun h => Work4.result.2.2 M hm x ((exactSpectrum M hm x).mp h)
  · rintro ⟨V, valid, _, low, peak⟩
    exact ⟨V, valid, low, peak⟩

#print axioms exactSpectrum
#print axioms realized_iff_at_most_one_edit

end Spectrum.Work5
