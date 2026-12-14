module

public import Spectrum.Assembly
public import Spectrum.Task1.Main
public import Spectrum.Task2.Main
public import Spectrum.Task3.Classification

@[expose] public section

/-! Closed one-in-32 classification. The sparse inverse argument and the
dyadic prime supply are only needed in the separate inverse theorem. -/
set_option autoImplicit false

namespace Spectrum.Work5
open Reduction

/-- For 32r ≤ N, separation at 1/N, equality exactly under (G), and
strict separation otherwise. -/
theorem classification : ClassificationGoal :=
  classification32 Work1.result Work2.result Work3.classification

/-- Time-existence form, with the same hypotheses as the one-in-128 result
apart from the improved edit allowance. -/
theorem lonelyRunner32 {N : ℕ} (hN : 1 < N) (V : Speeds) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 32 * (insertions N V).card ≤ N) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / (N : ℝ) ≤ distance v t :=
  (classification N hN V pos card few).2.2

theorem density : AdmissibleDensity (1/32) ∧ ∀ c, AdmissibleDensity c → c < 1/8 :=
  density32 Work1.result Work2.result Work3.classification

end Spectrum.Work5
