module

public import Spectrum.Task29.Assembly
public import Spectrum.Task29.Certificates
public import Spectrum.Task29.Elimination

@[expose] public section

/-! Integration of the independent one-in-29 assignments. -/
set_option autoImplicit false

namespace Spectrum.Work29
open Reduction

theorem inverse_of_remaining (short : ShortChecks29 Work2.profiles)
    (force : CertificateGoal29 → LocalGoal29) (smallPrimes : SmallPrimeGoal29)
    (restore : SmallPrimeGoal29 → RestoreGoal29) (smallCounts : SmallCountGoal29)
    (exceptional : ExceptionalGoal29) (units : UnitsGoal29)
    (cover : LocalGoal29 → ExceptionalGoal29 → UnitsGoal29 → DenseGoal29) :
    InverseGoal29 := by
  have localPartners := force (certificate_of_short short)
  exact inverse localPartners (restore smallPrimes) smallCounts
    (denseImpossible (cover localPartners exceptional units))

theorem result_of_remaining (short : ShortChecks29 Work2.profiles)
    (force : CertificateGoal29 → LocalGoal29) (smallPrimes : SmallPrimeGoal29)
    (restore : SmallPrimeGoal29 → RestoreGoal29) (smallCounts : SmallCountGoal29)
    (exceptional : ExceptionalGoal29) (units : UnitsGoal29)
    (cover : LocalGoal29 → ExceptionalGoal29 → UnitsGoal29 → DenseGoal29)
    (newRule : RuleStripGoal29) :
    ClassificationGoal29 ∧ InverseGoal29 ∧ RuleGoal29 ∧ SpectrumGoal29 := by
  have inv := inverse_of_remaining short force smallPrimes restore smallCounts exceptional units cover
  have perSet := rule newRule
  exact ⟨classification inv, inv, perSet, exactSpectrum inv perSet⟩

theorem lonelyRunner29 (cls : ClassificationGoal29) {N : ℕ} (hN : 1 < N)
    (V : Speeds) (pos : ∀ v ∈ V, 0 < v) (card : V.card = N-1)
    (few : 29 * (insertions N V).card ≤ N) : Reaches V (1 / (N : ℝ)) :=
  (cls N hN V pos card few).2.2

theorem density (cls : ClassificationGoal29) :
    AdmissibleDensity (1/29) ∧ ∀ c, AdmissibleDensity c → c < 1/8 := by
  refine ⟨?_, density_bounds.2⟩
  intro N hN V pos card few
  have lim : (29 : ℝ) * ((insertions N V).card : ℝ) ≤ N := by linarith
  have result := cls N hN V pos card (by exact_mod_cast lim)
  exact ⟨result.1, result.2.1⟩

end Spectrum.Work29
