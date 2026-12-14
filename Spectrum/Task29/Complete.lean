module

public import Spectrum.Task29.Main
public import Spectrum.Task29.Finite.Main
public import Spectrum.Task29.Local.Main
public import Spectrum.Task29.Sieve.Main
public import Spectrum.Task29.Dense.Main
public import Spectrum.Task29.Restore.Main
public import Spectrum.Task29.Rule.Main

@[expose] public section

set_option autoImplicit false

namespace Spectrum.Work29
open Reduction

/-- All four conclusions at the one-in-29 budget. -/
theorem result : ClassificationGoal29 ∧ InverseGoal29 ∧ RuleGoal29 ∧ SpectrumGoal29 :=
  result_of_remaining Finite.short Local.result Finite.primes Restore.result Finite.smallCounts
    Sieve.exceptional Sieve.units Dense.result Rule.result

theorem classification29 : ClassificationGoal29 := result.1

theorem inverse29 : InverseGoal29 := result.2.1

theorem rule29 : RuleGoal29 := result.2.2.1

theorem exactSpectrum29 : SpectrumGoal29 := result.2.2.2

/-- At low separation the partners give a bijection from the holes to the insertions. -/
theorem matching29 {M : ℕ} {V : Speeds} (valid : Valid29 M V) (low : Low M V) :
    ∃ K, Paired M V K ∧
      Set.BijOn (fun q => K (M+1-q)*q) (holes (M+1) V) (insertions (M+1) V) :=
  low_matching inverse29 valid low

theorem oneEditRealization29 {M : ℕ} (hm : 31 ≤ M) (x : ℝ) :
    Realized29 M x ↔
      ∃ V, Valid29 M V ∧ (insertions (M+1) V).card ≤ 1 ∧ Low M V ∧ Peak V x :=
  realized_iff_at_most_one_edit inverse29 rule29 hm x

end Spectrum.Work29
