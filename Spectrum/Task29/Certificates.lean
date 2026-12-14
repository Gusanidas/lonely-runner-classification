module

public import Spectrum.Task29.Contracts
public import Spectrum.Task2.Main

@[expose] public section

set_option autoImplicit false

namespace Spectrum.Work29
open Reduction

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sharpProfiles : SharpProfiles29 Work2.profiles := by
  have tested : Work2.profiles.all
      (fun p => decide (p.cost * (1+p.hi) ≤ (2597/500 : ℚ) * p.mass)) = true := by
    decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp tested p hp)

/-- Geometry, coverage and frequency checks already use the same profiles. -/
theorem certificate_of_short (short : ShortChecks29 Work2.profiles) : CertificateGoal29 :=
  ⟨Work2.profiles, fun p hp => Work2.checked_of_geometry
    (Work2.geometry p hp) (Work2.frequencyChecks p hp), Work2.coverage, sharpProfiles, short⟩

theorem threePrimes29 (M a : ℕ) (lo : 500 ≤ M) (hi : M < cutoff29)
    (bound : 100*a < 44*M) : ThreePrimes M a :=
  Work2.threePrimes M a lo (by unfold cutoff cutoff29 at *; omega) bound

end Spectrum.Work29
