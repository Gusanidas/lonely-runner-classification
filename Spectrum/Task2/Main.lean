module

public import Spectrum.Task2.Primes
public import Spectrum.Task2.Windows
public import Spectrum.Task2.ArcSound
public import Spectrum.Task2.ArcData0
public import Spectrum.Task2.ArcData1
public import Spectrum.Task2.ArcData2
public import Spectrum.Task2.ArcData3
public import Spectrum.Task2.ArcData4
public import Spectrum.Task2.ArcData5

@[expose] public section

namespace Spectrum.Work2

theorem frequencyChecks : ∀ p ∈ profiles, FrequencyChecks p := by
  intro p hp
  have geom := geometry p hp
  simp only [profiles, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Arc.frequency geom Arc.tests0
  · exact Arc.frequency geom Arc.tests1
  · exact Arc.frequency geom Arc.tests2
  · exact Arc.frequency geom Arc.tests3
  · exact Arc.frequency geom Arc.tests4
  · exact Arc.frequency geom Arc.tests5
  · exact Arc.frequency geom Arc.tests6
  · exact Arc.frequency geom Arc.tests7
  · exact Arc.frequency geom Arc.tests8
  · exact Arc.frequency geom Arc.tests9
  · exact Arc.frequency geom Arc.tests10
  · exact Arc.frequency geom Arc.tests11
  · exact Arc.frequency geom Arc.tests12
  · exact Arc.frequency geom Arc.tests13
  · exact Arc.frequency geom Arc.tests14
  · exact Arc.frequency geom Arc.tests15
  · exact Arc.frequency geom Arc.tests16
  · exact Arc.frequency geom Arc.tests17

theorem certificateGoal : CertificateGoal := certificate_of_checks frequencyChecks shortChecks

theorem result : Task2 := ⟨certificateGoal, primeGoal⟩

end Spectrum.Work2
