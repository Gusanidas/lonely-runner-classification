module

public import Spectrum.Task29.Finite.Windows
public import Spectrum.Task29.Finite.SmallData
public import Spectrum.Task29.Finite.SmallCountsData
public import Spectrum.Task3.Rows

@[expose] public section

namespace Spectrum.Work29.Finite

theorem primes : SmallPrimeGoal29 := by
  intro M a hm small ha am j b
  have ab := (Work3.preliminary_bounds b).2.1
  exact Small.full M a hm small (by omega) (by omega) ab b

end Spectrum.Work29.Finite
