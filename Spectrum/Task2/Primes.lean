module

public import Spectrum.Task2.SmallData
public import Spectrum.Task2.PrimeRange

@[expose] public section

namespace Spectrum.Work2

theorem smallPrimeGoal : SmallPrimeGoal := by
  intro M a hM lt ha _ k bound
  have small : 100*a < 44*M := by
    rcases bound with h | ⟨hk,h⟩
    · exact h.2
    have := Nat.mul_le_mul_right a (Nat.mul_le_mul_left 100 hk)
    omega
  exact Small.full M a hM lt ha (by omega) small bound

theorem primeGoal : PrimeGoal := primeGoal_of_small smallPrimeGoal

end Spectrum.Work2
