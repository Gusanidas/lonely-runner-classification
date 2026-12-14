module

public import Spectrum.Primes
public import Spectrum.Task2.Triples

@[expose] public section

namespace Spectrum.Work2

/-- The whole three-prime range in RECTANGLES §5 below the cutoff. -/
theorem threePrimes (M a : ℕ) (low : 500 ≤ M) (high : M < cutoff)
    (small : 100*a < 44*M) : ThreePrimes M a := by
  unfold cutoff at high
  exact Cover.complete M (max (100*a) (6*M)) low (by omega) (by omega) (by omega)

theorem primeGoal_of_small (small : SmallPrimeGoal) : PrimeGoal := ⟨small, threePrimes⟩

end Spectrum.Work2
