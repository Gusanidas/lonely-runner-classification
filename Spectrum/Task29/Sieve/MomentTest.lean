module

public import Spectrum.Task29.Sieve.Euler

@[expose] public section

namespace Spectrum.Work29.Sieve
open Finset

def smallPrimes : Finset ℕ := {3,5,7,11,13,17,19,23}

theorem smallPrimes_ident :
    smallPrimes = (Nat.primesBelow 29).erase 2 := by decide +kernel

structure MomentRow where
  factors : Finset ℕ
  exponent : ℕ
  cost : ℕ

abbrev costScale : ℕ := 10^18

def rowTest (cap : ℕ → ℕ) (exponents : List ℕ) (row : MomentRow) : Bool :=
  decide (row.factors ⊆ smallPrimes) && decide (row.exponent ∈ exponents) &&
    decide ((cap row.exponent/(scale : ℚ)) *
      ((2 * ∏ p ∈ row.factors, (p : ℚ)/(p-1))/(139/25))^row.exponent /
      ((∏ p ∈ row.factors, p : ℕ) : ℚ) ≤ row.cost/(costScale : ℚ))

end Spectrum.Work29.Sieve
