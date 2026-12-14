module

public import Spectrum.Core

@[expose] public section

/-! Finite prime comparisons for the restoration step in RECTANGLES §5.
Use congruences before subtraction, since the other deficit may be larger. -/
namespace Spectrum

def TestUnit (M a k F : ℕ) : Prop :=
  a < F ∧ F < M-a ∧ F < k*a ∧ F.Coprime (M-a)

/-- The test includes integral rows when the extra unit is composite.
Entry e = 1 is excluded only if the top has changed. -/
def Unblocked (M a F first : ℕ) : Prop :=
  ∀ e ℓ : ℕ, first ≤ e → e < M → e ≠ a → PreliminaryBound M e ℓ →
    (e < a → 2*ℓ*(e+1) ≤ M) →
    (ℓ*a ≡ ℓ*e [MOD F] → F ≤ ℓ*e) ∧
    (M-a + ℓ*a ≡ ℓ*e [MOD F] → ℓ*e + F ≤ M)

/-- For M < 63 there cannot be a second edit. For M < 95 a
changed top leaves no room for another non-top row. -/
def SmallPrimeGoal : Prop :=
  ∀ M a : ℕ, 31 ≤ M → M < 500 → 0 < a → a < M →
    let k := max 2 (M / (2*(a+1)) + 1)
    PreliminaryBound M a k →
    (∃ p : ℕ, p.Prime ∧ TestUnit M a k p ∧ (63 ≤ M → Unblocked M a p 1)) ∧
    (63 ≤ M → ∃ p F : ℕ, p.Prime ∧ TestUnit M a k p ∧ TestUnit M a k F ∧
      p < F / Nat.gcd F a ∧ p.Coprime F ∧
      (95 ≤ M → Unblocked M a p 2 ∧ Unblocked M a F 2))

/-- A finite range suffices for the short-interval prime supply if
restoration above the cutoff uses the shifted small-product bound. -/
def ThreePrimes (M a : ℕ) : Prop :=
  let x := max (100*a) (6*M)
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    x < 100*p ∧ p < q ∧ q < r ∧ 100*r ≤ x+6*M

def PrimeGoal : Prop :=
  SmallPrimeGoal ∧ ∀ M a : ℕ, 500 ≤ M → M < cutoff → 100*a < 44*M → ThreePrimes M a

end Spectrum
