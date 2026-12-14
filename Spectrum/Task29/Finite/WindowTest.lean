module

public import Spectrum.Task2.WindowTest

@[expose] public section

namespace Spectrum.Work29.Finite.Window
open Work2 (profiles)
open Work2.Window

def enough (p : Profile) (q M : ℕ) (f : Box → ℕ) : Bool :=
  decide (p.cost * (1 + (q%2 : ℕ)) * (((M+1)/29 : ℕ) : ℚ) <
    (weighted p f : ℚ) / 100000000000)

def single (p : Profile) (q M : ℕ) : Bool :=
  decide (M < 31 ∨ M ≤ q ∨ (q = 30 ∧ (M = 31 ∨ M = 32)) ∨
    ¬ (p.lo ≤ ((M-q : ℕ) / (q : ℚ)))) ||
  enough p q M (exactCount (M-q) q)

/-- Test the discrepancy bound once at the worst M in each profile.
Only when it fails, evaluate the prefix counts for each admissible M. -/
def windowTest (b : Bounds) (p : Profile) : Bool :=
  let n := maxM p b.q
  decide (n < 31 ∨ n ≤ b.q) || enough p b.q n (lower b) ||
    (List.range (n+1)).all (single p b.q)

def check (b : Bounds) : Bool := valid b && profiles.all (windowTest b)

end Spectrum.Work29.Finite.Window
