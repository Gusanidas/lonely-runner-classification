module

public import Spectrum.Task2.Data

@[expose] public section

namespace Spectrum.Work2.Arc

/-- Integrated length up to x, for arcs of radius r at positive multiples
of d. Truncated subtraction handles the missing arc at zero. Use the
primitive arithmetic operations inside the kernel's innermost loop. -/
def cumulative (x d r : ℕ) :=
  let j := Nat.div (Nat.add x r) d
  Nat.sub (Nat.mul j (Nat.add r r)) (Nat.sub (Nat.add (Nat.mul j d) r) x)

def total (n d r g : ℕ) : List Box → ℕ
  | [] => 0
  | b :: bs => Nat.add (Nat.mul (Nat.mul b.w (b.lifts g))
      (Nat.sub (cumulative (Nat.mul b.h n) d r) (cumulative (Nat.mul b.l n) d r)))
      (total n d r g bs)

/-- The test at frequency 100000 n / (s Q g), with b₀ = P/Q. -/
def atPoint (p : Profile) (P Q g s n : ℕ) :=
  Nat.ble (1000*Q*total n (s*(Q*g)) (s*P) g p.boxes) (1001*P*100000000000*n)

def below (p : Profile) (P Q g Y s n : ℕ) :=
  Nat.ble (Y*(Q*g)*s) (100000*n) || atPoint p P Q g s n

def atEdge (p : Profile) (P Q g Y s k : ℕ) :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih =>
    below p P Q g Y s ((i+1)*(Q*g)+P) && below p P Q g Y s ((i+1)*(Q*g)-P) && ih) k

def endpoints (p : Profile) (P Q g Y : ℕ) :=
  atPoint p P Q g 100000 (Y*(Q*g)) &&
  (p.boxes.flatMap fun b => [b.l,b.h]).eraseDups.all (fun s => atEdge p P Q g Y s (2*Y+1))

/-- Zero denotes an area-only check, or the separately handled unit gcd. -/
def test (p : Profile) (P Q g Y : ℕ) :=
  if Y = 0 then decide ((g = 1 ∧ p.lo < 3) ∨ p.area g ≤ p.cost)
  else decide (0 < Q ∧ p.b₀ = (P : ℚ) / Q ∧ 2*P ≤ Q*g ∧ Y ≤ 1024 ∧
    2*(p.b₀ / g)*(p.area g + p.variation g / Y) ≤ p.cost) && endpoints p P Q g Y

def batch (p : Profile) (P Q : ℕ) : ℕ → List ℕ → Bool
  | g, [] => decide (40 < g)
  | g, y :: ys => test p P Q g y && batch p P Q (g+1) ys

end Spectrum.Work2.Arc
