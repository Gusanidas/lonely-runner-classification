module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Interval

@[expose] public section

/-! The interface between the analytic argument and the finite checks.
Every numerical comparison in this module is over ℕ or ℚ. -/
namespace Spectrum
open Finset

structure Box where
  l : ℕ
  h : ℕ
  c : ℕ
  d : ℕ
  w : ℕ
  deriving DecidableEq

structure Profile where
  lo : ℚ
  hi : ℚ
  boxes : List Box
  deriving DecidableEq

def coord (s : ℕ) : ℚ := s / (100000 : ℚ)
def Box.width (b : Box) : ℚ := b.c / (b.d : ℚ)
def Box.weight (b : Box) : ℚ := b.w / (1000000 : ℚ)
def Box.length (b : Box) : ℚ := coord b.h - coord b.l
def Box.lifts (b : Box) (g : ℕ) : ℕ := (g*b.c + b.d - 1) / b.d
def Profile.b₀ (p : Profile) : ℚ := 1 / (1 + p.lo)
def Profile.cost (p : Profile) : ℚ := 1001/1000 * p.b₀
def Profile.total (p : Profile) : ℚ :=
  (p.boxes.map fun b => b.weight * b.length).sum
def Profile.mass (p : Profile) : ℚ :=
  (p.boxes.map fun b => b.weight * b.length * b.width).sum
def Profile.edges (p : Profile) : Finset ℕ :=
  (p.boxes.flatMap fun b => [b.l,b.h]).toFinset

def Fits (p : Profile) (b : Box) : Prop :=
  100000 ≤ b.l ∧ b.l < b.h ∧ b.h ≤ 187000 ∧ 0 < b.c ∧ b.c ≤ b.d ∧ 0 < b.w ∧
  let z := max p.lo (14/61)
  coord b.h * (z + b.width) ≤ (if p.lo < 11/14 then 3 else 2) * z

def Profile.envelope (p : Profile) (s : ℕ) : ℚ :=
  (p.boxes.map fun b => if b.l < s ∧ s ≤ b.h then
    b.weight * (b.width + 1/40) else 0).sum

def Profile.area (p : Profile) (g : ℕ) : ℚ :=
  (p.boxes.map fun b => b.weight * (b.lifts g : ℚ) * b.length).sum

def Profile.jump (p : Profile) (g s : ℕ) : ℚ :=
  (p.boxes.map fun b => b.weight * (b.lifts g : ℚ) *
    ((if b.l = s then 1 else 0) - (if b.h = s then 1 else 0))).sum

def Profile.variation (p : Profile) (g : ℕ) : ℚ :=
  ∑ s ∈ p.edges, max 0 (p.jump g s)

/-- Arc index zero is excluded. The finite sum suffices for 0 < y ≤ Y. -/
def Box.clip (b : Box) (y η : ℚ) (j : ℕ) : ℚ :=
  max 0 (min (coord b.h) ((j + η) / y) - max (coord b.l) ((j - η) / y))

def Profile.occupied (p : Profile) (g Y : ℕ) (y : ℚ) : ℚ :=
  (p.boxes.map fun b => b.weight * (b.lifts g : ℚ) *
    ∑ j ∈ Icc 1 (2*Y+1), b.clip y (p.b₀ / g) j).sum

def Breakpoints (p : Profile) (g Y : ℕ) : Prop :=
  let η := p.b₀ / g
  0 < Y ∧ Y ≤ 1024 ∧ 2 * η * (p.area g + p.variation g / Y) ≤ p.cost ∧
  p.occupied g Y Y ≤ p.cost ∧
  ∀ s ∈ p.edges, ∀ j ∈ Icc 1 (2*Y+1), ∀ δ ∈ [η,-η],
    let y := ((j : ℚ) + δ) / coord s
    0 < y → y < Y → p.occupied g Y y ≤ p.cost

def Checked (p : Profile) : Prop :=
  0 ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ 5 ∧ (p.hi ≤ 11/14 ∨ 11/14 ≤ p.lo) ∧
  (∀ b ∈ p.boxes, Fits p b) ∧ 19/100 < p.mass ∧ p.total ≤ 101/100 ∧
  p.cost * (1+p.hi) ≤ 26/5 * p.mass ∧
  (p.lo < 3 → p.total ≤ p.cost) ∧
  (∀ s ∈ p.edges, 80/39 * coord s * p.envelope s ≤ 1001/1000) ∧
  ∀ g : ℕ, 1 ≤ g → g ≤ 40 → (g ≠ 1 ∨ 3 ≤ p.lo) →
    p.area g ≤ p.cost ∨ ∃ Y, Breakpoints p g Y

def Profile.covers (p : Profile) (z : ℚ) : Prop := p.lo ≤ z ∧ z < p.hi

/-- Strict at both ends, including when q*c is a multiple of d. -/
def Box.units (b : Box) (a q : ℕ) : ℕ :=
  ((Ioo a (a+q)).filter fun f => f.Coprime q ∧ (f-a)*b.d < q*b.c).card

def Profile.windowMass (p : Profile) (a q : ℕ) : ℚ :=
  (p.boxes.map fun b => b.weight * b.length * (b.units a q : ℚ)).sum

def ShortChecks (ps : List Profile) : Prop :=
  ∀ q M : ℕ, 0 < q → q < 50000 → q < M → 31 ≤ M → M < 6*q →
    32*(19*q.totient) ≤ 32*101*2^q.primeFactors.card + 99*(1+q%2)*(q+1) →
    (q = 30 ∧ (M = 31 ∨ M = 32)) ∨
    ∃ p ∈ ps, p.covers ((M-q : ℕ) / (q : ℚ)) ∧
      p.cost * (1 + (q%2 : ℕ)) * (((M+1)/32 : ℕ) : ℚ) < p.windowMass (M-q) q

/-- The witness can be generated from rect32.json. No external data is trusted. -/
def CertificateGoal : Prop :=
  ∃ ps : List Profile, (∀ p ∈ ps, Checked p) ∧
    (∀ z : ℚ, 0 ≤ z → z < 5 → ∃ p ∈ ps, p.covers z) ∧ ShortChecks ps

end Spectrum
