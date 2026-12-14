module

public import Spectrum.Contracts
public import Spectrum.Task3.PaperBounds
public import Spectrum.Task3.Widths

@[expose] public section

/-! Interfaces for the additional strip. The one-in-32 definitions are unchanged. -/
set_option autoImplicit false

namespace Spectrum.Work29
open Reduction

abbrev cutoff29 : ℕ := 4849845

def Valid29 (M : ℕ) (V : Speeds) : Prop :=
  (∀ v ∈ V, 0 < v) ∧ V.card = M ∧ 29 * (insertions (M+1) V).card ≤ M+1

def NewStrip (M : ℕ) (V : Speeds) : Prop := M+1 < 32 * (insertions (M+1) V).card

structure Input29 (M : ℕ) (V : Speeds) : Prop where
  valid : Valid29 M V
  strip : NewStrip M V
  low : Low M V

def Eligible29 (q : ℕ) : Prop := q < cutoff29 ∨ ratioA (2*q) ≤ 139/25

def SharpProfiles29 (ps : List Profile) : Prop :=
  ∀ p ∈ ps, p.cost * (1+p.hi) ≤ 2597/500 * p.mass

def ShortChecks29 (ps : List Profile) : Prop :=
  ∀ q M : ℕ, 0 < q → q < 50000 → q < M → 31 ≤ M → M < 6*q →
    29*(19*q.totient) ≤ 29*101*2^q.primeFactors.card + 99*(1+q%2)*(q+1) →
    (q = 30 ∧ (M = 31 ∨ M = 32)) ∨
    ∃ p ∈ ps, p.covers ((M-q : ℕ) / (q : ℚ)) ∧
      p.cost * (1 + (q%2 : ℕ)) * (((M+1)/29 : ℕ) : ℚ) < p.windowMass (M-q) q

def CertificateGoal29 : Prop :=
  ∃ ps : List Profile, (∀ p ∈ ps, Checked p) ∧
    (∀ z : ℚ, 0 ≤ z → z < 5 → ∃ p ∈ ps, p.covers z) ∧
    SharpProfiles29 ps ∧ ShortChecks29 ps

def LocalGoal29 : Prop :=
  ∀ M V, Input29 M V → 31 ≤ M → ∀ a, Hole M V a →
    Eligible29 (M-a) → Preliminary M V a

def SmallPrimeGoal29 : Prop :=
  ∀ M a : ℕ, 31 ≤ M → M < 500 → 0 < a → a < M →
    let k := max 2 (M / (2*(a+1)) + 1)
    PreliminaryBound M a k →
    (∃ p : ℕ, p.Prime ∧ TestUnit M a k p ∧ (57 ≤ M → Unblocked M a p 1)) ∧
    (57 ≤ M → ∃ p F : ℕ, p.Prime ∧ TestUnit M a k p ∧ TestUnit M a k F ∧
      p < F / Nat.gcd F a ∧ p.Coprime F ∧
      (86 ≤ M → Unblocked M a p 2 ∧ Unblocked M a F 2))

def RestoreGoal29 : Prop :=
  ∀ M V, Input29 M V → 31 ≤ M → M < cutoff29 →
    (∀ a, Hole M V a → Preliminary M V a) → ∃ K, Paired M V K

/-- Only the non-top holes need a finite certificate. -/
def SmallCountGoal29 : Prop :=
  ∀ M V, Input29 M V → M < 31 → ∀ a, Hole M V a →
    M = 29 ∧ a = 1 ∧ 56 ∈ V

def Regular29 (q : ℕ) : Prop := ratioA (2*q) ≤ 139/25 ∧ Work3.tail79 q ≤ 7/5

def ExceptionalGoal29 : Prop :=
  ∀ M : ℕ, cutoff29 ≤ M → ∀ I : Finset ℕ,
    (∀ q ∈ I, 0 < q ∧ q < M ∧ ¬ Regular29 q) →
    (I.card : ℝ) < 18*M/10^6

noncomputable def unitError29 (M : ℕ) : ℝ :=
  if M < 149^4 then 228 else if M < 2^63 then 263
  else 2^43 * ((M : ℝ) / 2^63) ^ (1/6 : ℝ)

def UnitsGoal29 : Prop :=
  (∀ M a : ℕ, cutoff29 ≤ M → 0 < a → a < M → Regular29 (M-a) →
    Work3.UnitEstimate M a (unitError29 M)) ∧
  (∀ M : ℕ, cutoff29 ≤ M → 0 ≤ unitError29 M ∧
    18*(M : ℝ)/10^6 + 1 + unitError29 M/2 < 42*M/10^6)

/-- T counts regular holes. A is the largest shifted deficit in each class. -/
structure DenseData29 (M β : ℝ) (T A : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ β
  small : β < 42*M/10^6
  many : M/32 - β ≤ T 2
  size : ∀ t, 2 ≤ t → T t ≤ A t
  double : 100 * A 2 < 44*M
  higher : ∀ t : ℕ, 3 ≤ t → 25*(t : ℝ)*A t < 14*M
  step : ∀ t u : ℕ, (t = 3 ∨ 6 ≤ t) → 2 ≤ u → u ≤ 149 →
    ((u : ℝ)-1)*A t < M →
    min (LowSpectrum.Rectangles.factor t * A t) (3*M/50) ≤ 15*(T u + β)
  wideSmall : A 2 < M/5 → ∀ u : ℕ, 6 ≤ u → u ≤ 33 →
    ((u : ℝ)-1)*A 2 < M → (19/100)*A 2 ≤ 15*(T u + β)
  wideMiddle : M/5 ≤ A 2 → A 2 ≤ M/3 →
    (19/100)*A 2 ≤ (139/25)*((8/7)*(1-A 2/M)*(T 3+β)+53*M/(2*10^6))
  wideLarge : M/3 < A 2 →
    (19/200)*A 2 ≤ (139/25)*((8/7)*(1-A 2/M)*(T 3+β)+53*M/(2*10^6))

def DenseGoal29 : Prop :=
  ∀ M V, Input29 M V → cutoff29 ≤ M → ∃ β T A, DenseData29 M β T A

def ClassificationGoal29 : Prop :=
  ∀ N : ℕ, 1 < N → ∀ V : Speeds, (∀ v ∈ V, 0 < v) → V.card = N-1 →
    29 * (insertions N V).card ≤ N →
    (TightSet N V ↔ GCondition N V) ∧ (¬ GCondition N V → Strict N V) ∧
    Reaches V (1 / (N : ℝ))

def InverseGoal29 : Prop :=
  ∀ M V, Valid29 M V → Low M V → ∃ K, Paired M V K

def RuleStripGoal29 : Prop :=
  ∀ M V K, 31 ≤ M → Valid29 M V → NewStrip M V → Paired M V K →
    (Low M V ↔ (K 1 = 1 ∧ RetainedTest M K) ∨ (2 ≤ K 1 ∧ ChangedTest M K)) ∧
    (Low M V → ∃ x : ℝ, Peak V x ∧ IsGreatest {y | Candidate M K y} x ∧ Level M x)

def RuleGoal29 : Prop :=
  ∀ M V K, 31 ≤ M → Valid29 M V → Paired M V K →
    (Low M V ↔ (K 1 = 1 ∧ RetainedTest M K) ∨ (2 ≤ K 1 ∧ ChangedTest M K)) ∧
    (Low M V → ∃ x : ℝ, Peak V x ∧ IsGreatest {y | Candidate M K y} x ∧ Level M x)

def Realized29 (M : ℕ) (x : ℝ) : Prop :=
  ∃ V, Valid29 M V ∧ Low M V ∧ Peak V x

def SpectrumGoal29 : Prop :=
  ∀ M : ℕ, 31 ≤ M → ∀ x : ℝ, Realized29 M x ↔ Level M x

end Spectrum.Work29
