module

public import Spectrum.Core

@[expose] public section

/-! SINGLETON (1), the retained-top exception and the integer version
of TOP_RULE (1). The arguments a and e here are shifted deficits. -/
namespace Spectrum
open Reduction

def FirstUnit (M a f : ℕ) : Prop :=
  a < f ∧ f.Coprime (M-a) ∧ ∀ j, a < j → j < f → ¬ j.Coprime (M-a)

def Level (M : ℕ) (x : ℝ) : Prop :=
  (∃ t : ℕ, 1 ≤ t ∧ x = (t : ℝ) / (t*M+1)) ∨
  ∃ a k f : ℕ, 1 ≤ a ∧ 2*a < M ∧ 3 ≤ k ∧ 2*k*(a+1) ≤ M ∧
    FirstUnit M a f ∧ k*a < f ∧ f < k*(a+1) ∧
    x = (k : ℝ) / (k*((M-a : ℕ) : ℝ)+f)

def Realized (M : ℕ) (x : ℝ) : Prop :=
  ∃ V, Valid M V ∧ Low M V ∧ Peak V x

def SpectrumGoal : Prop :=
  ∀ M : ℕ, 31 ≤ M → ∀ x : ℝ, Realized M x ↔ Level M x

def SingletonGoal : Prop :=
  ∀ M : ℕ, 31 ≤ M → ∀ x : ℝ, Level M x →
    ∃ V, Valid M V ∧ (insertions (M+1) V).card ≤ 1 ∧ Low M V ∧ Peak V x

def Row (M : ℕ) (K : ℕ → ℕ) (a : ℕ) : Prop :=
  0 < a ∧ a < M ∧ 2 ≤ K (a+1)

def RetainedTest (M : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ a, Row M K a → Even (M-a) ∧
    ∀ F, a < F → F ≤ K (a+1)*a → F.Coprime (M-a) →
      K (a+1) = 2 ∧ K 2 = 3 ∧ 2*F = 3*(a-1)

def Listed (M : ℕ) (K : ℕ → ℕ) (a F e : ℕ) : Prop :=
  Row M K e ∧ e ≤ a ∧ F ∣ K (e+1)*(a-e)

/-- Keep a positive-branch endpoint, allowing equality at zero.
Test the absolute difference by two ordered natural-number comparisons. -/
def Kept (M : ℕ) (K : ℕ → ℕ) (a F e : ℕ) : Prop :=
  Listed M K a F e ∧ F ≤ K (e+1)*e ∧
  let n := K (e+1)*e - F
  let d := K (e+1)*(M-e)
  n*K (a+1)*(M-a) ≤ d*(K (a+1)*a - F) ∧
  ∀ i, Listed M K a F i →
    let h := K (i+1)*i
    let v := K (i+1)*(M-i)
    F*d + v*n ≤ h*d ∨ F*d + h*d ≤ v*n

/-- Intersect the constraints directly. At n = 0 only divisibility matters. -/
def ChangedTest (M : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ a, Row M K a → 2 ≤ a ∧ K (a+1)*a < 6*M.size ∧
    (∀ p : ℕ, p.Prime → p ≤ K (a+1) → p ∣ M-a) ∧
    ∀ F, a ≤ F → F < K (a+1)*a → F.Coprime (M-a) →
      ∀ e, Kept M K a F e →
        F ∣ K 1*a ∧ K 1*M*(K (e+1)*e - F) < F*K (e+1)*(M-e)

def Candidate (M : ℕ) (K : ℕ → ℕ) (x : ℝ) : Prop :=
  let T := (K 1 : ℝ) / (K 1*M+1)
  x = T ∨
  (∃ a f, Row M K a ∧ max 2 (K 1) < K (a+1) ∧ FirstUnit M a f ∧
    x = (K (a+1) : ℝ) / (K (a+1)*((M-a : ℕ) : ℝ)+f) ∧ T < x) ∨
  (K 1 = 1 ∧ x = 2/(2*(M : ℝ)+1) ∧
    ∃ a, Row M K a ∧ K (a+1) = 2 ∧ Nat.Coprime (2*a+1) (M-a))

def RuleGoal : Prop :=
  ∀ M V K, 31 ≤ M → Valid M V → Paired M V K →
    (Low M V ↔ (K 1 = 1 ∧ RetainedTest M K) ∨ (2 ≤ K 1 ∧ ChangedTest M K)) ∧
    (Low M V → ∃ x : ℝ, Peak V x ∧ IsGreatest {y | Candidate M K y} x ∧ Level M x)

end Spectrum
