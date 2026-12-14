module

public import Spectrum.Certificate
public import Spectrum.Primes
public import Spectrum.Dense
public import Spectrum.Levels

@[expose] public section

/-! The four independent proof assignments. Definitions only. -/
namespace Spectrum
open Reduction

def DenseGoal : Prop :=
  ∀ M V, Input M V → cutoff ≤ M → M < 128 * (insertions M V).card →
    ∃ β T A, Chain M β T A

def RestoreGoal : Prop :=
  ∀ M V, Input M V → M < cutoff →
    (∀ a, Hole M V a → Preliminary M V a) → ∃ K, Paired M V K

def Shifted (M : ℕ) (V : Speeds) : Prop :=
  ∀ a, Hole M V a → ∃ k, 2 ≤ k ∧ 2*k*a < M ∧ k*(M-a) ∈ V

/-- Below the density needed for DenseGoal there is one remaining
large-count regime between the two existing sparse partner lemmas. -/
def MiddleGoal : Prop :=
  ∀ M V, Input M V → 2^100 < M → 128 * (insertions M V).card ≤ M →
    M < 100 * (Nat.log 2 M + 1) * (insertions M V).card → False

def DyadicGoal : Prop :=
  ∀ m : ℕ, 4096 ≤ m → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    m < p ∧ p < q ∧ q < r ∧ r < 2*m

def ShiftRestoreGoal : Prop :=
  ∀ M V, Input M V → cutoff ≤ M → Shifted M V → ∃ K, Paired M V K

/-- The first three core outputs already give classification, since
the original theorem handles 128r ≤ N. The remaining outputs give the
stronger inverse theorem needed for the low spectrum. -/
def Task1 : Prop := CertificateGoal → LocalGoal
def Task2 : Prop := CertificateGoal ∧ PrimeGoal
def ClassificationStep : Prop := (LocalGoal → DenseGoal) ∧ (PrimeGoal → RestoreGoal)
def Task3 : Prop := ClassificationStep ∧ MiddleGoal ∧ (DyadicGoal → ShiftRestoreGoal)
def Task4 : Prop := DyadicGoal ∧ RuleGoal ∧ SingletonGoal

end Spectrum
