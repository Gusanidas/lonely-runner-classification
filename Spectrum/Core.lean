module

public import Reduction.Third.Boundary

@[expose] public section

/-! Shared conventions. M = N - 1 moving speeds. Use the distance,
edit count and equality predicate of Reduction without any conversion. -/
namespace Spectrum
open Reduction

abbrev Speeds := Finset ℕ

def Valid (M : ℕ) (V : Speeds) : Prop :=
  (∀ v ∈ V, 0 < v) ∧ V.card = M ∧ 32 * (insertions (M+1) V).card ≤ M+1

def Reaches (V : Speeds) (x : ℝ) : Prop :=
  ∃ t : ℝ, ∀ v ∈ V, x ≤ distance v t

/-- The attainability predicate includes equality. The second conjunct
says no strict improvement is possible. -/
def Peak (V : Speeds) (x : ℝ) : Prop :=
  Reaches V x ∧ ¬ ∃ t : ℝ, ∀ v ∈ V, x < distance v t

def Low (M : ℕ) (V : Speeds) : Prop := ¬ Reaches V (1 / (M : ℝ))

/-- Input to the inverse theorem. The baseline is handled separately. -/
structure Input (M : ℕ) (V : Speeds) : Prop where
  valid : Valid M V
  edited : 0 < (insertions (M+1) V).card
  low : Low M V

theorem Input.size {M : ℕ} {V : Speeds} (h : Input M V) : 31 ≤ M := by
  have := h.edited
  have := h.valid.2.2
  omega

theorem Input.notStrict {M : ℕ} {V : Speeds} (h : Input M V) :
    ¬ Strict M V := by
  rintro ⟨t, ht⟩
  exact h.low ⟨t, fun v hv => (ht v hv).le⟩

def Hole (M : ℕ) (V : Speeds) (a : ℕ) : Prop :=
  0 < a ∧ a < M ∧ M - a ∉ V

def PreliminaryBound (M a k : ℕ) : Prop :=
  (k = 2 ∧ 100*a < 44*M) ∨ (3 ≤ k ∧ 100*k*a < 56*M)

/-- At a non-top hole the chosen partner is the least available multiple
at or above M. The bounds will imply that it actually exceeds M. -/
def Preliminary (M : ℕ) (V : Speeds) (a : ℕ) : Prop :=
  ∃ k, 2 ≤ k ∧ M ≤ k*(M-a) ∧ k*(M-a) ∈ V ∧ PreliminaryBound M a k ∧
    ∀ j, 2 ≤ j → j < k → M ≤ j*(M-a) → j*(M-a) ∉ V

abbrev cutoff : ℕ := 3234846615

def Eligible (q : ℕ) : Prop := q < cutoff ∨ ratioA (2*q) ≤ 153/25

def LocalGoal : Prop :=
  ∀ M V, Input M V → ∀ a, Hole M V a → Eligible (M-a) → Preliminary M V a

/-- K is indexed by the original deficit d, including K 1 = κ.
The image equality records all speeds, with no upper bound on κ. -/
structure Paired (M : ℕ) (V : Speeds) (K : ℕ → ℕ) : Prop where
  image : V = (Finset.Ico 1 (M+1)).image (fun d => K d * (M+1-d))
  positive : ∀ d, 0 < d → d ≤ M → 1 ≤ K d
  retained : ∀ d, 0 < d → d ≤ M → (M+1-d ∈ V ↔ K d = 1)
  product : ∀ d, 2 ≤ d → d ≤ M → 2 ≤ K d → 2 * K d * d < M+1

def InverseGoal : Prop := ∀ M V, Input M V → ∃ K, Paired M V K

def ClassificationGoal : Prop :=
  ∀ N : ℕ, 1 < N → ∀ V : Speeds, (∀ v ∈ V, 0 < v) → V.card = N-1 →
    32 * (insertions N V).card ≤ N →
    (TightSet N V ↔ GCondition N V) ∧ (¬ GCondition N V → Strict N V) ∧
    Reaches V (1 / (N : ℝ))

end Spectrum
