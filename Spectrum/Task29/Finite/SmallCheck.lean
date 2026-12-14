module

public import Spectrum.Task29.Contracts
public import Spectrum.Task2.SmallCheck

@[expose] public section

namespace Spectrum.Work29.Finite.Small
open Work2.Small (mult unitTest unit_spec mono safeTest safe_spec)

def Target (M a : ℕ) : Prop :=
  let k := mult M a
  (∃ p : ℕ, p.Prime ∧ TestUnit M a k p ∧ (57 ≤ M → Unblocked M a p 1)) ∧
  (57 ≤ M → ∃ p F : ℕ, p.Prime ∧ TestUnit M a k p ∧ TestUnit M a k F ∧
    p < F / Nat.gcd F a ∧ p.Coprime F ∧
    (86 ≤ M → Unblocked M a p 2 ∧ Unblocked M a F 2))

def checkRow (a lo : ℕ) (r : Work2.Small.Row) : Bool :=
  decide (3 ≤ mult lo a ∧ 56*r.hi ≤ 100*mult lo a*a) ||
  (decide r.p.Prime && unitTest a lo r.hi r.p &&
    (decide (r.hi < 57) ||
      (safeTest a lo r.hi r.p 1 && unitTest a lo r.hi r.F &&
      decide (r.p < r.F / Nat.gcd r.F a ∧ Nat.gcd r.p r.F = 1) &&
      (decide (r.hi < 86) || safeTest a lo r.hi r.F 2))))

theorem row_spec {a lo M : ℕ} {r : Work2.Small.Row} (low : lo ≤ M) (high : M ≤ r.hi)
    (hb : PreliminaryBound M a (mult M a)) (t : checkRow a lo r = true) : Target M a := by
  simp only [checkRow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with ⟨hl,h⟩ | ⟨⟨prime,u⟩,rest⟩
  · have h' := mono (a := a) low
    have := Nat.mul_le_mul_right a (Nat.mul_le_mul_left 100 h')
    rcases hb with hb | hb <;> omega
  have pu := unit_spec low high u
  rcases rest with small | ⟨⟨⟨s,v⟩,gap,cop⟩,later⟩
  · exact ⟨⟨r.p, prime, pu, by omega⟩, by omega⟩
  have safe := safe_spec low high pu (by decide : 1 ≤ 1) s
  have fu := unit_spec low high v
  refine ⟨⟨r.p,prime,pu,fun _ => safe⟩,
    fun _ => ⟨r.p,r.F,prime,pu,fu,gap,cop,fun big => ⟨?_, ?_⟩⟩⟩
  · exact fun e l he => safe e l (by omega)
  exact safe_spec low high fu (by decide) (later.resolve_left (by omega))

def scan (a : ℕ) : ℕ → List Work2.Small.Row → Bool
  | lo, [] => decide (500 ≤ lo)
  | lo, r :: rs => checkRow a lo r && scan a (r.hi+1) rs

theorem scan_spec {a M : ℕ} (lt : M < 500) (hb : PreliminaryBound M a (mult M a))
    (lo : ℕ) (rs : List Work2.Small.Row) (low : lo ≤ M) (h : scan a lo rs = true) : Target M a := by
  induction rs generalizing lo with
  | nil =>
    simp only [scan, decide_eq_true_eq] at h
    omega
  | cons r rs ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases hi : M ≤ r.hi
    · exact row_spec low hi hb h.1
    exact ih _ (by omega) h.2

def check (endA : ℕ) : ℕ → List (List Work2.Small.Row) → Bool
  | a, [] => decide (endA ≤ a)
  | a, rs :: tail => scan a (max 31 (100*a/44+1)) rs && check endA (a+1) tail

def Range (l h : ℕ) : Prop :=
  ∀ M a, 31 ≤ M → M < 500 → l ≤ a → a < h → 100*a < 44*M →
    PreliminaryBound M a (mult M a) → Target M a

theorem join {l m h : ℕ} (x : Range l m) (y : Range m h) : Range l h := by
  intro M a hM lt low high
  by_cases mid : a < m
  · exact x M a hM lt low mid
  exact y M a hM lt (by omega) high

theorem sound (l h : ℕ) (data : List (List Work2.Small.Row)) (t : check h l data = true) : Range l h := by
  induction data generalizing l with
  | nil =>
    simp only [check, decide_eq_true_eq] at t
    intro M a _ _ _ _
    omega
  | cons rs tail ih =>
    rw [check, Bool.and_eq_true] at t
    intro M a hM lt low high small hb
    rcases low.eq_or_lt with rfl | lower
    · exact scan_spec lt hb _ rs (by omega) t.1
    exact ih _ t.2 M a hM lt lower high small hb

end Spectrum.Work29.Finite.Small
