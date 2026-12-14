module

public import Spectrum.Task2.Unblocked

@[expose] public section

namespace Spectrum.Work2.Small

def mult (M a : ℕ) := max 2 (M / (2*(a+1)) + 1)

def Target (M a : ℕ) : Prop :=
  let k := mult M a
  (∃ p : ℕ, p.Prime ∧ TestUnit M a k p ∧ (63 ≤ M → Unblocked M a p 1)) ∧
  (63 ≤ M → ∃ p F : ℕ, p.Prime ∧ TestUnit M a k p ∧ TestUnit M a k F ∧
    p < F / Nat.gcd F a ∧ p.Coprime F ∧
    (95 ≤ M → Unblocked M a p 2 ∧ Unblocked M a F 2))

structure Row where
  hi : ℕ
  p : ℕ
  F : ℕ

/-- On a nonsingleton interval use a prime whose remainder stays strictly
between zero and the modulus. Singletons can also use composite units. -/
def unitTest (a lo hi p : ℕ) : Bool :=
  decide (a < p ∧ p < lo-a ∧ p < mult lo a * a) &&
    (decide (lo = hi ∧ Nat.gcd p (lo-a) = 1) ||
     decide (p.Prime ∧ 0 < (lo-a)%p ∧ (lo-a)%p + hi < p+lo))

theorem mono {M lo a : ℕ} (low : lo ≤ M) : mult lo a ≤ mult M a := by
  unfold mult
  exact max_le_max le_rfl (Nat.succ_le_succ (Nat.div_le_div_right low))

theorem unit_spec {a lo hi p M : ℕ} (low : lo ≤ M) (high : M ≤ hi)
    (t : unitTest a lo hi p = true) : TestUnit M a (mult M a) p := by
  simp only [unitTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨ha,hq,hk⟩,h⟩ := t
  refine ⟨ha, by omega, hk.trans_le (Nat.mul_le_mul_right a (mono low)), ?_⟩
  rcases h with ⟨eq,h⟩ | ⟨prime,pos,room⟩
  · rwa [show M = lo by omega]
  apply prime.coprime_iff_not_dvd.mpr
  intro dvd
  have r : M-a = lo-a + (M-lo) := by omega
  have ht : (lo-a)%p + (M-lo) < p := by omega
  have hm := Nat.mod_eq_zero_of_dvd dvd
  rw [r, Nat.add_mod, Nat.mod_eq_of_lt (show M-lo < p by omega), Nat.mod_eq_of_lt ht] at hm
  omega

def safeTest (a lo hi p first : ℕ) : Bool :=
  decide (2*p ≤ lo+6 ∧ (56*hi ≤ 300*a ∨ 100*p ≤ 44*lo) ∧
    100*p ≤ 100*a + 12*lo ∧ p.Prime) ||
  (decide (lo = hi) && direct lo a p first)

theorem safe_spec {a lo hi p M first : ℕ} (low : lo ≤ M) (high : M ≤ hi)
    (hp : TestUnit M a (mult M a) p) (pos : 1 ≤ first)
    (t : safeTest a lo hi p first = true) : Unblocked M a p first := by
  simp only [safeTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with ⟨half,later,gap,prime⟩ | ⟨eq,ht⟩
  · obtain ⟨ha,hq,_⟩ := hp
    intro e l he
    exact quick prime ha (by omega : a < M) (by omega) (by omega) (by omega) e l (by omega)
  rw [show M = lo by omega]
  exact direct_spec pos ht

def checkRow (a lo : ℕ) (r : Row) : Bool :=
  decide (3 ≤ mult lo a ∧ 56*r.hi ≤ 100*mult lo a*a) ||
  (decide r.p.Prime && unitTest a lo r.hi r.p &&
    (decide (r.hi < 63) ||
      (safeTest a lo r.hi r.p 1 && unitTest a lo r.hi r.F &&
      decide (r.p < r.F / Nat.gcd r.F a ∧ Nat.gcd r.p r.F = 1) &&
      (decide (r.hi < 95) || safeTest a lo r.hi r.F 2))))

theorem row_spec {a lo M : ℕ} {r : Row} (low : lo ≤ M) (high : M ≤ r.hi)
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

def scan (a : ℕ) : ℕ → List Row → Bool
  | lo, [] => decide (500 ≤ lo)
  | lo, r :: rs => checkRow a lo r && scan a (r.hi+1) rs

theorem scan_spec {a M : ℕ} (lt : M < 500) (hb : PreliminaryBound M a (mult M a))
    (lo : ℕ) (rs : List Row) (low : lo ≤ M) (h : scan a lo rs = true) : Target M a := by
  induction rs generalizing lo with
  | nil =>
    simp only [scan, decide_eq_true_eq] at h
    omega
  | cons r rs ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases hi : M ≤ r.hi
    · exact row_spec low hi hb h.1
    exact ih _ (by omega) h.2

def check (endA : ℕ) : ℕ → List (List Row) → Bool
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

theorem sound (l h : ℕ) (data : List (List Row)) (t : check h l data = true) : Range l h := by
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

end Spectrum.Work2.Small
