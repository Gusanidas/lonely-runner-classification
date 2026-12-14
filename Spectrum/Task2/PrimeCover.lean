module

public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-! Cover all large prime intervals with a short list of prime triples.
One gcd check between the product of a batch and a factorial suffices
to certify all the primes in the batch. -/
namespace Spectrum.Work2.Cover

def block : ℕ → ℕ → ℕ
  | 0, a => a+1
  | n+1, a => block n a * block n (a + 2^n)

private theorem divides {m : ℕ} (n a : ℕ) (lo : a < m) (hi : m ≤ a+2^n) :
    m ∣ block n a := by
  induction n generalizing a with
  | zero =>
    rw [block, show a+1 = m by omega]
  | succ n ih =>
    rw [block]
    rw [pow_succ] at hi
    by_cases h : m ≤ a+2^n
    · exact Nat.dvd_mul_right_of_dvd (ih _ lo h) _
    exact Nat.dvd_mul_left_of_dvd (ih _ (by omega) (by omega)) _

private theorem prime {p n : ℕ} (lo : 2 ≤ p) (hi : p ≤ 2^n * 2^n)
    (g : p.Coprime (block n 0)) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨lo, ?_⟩
  intro m two small dvd
  have ub : p.sqrt ≤ 2^n := by
    by_contra bad
    have lt := Nat.lt_of_not_ge bad
    exact (Nat.mul_lt_mul_of_lt_of_lt lt lt).not_ge ((Nat.sqrt_le p).trans hi)
  have h := Nat.dvd_gcd dvd (divides n 0 (by omega) (by omega))
  rw [g] at h
  have := Nat.eq_one_of_dvd_one h
  omega

structure Triple where
  p : ℕ
  q : ℕ
  r : ℕ

def Good (M x : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    x < 100*p ∧ p < q ∧ q < r ∧ 100*r ≤ x+6*M

def Covers (lo hi : ℕ) : Prop :=
  ∀ M x : ℕ, 500 ≤ M → x ≤ 44*M → 100*lo ≤ x → x < 100*hi → Good M x

theorem join {l m h : ℕ} (a : Covers l m) (b : Covers m h) : Covers l h := by
  intro M x hM hx low high
  by_cases cut : x < 100*m
  · exact a M x hM hx low cut
  exact b M x hM hx (by omega) high

def total : List Triple → ℕ
  | [] => 1
  | t :: ts => t.p * t.q * t.r * total ts

def intervals (cap hi : ℕ) : ℕ → List Triple → Bool
  | lo, [] => decide (hi ≤ lo)
  | lo, t :: ts =>
    decide (2 ≤ t.p ∧ t.p < t.q ∧ t.q < t.r ∧ t.r ≤ cap ∧
      (t.r ≤ lo + 30 ∨ 22*t.r ≤ 25*lo)) && intervals cap hi t.p ts

def check (n lo hi : ℕ) (ts : List Triple) : Bool :=
  intervals (2^n * 2^n) hi lo ts && decide (Nat.gcd (total ts) (block n 0) = 1)

theorem sound (n lo hi : ℕ) (ts : List Triple) (h : check n lo hi ts = true) :
    Covers lo hi := by
  unfold check at h
  obtain ⟨valid, cop⟩ := Bool.and_eq_true _ _ |>.mp h
  have g : (total ts).Coprime (block n 0) := of_decide_eq_true cop
  clear cop h
  induction ts generalizing lo with
  | nil =>
    simp only [intervals, decide_eq_true_eq] at valid
    intro M x hM hx low high
    omega
  | cons t ts ih =>
    simp only [intervals, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨two, pq, qr, cap, room⟩, rest⟩ := valid
    rw [total, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_left] at g
    intro M x hM hx low high
    by_cases cut : x < 100*t.p
    · exact ⟨t.p, t.q, t.r, prime two (by omega) g.1.1.1,
        prime (by omega) (by omega) g.1.1.2, prime (by omega) cap g.1.2,
        cut, pq, qr, by omega⟩
    exact ih t.p rest g.2 M x hM hx (by omega) high

end Spectrum.Work2.Cover
