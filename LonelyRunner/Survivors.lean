module

public import LonelyRunner.Endpoint

/-! Strict witnesses for baseline accelerations, indexed by deficit.
An unchanged position has multiplier one. -/

@[expose] public section

namespace LonelyRunner

def Family (N : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ e, 0 < e → e < N → Admissible N e (K e)

def Strict (N : ℕ) (K : ℕ → ℕ) : Prop :=
  ∃ t : ℝ, ∀ e, 0 < e → e < N → 1 / (N : ℝ) < distance (K e * (N-e)) t

def UnitIn (N : ℕ) (K : ℕ → ℕ) (d F : ℕ) : Prop :=
  0 < d ∧ d < N ∧ d ≤ F ∧ F < K d * d ∧ F.Coprime (N-d)

/-- Goddyn–Wong's interval condition, vacuous for unchanged positions. -/
def GW (N : ℕ) (K : ℕ → ℕ) : Prop := ∀ d F, ¬ UnitIn N K d F

def Blocks (K : ℕ → ℕ) (d F e : ℕ) : Prop :=
  0 < e ∧ e < d ∧ K e * e ≤ F ∧ F ∣ K e * (d-e)

variable {N d F e : ℕ} {K : ℕ → ℕ}

/-- A unit that fails to give a strict time has an earlier blocker.
The proof also works for d=1 and F=1. -/
theorem blocker_at_endpoint (fam : Family N K) (u : UnitIn N K d F)
    {a b : ℤ} (hab : a * ((N-d : ℕ) : ℤ) + b * F = 1)
    (fail : ¬ ∀ e, 0 < e → e < N →
      1 / (N : ℝ) < distance (K e * (N-e)) (endpoint N F a)) :
    ∃ e, Blocks K d F e := by
  obtain ⟨hd, hdN, hdf, hf, _⟩ := u
  have hfN : 2 * F < N := by
    rcases (fam d hd hdN).2.2.2 with one | small
    · rw [one, one_mul] at hf
      omega
    · rw [mul_assoc] at small
      omega
  push Not at fail
  obtain ⟨e, he, heN, bad⟩ := fail
  have row := fam e he heN
  obtain ⟨hle, dvd⟩ := (blocked_iff hdN (by omega) hfN hab row).mp bad
  have hk := row.2.2.1
  rcases lt_trichotomy e d with lt | eq | gt
  · refine ⟨e, he, lt, hle, Int.ofNat_dvd.mp ?_⟩
    rwa [Nat.cast_mul, Nat.cast_sub lt.le]
  · subst e
    omega
  · have pos : 0 < K e * (e-d) := Nat.mul_pos hk (by omega)
    have div : F ∣ K e * (e-d) := by
      apply Int.ofNat_dvd.mp
      rw [Nat.cast_mul, Nat.cast_sub gt.le, ← neg_sub, mul_neg]
      exact dvd_neg.mpr dvd
    have lt' : K e * (e-d) < K e * e := Nat.mul_lt_mul_of_pos_left (by omega) hk
    exact False.elim ((Nat.le_of_dvd pos div).not_gt (lt'.trans_le hle))

theorem blocker_of_not_strict (fam : Family N K) (ns : ¬ Strict N K)
    (u : UnitIn N K d F) : ∃ e, Blocks K d F e := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr u.2.2.2.2.symm
  exact blocker_at_endpoint fam u hab (fun good => ns ⟨_, good⟩)

/-- A specific certified time for every unblocked unit. -/
theorem witness (fam : Family N K) (u : UnitIn N K d F)
    {a b : ℤ} (hab : a * ((N-d : ℕ) : ℤ) + b * F = 1)
    (free : ∀ e, ¬ Blocks K d F e) :
    ∀ e, 0 < e → e < N →
      1 / (N : ℝ) < distance (K e * (N-e)) (endpoint N F a) := by
  by_contra fail
  obtain ⟨e, bl⟩ := blocker_at_endpoint fam u hab fail
  exact free e bl

lemma Blocks.shared (b : Blocks K d F e) (df : d ≤ F) : ¬ F.Coprime (K e) := by
  obtain ⟨he, lt, _, dvd⟩ := b
  intro hc
  have := Nat.le_of_dvd (show 0 < d-e by omega) (hc.dvd_of_dvd_mul_left dvd)
  omega

/-- The local coprime survivor rule of note 23 §1. -/
theorem strict_of_coprime (fam : Family N K) (u : UnitIn N K d F)
    (free : ∀ e, 0 < e → e < d → F.Coprime (K e)) : Strict N K := by
  by_contra ns
  obtain ⟨e, b⟩ := blocker_of_not_strict fam ns u
  exact b.shared u.2.2.1 (free e b.1 b.2.1)

theorem strict_at_one (fam : Family N K) (hn : 1 < N) (change : 1 < K 1) :
    Strict N K := by
  apply strict_of_coprime (d := 1) (F := 1) fam
  · exact ⟨by decide, hn, le_rfl, by simpa, Nat.coprime_one_left _⟩
  · intro e he lt
    omega

/-- Note 22's necessary prime test for all small-product families. -/
theorem prime_test (fam : Family N K) (ns : ¬ Strict N K)
    (hd : 0 < d) (hdN : d < N) (df : d ≤ F) (fk : F < K d*d)
    (prime : F.Prime) : F ∣ N-d := by
  by_contra h
  obtain ⟨e, b⟩ := blocker_of_not_strict fam ns
    (show UnitIn N K d F from ⟨hd, hdN, df, fk, prime.coprime_iff_not_dvd.mpr h⟩)
  have dvd : F ∣ K e := by
    by_contra nd
    exact b.shared df (prime.coprime_iff_not_dvd.mpr nd)
  obtain ⟨he, lt, le, _⟩ := b
  have hk := (fam e he (lt.trans hdN)).2.2.1
  have := Nat.le_of_dvd hk dvd
  have one : e = 1 := by nlinarith
  subst e
  exact ns (strict_at_one fam (by omega) (by have := prime.two_le; omega))

end LonelyRunner
