module

public import LonelyRunner.Selection

/-! Main statements for the stationary runner in a simultaneously accelerated
baseline. Family uses the deficit d, so speed N-d becomes K d * (N-d). -/

@[expose] public section

namespace LonelyRunner

variable {N : ℕ} {K : ℕ → ℕ}

/-- The indexed formulation gives N-1 distinct speeds. Each row lies
strictly between the consecutive multiples (K d - 1)*N and K d*N. -/
theorem Family.injective (fam : Family N K) {d e : ℕ}
    (hd : 0 < d) (hdN : d < N) (he : 0 < e) (heN : e < N)
    (eq : K d * (N-d) = K e * (N-e)) : d = e := by
  have band (j : ℕ) (hj : 0 < j) (hjN : j < N) :
      K j * (N-j) < K j * N ∧ K j * N < K j * (N-j) + N := by
    obtain ⟨_, _, hk, hs⟩ := fam j hj hjN
    have lt : K j * j < N := by rcases hs with one | small <;> nlinarith
    have pos := Nat.mul_pos hk hj
    have := Nat.mul_le_mul_left (K j) hjN.le
    rw [Nat.mul_sub]
    omega
  obtain ⟨dl, du⟩ := band d hd hdN
  obtain ⟨el, eu⟩ := band e he heN
  rcases lt_trichotomy (K d) (K e) with lt | same | gt
  · have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at h
    omega
  · rw [← same] at eq
    have := Nat.mul_left_cancel (fam d hd hdN).2.2.1 eq
    omega
  · have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at h
    omega

/-- Translate the no-unit predicate back to equation (1) of note 23. -/
theorem gw_iff_gcd : GW N K ↔
    ∀ d, 0 < d → d < N → 1 < K d →
      ∀ F, d ≤ F → F < K d * d → 1 < Nat.gcd F (N-d) := by
  constructor
  · intro gw d hd hdN _ F lo hi
    have pos := Nat.gcd_pos_of_pos_right F (show 0 < N-d by omega)
    by_contra! le
    exact gw d F ⟨hd, hdN, lo, hi, Nat.coprime_iff_gcd_eq_one.mpr (by omega)⟩
  · rintro h d F ⟨hd, hdN, lo, hi, cp⟩
    have ch : 1 < K d := by nlinarith
    exact (h d hd hdN ch F lo hi).ne cp.gcd_eq_one.symm

/-- Unconditional classification when each changed multiplier bounds
all prime factors of the earlier multipliers. -/
theorem tight_iff_ordered (hn : 1 < N) (fam : Family N K) (order : OrderedFactors N K) :
    Tight N K ↔ GW N K :=
  ⟨fun t => gw_of_ordered fam order t.2, tight_of_gw hn fam⟩

/-- Arbitrary mixtures of unmodified rows and powers of two. -/
theorem tight_iff_pow_two (hn : 1 < N) (fam : Family N K)
    (powers : ∀ e, 0 < e → e < N → ∃ i : ℕ, K e = 2^i) :
    Tight N K ↔ GW N K := by
  apply tight_iff_ordered hn fam
  intro d _ hdN ch e he ed p hp dvd
  obtain ⟨i, eq⟩ := powers e he (ed.trans hdN)
  rw [eq] at dvd
  exact (Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow dvd)).trans ch

/-- Any fixed multiplier, applied to an arbitrary subset of eligible rows. -/
theorem tight_iff_uniform (hn : 1 < N) (fam : Family N K) (k : ℕ)
    (uniform : ∀ e, 0 < e → e < N → K e = 1 ∨ K e = k) :
    Tight N K ↔ GW N K := by
  apply tight_iff_ordered hn fam
  intro d hd hdN ch e he ed p hp dvd
  have eq := (uniform d hd hdN).resolve_left (by omega)
  rcases uniform e he (ed.trans hdN) with one | same
  · rw [one] at dvd
    exact False.elim (hp.not_dvd_one dvd)
  · rw [same, ← eq] at dvd
    exact Nat.le_of_dvd (by omega) dvd

/-- The original modular reduction, retained for callers supplying a selection proof. -/
theorem tight_iff_of_selection (selection : PrimeSelection) (hn : 1 < N)
    (fam : Family N K) : Tight N K ↔ GW N K :=
  ⟨fun t => gw_of_selection selection fam t.2, tight_of_gw hn fam⟩

/-- The general converse, with no ordering restriction on multipliers. -/
theorem gw_of_not_strict (fam : Family N K) (ns : ¬ Strict N K) : GW N K :=
  gw_of_selection primeSelection fam ns

/-- Note 23, equation (1), for arbitrary simultaneous accelerations in Family. -/
theorem tight_iff_gw (hn : 1 < N) (fam : Family N K) : Tight N K ↔ GW N K :=
  tight_iff_of_selection primeSelection hn fam

theorem tight_iff_gcd (hn : 1 < N) (fam : Family N K) :
    Tight N K ↔ ∀ d, 0 < d → d < N → 1 < K d →
      ∀ F, d ≤ F → F < K d * d → 1 < Nat.gcd F (N-d) :=
  (tight_iff_gw hn fam).trans gw_iff_gcd

/-- At the first failing deficit some inverse parameter supplies a strict
time by the rational endpoint formula of note 23, equation (2). -/
theorem first_failure_witness {d F : ℕ} (fam : Family N K)
    (first : ∀ e, e < d → ∀ f, ¬ UnitIn N K e f) (start : UnitIn N K d F) :
    ∃ (f : ℕ) (a b : ℤ), UnitIn N K d f ∧ a * ((N-d : ℕ) : ℤ) + b*f = 1 ∧
      ∀ e, 0 < e → e < N →
        1 / (N : ℝ) < distance (K e * (N-e)) (endpoint N f a) := by
  obtain ⟨f, u, free⟩ := survivor_of_selection primeSelection fam first start
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr u.2.2.2.2.symm
  exact ⟨f, a, b, u, hab, witness fam u hab free⟩

end LonelyRunner
