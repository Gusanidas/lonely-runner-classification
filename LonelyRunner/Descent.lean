module

public import LonelyRunner.Survivors

/-! The prime-power descent and a closed converse for a class of simultaneous
accelerations. No prime distribution result is needed here. -/

@[expose] public section

namespace LonelyRunner

variable {N d F p : ℕ} {K : ℕ → ℕ}

/-- A first power at least d lies strictly below p*d. -/
lemma power_in_window (hd : 0 < d) (hp : 1 < p) : ∃ i : ℕ, d ≤ p^i ∧ p^i < p*d := by
  have ex : ∃ i : ℕ, d ≤ p^i := ⟨d, (Nat.lt_pow_self hp).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases hi : Nat.find ex with
  | zero => rw [pow_zero]; nlinarith
  | succ i =>
    have lt : p^i < d := lt_of_not_ge (Nat.find_min ex (m := i) (by omega))
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left lt (by omega)

/-- Under failure of strict separation, every prime power in a changed
interval has its base prime dividing the missing speed. This includes
powers whose base is larger than the multiplier. -/
theorem power_test (fam : Family N K) (ns : ¬ Strict N K) (hp : p.Prime)
    (hd : 0 < d) (hdN : d < N) {i : ℕ} (lo : d ≤ p^i) (hi : p^i < K d*d) :
    p ∣ N-d := by
  induction d using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    by_contra nd
    have cp := hp.coprime_iff_not_dvd.mpr nd
    have u : UnitIn N K d (p^i) := ⟨hd, hdN, lo, hi, cp.pow_left i⟩
    obtain ⟨e, b⟩ := blocker_of_not_strict fam ns u
    have pe : p ∣ K e := by
      by_contra h
      exact b.shared lo ((hp.coprime_iff_not_dvd.mpr h).pow_left i)
    obtain ⟨he, ed, le, dvd⟩ := b
    have hk := (fam e he (ed.trans hdN)).2.2.1
    have ple := Nat.le_of_dvd hk pe
    have he2 : 1 < e := by
      by_contra h
      have : e = 1 := by omega
      subst e
      exact ns (strict_at_one fam (by omega) (hp.one_lt.trans_le ple))
    have pd : p ∣ d-e := by
      by_contra h
      have small := ((hp.coprime_iff_not_dvd.mpr h).pow_left i).dvd_of_dvd_mul_right dvd
      have := Nat.le_of_dvd hk small
      nlinarith
    obtain ⟨j, ej, jp⟩ := power_in_window he hp.one_lt
    have prior := ih e ed he (ed.trans hdN) ej (jp.trans_le (Nat.mul_le_mul_right e ple))
    apply nd
    rw [show N-d = (N-e)-(d-e) by omega]
    exact Nat.dvd_sub prior pd

theorem small_prime_test (fam : Family N K) (ns : ¬ Strict N K)
    (hd : 0 < d) (hdN : d < N) (hp : p.Prime) (hle : p ≤ K d) : p ∣ N-d := by
  obtain ⟨i, lo, hi⟩ := power_in_window hd hp.one_lt
  exact power_test fam ns hp hd hdN lo (hi.trans_le (Nat.mul_le_mul_right d hle))

/-- Every prime factor of an earlier multiplier is bounded by each
later changed multiplier. Includes all constant-factor changes and
arbitrary mixtures of powers of two. -/
def OrderedFactors (N : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ d, 0 < d → d < N → 1 < K d →
    ∀ e, 0 < e → e < d → ∀ p : ℕ, p.Prime → p ∣ K e → p ≤ K d

theorem gw_of_ordered (fam : Family N K) (order : OrderedFactors N K)
    (ns : ¬ Strict N K) : GW N K := by
  intro d F u
  obtain ⟨hd, hdN, lo, hi, cp⟩ := u
  have changed : 1 < K d := by nlinarith
  apply ns
  apply strict_of_coprime fam (show UnitIn N K d F from ⟨hd, hdN, lo, hi, cp⟩)
  intro e he ed
  apply Nat.coprime_of_dvd
  intro p hp pf pe
  have bound := order d hd hdN changed e he ed p hp pe
  have unit := Nat.Coprime.coprime_dvd_left pf cp
  exact (hp.coprime_iff_not_dvd.mp unit) (small_prime_test fam ns hd hdN hp bound)

end LonelyRunner
