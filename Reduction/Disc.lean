module

public import Reduction.Disc.Data1
public import Reduction.Disc.Data2
public import Reduction.Disc.Data3
public import Reduction.Disc.Data4
public import Reduction.Disc.Data5
public import Mathlib

/-! §4, the moduli below the analytic range. For `86 ≤ q < 1163` and
`q ∈ {2310, 2730}` the kernel computed the exact spread of
`q · #{x < n coprime to q} - n φ(q)` over one period (`Reduction.Disc.Defs`).
Its periodicity turns this into a lower bound for units in every interval, and
the kernel also checked that the resulting error passes the missing-partner test.
This replaces the paper's finite check of 81,993 pairs. -/

@[expose] public section

namespace Reduction

open Finset

/-! ### Helper lemmas about the kernel-evaluable definitions -/

private lemma unitStep_eq (q x c : ℕ) :
    Disc.unitStep q x c = c + if Nat.Coprime x q then 1 else 0 := by
  show cond (Nat.beq (Nat.gcd x q) 1) (c + 1) c = _
  cases h : Nat.beq (Nat.gcd x q) 1
  · have hx : ¬ Nat.Coprime x q := Nat.ne_of_beq_eq_false h
    simp [hx]
  · have hx : Nat.Coprime x q := Nat.eq_of_beq_eq_true h
    simp [hx]

private lemma unitCount_succ (q n : ℕ) :
    Disc.unitCount q (n + 1) = Disc.unitCount q n + if Nat.Coprime n q then 1 else 0 := by
  show Disc.unitStep q n (Disc.unitCount q n) = _
  exact unitStep_eq q n _

private lemma unitCount_eq_sum (q n : ℕ) :
    Disc.unitCount q n = ∑ k ∈ range n, if Nat.Coprime k q then 1 else 0 := by
  induction n with
  | zero => exact (Finset.sum_range_zero _).symm
  | succ n ih => rw [unitCount_succ, ih, Finset.sum_range_succ]

private lemma unitCount_le (q n : ℕ) : Disc.unitCount q n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [unitCount_succ]
    split <;> omega

private lemma unitCount_self (q : ℕ) : Disc.unitCount q q = Nat.totient q := by
  rw [unitCount_eq_sum, Nat.totient_eq_card_coprime, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : Nat.Coprime x q
  · rw [ite_eq_left hx, ite_eq_left (Nat.Coprime.symm hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun h' => hx (Nat.Coprime.symm h'))]

/-- Units in `[a, a + m)` are a difference of two prefix counts. -/
private lemma card_Ico_units (q a m : ℕ) :
    ((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card + Disc.unitCount q a =
      Disc.unitCount q (a + m) := by
  rw [Finset.card_filter, unitCount_eq_sum, unitCount_eq_sum,
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right a m)]
  exact Nat.add_comm _ _

/-- Periodicity: `U(n + q) = U(n) + φ`. -/
private lemma unitCount_add_period (q n : ℕ) :
    Disc.unitCount q (n + q) = Disc.unitCount q n + Disc.unitCount q q := by
  induction n with
  | zero =>
    show Disc.unitCount q (0 + q) = 0 + Disc.unitCount q q
    simp only [Nat.zero_add]
  | succ n ih =>
    rw [show n + 1 + q = (n + q) + 1 by omega, unitCount_succ, unitCount_succ, ih]
    by_cases hc : Nat.Coprime n q
    · rw [ite_eq_left (Nat.coprime_add_self_left.mpr hc), ite_eq_left hc]
      omega
    · rw [ite_eq_right (fun h' => hc (Nat.coprime_add_self_left.mp h')), ite_eq_right hc]
      omega

private lemma unitCount_add_mul (q r k : ℕ) :
    Disc.unitCount q (r + q * k) = Disc.unitCount q r + k * Disc.unitCount q q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r + q * (k + 1) = (r + q * k) + q by ring, unitCount_add_period, ih]
    ring

/-- One step of the scan. -/
private lemma discScan_succ (q phi n : ℕ) :
    Disc.discScan q phi (n + 1) =
      ⟨Disc.unitStep q n (Disc.discScan q phi n).c,
        Nat.min (q * (Disc.discScan q phi n).c + q * q - n * phi) (Disc.discScan q phi n).lo,
        Nat.max (Disc.discScan q phi n).hi (q * (Disc.discScan q phi n).c + q * q - n * phi)⟩ := by
  rfl

/-- Invariant of the scan: the count field is `U(n)` and `[lo, hi]` contains
`e x = q U(x) + q² - x φ` (truncated subtraction) for every `x < n`. -/
private lemma discScan_spec (q phi n : ℕ) :
    (Disc.discScan q phi n).c = Disc.unitCount q n ∧
    ∀ x < n, (Disc.discScan q phi n).lo ≤ q * Disc.unitCount q x + q * q - x * phi ∧
      q * Disc.unitCount q x + q * q - x * phi ≤ (Disc.discScan q phi n).hi := by
  induction n with
  | zero => exact ⟨rfl, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | succ n ih =>
    obtain ⟨hc, hb⟩ := ih
    rw [discScan_succ]
    refine ⟨?_, fun x hx => ?_⟩
    · show Disc.unitStep q n (Disc.discScan q phi n).c = Disc.unitCount q (n + 1)
      exact congrArg (Disc.unitStep q n) hc
    · show Nat.min (q * (Disc.discScan q phi n).c + q * q - n * phi) (Disc.discScan q phi n).lo ≤
            q * Disc.unitCount q x + q * q - x * phi ∧
          q * Disc.unitCount q x + q * q - x * phi ≤
            Nat.max (Disc.discScan q phi n).hi (q * (Disc.discScan q phi n).c + q * q - n * phi)
      rw [hc, Nat.min_eq_min, Nat.max_eq_max]
      by_cases hxn : x < n
      · obtain ⟨h1, h2⟩ := hb x hxn
        exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
      · have hx' : x = n := by omega
        subst hx'
        exact ⟨min_le_left _ _, le_max_right _ _⟩

/-- For every `n`, `q U(n) - n φ + q²` lies in `[lo, hi]` (periodicity + the scan). -/
private lemma E_bounds (q : ℕ) (hq : 0 < q) (n : ℕ) :
    ((Disc.discScan q (Disc.unitCount q q) q).lo : ℝ) ≤
        (q : ℝ) * (Disc.unitCount q n : ℝ) - (n : ℝ) * (Disc.unitCount q q : ℝ) + (q : ℝ) * q ∧
      (q : ℝ) * (Disc.unitCount q n : ℝ) - (n : ℝ) * (Disc.unitCount q q : ℝ) + (q : ℝ) * q ≤
        ((Disc.discScan q (Disc.unitCount q q) q).hi : ℝ) := by
  obtain ⟨r, k, hr, rfl⟩ : ∃ r k, r < q ∧ n = r + q * k :=
    ⟨n % q, n / q, Nat.mod_lt n hq, (Nat.mod_add_div n q).symm⟩
  have hU := unitCount_add_mul q r k
  have hphi_le : Disc.unitCount q q ≤ q := unitCount_le q q
  have hrphi : r * Disc.unitCount q q ≤ q * Disc.unitCount q r + q * q :=
    le_trans (Nat.mul_le_mul hr.le hphi_le) (Nat.le_add_left _ _)
  obtain ⟨-, hb⟩ := discScan_spec q (Disc.unitCount q q) q
  obtain ⟨h1, h2⟩ := hb r hr
  have hcast : ((q * Disc.unitCount q r + q * q - r * Disc.unitCount q q : ℕ) : ℝ) =
      (q : ℝ) * (Disc.unitCount q r : ℝ) + (q : ℝ) * q -
        (r : ℝ) * (Disc.unitCount q q : ℝ) := by
    rw [Nat.cast_sub hrphi]
    push_cast
    ring
  have h1' : ((Disc.discScan q (Disc.unitCount q q) q).lo : ℝ) ≤
      ((q * Disc.unitCount q r + q * q - r * Disc.unitCount q q : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : ((q * Disc.unitCount q r + q * q - r * Disc.unitCount q q : ℕ) : ℝ) ≤
      ((Disc.discScan q (Disc.unitCount q q) q).hi : ℝ) := by
    exact_mod_cast h2
  rw [hcast] at h1' h2'
  rw [hU]
  push_cast
  constructor <;> linarith

/-- The real-number part of soundness, with the scan data abstracted. -/
private lemma sound_aux (q phi lo hi : ℕ) (U : ℕ → ℕ) (hq : 0 < q)
    (hE : ∀ n : ℕ, (lo : ℝ) ≤ (q : ℝ) * (U n : ℝ) - (n : ℝ) * (phi : ℝ) + (q : ℝ) * q ∧
      (q : ℝ) * (U n : ℝ) - (n : ℝ) * (phi : ℝ) + (q : ℝ) * q ≤ (hi : ℝ))
    (hcnt : ∀ a m : ℕ,
      ((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card + U a = U (a + m))
    (htest : 10000 * q * q + 640000 * (hi - lo) < 82304 * phi * q) :
    ∃ D : ℝ, (∀ a m : ℕ, (m : ℝ) * (phi : ℝ) / q - D ≤
        (((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card : ℝ)) ∧
      (q : ℝ) / 128 < 643 / 10000 * (phi : ℝ) - D / 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hle : lo ≤ hi := by
    obtain ⟨h1, h2⟩ := hE 0
    exact_mod_cast le_trans h1 h2
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((hi : ℝ) - lo) / q := ⟨_, rfl⟩
  refine ⟨D, fun a m => ?_, ?_⟩
  · obtain ⟨hA1, hA2⟩ := hE a
    obtain ⟨hB1, hB2⟩ := hE (a + m)
    have hc : (((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card : ℝ) + (U a : ℝ) =
        (U (a + m) : ℝ) := by
      exact_mod_cast hcnt a m
    generalize (((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card : ℝ) = C at hc ⊢
    have hq' : (q : ℝ) * (U (a + m) : ℝ) = (q : ℝ) * C + (q : ℝ) * (U a : ℝ) := by
      rw [← hc]; ring
    rw [Nat.cast_add] at hB1 hB2
    have key : (m : ℝ) * phi - ((hi : ℝ) - lo) ≤ C * q := by linarith
    have hsplit : (m : ℝ) * phi / q - D = ((m : ℝ) * phi - ((hi : ℝ) - lo)) / q := by
      rw [hD]; ring
    rw [hsplit, div_le_iff₀ hqR]
    exact key
  · have hsub : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - lo := Nat.cast_sub hle
    have h1 : (10000 : ℝ) * q * q + 640000 * ((hi : ℝ) - lo) < 82304 * (phi : ℝ) * q := by
      rw [← hsub]
      exact_mod_cast htest
    have hDq : D * q = (hi : ℝ) - lo := by
      rw [hD]; exact div_mul_cancel₀ _ hqR.ne'
    have h2 : (q : ℝ) * (10000 * q + 640000 * D - 82304 * phi) < 0 := by
      linarith
    have h3 : (10000 : ℝ) * q + 640000 * D - 82304 * phi < 0 := by
      by_contra hcon
      have := mul_nonneg hqR.le (not_lt.mp hcon)
      linarith
    linarith

/-- `allDiscOK q0 n` gives `discOK` at each of `q0, …, q0 + n - 1`. -/
private lemma allDiscOK_spec (q0 n : ℕ) :
    Disc.allDiscOK q0 n = true → ∀ i < n, Disc.discOK (q0 + i) = true := by
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro h i hi
    have h' : (Disc.discOK (q0 + n) && Disc.allDiscOK q0 n) = true := h
    simp only [Bool.and_eq_true] at h'
    by_cases hin : i < n
    · exact ih h'.2 i hin
    · have : i = n := by omega
      subst this
      exact h'.1

/-- Soundness of the scan: a passing modulus has an interval-count error `D` with
`q/128 < 0.0643 φ(q) - D/2`. -/
theorem Disc.sound {q : ℕ} (hq : 0 < q) (h : Disc.discOK q = true) :
    ∃ D : ℝ, (∀ a m : ℕ, (m : ℝ) * (Nat.totient q : ℝ) / q - D ≤
        (((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card : ℝ)) ∧
      (q : ℝ) / 128 < 643 / 10000 * (Nat.totient q : ℝ) - D / 2 := by
  have h2 : Nat.blt (10000 * q * q + 640000 * ((Disc.discScan q (Disc.unitCount q q) q).hi -
      (Disc.discScan q (Disc.unitCount q q) q).lo)) (82304 * Disc.unitCount q q * q) = true := h
  have htest : 10000 * q * q + 640000 * ((Disc.discScan q (Disc.unitCount q q) q).hi -
      (Disc.discScan q (Disc.unitCount q q) q).lo) < 82304 * Disc.unitCount q q * q := by
    exact Nat.le_of_ble_eq_true h2
  have key := sound_aux q (Disc.unitCount q q) (Disc.discScan q (Disc.unitCount q q) q).lo
    (Disc.discScan q (Disc.unitCount q q) q).hi (Disc.unitCount q) hq (E_bounds q hq)
    (card_Ico_units q) htest
  rw [unitCount_self] at key
  exact key

/-- The computed range. -/
theorem disc_small {q : ℕ} (hq : (86 ≤ q ∧ q < 1163) ∨ q = 2310 ∨ q = 2730) :
    ∃ D : ℝ, (∀ a m : ℕ, (m : ℝ) * (Nat.totient q : ℝ) / q - D ≤
        (((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card : ℝ)) ∧
      (q : ℝ) / 128 < 643 / 10000 * (Nat.totient q : ℝ) - D / 2 := by
  have hpos : 0 < q := by rcases hq with ⟨h1, _⟩ | h1 | h1 <;> omega
  have hok : Disc.discOK q = true := by
    rcases hq with ⟨h1, h2⟩ | rfl | rfl
    · by_cases ha : q < 586
      · have := allDiscOK_spec 86 500 Disc.data1 (q - 86) (by omega)
        rwa [show 86 + (q - 86) = q by omega] at this
      · by_cases hb : q < 825
        · have := allDiscOK_spec 586 239 Disc.data2 (q - 586) (by omega)
          rwa [show 586 + (q - 586) = q by omega] at this
        · by_cases hc : q < 1008
          · have := allDiscOK_spec 825 183 Disc.data3 (q - 825) (by omega)
            rwa [show 825 + (q - 825) = q by omega] at this
          · have := allDiscOK_spec 1008 155 Disc.data4 (q - 1008) (by omega)
            rwa [show 1008 + (q - 1008) = q by omega] at this
    · exact Disc.data5.1
    · exact Disc.data5.2
  exact Disc.sound hpos hok

end Reduction
