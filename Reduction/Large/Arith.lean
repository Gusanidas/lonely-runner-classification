module

public import Reduction.Primes
public import Reduction.Large.Defs

/-! §5, first paragraph: `A(q) ≤ 1 + ω(q) ≤ 1 + log₂ N` and `2^ω(q) ≤ 64 q^{1/4}`,
in integer form, and the size of the error term in the dense range. -/

@[expose] public section

namespace Reduction

open Finset

theorem ratioA_pos {q : ℕ} (hq : 0 < q) : 0 < ratioA q := by
  unfold ratioA
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact div_pos hq' hφ

/-- `A(q) = ∏_{p ∣ q} p/(p-1)`. -/
theorem ratioA_eq_prod {q : ℕ} (hq : 0 < q) :
    ratioA q = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  unfold ratioA
  exact div_totient_eq_prod hq.ne'

theorem one_le_ratioA {q : ℕ} (hq : 0 < q) : 1 ≤ ratioA q := by
  unfold ratioA
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [one_le_div hφ]
  exact_mod_cast Nat.totient_le q

theorem one_le_ratioB (q : ℕ) : 1 ≤ ratioB q := by
  unfold ratioB
  refine Finset.one_le_prod₀ fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  rw [one_le_div (by linarith)]
  linarith

/-- The product of `p/(p-1)` over the first `k` primes is at most `k + 1`: the `i`th
prime is at least `i + 2`, and `∏_{i<k} (i+2)/(i+1)` telescopes. -/
private lemma prod_nth_ratio_le (k : ℕ) :
    ∏ i ∈ range k, ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1)) ≤
      (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    have h1 : (n : ℝ) + 2 ≤ (Nat.nth Nat.Prime n : ℝ) := by
      exact_mod_cast Nat.add_two_le_nth_prime n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : (Nat.nth Nat.Prime n : ℝ) / ((Nat.nth Nat.Prime n : ℝ) - 1) ≤
        ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h3 : (0 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) / ((Nat.nth Nat.Prime n : ℝ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    calc _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 2) / ((n : ℝ) + 1)) :=
          mul_le_mul ih h2 h3 (by linarith)
      _ = ((n + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          field_simp
          ring

/-- `A(q) ≤ ω(q) + 1`, since the `i`th prime is at least `i + 1`. -/
theorem ratioA_le_card {q : ℕ} (hq : 0 < q) : ratioA q ≤ (q.primeFactors.card : ℝ) + 1 := by
  rw [ratioA_eq_prod hq]
  exact (prod_ratio_le_nth_prime q.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)).trans (prod_nth_ratio_le _)

theorem two_pow_card_le {q : ℕ} (hq : 0 < q) : 2 ^ q.primeFactors.card ≤ q := by
  have h1 : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
    calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := (prod_const 2).symm
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact h1.trans (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

/-- At most six primes are below `16`. -/
private lemma card_small_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (P.filter (· < 16)).card ≤ 6 := by
  have hsub : P.filter (· < 16) ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpP, hlt⟩ := hp
    have hpr : p.Prime := hP p hpP
    clear hpP
    interval_cases p <;> first | decide | exact absurd hpr (by norm_num)
  exact (card_le_card hsub).trans (by decide)

/-- `2^ω(q) ≤ 64 q^{1/4}`: at most six primes are below `16`. -/
theorem two_pow_card_pow_four_le {q : ℕ} (hq : 0 < q) :
    (2 ^ q.primeFactors.card) ^ 4 ≤ 2 ^ 24 * q := by
  have hP : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hS : (q.primeFactors.filter (fun p => p < 16)).card ≤ 6 := card_small_primes _ hP
  have hT : 16 ^ (q.primeFactors.filter (fun p => ¬ p < 16)).card ≤ q := by
    have h1 : 16 ^ (q.primeFactors.filter (fun p => ¬ p < 16)).card ≤
        ∏ p ∈ q.primeFactors.filter (fun p => ¬ p < 16), p := by
      calc 16 ^ (q.primeFactors.filter (fun p => ¬ p < 16)).card
          = ∏ _p ∈ q.primeFactors.filter (fun p => ¬ p < 16), 16 := (prod_const 16).symm
        _ ≤ ∏ p ∈ q.primeFactors.filter (fun p => ¬ p < 16), p :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => by
              rw [mem_filter] at hp
              omega)
    have h2 : ∏ p ∈ q.primeFactors.filter (fun p => ¬ p < 16), p ∣ q :=
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd q)
    exact h1.trans (Nat.le_of_dvd hq h2)
  have hcard : (q.primeFactors.filter (fun p => p < 16)).card +
      (q.primeFactors.filter (fun p => ¬ p < 16)).card = q.primeFactors.card :=
    card_filter_add_card_filter_not (fun p => p < 16)
  have h16 : (2 ^ q.primeFactors.card) ^ 4 = 16 ^ q.primeFactors.card := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc (2 ^ q.primeFactors.card) ^ 4
      = 16 ^ (q.primeFactors.filter (fun p => p < 16)).card *
        16 ^ (q.primeFactors.filter (fun p => ¬ p < 16)).card := by
        rw [h16, ← hcard, pow_add]
    _ ≤ 16 ^ 6 * q := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hS) hT
    _ = 2 ^ 24 * q := by norm_num

/-- `A(q) ≤ 1 + s` for `q < N`, `s = log₂ N`. -/
theorem ratioA_le_log {N q : ℕ} (hq : 0 < q) (hqN : q < N) :
    ratioA q ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
  have h1 := ratioA_le_card hq
  have h2 : q.primeFactors.card ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by norm_num) ((two_pow_card_le hq).trans hqN.le)
  have h3 : (q.primeFactors.card : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast h2
  push_cast
  linarith

/-- `(j + 1)^12 ≤ 2^j` for `j ≥ 100`. -/
private lemma succ_pow_twelve_le (j : ℕ) (hj : 100 ≤ j) : (j + 1) ^ 12 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : 100 * (j + 2) ≤ 101 * (j + 1) := by omega
    have h3 : (101 : ℕ) ^ 12 ≤ 2 * 100 ^ 12 := by norm_num
    have h4 : 100 ^ 12 * (j + 2) ^ 12 ≤ 100 ^ 12 * (2 * (j + 1) ^ 12) := by
      calc 100 ^ 12 * (j + 2) ^ 12 = (100 * (j + 2)) ^ 12 := by rw [mul_pow]
        _ ≤ (101 * (j + 1)) ^ 12 := Nat.pow_le_pow_left h1 12
        _ = 101 ^ 12 * (j + 1) ^ 12 := by rw [mul_pow]
        _ ≤ 2 * 100 ^ 12 * (j + 1) ^ 12 := Nat.mul_le_mul_right _ h3
        _ = 100 ^ 12 * (2 * (j + 1) ^ 12) := by ring
    have h5 : (j + 2) ^ 12 ≤ 2 * (j + 1) ^ 12 :=
      Nat.le_of_mul_le_mul_left h4 (by norm_num)
    calc (j + 1 + 1) ^ 12 = (j + 2) ^ 12 := rfl
      _ ≤ 2 * (j + 1) ^ 12 := h5
      _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (j + 1) := by ring

theorem log_pow_le {N : ℕ} (hN : 2 ^ 100 < N) : (Nat.log 2 N + 1) ^ 12 ≤ N := by
  have hj : 100 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN.le
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact absurd hN (Nat.not_lt_zero _)
  exact (succ_pow_twelve_le _ hj).trans (Nat.pow_log_le_self 2 hN0)

/-- The arithmetic behind `err_small`, with `S = 2^ω(q)` and `L = 1 + log₂ N`. -/
private lemma err_aux {N S L r : ℕ} (hN : 2 ^ 100 < N) (hS4 : S ^ 4 ≤ 2 ^ 24 * N)
    (hL : L ^ 12 ≤ N) (dense : N < 100 * L * r) : 2 ^ 25 * 10 ^ 5 * S ≤ r := by
  have hX : (100 * L * (2 ^ 25 * 10 ^ 5 * S)) ^ 12 ≤ N ^ 12 := by
    calc (100 * L * (2 ^ 25 * 10 ^ 5 * S)) ^ 12
        = (100 ^ 12 * (2 ^ 25 * 10 ^ 5) ^ 12) * (L ^ 12 * (S ^ 4) ^ 3) := by ring
      _ ≤ (100 ^ 12 * (2 ^ 25 * 10 ^ 5) ^ 12) * (N * (2 ^ 24 * N) ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hL (Nat.pow_le_pow_left hS4 3))
      _ = (100 ^ 12 * (2 ^ 25 * 10 ^ 5) ^ 12 * (2 ^ 24) ^ 3) * N ^ 4 := by ring
      _ ≤ (2 ^ 100) ^ 8 * N ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ N ^ 8 * N ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN.le 8)
      _ = N ^ 12 := by ring
  have hXN : 100 * L * (2 ^ 25 * 10 ^ 5 * S) ≤ N :=
    (Nat.pow_le_pow_iff_left (by norm_num)).mp hX
  have hlt : 100 * L * (2 ^ 25 * 10 ^ 5 * S) < 100 * L * r := lt_of_le_of_lt hXN dense
  exact (Nat.lt_of_mul_lt_mul_left hlt).le

/-- In the dense range `r > N / (100 (1 + s))` the sieve error `2^25 · 2^ω(q)` is
below `r / 10^5` for every `q < N`. -/
theorem err_small {N q r : ℕ} (hN : 2 ^ 100 < N) (hq : 0 < q) (hqN : q < N)
    (dense : N < 100 * (Nat.log 2 N + 1) * r) :
    2 ^ 25 * 10 ^ 5 * 2 ^ q.primeFactors.card ≤ r := by
  have hS4 : (2 ^ q.primeFactors.card) ^ 4 ≤ 2 ^ 24 * N :=
    (two_pow_card_pow_four_le hq).trans (Nat.mul_le_mul_left _ hqN.le)
  exact err_aux hN hS4 (log_pow_le hN) dense

/-- There are as many holes as insertions. -/
theorem card_holes {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v) (card : V.card = N - 1) :
    (holes N V).card = (insertions N V).card := by
  unfold holes insertions
  have h1 : (V.filter (fun v => N ≤ v)).card + (V.filter (fun v => ¬ N ≤ v)).card = V.card :=
    card_filter_add_card_filter_not (fun v => N ≤ v)
  have h2 : ((Ico 1 N).filter (fun v => v ∈ V)).card +
      ((Ico 1 N).filter (fun v => ¬ v ∈ V)).card = (Ico 1 N).card :=
    card_filter_add_card_filter_not (fun v => v ∈ V)
  have h3 : V.filter (fun v => ¬ N ≤ v) = (Ico 1 N).filter (fun v => v ∈ V) := by
    ext v
    rw [mem_filter, mem_filter, mem_Ico]
    constructor
    · rintro ⟨hv, hlt⟩
      have := pos v hv
      exact ⟨⟨by omega, by omega⟩, hv⟩
    · rintro ⟨⟨_, hlt⟩, hv⟩
      exact ⟨hv, by omega⟩
  have h4 : (Ico 1 N).card = N - 1 := Nat.card_Ico 1 N
  rw [h3] at h1
  omega

end Reduction
