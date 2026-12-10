module

public import Reduction.Large.Arith
public import Reduction.Large.Sieve
public import Reduction.Large.Numeric

/-! §§5–6: the weighted 160th moments of `A` and `B` over the moduli `q < N`,
with the weights `u_d = min(1, (X/d)^2)`, `d = N - q`. Each is bounded in two
ways, through `∑_{a ≤ N} c(a) ≤ N ∑ c(a)/a` and through
`∑_{a ≤ N} c(a) ≤ √N ∏ (1 + c(p)/√p)`. -/

@[expose] public section

namespace Reduction

open Finset

theorem wt_nonneg (N X q : ℕ) : 0 ≤ wt N X q := by
  unfold wt
  exact le_min zero_le_one (sq_nonneg _)

theorem wt_le_one (N X q : ℕ) : wt N X q ≤ 1 := by
  unfold wt
  exact min_le_left _ _

theorem wt_mono (N X : ℕ) {q q' : ℕ} (h : q ≤ q') (hq' : q' < N) : wt N X q ≤ wt N X q' := by
  unfold wt
  have h1 : (0 : ℝ) < ((N - q' : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hq')
  have h2 : ((N - q' : ℕ) : ℝ) ≤ ((N - q : ℕ) : ℝ) := Nat.cast_le.2 (Nat.sub_le_sub_left h N)
  have h3 : (X : ℝ) / ((N - q : ℕ) : ℝ) ≤ (X : ℝ) / ((N - q' : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg X) h1 h2
  have h0 : (0 : ℝ) ≤ (X : ℝ) / ((N - q : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg _)
  exact min_le_min le_rfl (pow_le_pow_left₀ h0 h3 2)

/-- `∑_{1 ≤ d < N} min(1, (X/d)^2) ≤ 2X`: the terms with `d ≤ X` are at most `1`,
the others are at most `X^2/d^2`, and `∑_{d > X} 1/d^2 ≤ 1/X`. -/
private theorem sum_min_le (N : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    ∑ d ∈ Ico 1 N, min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2) ≤ 2 * (X : ℝ) := by
  have hX0 : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.2 hX
  have hcard : ∀ a b : ℕ,
      ∑ d ∈ Ico a b, min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2) ≤ ((b - a : ℕ) : ℝ) := by
    intro a b
    calc ∑ d ∈ Ico a b, min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2)
        ≤ ∑ _d ∈ Ico a b, (1 : ℝ) := Finset.sum_le_sum (fun d _ => min_le_left _ _)
      _ = ((b - a : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rcases le_or_gt N (X + 1) with hN | hN
  · have h1 := hcard 1 N
    have h2 : ((N - 1 : ℕ) : ℝ) ≤ (X : ℝ) := Nat.cast_le.2 (by omega)
    linarith
  · have hsplit : ∑ d ∈ Ico 1 N, min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2)
        = ∑ d ∈ Ico 1 (X + 1), min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2)
          + ∑ d ∈ Ico (X + 1) N, min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2) :=
      (Finset.sum_Ico_consecutive (fun d : ℕ => min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2))
        (by omega) (by omega)).symm
    have h1 : ∑ d ∈ Ico 1 (X + 1), min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2) ≤ (X : ℝ) := by
      have h := hcard 1 (X + 1)
      rwa [Nat.add_sub_cancel] at h
    have h2 : ∑ d ∈ Ico (X + 1) N, min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2) ≤ (X : ℝ) := by
      have hset : Ico (X + 1) N = Ioc X (N - 1) := by
        ext d
        simp only [Finset.mem_Ico, Finset.mem_Ioc]
        omega
      have hps : ∑ d ∈ Ioc X (N - 1), ((d : ℝ) ^ 2)⁻¹ ≤ (X : ℝ)⁻¹ - ((N - 1 : ℕ) : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub (by omega) (by omega)
      have hinv : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
      rw [hset]
      calc ∑ d ∈ Ioc X (N - 1), min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2)
          ≤ ∑ d ∈ Ioc X (N - 1), (X : ℝ) ^ 2 * ((d : ℝ) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum
            intro d _
            rw [← div_eq_mul_inv, ← div_pow]
            exact min_le_right _ _
        _ = (X : ℝ) ^ 2 * ∑ d ∈ Ioc X (N - 1), ((d : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ (X : ℝ) ^ 2 * ((X : ℝ)⁻¹ - ((N - 1 : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hps (sq_nonneg _)
        _ ≤ (X : ℝ) ^ 2 * (X : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = (X : ℝ) := by rw [sq, mul_assoc, mul_inv_cancel₀ hX0.ne', mul_one]
    linarith

/-- The weights sum to at most `2X`. -/
theorem sum_wt_le (N : ℕ) {X : ℕ} (hX : 1 ≤ X) : ∑ q ∈ Ico 1 N, wt N X q ≤ 2 * (X : ℝ) := by
  have h := Finset.sum_Ico_reflect (fun d : ℕ => min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2)) 1
    (m := N) (n := N) (Nat.le_add_right N 1)
  have e1 : N + 1 - N = 1 := by omega
  have e2 : N + 1 - 1 = N := by omega
  rw [e1, e2] at h
  have hreflect : ∑ q ∈ Ico 1 N, wt N X q
      = ∑ d ∈ Ico 1 N, min (1 : ℝ) (((X : ℝ) / (d : ℝ)) ^ 2) := h
  rw [hreflect]
  exact sum_min_le N hX

private theorem primeFactors_eq_filter {N q : ℕ} (hq : 0 < q) (hqN : q < N) :
    q.primeFactors = (Nat.primesBelow N).filter (· ∣ q) := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_primesBelow]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨lt_of_le_of_lt (Nat.le_of_dvd hq hd) hqN, hp⟩, hd⟩
  · rintro ⟨⟨_, hp⟩, hd⟩
    exact ⟨hp, hd, hq.ne'⟩

/-- `A(q)^160` as a product over the primes below `N` dividing `q`. -/
theorem ratioA_pow_eq {N q : ℕ} (hq : 0 < q) (hqN : q < N) :
    ratioA q ^ 160 = ∏ p ∈ (Nat.primesBelow N).filter (· ∣ q), (1 + cPow p) := by
  calc ratioA q ^ 160
      = (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 160 := by rw [ratioA_eq_prod hq]
    _ = ∏ p ∈ q.primeFactors, (1 + cPow p) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl (fun p _ => (one_add_cPow p).symm)
    _ = ∏ p ∈ (Nat.primesBelow N).filter (· ∣ q), (1 + cPow p) := by
        rw [primeFactors_eq_filter hq hqN]

/-- `B(q)^160` as a product over the primes in `(100, N)` dividing `q`. -/
theorem ratioB_pow_eq {N q : ℕ} (hq : 0 < q) (hqN : q < N) :
    ratioB q ^ 160 =
      ∏ p ∈ ((Nat.primesBelow N).filter (100 < ·)).filter (· ∣ q), (1 + cPow p) := by
  have hset : q.primeFactors.filter (100 < ·)
      = ((Nat.primesBelow N).filter (100 < ·)).filter (· ∣ q) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hp, hd, _⟩, h100⟩
      exact ⟨⟨⟨lt_of_le_of_lt (Nat.le_of_dvd hq hd) hqN, hp⟩, h100⟩, hd⟩
    · rintro ⟨⟨⟨_, hp⟩, h100⟩, hd⟩
      exact ⟨⟨hp, hd, hq.ne'⟩, h100⟩
  calc ratioB q ^ 160
      = (∏ p ∈ q.primeFactors.filter (100 < ·), ((p : ℝ) / ((p : ℝ) - 1))) ^ 160 := rfl
    _ = ∏ p ∈ q.primeFactors.filter (100 < ·), (1 + cPow p) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl (fun p _ => (one_add_cPow p).symm)
    _ = ∏ p ∈ ((Nat.primesBelow N).filter (100 < ·)).filter (· ∣ q), (1 + cPow p) := by
        rw [hset]

/-- The two sieve bounds for a set `P` of primes, with `φ(a) = N/a` and
`φ(a) = √N/√a`. -/
private theorem moment_aux {N X : ℕ} (hX : 1 ≤ X) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ q ∈ Ico 1 N, wt N X q * ∏ p ∈ P.filter (· ∣ q), (1 + cPow p)
      ≤ 2 * (X : ℝ) * ∏ p ∈ P, (1 + cPow p / (p : ℝ))
        + min ((N : ℝ) * ∏ p ∈ P, (1 + cPow p / (p : ℝ)))
            (Real.sqrt N * ∏ p ∈ P, (1 + cPow p * (1 / Real.sqrt p))) := by
  have hc : ∀ p ∈ P, 0 ≤ cPow p := fun p hp => cPow_nonneg (hP p hp).two_le
  have hcop : ∀ p ∈ P, ¬ p ∣ 1 := fun p hp h => (hP p hp).one_lt.ne' (Nat.dvd_one.1 h)
  have hmono : ∀ q q', 1 ≤ q → q ≤ q' → q' < N → wt N X q ≤ wt N X q' :=
    fun q q' _ h h' => wt_mono N X h h'
  -- first choice: `φ(a) = N/a`, `κ(p) = 1/p`
  have hφ1a : ∀ a : ℕ, 1 ≤ a → a < N → (1 : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
    intro a ha haN
    have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
    have haN' : (a : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 haN.le
    rw [one_le_div ha0]
    exact haN'
  have hφma : ∀ a p : ℕ, 1 ≤ a → p.Prime →
      (N : ℝ) / ((a * p : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) * (1 / (p : ℝ)) := by
    intro a p _ _
    apply le_of_eq
    rw [Nat.cast_mul, div_mul_div_comm, mul_one]
  have h1 := sieve_weighted_le (N := N) (wt N X) cPow (fun p => 1 / (p : ℝ))
    (fun a => (N : ℝ) / (a : ℝ)) (2 * (X : ℝ)) (wt_nonneg N X) (wt_le_one N X) hmono
    (sum_wt_le N hX)
    (fun a => div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg a)) hφ1a hφma
    P hP hc (fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)) 1 le_rfl hcop
  -- second choice: `φ(a) = √N/√a`, `κ(p) = 1/√p`
  have hφ1b : ∀ a : ℕ, 1 ≤ a → a < N → (1 : ℝ) ≤ Real.sqrt (N : ℝ) / Real.sqrt (a : ℝ) := by
    intro a ha haN
    have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
    have haN' : (a : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 haN.le
    rw [one_le_div (Real.sqrt_pos.2 ha0)]
    exact Real.sqrt_le_sqrt haN'
  have hφmb : ∀ a p : ℕ, 1 ≤ a → p.Prime →
      Real.sqrt (N : ℝ) / Real.sqrt ((a * p : ℕ) : ℝ)
        ≤ Real.sqrt (N : ℝ) / Real.sqrt (a : ℝ) * (1 / Real.sqrt (p : ℝ)) := by
    intro a p _ _
    apply le_of_eq
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), div_mul_div_comm, mul_one]
  have h2 := sieve_weighted_le (N := N) (wt N X) cPow (fun p => 1 / Real.sqrt (p : ℝ))
    (fun a => Real.sqrt (N : ℝ) / Real.sqrt (a : ℝ)) (2 * (X : ℝ)) (wt_nonneg N X)
    (wt_le_one N X) hmono (sum_wt_le N hX)
    (fun a => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hφ1b hφmb
    P hP hc (fun p _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)) 1 le_rfl hcop
  have hfilter : (Ico 1 N).filter (fun q => 1 ∣ q) = Ico 1 N :=
    Finset.filter_true_of_mem (fun q _ => one_dvd q)
  rw [hfilter] at h1 h2
  simp only [Nat.cast_one, div_one, mul_one_div] at h1
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at h2
  rcases le_total ((N : ℝ) * ∏ p ∈ P, (1 + cPow p / (p : ℝ)))
      (Real.sqrt N * ∏ p ∈ P, (1 + cPow p * (1 / Real.sqrt p))) with h | h
  · rw [min_eq_left h]
    exact h1
  · rw [min_eq_right h]
    exact h2

/-- A product over the primes below `N` is split at `100`: the factors up to `100`
are compared with the full product over the primes below `101`, the others form a
tail. -/
private theorem prod_split_le (N : ℕ) (f g : ℕ → ℝ) (A B : ℝ)
    (hg : ∀ p : ℕ, p.Prime → 1 ≤ g p) (hf0 : ∀ p : ℕ, p.Prime → 0 ≤ f p)
    (hfg : ∀ p : ℕ, p.Prime → f p ≤ g p)
    (hA : ∏ p ∈ Nat.primesBelow 101, g p ≤ A)
    (hB : ∀ P : Finset ℕ, (∀ p ∈ P, 101 ≤ p) → ∏ p ∈ P, f p ≤ B) :
    ∏ p ∈ Nat.primesBelow N, f p ≤ A * B := by
  have hprime : ∀ p ∈ Nat.primesBelow N, p.Prime := fun p hp => (Nat.mem_primesBelow.1 hp).2
  have hsub : (Nat.primesBelow N).filter (fun p => p ≤ 100) ⊆ Nat.primesBelow 101 := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primesBelow] at hp
    rw [Nat.mem_primesBelow]
    have h100 := hp.2
    exact ⟨by omega, hp.1.2⟩
  have hsmall : ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ≤ 100), f p ≤ A :=
    calc ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ≤ 100), f p
        ≤ ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ≤ 100), g p :=
          Finset.prod_le_prod₀ (fun p hp => hf0 p (hprime p (Finset.mem_filter.1 hp).1))
            (fun p hp => hfg p (hprime p (Finset.mem_filter.1 hp).1))
      _ ≤ ∏ p ∈ Nat.primesBelow 101, g p :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub
            (fun p hp => le_trans zero_le_one (hg p (hprime p (Finset.mem_filter.1 hp).1)))
            (fun p hp _ => hg p (Nat.mem_primesBelow.1 hp).2)
      _ ≤ A := hA
  have htail : ∏ p ∈ (Nat.primesBelow N).filter (fun p => ¬ p ≤ 100), f p ≤ B :=
    hB _ (fun p hp => by
      have h100 := (Finset.mem_filter.1 hp).2
      omega)
  have htail0 : 0 ≤ ∏ p ∈ (Nat.primesBelow N).filter (fun p => ¬ p ≤ 100), f p :=
    Finset.prod_nonneg (fun p hp => hf0 p (hprime p (Finset.mem_filter.1 hp).1))
  have hA0 : 0 ≤ A :=
    le_trans (Finset.prod_nonneg (fun p hp => hf0 p (hprime p (Finset.mem_filter.1 hp).1)))
      hsmall
  rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow N) (fun p => p ≤ 100) f]
  exact mul_le_mul hsmall htail htail0 hA0

/-- Weighted 160th moment of `A`. -/
theorem moment_A {N X : ℕ} (hX : 1 ≤ X) :
    ∑ q ∈ Ico 1 N, wt N X q * ratioA q ^ 160
      ≤ 2 * (X : ℝ) * (7 / 10 ^ 24 * 8 ^ 160 * 2981)
        + min ((N : ℝ) * (7 / 10 ^ 24 * 8 ^ 160 * 2981))
            (Real.sqrt N * ((60 / 7) ^ 160 * 2 ^ 347)) := by
  have hP : ∀ p ∈ Nat.primesBelow N, p.Prime := fun p hp => (Nat.mem_primesBelow.1 hp).2
  have hsum : ∑ q ∈ Ico 1 N, wt N X q * ratioA q ^ 160 =
      ∑ q ∈ Ico 1 N, wt N X q * ∏ p ∈ (Nat.primesBelow N).filter (· ∣ q), (1 + cPow p) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_Ico] at hq
    rw [ratioA_pow_eq (N := N) (by omega : 0 < q) hq.2]
  rw [hsum]
  refine le_trans (moment_aux hX (Nat.primesBelow N) hP) ?_
  have hPi1 : ∏ p ∈ Nat.primesBelow N, (1 + cPow p / (p : ℝ))
      ≤ 7 / 10 ^ 24 * 8 ^ 160 * 2981 :=
    prod_split_le N (fun p => 1 + cPow p / (p : ℝ)) (fun p => 1 + cPow p / (p : ℝ))
      (7 / 10 ^ 24 * 8 ^ 160) 2981
      (fun p hp =>
        le_add_of_nonneg_right (div_nonneg (cPow_nonneg hp.two_le) (Nat.cast_nonneg p)))
      (fun p hp =>
        add_nonneg zero_le_one (div_nonneg (cPow_nonneg hp.two_le) (Nat.cast_nonneg p)))
      (fun p _ => le_rfl) prod_small_le prod_tail_le
  have hPis : ∏ p ∈ Nat.primesBelow N, (1 + cPow p * (1 / Real.sqrt (p : ℝ)))
      ≤ (60 / 7) ^ 160 * 2 ^ 347 :=
    prod_split_le N (fun p => 1 + cPow p * (1 / Real.sqrt (p : ℝ))) (fun p => 1 + cPow p)
      ((60 / 7) ^ 160) (2 ^ 347)
      (fun p hp => le_add_of_nonneg_right (cPow_nonneg hp.two_le))
      (fun p hp => add_nonneg zero_le_one
        (mul_nonneg (cPow_nonneg hp.two_le) (div_nonneg zero_le_one (Real.sqrt_nonneg _))))
      (fun p hp => by
        have h1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
          have h := Real.sqrt_le_sqrt (Nat.one_le_cast.2 hp.one_le : (1 : ℝ) ≤ (p : ℝ))
          rwa [Real.sqrt_one] at h
        have h2 : 1 / Real.sqrt (p : ℝ) ≤ 1 := (div_le_one (lt_of_lt_of_le one_pos h1)).2 h1
        have h3 : cPow p * (1 / Real.sqrt (p : ℝ)) ≤ cPow p :=
          mul_le_of_le_one_right (cPow_nonneg hp.two_le) h2
        show 1 + cPow p * (1 / Real.sqrt (p : ℝ)) ≤ 1 + cPow p
        linarith)
      prod_small_one_le prod_tail_sqrt_le
  have hX0 : (0 : ℝ) ≤ 2 * (X : ℝ) := mul_nonneg zero_le_two (Nat.cast_nonneg X)
  exact add_le_add (mul_le_mul_of_nonneg_left hPi1 hX0)
    (min_le_min (mul_le_mul_of_nonneg_left hPi1 (Nat.cast_nonneg N))
      (mul_le_mul_of_nonneg_left hPis (Real.sqrt_nonneg _)))

/-- Weighted 160th moment of `B`. -/
theorem moment_B {N X : ℕ} (hX : 1 ≤ X) :
    ∑ q ∈ Ico 1 N, wt N X q * ratioB q ^ 160
      ≤ 2 * (X : ℝ) * 2981 + min ((N : ℝ) * 2981) (Real.sqrt N * 2 ^ 347) := by
  have hP : ∀ p ∈ (Nat.primesBelow N).filter (100 < ·), p.Prime :=
    fun p hp => (Nat.mem_primesBelow.1 (Finset.mem_filter.1 hp).1).2
  have hP101 : ∀ p ∈ (Nat.primesBelow N).filter (100 < ·), 101 ≤ p := by
    intro p hp
    have h100 := (Finset.mem_filter.1 hp).2
    omega
  have hsum : ∑ q ∈ Ico 1 N, wt N X q * ratioB q ^ 160 =
      ∑ q ∈ Ico 1 N, wt N X q *
        ∏ p ∈ ((Nat.primesBelow N).filter (100 < ·)).filter (· ∣ q), (1 + cPow p) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_Ico] at hq
    rw [ratioB_pow_eq (N := N) (by omega : 0 < q) hq.2]
  rw [hsum]
  refine le_trans (moment_aux hX _ hP) ?_
  have hPi1 := prod_tail_le _ hP101
  have hPis := prod_tail_sqrt_le _ hP101
  have hX0 : (0 : ℝ) ≤ 2 * (X : ℝ) := mul_nonneg zero_le_two (Nat.cast_nonneg X)
  exact add_le_add (mul_le_mul_of_nonneg_left hPi1 hX0)
    (min_le_min (mul_le_mul_of_nonneg_left hPi1 (Nat.cast_nonneg N))
      (mul_le_mul_of_nonneg_left hPis (Real.sqrt_nonneg _)))

end Reduction
