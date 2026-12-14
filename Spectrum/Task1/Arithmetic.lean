module

public import Spectrum.Task1.Geometry

@[expose] public section

/-! Primorial bounds and the five density bands. We use 2 S(q)^2 ≤ q
above 50000, avoiding any rounding of a square root. -/
namespace Spectrum.Work1
open Reduction Finset

variable {q : ℕ}

noncomputable def prim (k : ℕ) := ∏ i ∈ range k, Nat.nth Nat.Prime i
noncomputable def ratio (k : ℕ) :=
  ∏ i ∈ range k, ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1))

theorem prim_le (hq : 0 < q) : prim q.primeFactors.card ≤ q :=
  (prod_nth_prime_le q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)).trans
    (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

theorem prim_mono : Monotone prim := by
  apply monotone_nat_of_le_succ
  intro k
  unfold prim
  rw [prod_range_succ]
  exact Nat.le_mul_of_pos_right _ (Nat.prime_nth_prime _).pos

theorem ratio_mono : Monotone ratio := by
  apply monotone_nat_of_le_succ
  intro k
  have h2 (i : ℕ) : (2 : ℝ) ≤ Nat.nth Nat.Prime i := by
    exact_mod_cast (Nat.prime_nth_prime i).two_le
  unfold ratio
  rw [prod_range_succ]
  apply le_mul_of_one_le_right
  · exact prod_nonneg fun i _ => div_nonneg (by positivity) (by linarith [h2 i])
  · rw [le_div_iff₀ (by linarith [h2 k])]
    linarith

theorem ratio_cap (hq : 0 < q) {k : ℕ} {R : ℝ} (h : q < prim (k+1)) (hr : ratio k ≤ R) :
    ratioA q ≤ R := by
  have hk : q.primeFactors.card ≤ k := by
    by_contra! hh
    exact (h.not_ge ((prim_mono hh).trans (prim_le hq)))
  exact (div_totient_eq_prod hq.ne').trans_le
    ((prod_ratio_le_nth_prime _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)).trans
      ((ratio_mono hk).trans hr))

private lemma nth_eq_of_count {i p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by rw [← hc]; exact Nat.nth_count hp

private lemma np5 : Nat.nth Nat.Prime 5 = 13 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np6 : Nat.nth Nat.Prime 6 = 17 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np7 : Nat.nth Nat.Prime 7 = 19 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np8 : Nat.nth Nat.Prime 8 = 23 := nth_eq_of_count (by norm_num) (by decide +kernel)
private lemma np9 : Nat.nth Nat.Prime 9 = 29 := nth_eq_of_count (by norm_num) (by decide +kernel)

theorem cap2 (hq : 0 < q) (h : q < 30) : ratioA q ≤ 3 := by
  apply ratio_cap (k := 2) hq
  · norm_num [prim, prod_range_succ]
    exact h
  · norm_num [ratio, prod_range_succ]

theorem cap3 (hq : 0 < q) (h : q < 210) : ratioA q ≤ 15/4 := by
  apply ratio_cap (k := 3) hq
  · norm_num [prim, prod_range_succ]
    exact h
  · norm_num [ratio, prod_range_succ]

theorem cap6 (hq : 0 < q) (h : q < 510510) : ratioA q ≤ 523/100 := by
  apply ratio_cap (k := 6) hq
  · norm_num [prim, prod_range_succ, np5, np6]
    exact h
  · norm_num [ratio, prod_range_succ, np5]

theorem cap7 (hq : 0 < q) (h : q < 9699690) : ratioA q ≤ 554/100 := by
  apply ratio_cap (k := 7) hq
  · norm_num [prim, prod_range_succ, np5, np6, np7]
    exact h
  · norm_num [ratio, prod_range_succ, np5, np6]

theorem cap8 (hq : 0 < q) (h : q < 223092870) : ratioA q ≤ 585/100 := by
  apply ratio_cap (k := 8) hq
  · norm_num [prim, prod_range_succ, np5, np6, np7, np8]
    exact h
  · norm_num [ratio, prod_range_succ, np5, np6, np7]

theorem cap9 (hq : 0 < q) (h : q < 6469693230) : ratioA q ≤ 6114/1000 := by
  apply ratio_cap (k := 9) hq
  · norm_num [prim, prod_range_succ, np5, np6, np7, np8, np9]
    exact h
  · norm_num [ratio, prod_range_succ, np5, np6, np7, np8]

theorem eligible_cap (hq : 0 < q) (he : Eligible q) : ratioA (2*q) ≤ 153/25 := by
  rcases he with h | h
  · unfold cutoff at h
    exact (cap9 (show 0 < 2*q by omega) (by omega)).trans (by norm_num)
  · exact h

theorem parity_ratio (hq : 0 < q) : ratioA (2*q) = (1+((q%2 : ℕ) : ℝ))*ratioA q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold ratioA
  rcases Nat.even_or_odd q with h | h
  · rw [Nat.totient_two_mul_of_even h, Nat.even_iff.mp h]
    push_cast; field_simp; ring
  · rw [Nat.totient_two_mul_of_odd h, Nat.odd_iff.mp h]
    push_cast; ring

theorem base_cap (hq : 0 < q) (he : Eligible q) : ratioA q ≤ 153/25 := by
  have h := eligible_cap hq he
  rw [parity_ratio hq] at h
  exact le_trans (le_mul_of_one_le_left (ratioA_pos hq).le
    (by linarith [Nat.cast_nonneg (α := ℝ) (q%2)])) h

theorem small_error (hq : 50000 ≤ q) : 2*(2^q.primeFactors.card)^2 ≤ q := by
  have h (k : ℕ) (hk : 6 ≤ k) : 2*(2^k)^2 ≤ prim k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [prim, prod_range_succ, np5]
    | succ k hk ih =>
      have h4 : 4 ≤ Nat.nth Nat.Prime k :=
        (show 4 ≤ k by omega).trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le k)
      rw [show prim (k+1) = prim k * Nat.nth Nat.Prime k from prod_range_succ _ _, pow_succ]
      exact le_trans (le_of_eq (by ring : 2*(2^k*2)^2 = 2*(2^k)^2*4)) (Nat.mul_le_mul ih h4)
  by_cases hk : 6 ≤ q.primeFactors.card
  · exact (h _ hk).trans (prim_le (by omega))
  · have he : 2^q.primeFactors.card ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left he 2)).trans (by norm_num; omega)

def Quick (q : ℕ) : Prop :=
  19*(26/5 : ℝ)*(1+((q%2 : ℕ) : ℝ))*(q+1) <
    32*(19*(q.totient : ℝ)-101*2^q.primeFactors.card)

/-- Eliminate all q ≥ Q with ratio bounded by R and relative error at most e. -/
theorem quick_band (hq : 50000 ≤ q) (Q : ℕ) (R e : ℝ)
    (hQ : Q ≤ q) (hR : ratioA (2*q) ≤ R) (hp : 0 < R) (he : 0 < e)
    (herr : R^2 ≤ 2*e^2*Q)
    (ht : 19*(26/5)*R*(Q+1) < 32*(19-101*e)*Q) : Quick q := by
  have hq0 : 0 < q := by omega
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hqr : (0 : ℝ) < q := by positivity
  have hQr : (Q : ℝ) ≤ q := by exact_mod_cast hQ
  rw [parity_ratio hq0, ratioA, ← mul_div_assoc, div_le_iff₀ hφ] at hR
  have h1 : (q : ℝ) ≤ R*q.totient := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (q%2)) hqr.le]
  have h2 : 2*(2^q.primeFactors.card : ℝ)^2 ≤ q := by exact_mod_cast small_error hq
  have h3 : R^2 ≤ 2*e^2*q := herr.trans (by gcongr)
  have h4 : (2^q.primeFactors.card : ℝ) ≤ e*q.totient := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 2*R^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg R),
      mul_le_mul_of_nonneg_right h3 hqr.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqr.le h1 2) (sq_nonneg e)]
  have ht' : 19*(26/5)*R*(q+1) < 32*(19-101*e)*q := by
    have hc : 19*(26/5)*R < 32*(19-101*e) := by
      by_contra! h
      linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) Q)]
    linarith [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hQr)]
  unfold Quick
  apply lt_of_mul_lt_mul_right _ hqr.le
  linarith only [mul_lt_mul_of_pos_right ht' hφ,
    mul_le_mul_of_nonneg_right hR (show (0 : ℝ) ≤ q+1 by positivity),
    mul_le_mul_of_nonneg_right h4 hqr.le]

theorem quick_large (hq : 50000 ≤ q) (he : Eligible q) : Quick q := by
  have hp : 0 < 2*q := by omega
  by_cases h1 : q < 250000
  · apply quick_band hq 50000 (523/100) (1/40) hq (cap6 hp (by omega)) <;> norm_num
  by_cases h2 : q < 4849845
  · apply quick_band hq 250000 (554/100) (11/1000) (by omega) (cap7 hp (by omega)) <;> norm_num
  by_cases h3 : q < 111546435
  · apply quick_band hq 4849845 (585/100) (1/400) (by omega) (cap8 hp (by omega)) <;> norm_num
  by_cases h4 : q < 3234846615
  · apply quick_band hq 111546435 (6114/1000) (1/1900) (by omega) (cap9 hp (by omega)) <;> norm_num
  apply quick_band hq 3234846615 (153/25) (1/10000) (by omega)
    (eligible_cap (by omega) he) <;> norm_num

end Spectrum.Work1

/-! Refine Reduction.UnitCount by saving the empty-subset error term.
That unit of slack pays for the strictly open interval at both ends.
The inclusion-exclusion proof is adapted from Reduction.UnitCount. -/
namespace Spectrum.Work1
open Finset

/-- The number of multiples of `d` in `[a, a + m)` is within `1` of `m / d`. -/
private lemma card_dvd_Ico_bound (a m d : ℕ) (hd : 0 < d) :
    |(((Ico a (a + m)).filter (fun F => d ∣ F)).card : ℝ) - (m : ℝ) / d| ≤ 1 := by
  have h := Nat.Ico_filter_modEq_card a (a + m) hd 0
  have e : (Ico a (a + m)).filter (fun F => d ∣ F) =
      (Ico a (a + m)).filter (fun x => x ≡ 0 [MOD d]) := by
    ext x; simp [Nat.modEq_zero_iff_dvd]
  rw [e]
  set N := ((Ico a (a + m)).filter (fun x => x ≡ 0 [MOD d])).card
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add] at h
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have h1 := Int.le_ceil (((a : ℚ) + m) / d)
  have h2 := Int.ceil_lt_add_one (((a : ℚ) + m) / d)
  have h3 := Int.le_ceil ((a : ℚ) / d)
  have h4 := Int.ceil_lt_add_one ((a : ℚ) / d)
  have hmono : ⌈(a : ℚ) / d⌉ ≤ ⌈((a : ℚ) + m) / d⌉ := by
    apply Int.ceil_mono
    apply div_le_div_of_nonneg_right _ hdq.le
    have : (0 : ℚ) ≤ m := by positivity
    linarith
  rw [max_eq_left (by omega)] at h
  have hsplit : ((a : ℚ) + m) / d = a / d + m / d := add_div _ _ _
  have hq : |(N : ℚ) - (m : ℚ) / d| ≤ 1 := by
    have hN : (N : ℚ) = ((⌈((a : ℚ) + m) / d⌉ - ⌈(a : ℚ) / d⌉ : ℤ) : ℚ) := by
      exact_mod_cast h
    rw [hN, abs_le]
    push_cast
    constructor <;> linarith
  have hcast : ((N : ℝ) - (m : ℝ) / d) = (((N : ℚ) - (m : ℚ) / d : ℚ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  exact_mod_cast hq

/-- Inclusion–exclusion over the prime factors of `q` for the indicator of `gcd(F, q) = 1`. -/
private lemma coprime_indicator (F q : ℕ) (hq : q ≠ 0) :
    (if Nat.Coprime F q then (1 : ℝ) else 0) =
      ∑ S ∈ q.primeFactors.powerset,
        (-1 : ℝ) ^ S.card * (if (∏ p ∈ S, p) ∣ F then 1 else 0) := by
  set T := q.primeFactors.filter (fun p => p ∣ F) with hTdef
  have hfilt : q.primeFactors.powerset.filter (fun S => (∏ p ∈ S, p) ∣ F) = T.powerset := by
    ext S
    simp only [mem_filter, mem_powerset, hTdef, Finset.subset_iff]
    constructor
    · rintro ⟨hS, hd⟩ p hp
      exact ⟨hS hp, (Finset.dvd_prod_of_mem _ hp).trans hd⟩
    · intro h
      refine ⟨fun p hp => (h hp).1, ?_⟩
      exact Finset.prod_primes_dvd F
        (fun p hp => (Nat.prime_of_mem_primeFactors (h hp).1).prime) (fun p hp => (h hp).2)
  have hsum : ∑ S ∈ q.primeFactors.powerset,
        (-1 : ℝ) ^ S.card * (if (∏ p ∈ S, p) ∣ F then 1 else 0)
      = ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, hfilt]
  rw [hsum]
  have hint := Finset.sum_powerset_neg_one_pow_card (x := T)
  have hcast : ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card =
      ((∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hint]
  have hT : T = ∅ ↔ Nat.Coprime F q := by
    constructor
    · intro hT
      by_contra hc
      obtain ⟨p, hp, hpF, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hpT : p ∈ T := by
        rw [hTdef, mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨hp, hpq, hq⟩, hpF⟩
      rw [hT] at hpT
      exact absurd hpT (Finset.notMem_empty p)
    · intro hc
      apply Finset.eq_empty_of_forall_notMem
      intro p hpT
      rw [hTdef, mem_filter, Nat.mem_primeFactors] at hpT
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpT.1.1, hpT.2, hpT.1.2.1⟩ hc
  by_cases hc : Nat.Coprime F q
  · simp [hc, hT.mpr hc]
  · have hT' : ¬ T = ∅ := fun h => hc (hT.mp h)
    simp [hc, hT']

/-- An interval of length `m` contains at least `m φ(q)/q - (2^ω(q)-1)` units modulo `q`. -/
theorem count_sharp (q a m : ℕ) (hq : 0 < q) :
    (m : ℝ) * (Nat.totient q : ℝ) / q - (2 ^ q.primeFactors.card - 1) ≤
      (((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card : ℝ) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hcount : (((Ico a (a + m)).filter (fun F => Nat.Coprime F q)).card : ℝ) =
      ∑ S ∈ q.primeFactors.powerset, (-1 : ℝ) ^ S.card *
        (((Ico a (a + m)).filter (fun F => (∏ p ∈ S, p) ∣ F)).card : ℝ) := by
    rw [Finset.natCast_card_filter]
    simp_rw [coprime_indicator _ _ hq0]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, Finset.natCast_card_filter]
  have htot : (Nat.totient q : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors q
    have h' : ((Nat.totient q : ℚ) : ℝ) =
        (((q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by rw [h]
    push_cast at h'
    exact h'
  have hmain : (m : ℝ) * (Nat.totient q : ℝ) / q =
      ∑ S ∈ q.primeFactors.powerset,
        (-1 : ℝ) ^ S.card * ((m : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) := by
    rw [htot]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    have h1 : (m : ℝ) * (q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) / q =
        m * ∏ p ∈ q.primeFactors, (1 + (-(p : ℝ)⁻¹)) := by
      rw [mul_left_comm, mul_div_cancel_left₀ _ hqR]
      simp only [sub_eq_add_neg]
    rw [h1, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_neg, Finset.prod_inv_distrib, Nat.cast_prod]
    ring
  rw [hcount, hmain]
  have hcard : (2 : ℝ) ^ q.primeFactors.card - 1 =
      ∑ S ∈ q.primeFactors.powerset, (1 - if S = ∅ then (1 : ℝ) else 0) := by
    rw [sum_sub_distrib]
    simp
  rw [hcard, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S hS => ?_
  by_cases he : S = ∅
  · simp [he, Nat.card_Ico]
  rw [ite_eq_right he, sub_zero]
  have hd : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp)).pos
  have hb := card_dvd_Ico_bound a m (∏ p ∈ S, p) hd
  rw [abs_le] at hb
  obtain ⟨hb1, hb2⟩ := hb
  rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h] <;> linarith


variable {p : Profile} {b : Box} {a q : ℕ}

theorem units_lower (hf : Fits p b) (hq : 0 < q) (a : ℕ) :
    b.width * q.totient - 2^q.primeFactors.card ≤ (b.units a q : ℚ) := by
  obtain ⟨-, -, -, hv, hv', -⟩ := fit_bounds hf
  have hd := hf.2.2.2.1.trans_le hf.2.2.2.2.1
  let x := q*b.width
  have hx : 0 < x := mul_pos (by positivity) hv
  let m := ⌈x⌉₊-1
  have hm : m+1 = ⌈x⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr hx)
  have hlt : (m : ℚ) < x := Nat.lt_ceil.mp (by omega)
  have hle : x ≤ m+1 := by exact_mod_cast (show x ≤ ((m+1 : ℕ) : ℚ) by rw [hm]; exact Nat.le_ceil _)
  let S := (Ico (a+1) (a+1+m)).filter fun f => f.Coprime q
  have hsub : S ⊆ trials b a q := by
    intro F hF
    obtain ⟨hi,hc⟩ := mem_filter.mp hF
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have h3 : ((F-a : ℕ) : ℚ) < x := lt_of_le_of_lt (by exact_mod_cast (show F-a ≤ m by omega)) hlt
    have hxq : x ≤ q := mul_le_of_le_one_right (by positivity) hv'
    have h4 : F-a < q := by exact_mod_cast h3.trans_le hxq
    unfold x Box.width at h3
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at h3
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩,hc,by exact_mod_cast h3⟩
  have hcount : (m : ℚ)*q.totient/q - (2^q.primeFactors.card-1) ≤ S.card := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact count_sharp q (a+1) m hq
  have hqp : (0 : ℚ) < q := by positivity
  have hφ : (q.totient : ℚ) ≤ q := by exact_mod_cast Nat.totient_le q
  refine le_trans ?_ (show (S.card : ℚ) ≤ b.units a q by exact_mod_cast card_le_card hsub)
  refine le_trans ?_ hcount
  suffices b.width*q.totient ≤ (m : ℚ)*q.totient/q + 1 by linarith
  rw [← sub_le_iff_le_add, le_div_iff₀ hqp]
  unfold x at hle
  linarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℚ) q.totient)]

theorem mass_lower (hc : Checked p) (hq : 0 < q) (a : ℕ) :
    p.mass*q.totient - p.total*2^q.primeFactors.card ≤ p.windowMass a q := by
  have hm : p.mass = boxes p (fun b => b.weight*b.length*b.width) := rfl
  have ht : p.total = boxes p (fun b => b.weight*b.length) := rfl
  rw [hm,ht,mul_comm (boxes p _), mul_comm (boxes p _),sub_eq_add_neg, ← neg_mul,
    ← boxes_mul, ← boxes_mul, ← boxes_add]
  apply boxes_mono
  intro b hb
  have hf := box_fits hc hb
  obtain ⟨-, hl, -, -, -, hw⟩ := fit_bounds hf
  have hlen : 0 < b.length := sub_pos.mpr hl
  linarith only [mul_le_mul_of_nonneg_left (units_lower hf hq a) (mul_pos hw hlen).le]

end Spectrum.Work1

/-! When M ≥ 6q the full period suffices, including q = 1.
We charge every speed ≥ M here, so there can be one extra charge. -/
namespace Spectrum.Work1
open Reduction Finset MeasureTheory

variable {M a q : ℕ} {V : Speeds}

theorem full_length (h : Input M V) (hq : 0 < q) (he : Eligible q) (hf : 6*q ≤ M) :
    2 * ((insertions M V).card : ℝ) * q * (5/6) / M < (q.totient : ℝ) * (5/6 - 1/2) := by
  have hsize := h.size
  have hsub : insertions M V ⊆ insert M (insertions (M+1) V) := by
    intro v hv
    obtain ⟨hvV,hvM⟩ := mem_filter.mp hv
    rcases hvM.eq_or_lt with rfl | hvM
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hvV,hvM⟩)
  have hcard := (card_le_card hsub).trans (card_insert_le _ _)
  have hfew : 32*((insertions M V).card : ℝ) ≤ M+33 := by
    have := h.valid.2.2
    exact_mod_cast (show 32*(insertions M V).card ≤ M+33 by omega)
  have ht : 5*ratioA q*((M : ℝ)+33) < 32*M := by
    have hm : (31 : ℝ) ≤ M := by exact_mod_cast hsize
    by_cases h1 : M < 63
    · have hc := cap2 hq (by omega)
      nlinarith
    have hm' : (63 : ℝ) ≤ M := by exact_mod_cast (show 63 ≤ M by omega)
    by_cases h2 : M < 1000
    · have hc := cap3 hq (by omega)
      nlinarith
    have hm'' : (1000 : ℝ) ≤ M := by exact_mod_cast (show 1000 ≤ M by omega)
    have hc := base_cap hq he
    nlinarith
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hm0 : (0 : ℝ) < M := by positivity
  rw [ratioA, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hφ] at ht
  rw [div_lt_iff₀ hm0]
  linarith [mul_le_mul_of_nonneg_right hfew (Nat.cast_nonneg (α := ℝ) q)]

theorem full_period (h : Input M V) (ha : Hole M V a) (he : Eligible (M-a))
    (hf : 6*(M-a) ≤ M) : False := by
  obtain ⟨hd,hdM,hole⟩ := ha
  have hq : 0 < M-a := by omega
  obtain ⟨c,hc⟩ := centers hq
  have hmem : ∀ F ∈ units M a, a ≤ F ∧ F < M := fun F hF =>
    mem_Ico.mp (mem_filter.mp hF).1
  have hc' (F) (hF : F ∈ units M a) := hc F (mem_filter.mp hF).2
  apply h.notStrict
  refine strict_of_length (C := 5/6) V (insertions M V) h.valid.1 (filter_subset _ _)
    hq (by omega) (by norm_num) (units M a) c
    (fun F hF => ⟨(hc' F hF).1, coprime_of_dvd_succ (hc' F hF).2⟩) ?_
    (fun _ => Set.Icc (1/2) (5/6)) (fun _ _ _ hx => ⟨by linarith [hx.1],hx.2⟩) ?_ ?_ ?_
  · intro F hF G hG heq
    have hf' := hmem F hF
    have hg' := hmem G hG
    have d1 := (hc' F hF).2
    have d2 := (hc' G hG).2
    rw [heq] at d1
    have hm := (Nat.modEq_zero_iff_dvd.mpr d1).trans (Nat.modEq_zero_iff_dvd.mpr d2).symm
    have hmod : F ≡ G [MOD M-a] := Nat.ModEq.cancel_left_of_coprime
      (coprime_of_dvd_succ d2).symm (Nat.ModEq.add_right_cancel' 1 hm)
    have hz := Int.eq_zero_of_abs_lt_dvd (Nat.modEq_iff_dvd.mp hmod)
      (by rw [abs_lt]; constructor <;> omega)
    omega
  · intro v hv hvB F hF x hx
    have hvM : v < M := lt_of_not_ge fun hge => hvB (mem_filter.mpr ⟨hv,hge⟩)
    have hv0 := h.valid.1 v hv
    by_cases hqv : M-a ∣ v
    · obtain ⟨m,rfl⟩ := hqv
      have hm : 2 ≤ m := by
        rcases m with _ | _ | m
        · simp at hv0
        · simp [hole] at hv
        · omega
      rw [mul_comm (M-a)]
      exact retained_multiple_good hq hm (by rw [mul_comm]; exact hvM) hx.1 (by linarith [hx.2])
    apply retained_good hd hdM (hmem F hF).1 (hc' F hF).2 hv0 hvM hqv (by linarith [hx.1])
    have hfa : 5*(F : ℝ) ≤ 6*a := by
      have := hmem F hF
      exact_mod_cast (show 5*F ≤ 6*a by omega)
    linarith [mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) F)]
  · intro w hw _ F _ x hx
    have hwM := (mem_filter.mp hw).2
    have hwq : 2*((M-a : ℕ) : ℝ) ≤ w := by exact_mod_cast (show 2*(M-a) ≤ w by omega)
    linarith [mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg (α := ℝ) w)]
  · have hcU : (units M a).card = (M-a).totient := by
      have ht := Nat.filter_coprime_Ico_eq_totient (M-a) a
      rw [show a+(M-a) = M by omega] at ht
      rw [← ht]
      unfold units
      congr 1
      exact filter_congr fun _ _ => Nat.coprime_comm
    simp only [Real.volume_Icc, sum_const, nsmul_eq_mul,hcU]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    have hφ : (0 : ℝ) < (M-a).totient := by exact_mod_cast Nat.totient_pos.mpr hq
    rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hφ (by norm_num))]
    exact full_length h hq he hf

end Spectrum.Work1
