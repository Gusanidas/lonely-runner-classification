module

public import Spectrum.Task29.Local.Period
public import Spectrum.Task29.Local.Window

@[expose] public section

namespace Spectrum.Work29.Local
open Reduction Work1 Finset

variable {M q a : ℕ} {V : Speeds} {p : Profile}

def Quick29 (q : ℕ) : Prop :=
  19*(2597/500 : ℝ)*(1+((q%2 : ℕ) : ℝ))*(q+1) <
    29*(19*(q.totient : ℝ)-101*2^q.primeFactors.card)

theorem quick_of_short (h : 29*101*2^q.primeFactors.card + 99*(1+q%2)*(q+1) <
    29*(19*q.totient)) : Quick29 q := by
  have hr : (29 : ℝ)*101*2^q.primeFactors.card + 99*(1+((q%2 : ℕ) : ℝ))*(q+1) <
      29*(19*(q.totient : ℝ)) := by exact_mod_cast h
  unfold Quick29
  linarith [show (0 : ℝ) ≤ (1+((q%2 : ℕ) : ℝ))*(q+1) by positivity]

private theorem nth_eq {i p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by rw [← hc]; exact Nat.nth_count hp

private theorem nth5 : Nat.nth Nat.Prime 5 = 13 := nth_eq (by norm_num) (by decide +kernel)
private theorem nth6 : Nat.nth Nat.Prime 6 = 17 := nth_eq (by norm_num) (by decide +kernel)
private theorem nth7 : Nat.nth Nat.Prime 7 = 19 := nth_eq (by norm_num) (by decide +kernel)
private theorem nth8 : Nat.nth Nat.Prime 8 = 23 := nth_eq (by norm_num) (by decide +kernel)

private theorem cap6_sharp (hq : 0 < q) (h : q < 510510) : ratioA q ≤ 522/100 := by
  apply ratio_cap (k := 6) hq
  · norm_num [prim, prod_range_succ, nth5, nth6]
    exact h
  · norm_num [ratio, prod_range_succ, nth5]

private theorem factors_le (hq : 0 < q) {k : ℕ} (h : q < prim (k+1)) :
    q.primeFactors.card ≤ k := by
  by_contra! hh
  exact h.not_ge ((prim_mono hh).trans (prim_le hq))

private theorem quick_band29 (hq : 0 < q) (Q : ℕ) (R e : ℝ) (hQ : Q ≤ q)
    (hR : ratioA (2*q) ≤ R) (herr : (2^q.primeFactors.card : ℝ) ≤ e*q.totient)
    (ht : 19*(2597/500)*R*(Q+1) < 29*(19-101*e)*Q) : Quick29 q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqr : (0 : ℝ) < q := by positivity
  have hQr : (Q : ℝ) ≤ q := by exact_mod_cast hQ
  have rp := (ratioA_pos (by omega : 0 < 2*q)).trans_le hR
  rw [parity_ratio hq, ratioA, ← mul_div_assoc, div_le_iff₀ hφ] at hR
  have ht' : 19*(2597/500)*R*(q+1) < 29*(19-101*e)*q := by
    have hc : 19*(2597/500)*R < 29*(19-101*e) := by
      by_contra! h
      linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) Q)]
    linarith [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hQr)]
  unfold Quick29
  apply lt_of_mul_lt_mul_right _ hqr.le
  linarith only [mul_lt_mul_of_pos_right ht' hφ,
    mul_le_mul_of_nonneg_right hR (show (0 : ℝ) ≤ q+1 by positivity),
    mul_le_mul_of_nonneg_right herr hqr.le]

private theorem totient_comparison (hq : 0 < q) {R : ℝ} (hR : ratioA (2*q) ≤ R) :
    (q : ℝ) ≤ R*q.totient := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [parity_ratio hq, ratioA, ← mul_div_assoc, div_le_iff₀ hφ] at hR
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (q%2)) (Nat.cast_nonneg (α := ℝ) q)]

private theorem finite_band {Q k : ℕ} {R : ℝ} (hq : 0 < q) (hQ : Q ≤ q)
    (hQ0 : 0 < Q) (hR : ratioA (2*q) ≤ R) (hcard : q.primeFactors.card ≤ k)
    (ht : 19*(2597/500)*R*(Q+1) < 29*(19-101*(2^k*R/Q))*Q) : Quick29 q := by
  have hp : 0 < R := (ratioA_pos (by omega : 0 < 2*q)).trans_le hR
  apply quick_band29 hq Q R (2^k*R/Q) hQ hR _ ht
  have bound : (2^q.primeFactors.card : ℝ) ≤ 2^k :=
    pow_le_pow_right₀ (by norm_num) hcard
  have hQr : (Q : ℝ) ≤ q := by exact_mod_cast hQ
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < Q)]
  calc
    _ ≤ (2:ℝ)^k * Q := mul_le_mul_of_nonneg_right bound (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hQr.trans (totient_comparison hq hR)) (by positivity)

theorem quick_large (hq : 50000 ≤ q) (he : Eligible29 q) : Quick29 q := by
  have hq0 : 0 < q := by omega
  have hp : 0 < 2*q := by omega
  by_cases h1 : q < 255255
  · apply finite_band (Q := 50000) (k := 6) hq0 hq (by decide) (cap6_sharp hp (by omega))
    · apply factors_le hq0
      norm_num [prim, prod_range_succ, nth5, nth6]
      omega
    · norm_num
  by_cases h2 : q < 510510
  · apply finite_band (Q := 255255) (k := 6) hq0 (by omega) (by decide) (cap7 hp (by omega))
    · apply factors_le hq0
      norm_num [prim, prod_range_succ, nth5, nth6]
      exact h2
    · norm_num
  by_cases h3 : q < 4849845
  · apply finite_band (Q := 510510) (k := 7) hq0 (by omega) (by decide) (cap7 hp (by omega))
    · apply factors_le hq0
      norm_num [prim, prod_range_succ, nth5, nth6, nth7]
      omega
    · norm_num
  have cap := eligible_cap29 hq0 he
  by_cases h4 : q < 223092870
  · apply finite_band (Q := 4849845) (k := 8) hq0 (by omega) (by decide) cap
    · apply factors_le hq0
      norm_num [prim, prod_range_succ, nth5, nth6, nth7, nth8]
      exact h4
    · norm_num
  apply quick_band29 hq0 223092870 (139/25) (1/2500) (by omega) cap _ (by norm_num)
  have h1 := totient_comparison hq0 cap
  have h2 : 2*(2^q.primeFactors.card : ℝ)^2 ≤ q := by exact_mod_cast small_error hq
  have hlarge : (223092870 : ℝ) ≤ q := by exact_mod_cast (show 223092870 ≤ q by omega)
  have h3 : (139/25 : ℝ)^2 ≤ 2*(1/2500)^2*q := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*(139/25 : ℝ)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (139/25 : ℝ)),
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) q) h1 2)
      (sq_nonneg (1/2500 : ℝ))]

theorem budget (hq : 0 < q) (hm : M = q+a) (hc : Checked p) (hp : p.cost * (1+p.hi) ≤ 2597/500 * p.mass)
    (hz : p.covers (a / (q : ℚ))) :
    29 * p.cost * (((M+1)/29 : ℕ) : ℚ) ≤ 2597/500 * p.mass * (q+1) := by
  have hpos := cost_pos hc
  have hmass := hc.2.2.2.2.2.1
  have hM : (M : ℚ) = q+a := by exact_mod_cast hm
  have hM0 : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hz' := (div_lt_iff₀ (by positivity : (0 : ℚ) < q)).mp hz.2
  have hpc : p.cost * M ≤ 2597/500 * p.mass * q := by
    have hle : (M : ℚ) ≤ (1+p.hi)*q := by linarith
    exact (mul_le_mul_of_nonneg_left hle hpos.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hp (by positivity))
  have h1 : p.cost ≤ 2597/500*p.mass := by
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < q)
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show q ≤ M by omega)) hpos.le) hpc
  have hd : (((M+1)/29 : ℕ) : ℚ) * 29 ≤ M+1 := by exact_mod_cast Nat.div_mul_le_self (M+1) 29
  linarith [mul_le_mul_of_nonneg_left hd hpos.le]

theorem quick_contradiction (h : Input29 M V) (ha : Hole M V a)
    (hn : ¬ Preliminary M V a) (hq : 0 < q) (hm : M = q+a) (hc : Checked p)
    (hp : p.cost * (1+p.hi) ≤ 2597/500 * p.mass)
    (hz : p.covers (a / (q : ℚ))) (ht : Quick29 q) : False := by
  have hlow := mass_lower hc hq a
  have hupp := Local.window_upper h ha hn hq hm hc hz
  have hmass := hc.2.2.2.2.2.1
  have htotal := hc.2.2.2.2.2.2.1
  have hε : (0 : ℚ) ≤ 1+((q%2 : ℕ) : ℚ) := by positivity
  have hb : 19*p.total ≤ 101*p.mass := by linarith
  have ht' : 19*(2597/500 : ℚ)*(1+((q%2 : ℕ) : ℚ))*(q+1) <
      29*(19*(q.totient : ℚ)-101*2^q.primeFactors.card) := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact ht
  linarith only [hlow,hupp,mul_le_mul_of_nonneg_right (Local.budget hq hm hc hp hz) hε,
    mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℚ) ≤ 2^q.primeFactors.card),
    mul_lt_mul_of_pos_left ht' (by linarith : 0 < p.mass)]

/-- Checked profiles force a least preliminary partner for every eligible hole. -/
theorem result : CertificateGoal29 → LocalGoal29 := by
  rintro ⟨ps,hps,hcover,hsharp,hshort⟩ M V h hsize a ha he
  let q := M-a
  have hq : 0 < q := Nat.sub_pos_of_lt ha.2.1
  have hqM : q < M := Nat.sub_lt (by omega) ha.1
  have hm : M = q+a := (Nat.sub_add_cancel ha.2.1.le).symm
  by_cases hf : 6*q ≤ M
  · exact (Local.full_period h hsize ha he hf).elim
  by_contra hn
  by_cases ht : Quick29 q
  · have h5 : (a : ℚ)/q < 5 := by
      rw [div_lt_iff₀ (by positivity)]
      exact_mod_cast (show a < 5*q by omega)
    obtain ⟨p,hp,hz⟩ := hcover _ (by positivity) h5
    exact quick_contradiction h ha hn hq hm (hps p hp) (hsharp p hp) hz ht
  have hsmall : q < 50000 := lt_of_not_ge fun hq' => ht (quick_large hq' he)
  rcases hshort q M hq hsmall hqM hsize (lt_of_not_ge hf)
    (le_of_not_gt fun hh => ht (quick_of_short hh)) with ⟨h30,hs⟩ | ⟨p,hp,hz,hlt⟩
  · have few := h.valid.2.2
    have strip := h.strip
    unfold NewStrip at strip
    omega
  rw [show M-q = a by omega] at hz hlt
  exact hlt.not_ge (Local.window_upper h ha hn hq hm (hps p hp) hz)


end Spectrum.Work29.Local
