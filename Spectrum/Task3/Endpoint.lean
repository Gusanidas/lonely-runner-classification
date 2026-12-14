module

public import Spectrum.Task3.Rows

@[expose] public section

namespace Spectrum.Work3
open Reduction

variable {M a e k l F κ v : ℕ} {V : Speeds} {K : ℕ → ℕ} {n : ℤ} {y : ℝ}

/-- In units of 1/(MF), a blocker at the endpoint shifted back by
y/(MF) has signed phase nM - v - vy, where nq ≡ v modulo F. -/
theorem endpoint_block (h : Input M V) (unit : TestUnit M a k F) (y : ℝ) :
    ∃ v ∈ V, ∃ n : ℤ, (F : ℤ) ∣ v - n*(M-a : ℕ) ∧
      |(n : ℝ)*M - v - v*y| < F := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by have := h.size; omega)
  have hf : (0 : ℝ) < F := by exact_mod_cast (show 0 < F by have := unit.1; omega)
  let q := M-a
  let B := Nat.gcdA q F
  let C := Nat.gcdB q F
  have bez : (1 : ℤ) = q*B + F*C := by
    have hb := Nat.gcd_eq_gcd_ab q F
    rw [show Nat.gcd q F = 1 from unit.2.2.2.symm, Nat.cast_one] at hb
    exact hb
  let t := ((B : ℝ)*M-1-y)/(M*F)
  have bad : ¬ ∀ v ∈ V, 1/(M : ℝ) ≤ distance v t := fun g => h.low ⟨t,g⟩
  push Not at bad
  obtain ⟨v,hv,lt⟩ := bad
  let z := round ((v : ℝ)*t)
  refine ⟨v,hv,v*B-z*F, ⟨v*C+z*q,?_⟩,?_⟩
  · change (v : ℤ) - (v*B-z*F)*q = _
    linear_combination (v : ℤ)*bez
  · have eq : (((v : ℤ)*B-z*F : ℤ) : ℝ)*M-v-v*y =
        ((v : ℝ)*t-z)*(M*F) := by
      dsimp only [t]
      push_cast
      field_simp
      ring
    rw [eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M*F)]
    exact (mul_lt_mul_of_pos_right lt (show (0 : ℝ) < M*F by positivity)).trans_eq
      (by field_simp)

private theorem kept_safe (ha0 : 0 < a) (ha : a < F) (hf : F < M-a) (hv : 0 < v) (hvm : v < M)
    (miss : v ≠ M-a) (mod : (F : ℤ) ∣ v - n*(M-a : ℕ))
    (hy : 0 ≤ y) (hy' : (M : ℝ)*y ≤ 1) :
    (F : ℝ) ≤ |(n : ℝ)*M - v - v*y| := by
  have lo : (0 : ℝ) ≤ v*y := by positivity
  have hi := (mul_le_mul_of_nonneg_right (show (v : ℝ) ≤ M by exact_mod_cast hvm.le) hy).trans hy'
  rcases lt_trichotomy n 0 with neg | zero | pos
  · have hn : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hfm : (F : ℝ) < M := by exact_mod_cast (show F < M by omega)
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) M)]
  · subst n
    simp only [zero_mul,sub_zero] at mod
    have dvd : F ∣ v := by exact_mod_cast mod
    have : (F : ℝ) ≤ v := by exact_mod_cast Nat.le_of_dvd hv dvd
    apply le_trans _ (neg_le_abs _)
    push_cast
    linarith
  · have gap : (F : ℤ)+1 ≤ n*M-v := by
      by_cases one : n = 1
      · subst n
        rw [one_mul] at mod ⊢
        by_contra! lt
        have := Int.eq_zero_of_abs_lt_dvd mod (by rw [abs_lt]; omega)
        omega
      have := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ n by omega)
        (show (0 : ℤ) ≤ M by omega)
      omega
    have : (F : ℝ)+1 ≤ n*M-v := by exact_mod_cast gap
    apply le_trans _ (le_abs_self _)
    linarith

/-- Both congruence tests on an actual partner. -/
def SafeRow (M a F e l : ℕ) : Prop :=
  (l*a ≡ l*e [MOD F] → F ≤ l*e) ∧
  (M-a + l*a ≡ l*e [MOD F] → l*e + F ≤ M)

def Safe (M a F : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ e, 0 < e → e < M → 2 ≤ K e → SafeRow M a F e (K e)

private theorem partner_safe (ha : a < M) (hf : F < M-a) (he : e < M)
    (prod : l*e < M) (mod : (F : ℤ) ∣ ↑(l*(M-e)) - n*(M-a : ℕ))
    (safe : SafeRow M a F e l)
    (lo : 0 ≤ (↑(l*(M-e)) : ℝ)*y) (hi : (↑(l*(M-e)) : ℝ)*y ≤ ↑(l*e))
    (margin : l*a ≡ l*e [MOD F] → (F : ℝ) + ↑(l*(M-e))*y ≤ ↑(l*e)) :
    (F : ℝ) ≤ |(n : ℝ)*M - ↑(l*(M-e)) - ↑(l*(M-e))*y| := by
  have hm : (0 : ℝ) ≤ M := by positivity
  have fm : (F : ℝ) < M := by exact_mod_cast (show F < M by omega)
  have em : (↑(l*e) : ℝ) < M := by exact_mod_cast prod
  have eq : (n : ℝ)*M - ↑(l*(M-e)) = (n-l)*M+↑(l*e) := by
    rw [Nat.cast_mul,Nat.cast_sub he.le,Nat.cast_mul]
    ring
  rw [eq]
  rw [Nat.cast_mul,Nat.cast_sub he.le,Nat.cast_sub ha.le] at mod
  rcases lt_trichotomy n (l : ℤ) with lt | same | gt
  · apply le_trans _ (neg_le_abs _)
    by_cases wrap : n = (l : ℤ)-1
    · have cong : M-a+l*a ≡ l*e [MOD F] := by
        apply Int.natCast_modEq_iff.mp
        rw [Int.modEq_iff_dvd,Nat.cast_add,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_mul]
        rw [wrap] at mod
        convert dvd_neg.mpr mod using 1
        ring
      have hb : (↑(l*e) : ℝ)+F ≤ M := by exact_mod_cast safe.2 cong
      have hn : (n : ℝ) = l-1 := by exact_mod_cast wrap
      rw [hn]
      linarith
    have hn : (n : ℝ)-l ≤ -2 := by exact_mod_cast (show n-l ≤ -2 by omega)
    linarith [mul_le_mul_of_nonneg_right hn hm]
  · subst n
    have cong : l*a ≡ l*e [MOD F] := by
      apply Int.natCast_modEq_iff.mp
      rw [Int.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul]
      convert dvd_neg.mpr mod using 1
      ring
    apply le_trans _ (le_abs_self _)
    push_cast only [Int.cast_natCast]
    linarith [margin cong]
  · have hn : (1 : ℝ) ≤ n-l := by exact_mod_cast (show 1 ≤ n-l by omega)
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right hn hm]

theorem Rows.top_block (r : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (unit : TestUnit M a (K a) F) (safe : Safe M a F K)
    (hy : 0 ≤ y) (hy' : (M : ℝ)*y ≤ 1)
    (margin : ∀ e, 0 < e → e < M → 2 ≤ K e → K e*a ≡ K e*e [MOD F] →
      (F : ℝ) + ↑(K e*(M-e))*y ≤ ↑(K e*e)) :
    ∃ n : ℤ, (F : ℤ) ∣ ↑(K 0*M) - n*(M-a : ℕ) ∧
      |((n : ℝ)-K 0)*M - ↑(K 0*M)*y| < F := by
  obtain ⟨v,hv,n,mod,bad⟩ := endpoint_block r.input unit y
  obtain ⟨e,he,rfl⟩ := r.cases hv
  by_cases ez : e = 0
  · subst e
    rw [Nat.sub_zero] at mod bad
    refine ⟨n,mod,?_⟩
    rwa [sub_mul, ← Nat.cast_mul]
  exfalso
  apply bad.not_ge
  by_cases hl : 2 ≤ K e
  · refine partner_safe ham unit.2.1 he (r.short he) mod (safe e (by omega) he hl)
      (by positivity) ?_ (margin e (by omega) he hl)
    have h1 : (↑(M-e) : ℝ)*y ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M e) hy).trans hy'
    have h2 : (1 : ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have := r.pos e he
  have miss : M-e ≠ M-a := fun eq => (mt (r.retained ham).mp (by omega)) (eq ▸
    (r.retained he).mpr (by omega))
  rw [show K e = 1 by omega,one_mul] at mod ⊢
  exact kept_safe ha unit.1 unit.2.1 (by omega) (by omega) miss mod hy hy'

theorem Rows.endpoint_dvd (r : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (unit : TestUnit M a (K a) F) (safe : Safe M a F K) : F ∣ K 0*a := by
  obtain ⟨n,mod,bad⟩ := r.top_block ha ham hk unit safe (y := 0) (by norm_num)
    (by simp) (by
      intro e he hem hl eq
      rw [mul_zero,add_zero]
      exact_mod_cast (safe e he hem hl).1 eq)
  rw [mul_zero,sub_zero] at bad
  have b : |(n-(K 0 : ℤ))*M| < (F : ℤ) := by exact_mod_cast bad
  have hn : n = K 0 := by
    have := Int.eq_zero_of_abs_lt_dvd (dvd_mul_left (M : ℤ) (n-K 0))
      (b.trans (by have := unit.2.1; omega))
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by omega))
  rw [hn,Nat.cast_mul,Nat.cast_sub ham.le,← mul_sub,sub_sub_cancel] at mod
  exact_mod_cast mod

theorem Rows.shift_limit (r : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (unit : TestUnit M a (K a) F) (safe : Safe M a F K)
    (hp : F.Prime) (change : 2 ≤ K 0) : K 0 < F*(F+1) := by
  by_contra! big
  have hf := hp.two_le
  have fm := unit.2.1
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have ht : (0 : ℝ) < K 0 := by exact_mod_cast (show 0 < K 0 by omega)
  let y : ℝ := F / (K 0 * (M : ℝ))
  have cost : (↑(K 0*M) : ℝ)*y = F := by rw [Nat.cast_mul]; unfold y; field_simp
  have hy : (M : ℝ)*y ≤ 1 := by
    have hfk : (F : ℝ) ≤ K 0 := by
      exact_mod_cast (Nat.le_mul_of_pos_right F (by omega : 0 < F+1)).trans big
    unfold y
    field_simp
    linarith
  have margins (e : ℕ) (he : 0 < e) (hem : e < M) (hl : 2 ≤ K e)
      (eq : K e*a ≡ K e*e [MOD F]) :
      (F : ℝ) + ↑(K e*(M-e))*y ≤ ↑(K e*e) := by
    have two := r.no_adjacent change he hem hl
    have lt := (LowSpectrum.prime_equality hp ha unit.1 he (by omega : 0 < K e)
      (by rintro rfl; exact unit.2.2.1) eq).resolve_right (by omega)
    have h1 := Nat.le_mul_of_pos_right (K e) he
    have h2 : K e ≤ (K e*e-F)*(F+1) := by
      rw [mul_add,mul_one]
      have := Nat.le_mul_of_pos_left F (show 0 < K e*e-F by omega)
      omega
    have h3 : K e*F ≤ (K e*e-F)*K 0 := calc
      _ ≤ (K e*e-F)*(F+1)*F := Nat.mul_le_mul_right _ h2
      _ = (K e*e-F)*(F*(F+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ big
    have h4 : K e*(M-e)*F ≤ (K e*e-F)*(K 0*M) := calc
      _ = K e*F*(M-e) := by ring
      _ ≤ (K e*e-F)*K 0*M := Nat.mul_le_mul h3 (Nat.sub_le _ _)
      _ = _ := by ring
    have h5 : (↑(K e*(M-e)) : ℝ)*F ≤ ↑(K e*e-F)*↑(K 0*M) := by exact_mod_cast h4
    rw [Nat.cast_sub lt.le,Nat.cast_mul (K 0)] at h5
    unfold y
    rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    exact h5
  obtain ⟨n,mod,bad⟩ := r.top_block ha ham hk unit safe (y := y) (by unfold y; positivity)
    hy margins
  rw [cost] at bad
  have b : |(n-(K 0 : ℤ))*M-F| < (F : ℤ) := by exact_mod_cast bad
  rw [abs_lt] at b
  have hn : n = K 0 + (1 : ℤ) := by
    have pos : 0 < n-(K 0 : ℤ) := pos_of_mul_pos_left (by linarith : 0 < (n-(K 0 : ℤ))*M)
      (by omega)
    by_contra ne
    have := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ n-K 0 by omega)
      (show (0 : ℤ) ≤ M by omega)
    omega
  have hd : (F : ℤ) ∣ (K 0 : ℤ)*a := by exact_mod_cast r.endpoint_dvd ha ham hk unit safe
  have dq : (F : ℤ) ∣ ↑(M-a : ℕ) := by
    rw [hn,Nat.cast_mul,Nat.cast_sub ham.le] at mod
    rw [Nat.cast_sub ham.le]
    convert dvd_sub hd mod using 1
    ring
  exact hp.coprime_iff_not_dvd.mp unit.2.2.2 (by exact_mod_cast dq)

end Spectrum.Work3
