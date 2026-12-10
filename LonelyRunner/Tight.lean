module

public import LonelyRunner.Descent
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Weak separation at 1/N and the Goddyn–Wong sufficient direction. -/

@[expose] public section

namespace LonelyRunner

variable {N d q : ℕ} {K : ℕ → ℕ}

/-- Attainment plus impossibility of strict improvement, avoiding any
assumptions about the existence of a maximizer. -/
def Tight (N : ℕ) (K : ℕ → ℕ) : Prop :=
  (∃ t : ℝ, ∀ e, 0 < e → e < N → 1 / (N : ℝ) ≤ distance (K e * (N-e)) t) ∧
  ¬ Strict N K

/-- Weak separation needs only k*e < N, including on the unchanged rows. -/
theorem baseline_time (h : ∀ e, 0 < e → e < N → 0 < K e ∧ K e * e < N)
    (hd : 0 < d) (hdN : d < N) :
    1 / (N : ℝ) ≤ distance (K d * (N-d)) (1 / (N : ℝ)) := by
  obtain ⟨hk, hprod⟩ := h d hd hdN
  let v := K d * (N-d)
  let z := round ((v : ℝ) * (1 / (N : ℝ)))
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have nz : (v : ℤ) - z * N ≠ 0 := by
    have heq : (v : ℤ) - z * N = ((K d : ℤ) - z)*N - (K d : ℤ)*d := by
      unfold v
      rw [Nat.cast_mul, Nat.cast_sub hdN.le]
      ring
    rw [heq]
    have lt : (K d : ℤ)*d < N := by exact_mod_cast hprod
    have pos : 0 < (K d : ℤ)*d := by positivity
    rcases le_or_gt (K d : ℤ) z with l | g
    · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) (Int.natCast_nonneg N)
      omega
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ (K d : ℤ)-z by omega) (Int.natCast_nonneg N)
      linarith
  have bound : (1 : ℝ) ≤ |(v : ℝ) - (z : ℝ)*N| := by
    exact_mod_cast Int.one_le_abs nz
  change _ ≤ |(v : ℝ) * (1 / (N : ℝ)) - z|
  rw [div_le_iff₀ hn]
  have scale : ((v : ℝ) * (1 / (N : ℝ)) - z) * N = v - (z : ℝ)*N := by
    field_simp
  rw [← scale, abs_mul, abs_of_pos hn] at bound
  exact bound

lemma Family.weak (fam : Family N K) (hd : 0 < d) (hdN : d < N) :
    1 / (N : ℝ) ≤ distance (K d * (N-d)) (1 / (N : ℝ)) := by
  apply baseline_time _ hd hdN
  intro e he heN
  obtain ⟨_, _, hk, hs⟩ := fam e he heN
  exact ⟨hk, by rcases hs with one | small <;> nlinarith⟩

/-- Place the negative inverse in the unique interval [d,d+q). -/
private lemma inverse_window {p : ℤ} (hq : 0 < q) (cop : IsCoprime p (q : ℤ)) (d : ℕ) :
    ∃ F : ℕ, d ≤ F ∧ F < d+q ∧ F.Coprime q ∧ ∃ z : ℤ, (F : ℤ)*p + 1 = z*q := by
  obtain ⟨a,b,hab⟩ := cop
  let w : ℤ := -a - d
  let F : ℕ := d + (w % (q : ℤ)).toNat
  let z : ℤ := b - (w / (q : ℤ))*p
  have pos : (0 : ℤ) < q := by omega
  have lo := Int.emod_nonneg w pos.ne'
  have hi := Int.emod_lt_of_pos w pos
  have rep : (F : ℤ) = d + w % (q : ℤ) := by
    unfold F
    rw [Nat.cast_add, Int.toNat_of_nonneg lo]
  have eq : (F : ℤ)*p + 1 = z*q := by
    rw [rep]
    unfold z
    have hw := Int.emod_add_mul_ediv w (q : ℤ)
    unfold w at *
    linear_combination p * hw - hab
  have fc : IsCoprime (F : ℤ) (q : ℤ) := by
    refine ⟨-p,z,?_⟩
    linear_combination -eq
  exact ⟨F, by omega, by omega, Nat.isCoprime_iff_coprime.mp fc, z, eq⟩

private def GoodAt (N : ℕ) (K : ℕ → ℕ) (t : ℝ) : Prop :=
  ∀ e, 0 < e → e < N → ∀ z : ℤ,
    1 < |((K e * (N-e) : ℕ) : ℝ) * t - z| * N

private lemma orient (hn : 1 < N) (hs : Strict N K) :
    ∃ (t : ℝ) (p : ℤ) (q : ℕ), GoodAt N K t ∧ 0 < q ∧ q < N ∧
        IsCoprime p (q : ℤ) ∧ 0 ≤ ((q : ℝ)*t - p)*N ∧ ((q : ℝ)*t - p)*N ≤ 1 := by
  obtain ⟨t, ht⟩ := hs
  have good : GoodAt N K t := by
    intro e he heN z
    apply (div_lt_iff₀ (show (0 : ℝ) < N by positivity)).mp
    exact lt_of_lt_of_le (ht e he heN) (round_le _ z)
  obtain ⟨r, approx, den⟩ := Real.exists_rat_abs_sub_le_and_den_le t
    (show 0 < N-1 by omega)
  have hq := r.den_pos
  have red : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact r.reduced
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_add_cancel, Rat.cast_def] at approx
  have eq : ((r.den : ℝ)*t - r.num)*N =
      (t - (r.num : ℝ)/r.den)*(N * (r.den : ℝ)) := by
    field_simp
  have bd : |((r.den : ℝ)*t - r.num)*N| ≤ 1 := by
    rw [eq, abs_mul, abs_of_pos (show 0 < (N : ℝ) * r.den by positivity)]
    exact (le_div_iff₀ (by positivity)).mp approx
  rcases le_total 0 (((r.den : ℝ)*t - r.num)*N) with pos | neg
  · exact ⟨t, r.num, r.den, good, hq, by omega, red, pos, (abs_le.mp bd).2⟩
  · refine ⟨-t, -r.num, r.den, ?_, hq, by omega, red.neg_left, ?_, ?_⟩
    · intro e he heN z
      have gg := good e he heN (-z)
      rw [Int.cast_neg] at gg
      rw [mul_neg, ← abs_neg, neg_sub, sub_neg_eq_add, add_comm]
      simpa only [sub_neg_eq_add] using gg
    · rw [Int.cast_neg]
      linarith
    · rw [Int.cast_neg]
      linarith [(abs_le.mp bd).1]

/-- Goddyn–Wong sufficiency in the small-product family of note 23. -/
theorem tight_of_gw (hn : 1 < N) (fam : Family N K) (gw : GW N K) : Tight N K := by
  refine ⟨⟨1 / (N : ℝ), fun _ he heN => fam.weak he heN⟩, ?_⟩
  intro strict
  obtain ⟨t, p, q, good, hq, qn, cp, xpos, xle⟩ := orient hn strict
  let d := N-q
  have hd : 0 < d := by unfold d; omega
  have hdN : d < N := by unfold d; omega
  have qd : N-d = q := by unfold d; omega
  let x : ℝ := ((q : ℝ)*t - p)*N
  have kx : 1 < (K d : ℝ)*x := by
    have g := good d hd hdN ((K d : ℤ)*p)
    rw [qd, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
      mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (K d)), mul_assoc,
      show |(q : ℝ)*t-p| * N = x by
        unfold x
        exact (by rw [← abs_of_nonneg xpos, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)])] at g
    exact g
  have changed : 1 < K d := by
    by_contra! h
    have hk : (K d : ℝ) ≤ 1 := by exact_mod_cast h
    exact kx.not_ge ((mul_le_of_le_one_left xpos hk).trans xle)
  have even : ∀ e, 0 < e → e < N → 1 < K e → 2 ∣ N-e := by
    intro e he heN ch
    by_contra ne
    obtain ⟨i, lo, hi⟩ := power_in_window he (show 1 < (2 : ℕ) by decide)
    exact gw e (2^i) ⟨he, heN, lo, hi.trans_le (Nat.mul_le_mul_right e ch),
      (Nat.prime_two.coprime_iff_not_dvd.mpr ne).pow_left i⟩
  obtain ⟨F, df, fN, cf, z, fz⟩ := inverse_window hq cp d
  have dq : d+q = N := by omega
  rw [dq] at fN
  have evenq := even d hd hdN changed
  rw [qd] at evenq
  have hf : 0 < F := by omega
  have retained : K (N-F) = 1 := by
    have hk := (fam (N-F) (by omega) (by omega)).2.2.1
    by_contra ne
    have two := even (N-F) (by omega) (by omega) (by omega)
    rw [show N-(N-F) = F by omega] at two
    exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left two cf) evenq
  have lower : K d * d ≤ F := by
    by_contra! lt
    exact gw d F ⟨hd, hdN, df, lt, by rwa [qd]⟩
  have fx : (d : ℝ) < F*x := calc
    (d : ℝ) < (d : ℝ) * ((K d : ℝ)*x) := by
      simpa using mul_lt_mul_of_pos_left kx (show (0 : ℝ) < d by positivity)
    _ = ((K d*d : ℕ) : ℝ) * x := by push_cast; ring
    _ ≤ F*x := mul_le_mul_of_nonneg_right (by exact_mod_cast lower) xpos
  have fx' : (F : ℝ)*x < N := lt_of_le_of_lt
    (mul_le_of_le_one_right (by positivity) xle) (by exact_mod_cast fN)
  have g := good (N-F) (by omega) (by omega) z
  rw [retained, one_mul, show N-(N-F) = F by omega] at g
  have zrel : (F : ℝ)*p + 1 = (z : ℝ)*q := by exact_mod_cast fz
  have err : ((F : ℝ)*t-z)*N*q = F*x - N := by
    unfold x
    linear_combination (N : ℝ) * zrel
  have far := mul_lt_mul_of_pos_right g (show (0 : ℝ) < q by positivity)
  rw [one_mul] at far
  have near : |((F : ℝ)*t-z)*N*q| ≤ q := by
    rw [err, abs_of_neg (sub_neg.mpr fx')]
    have sum : (d : ℝ)+q = N := by exact_mod_cast dq
    linarith
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at near
  exact far.not_ge near

end LonelyRunner
