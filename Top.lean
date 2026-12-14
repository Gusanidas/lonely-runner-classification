module

public import Reduction.Window

@[expose] public section

/-! Shift from 1/M when the top speed is accelerated by an arbitrary κ.
This checks the witness for the entire remaining family after the inverse step. -/

namespace Reduction.LowSpectrum

private theorem between {v : ℕ} {t : ℝ} (n : ℕ)
    (lo : (n : ℝ) + t ≤ v*t) (hi : (v : ℝ)*t ≤ (n : ℝ) + 1 - t) :
    t ≤ distance v t := by
  unfold distance
  set z := round ((v : ℝ)*t)
  rcases le_or_gt z (n : ℤ) with h | h
  · have h' : (z : ℝ) ≤ n := by exact_mod_cast h
    exact le_trans (by linarith : t ≤ (v : ℝ)*t - z) (le_abs_self _)
  · have h' : (n : ℝ)+1 ≤ z := by exact_mod_cast (show (n : ℤ)+1 ≤ z by omega)
    exact le_trans (by linarith : t ≤ -((v : ℝ)*t - z)) (neg_le_abs _)

/-- No cap on κ. The non-top partners use the product condition in the
original coordinates, where their deficits are e + 1. -/
theorem top_witness {M κ : ℕ} (hM : 2 ≤ M) (hk : 2 ≤ κ)
    (V : Finset ℕ) (rows : ∀ v ∈ V, (0 < v ∧ v < M) ∨ v = κ*M ∨
      ∃ l e : ℕ, 2 ≤ l ∧ 0 < e ∧ e < M ∧ 2*l*(e+1) < M+1 ∧ v = l*(M-e)) :
    let t := (κ : ℝ)/(κ*M+1)
    2/(2*(M : ℝ)+1) ≤ t ∧ ∀ v ∈ V, t ≤ distance v t := by
  have hr : (2 : ℝ) ≤ κ := by exact_mod_cast hk
  have hrM : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have den : 0 < (κ : ℝ)*M+1 := by positivity
  intro t
  constructor
  · dsimp [t]
    rw [div_le_div_iff₀ (by positivity) den]
    linarith
  intro v hv
  rcases rows v hv with ⟨h1,h2⟩ | rfl | ⟨l,e,hl,he,heM,hle,rfl⟩
  · have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast h1
    have hv2 : (v : ℝ)+1 ≤ M := by exact_mod_cast (show v+1 ≤ M by omega)
    apply between 0 <;> dsimp [t] <;> push_cast <;> field_simp <;> nlinarith
  · have hk1 : (↑(κ-1) : ℝ) = κ-1 := by rw [Nat.cast_sub (by omega)]; simp
    apply between (κ-1) <;> rw [hk1] <;> dsimp [t] <;> push_cast <;> field_simp
    · nlinarith [mul_le_mul_of_nonneg_left hrM (Nat.cast_nonneg κ)]
    · linarith
  · have hl1 : (↑(l-1) : ℝ) = l-1 := by rw [Nat.cast_sub (by omega)]; simp
    have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have heq : (↑(M-e) : ℝ) = M-e := Nat.cast_sub heM.le
    have bound : 2*(l : ℝ)*(e+1) ≤ M := by exact_mod_cast (show 2*l*(e+1) ≤ M by omega)
    have lo : (l : ℝ) * ((κ : ℝ)*e + 1) + κ ≤ (κ : ℝ)*M + 1 := by
      nlinarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg κ),
        mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg l), mul_nonneg
          (show 0 ≤ (κ : ℝ)*l by positivity) (Nat.cast_nonneg e)]
    have hi : (κ : ℝ) ≤ (l : ℝ) * ((κ : ℝ)*e + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg κ),
        mul_le_mul_of_nonneg_right hl2 (show 0 ≤ (κ : ℝ)*e by positivity)]
    apply between (l-1) <;> rw [hl1,Nat.cast_mul,heq] <;> dsimp [t] <;> field_simp <;> linarith

/-- Section 2. For a positive displacement j the blocking congruence
and the upper endpoint estimate contradict coprimality. Here q = M - a.
The hypotheses only need l*a < M and l*e + F <= M. -/
theorem no_partner_hit {q a e l j F : ℕ}
    (_hq : 0 < q) (he : 0 < e) (hl : 0 < l) (hj : 0 < j)
    (hF : 0 < F) (ha : a ≤ F) (hreach : l*a < q+a) (hcap : l*e+F ≤ q+a)
    (hc : F.Coprime l) (hmod : j*F+l*e ≡ l*a [MOD q])
    (hit : j*F*(q+a) < l*(q+a-e)*a+q*F) : False := by
  have h1 : F ≤ j*F := Nat.le_mul_of_pos_left _ hj
  have h2 : e ≤ l*e := Nat.le_mul_of_pos_left _ hl
  have hn : q+a-e+e = q+a := Nat.sub_add_cancel (by omega)
  have hup : j*F+l*e < l*a+q := by
    have h3 : l*(q+a-e)*a + l*e*a = l*(q+a)*a := by
      rw [← add_mul, ← mul_add, hn]
    have h4 : (j*F+l*e)*(q+a) < (l*a+q)*(q+a) := by
      nlinarith only [h3, hit, Nat.mul_le_mul_left q hcap]
    exact lt_of_mul_lt_mul_right h4 (by omega)
  have heq : j*F+l*e = l*a := by
    have hdiv := Nat.modEq_iff_dvd.mp hmod
    have hzero := Int.eq_zero_of_abs_lt_dvd hdiv (by rw [abs_lt]; constructor <;> omega)
    omega
  have hd : F ∣ a-e := by
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_sub, ← heq, Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  have hdiff := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  have hlower : l*a ≤ l*e := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Section 2, last step. The additive error b includes the extra insertion. -/
theorem tail_contradiction {s b T2 T4 T7 T11 T17 T26 T40 T61 T93 T100 : ℝ}
    (hs : 0 < s) (herr : 10^13*b ≤ 6*s) (h2 : s-b ≤ T2)
    (c2 : 13/(27*53)*T2 ≤ 24*(T4+b))
    (c4 : 2*T4 ≤ 96*(T7+b))
    (c7 : 5*T7 ≤ 96*(T11+b))
    (c11 : 9*T11 ≤ 96*(T17+b))
    (c17 : 15*T17 ≤ 96*(T26+b))
    (c26 : 24*T26 ≤ 96*(T40+b))
    (c40 : 38*T40 ≤ 96*(T61+b))
    (c61 : 59*T61 ≤ 96*(T93+b))
    (c93 : 91*T93 ≤ 96*(T100+b))
    (c100 : 98*T100 ≤ 96*(T100+b)) : False := by
  linarith

/-- At a prime trial F the only possible exact positive equality is the
row e = 1, l = F. Here the a = e case uses the target's strict product. -/
theorem prime_equality {F a e l : ℕ} (hp : F.Prime) (ha0 : 0 < a) (ha : a < F)
    (he : 0 < e) (hl : 0 < l) (target : a = e → F < l*e)
    (hd : l*a ≡ l*e [MOD F]) :
    F < l*e ∨ (e = 1 ∧ l = F) := by
  by_cases heq : a = e
  · exact Or.inl (target heq)
  by_cases hf : F ∣ l
  · have h1 := Nat.le_of_dvd hl hf
    rcases lt_or_eq_of_le (Nat.le_mul_of_pos_right l he) with h | h
    · exact Or.inl (by omega)
    · have h2 : e = 1 := Nat.eq_of_mul_eq_mul_left hl (by simpa using h.symm : l*e = l*1)
      rw [h2, mul_one]
      omega
  have hc : Nat.gcd F l = 1 := hp.coprime_iff_not_dvd.mpr hf
  have hmod : a ≡ e [MOD F] := Nat.ModEq.cancel_left_of_coprime hc hd
  have hFe : F < e := by
    by_contra hh
    rcases lt_or_eq_of_le (not_lt.mp hh) with h | h
    · apply heq
      change a % F = e % F at hmod
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt h] at hmod
    · subst e
      change a % F = F % F at hmod
      rw [Nat.mod_eq_of_lt ha, Nat.mod_self] at hmod
      omega
  exact Or.inl (lt_of_lt_of_le hFe (Nat.le_mul_of_pos_left _ hl))

/-- Clearing κ M costs less than the available phase margin, in units
1/(M F). These are the two cases for a shifted partner in Section 5. -/
theorem prime_shift_margin {F M e l κ : ℕ} (hF : 0 < F) (he : 0 < e)
    (hl : 0 < l) (hs : 2*l*(e+1) ≤ M) (hFM : 2*F < M)
    (hk : F*(F+1) ≤ κ) :
    l*F ≤ (M-l*e-F)*κ ∧ (F < l*e → l*F ≤ (l*e-F)*κ) := by
  have hfκ : F ≤ κ := le_trans (Nat.le_mul_of_pos_right F (by omega)) hk
  constructor
  · rw [mul_add, mul_one, mul_assoc] at hs
    exact Nat.mul_le_mul (by omega) hfκ
  · intro h
    have h1 : l ≤ l*e := Nat.le_mul_of_pos_right _ he
    have h2 : l ≤ (l*e-F)*(F+1) := by
      rw [mul_add, mul_one]
      have h3 := Nat.le_mul_of_pos_left F (show 0 < l*e-F by omega)
      omega
    calc
      l*F ≤ (l*e-F)*(F+1)*F := Nat.mul_le_mul_right _ h2
      _ = (l*e-F)*(F*(F+1)) := by ring
      _ ≤ (l*e-F)*κ := Nat.mul_le_mul_left _ hk

end Reduction.LowSpectrum

#print axioms Reduction.LowSpectrum.top_witness
#print axioms Reduction.LowSpectrum.tail_contradiction
#print axioms Reduction.LowSpectrum.prime_equality
#print axioms Reduction.LowSpectrum.prime_shift_margin
#print axioms Reduction.LowSpectrum.no_partner_hit
