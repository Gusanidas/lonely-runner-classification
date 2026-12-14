module

public import Reduction.Window

@[expose] public section

namespace Reduction.LowSpectrum

private theorem phase_band {v : ℕ} {t α : ℝ} (n : ℕ)
    (lo : (n : ℝ) + α ≤ v*t) (hi : (v : ℝ)*t ≤ (n : ℝ) + 1 - α) :
    α ≤ distance v t := by
  unfold distance
  set z := round ((v : ℝ)*t)
  rcases le_or_gt z (n : ℤ) with h | h
  · have h' : (z : ℝ) ≤ n := by exact_mod_cast h
    exact le_trans (by linarith : α ≤ (v : ℝ)*t - z) (le_abs_self _)
  · have h' : (n : ℝ)+1 ≤ z := by exact_mod_cast (show (n : ℤ)+1 ≤ z by omega)
    exact le_trans (by linarith : α ≤ -((v : ℝ)*t - z)) (neg_le_abs _)

/-- Accelerating both M and M-1 clears the next threshold once all other
rows have the product bound. The witness uses an arbitrary top multiplier. -/
theorem adjacent_witness {M κ : ℕ} (hM : 3 ≤ M) (hk : 2 ≤ κ)
    (V : Finset ℕ) (rows : ∀ v ∈ V, (0 < v ∧ v+2 ≤ M) ∨ v = κ*M ∨
      ∃ l e : ℕ, 2 ≤ l ∧ 0 < e ∧ e < M ∧ 2*l*(e+1) < M+1 ∧ v = l*(M-e)) :
    let t := 1/(M : ℝ)+1/(κ*(M : ℝ)^2)
    ∀ v ∈ V, 1/(M : ℝ) ≤ distance v t := by
  have hr : (2 : ℝ) ≤ κ := by exact_mod_cast hk
  have hm : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hmp : (0 : ℝ) < M := by linarith
  have hkp : (0 : ℝ) < κ := by linarith
  intro t v hv
  rcases rows v hv with ⟨h1,h2⟩ | rfl | ⟨l,e,hl,he,hem,hle,rfl⟩
  · have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast h1
    have hv2 : (v : ℝ)+2 ≤ M := by exact_mod_cast h2
    apply phase_band 0 <;> dsimp [t] <;> push_cast <;> field_simp
    · nlinarith [mul_le_mul_of_nonneg_right hv1 (show 0 ≤ (κ : ℝ)*M by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_right hv2 (show 0 ≤ (κ : ℝ)*M by positivity)]
  · apply phase_band κ <;> dsimp [t] <;> push_cast <;> field_simp <;> nlinarith
  · have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have heq : (↑(M-e) : ℝ) = M-e := Nat.cast_sub hem.le
    have heM : (e : ℝ) < M := by exact_mod_cast hem
    have bound : 2*(l : ℝ)*(e+1) ≤ M := by exact_mod_cast (show 2*l*(e+1) ≤ M by omega)
    have hl1 : (↑(l-1) : ℝ) = l-1 := by rw [Nat.cast_sub (by omega)]; simp
    have hlow : 1 + (l : ℝ)*e ≤ M := by nlinarith
    have hge : (l : ℝ)*e*κ ≥ κ+l := by
      nlinarith [mul_le_mul_of_nonneg_right (show (l : ℝ) ≤ l*e by
        nlinarith) hkp.le, mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr)]
    apply phase_band (l-1) <;> rw [hl1, Nat.cast_mul, heq] <;> dsimp [t] <;> field_simp
    · nlinarith [mul_le_mul_of_nonneg_right hlow (show 0 ≤ (κ : ℝ)*M by positivity),
        mul_nonneg (Nat.cast_nonneg l) (sub_nonneg.mpr heM.le)]
    · nlinarith [mul_le_mul_of_nonneg_right hge hmp.le,
        (show 0 ≤ (l : ℝ)*e by positivity)]

end Reduction.LowSpectrum

#print axioms Reduction.LowSpectrum.adjacent_witness
