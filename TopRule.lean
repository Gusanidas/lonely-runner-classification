module

public import Reduction.Window

@[expose] public section

/-! The finite endpoint step of TOP_RULE.md. The variable x is R/M.
For a finite list of rows, one distinguished row (the target) supplies
the upper bound on x. -/
namespace Reduction.LowSpectrum
open Finset

variable {ι : Type} {S : Finset ι} {h v : ι → ℝ} {F x : ℝ} {target : ι}

/-- Starting at any feasible point, one can move right to a positive
equality, without losing the feasibility of any negative branch. -/
theorem endpoint_ge (hv : ∀ i ∈ S, 0 < v i)
    (ht : target ∈ S) (htop : F ≤ h target - v target * x)
    (safe : ∀ i ∈ S, F ≤ |h i - v i * x|) :
    ∃ j ∈ S, ∃ y : ℝ, x ≤ y ∧ h j - v j * y = F ∧
      F ≤ h target - v target * y ∧ ∀ i ∈ S, F ≤ |h i - v i * y| := by
  classical
  let A := S.filter (fun i => F ≤ h i - v i * x)
  have ta : target ∈ A := mem_filter.mpr ⟨ht,htop⟩
  let stop (i : ι) := (h i - F) / v i
  obtain ⟨j,hj,low⟩ := exists_min_image A stop ⟨target,ta⟩
  have js := (mem_filter.mp hj).1
  have eq : h j - v j * stop j = F := by
    unfold stop
    rw [mul_div_cancel₀ _ (hv j js).ne']
    ring
  have xy : x ≤ stop j := by
    apply (le_div_iff₀ (hv j js)).mpr
    linarith only [(mem_filter.mp hj).2]
  have stays (i : ι) (hi : i ∈ A) : F ≤ h i - v i * stop j := by
    have hle := (le_div_iff₀ (hv i (mem_filter.mp hi).1)).mp (low i hi)
    linarith only [hle]
  refine ⟨j,js,stop j,xy,eq,stays target ta,?_⟩
  intro i hi
  by_cases hp : F ≤ h i - v i * x
  · exact (stays i (mem_filter.mpr ⟨hi,hp⟩)).trans (le_abs_self _)
  · have neg := (le_abs.mp (safe i hi)).resolve_left hp
    apply le_trans _ (neg_le_abs _)
    linarith only [neg, mul_le_mul_of_nonneg_left xy (hv i hi).le]

/-- If the top rule blocks every candidate edge, it blocks the whole
feasible set. Kappa is the positive top multiplier. -/
theorem endpoint_test (hv : ∀ i ∈ S, 0 < v i) (ht : target ∈ S)
    {κ M : ℝ} (hk : 0 < κ) (hm : 0 < M)
    (test : ∀ j ∈ S, ∀ y : ℝ, 0 ≤ y → h j - v j * y = F →
      F ≤ h target - v target * y → (∀ i ∈ S, F ≤ |h i - v i * y|) →
      κ * M * y < F)
    (hx : 0 ≤ x) (htop : F ≤ h target - v target * x)
    (safe : ∀ i ∈ S, F ≤ |h i - v i * x|) : κ * M * x < F := by
  obtain ⟨j,hj,y,xy,eq,top,good⟩ := endpoint_ge hv ht htop safe
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left xy (mul_pos hk hm).le)
    (test j hj y (hx.trans xy) eq top good)

/-- For a kept pair with a positive numerator, each allowed top
multiplier is z times F/gcd(F,a) with z strictly below the row
multiplier. This is the divisibility step in the sharp count. -/
theorem finite_index_bound {F a e l M κ z : ℕ} (he : e ≤ a)
    (hi : F ∣ l * (a-e)) (hp : F < l*e)
    (hz : z*F = κ*Nat.gcd F a)
    (cap : κ*M*(l*e-F) < F*l*(M-e)) : z < l := by
  have dg : Nat.gcd F a ∣ l * (a-e) := (Nat.gcd_dvd_left F a).trans hi
  have da : Nat.gcd F a ∣ l*a := (Nat.gcd_dvd_right F a).mul_left _
  have de : Nat.gcd F a ∣ l*e := by
    have h := Nat.dvd_sub da dg
    rw [Nat.mul_sub, Nat.sub_sub_self (Nat.mul_le_mul_left l he)] at h
    exact h
  have dn := Nat.dvd_sub de (Nat.gcd_dvd_left F a)
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp) dn
  have hlt : z*F*M < l*F*M := calc
    z*F*M = κ*Nat.gcd F a*M := by rw [hz]
    _ ≤ κ*(l*e-F)*M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left κ hle)
    _ = κ*M*(l*e-F) := by ring
    _ < F*l*(M-e) := cap
    _ ≤ F*l*M := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = l*F*M := by ring
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hlt)

end Reduction.LowSpectrum

#print axioms Reduction.LowSpectrum.endpoint_ge
#print axioms Reduction.LowSpectrum.endpoint_test
#print axioms Reduction.LowSpectrum.finite_index_bound
