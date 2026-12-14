module

public import Spectrum

@[expose] public section

namespace Spectrum.Work3
open Reduction Finset

variable {M a e k l κ : ℕ} {V : Speeds} {K : ℕ → ℕ}

theorem preliminary_bounds (b : PreliminaryBound M a k) :
    2 ≤ k ∧ 100*a < 44*M ∧ 100*(k*a) < 88*M := by
  rcases b with ⟨rfl,h⟩ | ⟨hk,h⟩
  · omega
  rw [mul_assoc] at h
  have := Nat.mul_le_mul_right a hk
  omega

/-- The ceiling of the speed divided by M recovers the multiplier,
including for a multiple of M at deficit zero. -/
theorem row_injective (ha : a < M) (he : e < M) (hk : 0 < k) (hl : 0 < l)
    (hka : k*a < M) (hle : l*e < M) (eq : k*(M-a) = l*(M-e)) : a = e := by
  have h : k*M + l*e = l*M + k*a := by
    rw [Nat.mul_sub, Nat.mul_sub] at eq
    have := Nat.mul_le_mul_left k ha.le
    have := Nat.mul_le_mul_left l he.le
    omega
  have : k = l := by
    rcases lt_trichotomy k l with lt | eq | gt
    · have := Nat.mul_le_mul_right M (show k+1 ≤ l by omega)
      rw [add_mul, one_mul] at this
      omega
    · exact eq
    · have := Nat.mul_le_mul_right M (show l+1 ≤ k by omega)
      rw [add_mul, one_mul] at this
      omega
  subst l
  have := Nat.eq_of_mul_eq_mul_left hk eq
  omega

theorem top_multiple (h : Input M V) : ∃ κ, 0 < κ ∧ κ*M ∈ V := by
  have hm : 0 < M := by have := h.size; omega
  have hr : (0 : ℝ) < M := by exact_mod_cast hm
  by_contra none
  apply h.low
  refine ⟨1/M, fun v hv => ?_⟩
  unfold distance
  generalize round ((_ : ℝ)) = z
  have hn : (v : ℤ) ≠ z*M := by
    intro eq
    have hd : M ∣ v := by
      exact_mod_cast (show (M : ℤ) ∣ v from ⟨z, by rw [eq,mul_comm]⟩)
    obtain ⟨k,hk⟩ := hd
    rw [mul_comm] at hk
    have := h.valid.1 v hv
    exact none ⟨k, Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega), hk ▸ hv⟩
  have hi : (1 : ℤ) ≤ |(v : ℤ) - z*M| := by rw [le_abs]; omega
  have hi' : (1 : ℝ) ≤ |(v : ℝ) - z*M| := by exact_mod_cast hi
  rw [show (v : ℝ)*(1/M)-z = (v-z*M)/M by field_simp, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right hi' hr.le

/-- K is indexed by the shifted deficit e, including zero. -/
structure Rows (M : ℕ) (V : Speeds) (K : ℕ → ℕ) : Prop where
  input : Input M V
  pos : ∀ e, e < M → 0 < K e
  mem : ∀ e, e < M → K e * (M-e) ∈ V
  bound : ∀ e, 0 < e → e < M → 2 ≤ K e → PreliminaryBound M e (K e)

namespace Rows
variable (r : Rows M V K)
include r

theorem short (he : e < M) : K e * e < M := by
  by_cases ez : e = 0
  · subst e; simpa using he
  by_cases h : 2 ≤ K e
  · have := (preliminary_bounds (r.bound e (by omega) he h)).2.2
    omega
  have := r.pos e he
  simpa [show K e = 1 by omega] using he

theorem distinct (ha : a < M) (he : e < M)
    (eq : K a*(M-a) = K e*(M-e)) : a = e :=
  row_injective ha he (r.pos _ ha) (r.pos _ he) (r.short ha) (r.short he) eq

theorem image : V = (Ico 1 (M+1)).image (fun d => K (d-1) * (M+1-d)) := by
  symm
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    rw [mem_Ico] at hd
    rw [show M+1-d = M-(d-1) by omega]
    exact r.mem _ (by omega)
  · rw [card_image_of_injOn, Nat.card_Ico, r.input.valid.2.1]
    · omega
    intro d hd f hf eq
    simp only [mem_coe, mem_Ico] at hd hf
    change K (d-1) * (M+1-d) = K (f-1) * (M+1-f) at eq
    rw [show M+1-d = M-(d-1) by omega, show M+1-f = M-(f-1) by omega] at eq
    have := r.distinct (by omega) (by omega) eq
    omega

theorem cases {v : ℕ} (hv : v ∈ V) :
    ∃ e, e < M ∧ v = K e * (M-e) := by
  rw [r.image] at hv
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
  rw [mem_Ico] at hd
  exact ⟨d-1,by omega, by rw [show M+1-d = M-(d-1) by omega]⟩

theorem retained (he : e < M) : M-e ∈ V ↔ K e = 1 := by
  constructor
  · intro hv
    obtain ⟨a,ha,eq⟩ := r.cases hv
    have ae := row_injective he ha (by decide : 0 < 1) (r.pos _ ha)
      (by simpa using he) (r.short ha) (by simpa using eq)
    subst a
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M-e) (by simpa using eq.symm)
  · intro hk
    simpa [hk] using r.mem e he

theorem paired (prod : ∀ e, 0 < e → e < M → 2 ≤ K e → 2*K e*(e+1) ≤ M) :
    ∃ L, Paired M V L := by
  refine ⟨fun d => K (d-1), r.image, fun d hd hm => r.pos _ (by omega), ?_, ?_⟩
  · intro d hd hm
    rw [show M+1-d = M-(d-1) by omega]
    exact r.retained (by omega)
  · intro d hd hm hk
    have := prod (d-1) (by omega) (by omega) hk
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d), ← Nat.lt_succ_iff] at this

end Rows

theorem choose_rows (h : Input M V) (P : ℕ → ℕ → Prop)
    (partners : ∀ e, Hole M V e →
      ∃ l, 2 ≤ l ∧ l*(M-e) ∈ V ∧ PreliminaryBound M e l ∧ P e l) :
    ∃ K, Rows M V K ∧ ∀ e, 0 < e → e < M → 2 ≤ K e → P e (K e) := by
  obtain ⟨κ,hκ,ht⟩ := top_multiple h
  have ex (e : ℕ) : ∃ l, 0 < l ∧ (e < M → l*(M-e) ∈ V) ∧
      (0 < e → e < M → 2 ≤ l → PreliminaryBound M e l ∧ P e l) := by
    by_cases he : e < M
    · by_cases ez : e = 0
      · subst e; exact ⟨κ,hκ,fun _ => by simpa using ht,by omega⟩
      by_cases ret : M-e ∈ V
      · exact ⟨1,by decide,fun _ => by simpa using ret,by omega⟩
      obtain ⟨l,hl,mem,b,p⟩ := partners e ⟨by omega,he,ret⟩
      exact ⟨l,by omega,fun _ => mem,fun _ _ _ => ⟨b,p⟩⟩
    exact ⟨1,by decide,by omega,by omega⟩
  choose K hk hm hb using ex
  exact ⟨K, ⟨h,fun e _ => hk e,hm,fun e he hem hl => (hb e he hem hl).1⟩,
    fun e he hem hl => (hb e he hem hl).2⟩

-- Adapted from the witness in Adjacent.lean.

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

/-- Accelerating both M and M-1 clears the next threshold under the
preliminary product bounds. The witness uses an arbitrary top multiplier. -/
theorem adjacent_preliminary {M κ : ℕ} (hM : 31 ≤ M) (hk : 2 ≤ κ)
    (V : Finset ℕ) (rows : ∀ v ∈ V, (0 < v ∧ v+2 ≤ M) ∨ v = κ*M ∨
      ∃ l e : ℕ, 2 ≤ l ∧ 0 < e ∧ e < M ∧ PreliminaryBound M e l ∧ v = l*(M-e)) :
    let t := 1/(M : ℝ)+1/(κ*(M : ℝ)^2)
    ∀ v ∈ V, 1/(M : ℝ) ≤ distance v t := by
  have hr : (2 : ℝ) ≤ κ := by exact_mod_cast hk
  have hm : (31 : ℝ) ≤ M := by exact_mod_cast hM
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
    have bound : 100*((l : ℝ)*e) < 88*M := by exact_mod_cast (preliminary_bounds hle).2.2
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

theorem Rows.no_adjacent (r : Rows M V K) (ht : 2 ≤ K 0) (he : 0 < e) (hem : e < M)
    (hl : 2 ≤ K e) : 2 ≤ e := by
  have hm := r.input.size
  by_contra! small
  obtain rfl : e = 1 := by omega
  have hole := mt (r.retained (by omega : 1 < M)).mp (by omega)
  apply r.input.low
  refine ⟨_,adjacent_preliminary hm ht V ?_⟩
  intro v hv
  obtain ⟨a,ha,rfl⟩ := r.cases hv
  by_cases az : a = 0
  · subst a; exact Or.inr (Or.inl (by simp))
  by_cases k : 2 ≤ K a
  · exact Or.inr (Or.inr ⟨_,_,k,by omega,ha,r.bound _ (by omega) ha k,rfl⟩)
  have := r.pos a ha
  have h1 : K a = 1 := by omega
  rw [h1,one_mul] at hv ⊢
  have : a ≠ 1 := by rintro rfl; exact hole hv
  exact Or.inl ⟨by omega,by omega⟩

end Spectrum.Work3
