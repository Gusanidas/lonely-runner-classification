module

public import Spectrum.Task29.Assembly
public import Spectrum.Task3.Rows

@[expose] public section

namespace Spectrum.Work29.Restore
open Reduction Finset

variable {M a e k l F p : ℕ} {V : Speeds} {K : ℕ → ℕ}

/-- K is indexed by the shifted deficit e, including zero. -/
structure Rows (M : ℕ) (V : Speeds) (K : ℕ → ℕ) : Prop where
  input : Input29 M V
  size : 31 ≤ M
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
  · have := (Work3.preliminary_bounds (r.bound e (by omega) he h)).2.2
    omega
  have := r.pos e he
  simpa [show K e = 1 by omega] using he

theorem distinct (ha : a < M) (he : e < M)
    (eq : K a*(M-a) = K e*(M-e)) : a = e :=
  Work3.row_injective ha he (r.pos _ ha) (r.pos _ he) (r.short ha) (r.short he) eq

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
    have ae := Work3.row_injective he ha (by decide : 0 < 1) (r.pos _ ha)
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

theorem choose_rows (h : Input29 M V) (size : 31 ≤ M) (P : ℕ → ℕ → Prop)
    (partners : ∀ e, Hole M V e →
      ∃ l, 2 ≤ l ∧ l*(M-e) ∈ V ∧ PreliminaryBound M e l ∧ P e l) :
    ∃ K, Rows M V K ∧ ∀ e, 0 < e → e < M → 2 ≤ K e → P e (K e) := by
  obtain ⟨κ,hκ,ht⟩ := Work29.top_multiple (by omega) h.valid.1 h.low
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
  exact ⟨K, ⟨h,size,fun e _ => hk e,hm,fun e he hem hl => (hb e he hem hl).1⟩,
    fun e he hem hl => (hb e he hem hl).2⟩
theorem Rows.no_adjacent (r : Rows M V K) (ht : 2 ≤ K 0) (he : 0 < e) (hem : e < M)
    (hl : 2 ≤ K e) : 2 ≤ e := by
  have hm := r.size
  by_contra! small
  obtain rfl : e = 1 := by omega
  have hole := mt (r.retained (by omega : 1 < M)).mp (by omega)
  apply r.input.low
  refine ⟨_,Work3.adjacent_preliminary hm ht V ?_⟩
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

end Spectrum.Work29.Restore
