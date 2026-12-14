module

public import Spectrum.Task2.FilterBound
public import Spectrum.Task2.WindowData

@[expose] public section

namespace Spectrum.Work2
namespace Window

theorem mass_le {p : Profile} (hp : Geometry p) {a q : ℕ} {f : Box → ℕ}
    (h : ∀ x ∈ p.boxes, Fits p x → f x ≤ x.units a q) :
    (weighted p f : ℚ) / 100000000000 ≤ p.windowMass a q := by
  have fits := hp.2.2.2.2.1
  unfold weighted Profile.windowMass
  generalize p.boxes = xs at fits h ⊢
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := fits x List.mem_cons_self
    have hf : (f x : ℚ) ≤ x.units a q := by exact_mod_cast h x List.mem_cons_self hx
    have l := hx.2.1.le
    have len : 0 ≤ x.length := by
      unfold Box.length coord
      exact sub_nonneg.mpr (by gcongr)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    refine add_le_add ?_ (ih (fun b hb => fits b (List.mem_cons_of_mem _ hb))
      (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    calc
      _ = x.weight * x.length * (f x : ℚ) := by
        unfold Box.weight Box.length coord
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub l]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (mul_nonneg (by unfold Box.weight; positivity) len)

theorem enough_spec {p : Profile} (hp : Geometry p) {q M N : ℕ} (hm : M ≤ N)
    {f : Box → ℕ} (h : enough p q N f = true)
    (h' : ∀ x ∈ p.boxes, Fits p x → f x ≤ x.units (M-q) q) :
    p.cost * (1 + (q%2 : ℕ)) * (((M+1)/32 : ℕ) : ℚ) < p.windowMass (M-q) q := by
  have h0 := hp.1
  have cost : 0 ≤ p.cost := by unfold Profile.cost Profile.b₀; positivity
  unfold enough at h
  rw [decide_eq_true_eq] at h
  apply lt_of_le_of_lt _ (h.trans_le (mass_le hp h'))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.div_le_div_right (Nat.succ_le_succ hm) (c := 32)

theorem upper {p : Profile} {q M : ℕ} (hq : 0 < q) (hm : q < M)
    (hc : p.covers ((M-q : ℕ) / (q : ℚ))) : M ≤ maxM p q := by
  have h := (div_lt_iff₀ (by positivity : (0:ℚ) < q)).mp hc.2
  rw [Nat.cast_sub hm.le] at h
  have ht : M < ⌈(1+p.hi)*q⌉₊ := Nat.lt_ceil.mpr (by linarith)
  unfold maxM
  omega

theorem sound {p : Profile} (hp : Geometry p) {b : Bounds} (hv : valid b = true)
    (ht : windowTest b p = true) {M : ℕ} (hq : 0 < b.q) (hm : b.q < M)
    (hl : 31 ≤ M) (hc : p.covers ((M-b.q : ℕ) / (b.q : ℚ))) :
    (b.q = 30 ∧ (M = 31 ∨ M = 32)) ∨
    p.cost * (1 + (b.q%2 : ℕ)) * (((M+1)/32 : ℕ) : ℚ) < p.windowMass (M-b.q) b.q := by
  have hu := upper hq hm hc
  simp only [windowTest, Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with (small | test) | test
  · omega
  · right
    apply enough_spec hp hu test
    intro x _ hx
    exact lower_le hv hq x _ hx.2.2.2.1 hx.2.2.2.2.1
  have singleM := List.all_eq_true.mp test M (List.mem_range.mpr (Nat.lt_succ_of_le hu))
  simp only [single, Bool.or_eq_true, decide_eq_true_eq] at singleM
  rcases singleM with (small | small | exc | bad) | pass
  · omega
  · omega
  · exact Or.inl exc
  · exact False.elim (bad hc.1)
  right
  apply enough_spec hp (le_refl _) pass
  intro x _ hx
  unfold exactCount
  rw [← window_eq x hq hx.2.2.2.1 hx.2.2.2.2.1]
  omega

end Window

theorem shortChecks : ShortChecks profiles := by
  intro q M hq hu hm hl h6 test
  have mem := mem_denominators hq (filter_bound hq hu test) test
  rw [← Window.complete, List.mem_map] at mem
  obtain ⟨b,hb,rfl⟩ := mem
  have valid := List.all_eq_true.mp Window.verified b hb
  rw [Window.check, Bool.and_eq_true] at valid
  have hz : ((M-b.q : ℕ) / (b.q : ℚ)) < 5 := by
    rw [div_lt_iff₀ (by positivity), Nat.cast_sub hm.le]
    have : (M : ℚ) < 6*b.q := by exact_mod_cast h6
    linarith
  obtain ⟨p,hp,hc⟩ := coverage _ (by positivity) hz
  rcases Window.sound (geometry p hp) valid.1 (List.all_eq_true.mp valid.2 p hp)
      hq hm hl hc with exc | pass
  · exact Or.inl exc
  exact Or.inr ⟨p,hp,hc,pass⟩

end Spectrum.Work2
