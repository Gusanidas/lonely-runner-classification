module

public import Spectrum.Task3.Cost
public import Spectrum.Task3.Widths
public import Spectrum.Task3.Middle

@[expose] public section

namespace Spectrum.Work3
open Reduction LowSpectrum.Rectangles Finset

/-- The exceptional set is counted among *all* moduli in [1,M).
The top row is charged separately when this estimate is applied. -/
def SieveEstimate : Prop :=
  ∀ M : ℕ, cutoff ≤ M → ∃ E : ℝ, 0 ≤ E ∧
    ∀ I : Finset ℕ, (∀ a ∈ I, 0 < a ∧ a < M ∧
      ¬ (Eligible (M-a) ∧ UnitEstimate M a E)) →
      10000000*((I.card : ℝ)+1+E/2) < 24*M

structure RegularRows (M : ℕ) (V H : Finset ℕ) (K : ℕ → ℕ) (E : ℝ) : Prop where
  input : Input M V
  nonneg : 0 ≤ E
  hole : ∀ a ∈ H, Hole M V a
  units : ∀ a ∈ H, UnitEstimate M a E
  bound : ∀ a ∈ H, PreliminaryBound M a (K a)
  mem : ∀ a ∈ H, K a*(M-a) ∈ insertions M V
  least : ∀ a ∈ H, ∀ j, 2 ≤ j → j < K a → M ≤ j*(M-a) → j*(M-a) ∉ V

def group (H : Finset ℕ) (K : ℕ → ℕ) (t : ℕ) := H.filter fun a => t ≤ K a

def largest (H : Finset ℕ) (K : ℕ → ℕ) (t : ℕ) := (group H K t).sup id

variable {M a t u : ℕ} {V H : Finset ℕ} {K : ℕ → ℕ} {E : ℝ}

theorem le_largest (h : a ∈ group H K t) : a ≤ largest H K t :=
  le_sup (f := id) h

theorem largest_cases (H : Finset ℕ) (K : ℕ → ℕ) (t : ℕ) :
    largest H K t = 0 ∨ largest H K t ∈ group H K t := by
  rcases (group H K t).eq_empty_or_nonempty with empty | ne
  · left; simp [largest,empty]
  obtain ⟨a,ha,h⟩ := exists_mem_eq_sup (group H K t) ne id
  right
  unfold largest
  rwa [h]

namespace RegularRows
variable (r : RegularRows M V H K E)
include r

theorem center (ha : a ∈ H) {v : ℕ} (hv : v ∈ V) (dv : M-a ∣ v) :
    K a*(M-a) ≤ v := by
  obtain ⟨_,ham,hole⟩ := r.hole a ha
  have ab := (preliminary_bounds (r.bound a ha)).2.1
  obtain ⟨l,eq⟩ := dv
  rw [mul_comm] at eq
  have hl : 2 ≤ l := by
    have := r.input.valid.1 _ hv
    rcases l with _ | _ | l
    · simp at eq; omega
    · simp at eq; exact (hole (eq ▸ hv)).elim
    · omega
  have m := Nat.mul_le_mul_right (M-a) hl
  have kl : K a ≤ l := by
    by_contra! lt
    exact r.least _ ha l hl lt (by omega) (eq ▸ hv)
  exact (Nat.mul_le_mul_right _ kl).trans_eq eq.symm

theorem blockers (u : ℕ) :
    ∃ B : Finset ℕ, B ⊆ V ∧ B.card+H.card = (insertions M V).card+(group H K u).card ∧
      ∀ v ∈ V, v ∉ B → M ≤ v → ∃ e ∈ H, K e < u ∧ v = K e*(M-e) := by
  let S := H.filter fun e => K e < u
  let f := fun e => K e*(M-e)
  have sub : S.image f ⊆ insertions M V := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact r.mem _ (mem_filter.mp he).1
  have inj : Set.InjOn f S := by
    intro a ha e he eq
    have ha' := (mem_filter.mp ha).1
    have he' := (mem_filter.mp he).1
    obtain ⟨ka,_,sa⟩ := preliminary_bounds (r.bound _ ha')
    obtain ⟨ke,_,se⟩ := preliminary_bounds (r.bound _ he')
    exact row_injective (r.hole _ ha').2.1 (r.hole _ he').2.1 (by omega : 0 < K a)
      (by omega : 0 < K e) (by omega) (by omega) eq
  refine ⟨insertions M V \ S.image f,sdiff_subset.trans (filter_subset _ _),?_,?_⟩
  · have le := card_le_card sub
    have counts : S.card + (group H K u).card = H.card := by
      simpa [S,group] using card_filter_add_card_filter_not (s := H) (fun e => K e < u)
    rw [card_sdiff_of_subset sub,card_image_of_injOn inj]
    rw [card_image_of_injOn inj] at le
    omega
  intro v hv out big
  have mem : v ∈ S.image f := by
    by_contra miss
    exact out (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,big⟩,miss⟩)
  obtain ⟨e,he,rfl⟩ := mem_image.mp mem
  exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2,rfl⟩

theorem restricted (ht : Threshold t) (hu : u ≤ 149)
    (ha : a ∈ group H K t) (maximal : a = largest H K t)
    (reach : (u-1)*a < M) :
    ∃ B : Finset ℕ, B.card+H.card = (insertions M V).card+(group H K u).card ∧
      ∑ F ∈ trials M a (width M a t), weight (K a*a) F ≤ (B.card : ℝ) := by
  obtain ⟨mem,tk⟩ := mem_filter.mp ha
  obtain ⟨ap,am,hole⟩ := r.hole _ mem
  have b := r.bound _ mem
  obtain ⟨hk,ab,_⟩ := preliminary_bounds b
  obtain ⟨B,sub,num,out⟩ := r.blockers u
  refine ⟨B,num,third_cost M a _ V B _ r.input (r.hole _ mem) hk (by omega) sub
    (fun _ h => (trial_mem h).1) ?_ ?_ (fun w hw => r.center mem (sub hw))⟩
  · intro F h
    obtain ⟨hf,lt,_⟩ := trial_mem h
    have af := (mem_Ico.mp (mem_filter.mp hf).1).1
    have hr : 3*(↑(F-a) : ℝ) < ↑(M-a) := by
      rw [Nat.cast_sub af]
      linarith [(width_bounds (t := t) ab).2]
    exact_mod_cast hr
  intro v hv free F h p hp x hx xf
  obtain ⟨hf,_,cp⟩ := trial_mem h
  have af := (mem_Ico.mp (mem_filter.mp hf).1).1
  have kp : (0 : ℝ) < K a := by exact_mod_cast (show 0 < K a by omega)
  have xp : 0 ≤ x := le_trans (by positivity) hx
  by_cases small : v < M
  · exact retained_good ap am af hp (r.input.valid.1 v hv) small
      (fun d => by
        have := r.center mem hv d
        have := Nat.mul_le_mul_right (M-a) hk
        omega) xp xf
  obtain ⟨e,he,lu,rfl⟩ := out _ hv free (by omega)
  have be := r.bound _ he
  have hl := (preliminary_bounds be).1
  have ea : t = 2 → e ≤ a := by
    intro two
    rw [maximal]
    exact le_largest (mem_filter.mpr ⟨he,by omega⟩)
  apply partner_window ap (r.hole _ he).1 ab be
    ((Nat.mul_le_mul_right _ (by omega : K e ≤ u-1)).trans_lt reach) af
    (trial_window b tk ht ea h) (cp _ hl (by omega)) hp xp xf
  intro dvd
  have vc : (K a : ℝ)*↑(M-a) ≤ ↑(K e*(M-e)) := by exact_mod_cast r.center mem hv dvd
  have := (div_le_iff₀ kp).mp hx
  nlinarith only [mul_le_mul_of_nonneg_right vc xp,
    mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) (M-a))]

theorem chain {i : ℕ} (num : H.card+i+1 = (insertions M V).card)
    (small : 10000000*((i : ℝ)+1+E/2) < 24*M)
    (many : M < 128*(insertions M V).card) :
    Chain M (i+1+E/2) (fun t => (group H K t).card) (fun t => largest H K t) := by
  have en := r.nonneg
  have pos := r.input.size
  have mp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  refine ⟨by positivity,small,?_,?_,?_,?_,?_⟩
  · have all : group H K 2 = H :=
      filter_true_of_mem (fun x hx => (preliminary_bounds (r.bound _ hx)).1)
    rw [all]
    have n : (M : ℝ) < 128*((H.card : ℝ)+i+1) := by exact_mod_cast (show M < 128*(H.card+i+1) by omega)
    linarith
  · intro t _
    have sub : group H K t ⊆ Icc 1 (largest H K t) := by
      intro a ha
      exact mem_Icc.mpr ⟨(r.hole _ (mem_filter.mp ha).1).1, le_largest ha⟩
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    exact_mod_cast (show (group H K t).card ≤ largest H K t by omega)
  · rcases largest_cases H K 2 with empty | ha
    · simpa [empty] using mp
    have := (preliminary_bounds (r.bound _ (mem_filter.mp ha).1)).2.1
    exact_mod_cast (show 2*largest H K 2 < M by omega)
  · intro t ht
    rcases largest_cases H K t with empty | ha
    · simpa [empty] using mp
    obtain ⟨mem,tk⟩ := mem_filter.mp ha
    rcases r.bound _ mem with ⟨eq,_⟩ | ⟨_,b⟩
    · omega
    rw [mul_assoc] at b
    have := Nat.mul_le_mul_right (largest H K t) tk
    exact_mod_cast (show 25*t*largest H K t < 14*M by rw [mul_assoc]; omega)
  · intro t u ht hu lim reach
    rcases largest_cases H K t with empty | ha
    · apply (min_le_left _ _).trans
      rw [empty,Nat.cast_zero,mul_zero]
      positivity
    have reach' : (u-1)*largest H K t < M := by
      have h : (↑(u-1) : ℝ)*largest H K t < M := by
        rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
        exact reach
      exact_mod_cast h
    obtain ⟨B,count,up⟩ := r.restricted ht lim ha rfl reach'
    obtain ⟨mem,tk⟩ := mem_filter.mp ha
    have low := weighted_trials (r.hole _ mem).1 (r.bound _ mem) ht tk en (r.units _ mem)
    have eq : (B.card : ℝ) = (group H K u).card + (i : ℝ)+1 := by
      exact_mod_cast (show B.card = (group H K u).card + i+1 by omega)
    rw [eq] at up
    linarith only [low.trans up,en,Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) (group H K u).card]

end RegularRows

theorem dense_of_sieve (sieve : SieveEstimate) :
    LocalGoal → DenseGoal := by
  classical
  intro localGoal M V h big many
  obtain ⟨E,en,exc⟩ := sieve M big
  let D := (holes M V).image (M-·)
  have spec (a : ℕ) (ha : a ∈ D) : Hole M V a := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    obtain ⟨hq,hv⟩ := mem_filter.mp hq
    rw [mem_Ico] at hq
    exact ⟨by omega,by omega,by rwa [Nat.sub_sub_self hq.2.le]⟩
  have card : D.card = (holes M V).card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have := (mem_Ico.mp (mem_filter.mp ha).1).2
    have := (mem_Ico.mp (mem_filter.mp hb).1).2
    change M-a = M-b at he
    omega
  let P (a : ℕ) := Eligible (M-a) ∧ UnitEstimate M a E
  let H := D.filter P
  let I := D.filter fun a => ¬ P a
  have num : H.card+I.card+1 = (insertions M V).card := by
    unfold H I
    rw [card_filter_add_card_filter_not,card]
    exact shifted_holes V h.valid.1 h.valid.2.1 (by have := h.size; omega)
  have sm := exc I (by
    intro a ha
    obtain ⟨hd,neg⟩ := mem_filter.mp ha
    exact ⟨(spec a hd).1,(spec a hd).2.1,neg⟩)
  have holesH (a : ℕ) (ha : a ∈ H) := spec a (mem_filter.mp ha).1
  have choice (a : ℕ) (ha : a ∈ H) :=
    localGoal M V h a (holesH a ha) (mem_filter.mp ha).2.1
  unfold Preliminary at choice
  choose! K hk hm hv b least using choice
  have rows : RegularRows M V H K E :=
    ⟨h,en,holesH,fun _ ha => (mem_filter.mp ha).2.2,b,
      fun a ha => mem_filter.mpr ⟨hv a ha,hm a ha⟩,least⟩
  exact ⟨_,_,_,rows.chain num sm many⟩

end Spectrum.Work3
