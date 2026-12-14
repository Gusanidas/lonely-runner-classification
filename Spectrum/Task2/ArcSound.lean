module

public import Spectrum.Task2.Cumulative
public import Spectrum.Task2.Geometry

@[expose] public section

namespace Spectrum.Work2.Arc
open Finset

theorem scaled_box {b : Box} {n d r Y : ℕ} (hn : 0 < n) (hd : 0 < d) (sep : 2*r ≤ d)
    (hy : 100000*n ≤ Y*d) (lh : b.l < b.h) (hi : b.h ≤ 187000) :
    (∑ j ∈ Icc 1 (2*Y+1), b.clip (100000*(n:ℚ)/d) ((r:ℚ)/d) j) * (100000*n) ≤
      ((cumulative (b.h*n) d r - cumulative (b.l*n) d r : ℕ) : ℚ) := by
  have last (s : ℕ) (hs : s ≤ 187000) : (s*n+r)/d ≤ 2*Y+1 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.add_mul, Nat.mul_assoc, one_mul]
    have := Nat.mul_le_mul_right n hs
    omega
  rw [sum_mul, sum_congr rfl (fun j _ => scaled_piece hn hd lh j), sum_sub_distrib,
    ← Nat.cast_sum, ← Nat.cast_sum, ← cumulative_eq hd sep (last b.h hi),
    ← cumulative_eq hd sep (last b.l (lh.le.trans hi))]
  by_cases h : cumulative (b.l*n) d r ≤ cumulative (b.h*n) d r
  · rw [Nat.cast_sub h]
  exact le_trans (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h)) (by positivity)

theorem scaled_sum {n d r g Y : ℕ} (hn : 0 < n) (hd : 0 < d) (sep : 2*r ≤ d)
    (hy : 100000*n ≤ Y*d) (bs : List Box)
    (hb : ∀ b ∈ bs, b.l < b.h ∧ b.h ≤ 187000) :
    (bs.map fun b => b.weight * (b.lifts g : ℚ) *
      ∑ j ∈ Icc 1 (2*Y+1), b.clip (100000*(n:ℚ)/d) ((r:ℚ)/d) j).sum *
      (100000000000*n) ≤ (total n d r g bs : ℚ) := by
  induction bs with
  | nil => simp [total]
  | cons b bs ih =>
    have prop := hb b List.mem_cons_self
    have pieceBound := scaled_box hn hd sep hy prop.1 prop.2
    have mul := mul_le_mul_of_nonneg_left pieceBound
      (show (0:ℚ) ≤ b.w * (b.lifts g : ℚ) by positivity)
    rw [List.map_cons, List.sum_cons]
    change _ ≤ ((b.w * b.lifts g *
      (cumulative (b.h*n) d r - cumulative (b.l*n) d r) + total n d r g bs : ℕ) : ℚ)
    rw [add_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    refine add_le_add ?_ (ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)))
    apply le_trans _ mul
    unfold Box.weight
    exact le_of_eq (by ring)

theorem point_spec {p : Profile} (geom : Geometry p) {P Q g s n Y : ℕ}
    (hp : p.b₀ = (P:ℚ)/Q) (hq : 0 < Q) (hg : 1 ≤ g) (hs : 0 < s) (hn : 0 < n)
    (sep : 2*P ≤ Q*g) (hy : 100000*n ≤ Y*(s*(Q*g))) (h : atPoint p P Q g s n = true) :
    p.occupied g Y (100000*(n:ℚ)/(s*(Q*(g:ℚ)))) ≤ p.cost := by
  have ds : 2*(s*P) ≤ s*(Q*g) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left s sep
  have bound := scaled_sum (g := g) hn (by positivity) ds hy p.boxes (by
    intro b hb
    have f := geom.2.2.2.2.1 b hb
    exact ⟨f.2.1,f.2.2.1⟩)
  have eta : p.b₀ / (g:ℚ) = ((s*P : ℕ):ℚ) / ((s*(Q*g) : ℕ):ℚ) := by
    rw [hp, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    field_simp
  have hscl : p.occupied g Y (100000*(n:ℚ)/(s*(Q*(g:ℚ)))) * (100000000000*n) ≤
      (total n (s*(Q*g)) (s*P) g p.boxes : ℚ) := by
    unfold Profile.occupied
    simp only [eta, Nat.cast_mul] at bound ⊢
    exact bound
  rw [atPoint, Nat.ble_eq] at h
  have ht : 1000*(Q:ℚ)*total n (s*(Q*g)) (s*P) g p.boxes ≤
      1001*(P:ℚ)*100000000000*n := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < 100000000000*n by positivity)
  apply hscl.trans
  rw [Profile.cost, hp]
  field_simp
  linarith


theorem edge_spec {p : Profile} {P Q g Y s k j : ℕ}
    (h : atEdge p P Q g Y s k = true) (lo : 1 ≤ j) (hi : j ≤ k) :
    below p P Q g Y s (j*(Q*g)+P) = true ∧
    below p P Q g Y s (j*(Q*g)-P) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (_ && _ && atEdge p P Q g Y s k) = true at h
    simp only [Bool.and_eq_true] at h
    rcases hi.eq_or_lt with rfl | lt
    · exact h.1
    exact ih h.2 (by omega)

theorem below_spec {p : Profile} (geom : Geometry p) {P Q g s n Y : ℕ} {y : ℚ}
    (hp : p.b₀ = (P:ℚ)/Q) (hq : 0 < Q) (hg : 1 ≤ g) (hs : 0 < s)
    (sep : 2*P ≤ Q*g) (test : below p P Q g Y s n = true)
    (eq : y = 100000*(n:ℚ)/(s*(Q*(g:ℚ)))) (pos : 0 < y) (lt : y < Y) :
    p.occupied g Y y ≤ p.cost := by
  rw [eq] at pos lt ⊢
  have hn : 0 < n := by
    by_contra! h
    simp [show n = 0 by omega] at pos
  rw [div_lt_iff₀ (by positivity)] at lt
  have hy : 100000*n < Y*(s*(Q*g)) := by exact_mod_cast lt
  rw [below, Bool.or_eq_true, Nat.ble_eq] at test
  exact point_spec geom hp hq hg hs hn sep hy.le
    (test.resolve_left (by rw [mul_assoc, mul_comm (Q*g)]; exact hy.not_ge))

theorem endpoints_spec {p : Profile} (geom : Geometry p) {P Q g Y : ℕ}
    (hp : p.b₀ = (P:ℚ)/Q) (hq : 0 < Q) (hg : 1 ≤ g) (hy : 0 < Y)
    (sep : 2*P ≤ Q*g) (test : endpoints p P Q g Y = true) :
    p.occupied g Y Y ≤ p.cost ∧
    ∀ s ∈ p.edges, ∀ j ∈ Icc 1 (2*Y+1), ∀ δ ∈ [p.b₀/g,-(p.b₀/g)],
      let y := ((j:ℚ)+δ)/coord s
      0 < y → y < Y → p.occupied g Y y ≤ p.cost := by
  rw [endpoints, Bool.and_eq_true] at test
  constructor
  · have h := point_spec (Y := Y) geom hp hq hg (by decide : 0 < 100000)
      (by positivity : 0 < Y*(Q*g)) sep (by rw [mul_left_comm]) test.1
    have he : 100000*(((Y*(Q*g)) : ℕ) : ℚ)/(100000*(Q*(g:ℚ))) = Y := by
      rw [Nat.cast_mul, Nat.cast_mul]
      field_simp
    norm_num only [Nat.cast_ofNat] at h
    rwa [he] at h
  intro s hs j hj δ hδ y pos lt
  rw [Profile.edges, List.mem_toFinset] at hs
  have es := List.all_eq_true.mp test.2 s (List.mem_eraseDups.mpr hs)
  have hs0 : 0 < s := by
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨b,hb,h⟩ := hs
    have f := geom.2.2.2.2.1 b hb
    have := f.1
    have := f.2.1
    omega
  obtain ⟨lo,hi⟩ := mem_Icc.mp hj
  have signs := edge_spec es lo hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl
  · refine below_spec geom hp hq hg hs0 sep signs.1 ?_ pos lt
    unfold y coord
    rw [hp, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    field_simp
  have le : P ≤ j*(Q*g) := le_trans (by omega : P ≤ Q*g) (Nat.le_mul_of_pos_left _ lo)
  refine below_spec geom hp hq hg hs0 sep signs.2 ?_ pos lt
  unfold y coord
  rw [hp, Nat.cast_sub le, Nat.cast_mul, Nat.cast_mul]
  field_simp
  ring

theorem test_spec {p : Profile} (geom : Geometry p) {P Q g Y : ℕ}
    (hg : 1 ≤ g) (eligible : g ≠ 1 ∨ 3 ≤ p.lo) (t : test p P Q g Y = true) :
    p.area g ≤ p.cost ∨ ∃ y, Breakpoints p g y := by
  unfold test at t
  split at t
  · rw [decide_eq_true_eq] at t
    exact Or.inl (t.resolve_left (fun h => eligible.elim (· h.1) (h.2.not_ge ·)))
  rw [Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨hq,hp,sep,hi,tail⟩,pts⟩ := t
  exact Or.inr ⟨Y, by omega, hi, tail, endpoints_spec geom hp hq hg (by omega) sep pts⟩

theorem batch_spec {p : Profile} (geom : Geometry p) {P Q lo : ℕ} {ys : List ℕ}
    (t : batch p P Q lo ys = true) (g : ℕ) (hg : 1 ≤ g) (low : lo ≤ g) (hi : g ≤ 40)
    (eligible : g ≠ 1 ∨ 3 ≤ p.lo) : p.area g ≤ p.cost ∨ ∃ y, Breakpoints p g y := by
  induction ys generalizing lo with
  | nil =>
    simp only [batch, decide_eq_true_eq] at t
    omega
  | cons y ys ih =>
    rw [batch, Bool.and_eq_true] at t
    rcases low.eq_or_lt with rfl | lt
    · exact test_spec geom hg eligible t.1
    exact ih t.2 lt

theorem frequency {p : Profile} (geom : Geometry p) {P Q : ℕ} {ys : List ℕ}
    (t : batch p P Q 1 ys = true) : FrequencyChecks p :=
  fun g lo hi => batch_spec geom t g lo lo hi

end Spectrum.Work2.Arc
