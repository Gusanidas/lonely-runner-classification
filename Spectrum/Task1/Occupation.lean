module

public import Spectrum.Task1.Geometry

@[expose] public section

/-! Multiply the clipped sum by y. Its summands become linear combinations
of positive parts of affine functions, including at y = 0. -/
namespace Spectrum.Work1
open Finset

variable {p : Profile} {b : Box} {g Y j s : ℕ} {l r y η : ℚ}

def cuts (p : Profile) (g Y : ℕ) : Finset ℚ :=
  insert 0 (insert (Y : ℚ) (p.edges.biUnion fun s => (Icc 1 (2*Y+1)).biUnion
    fun j => ({((j : ℚ)+p.b₀/g)/coord s, ((j : ℚ)-p.b₀/g)/coord s} : Finset ℚ)))

theorem bracket {S : Finset ℚ} {x z : ℚ} (hx : x ∈ S) (hz : z ∈ S)
    (hl : x ≤ y) (hr : y ≤ z) :
    ∃ l ∈ S, ∃ r ∈ S, x ≤ l ∧ l ≤ y ∧ y ≤ r ∧ r ≤ z ∧
      ∀ t ∈ S, t ≤ l ∨ r ≤ t := by
  let A := S.filter (· ≤ y)
  let B := S.filter (y ≤ ·)
  have ha : x ∈ A := mem_filter.mpr ⟨hx, hl⟩
  have hb : z ∈ B := mem_filter.mpr ⟨hz, hr⟩
  have hA := mem_filter.mp (A.max'_mem ⟨x, ha⟩)
  have hB := mem_filter.mp (B.min'_mem ⟨z, hb⟩)
  refine ⟨_, hA.1, _, hB.1, A.le_max' x ha, hA.2, hB.2, B.min'_le z hb, ?_⟩
  intro t ht
  rcases le_total t y with h | h
  · exact Or.inl (A.le_max' t (mem_filter.mpr ⟨ht,h⟩))
  · exact Or.inr (B.min'_le t (mem_filter.mpr ⟨ht,h⟩))

private theorem hinge {s a : ℚ} (hs : 0 < s) (hl : l ≤ y) (hr : y ≤ r)
    (h : a/s ≤ l ∨ r ≤ a/s) :
    (r-l)*max 0 (s*y-a) = (r-y)*max 0 (s*l-a) + (y-l)*max 0 (s*r-a) := by
  rcases h with h | h
  · rw [div_le_iff₀ hs] at h
    have h1 := mul_le_mul_of_nonneg_left hl hs.le
    have h2 := mul_le_mul_of_nonneg_left hr hs.le
    rw [max_eq_right (by linarith : 0 ≤ s*y-a), max_eq_right (by linarith : 0 ≤ s*l-a),
      max_eq_right (by linarith : 0 ≤ s*r-a)]
    ring
  · rw [le_div_iff₀ hs] at h
    have h1 := mul_le_mul_of_nonneg_left hl hs.le
    have h2 := mul_le_mul_of_nonneg_left hr hs.le
    rw [max_eq_left (by linarith : s*y-a ≤ 0), max_eq_left (by linarith : s*l-a ≤ 0),
      max_eq_left (by linarith : s*r-a ≤ 0)]
    ring

theorem clipped_diff {a b c d : ℚ} (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) =
      (max 0 (b-c) - max 0 (b-d)) - (max 0 (a-c) - max 0 (a-d)) := by
  grind

theorem scaled_clip (hl : coord b.l ≤ coord b.h) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (_he : η ≤ 1/2) (hj : 1 ≤ j) :
    y*b.clip y η j =
      (max 0 (coord b.h*y-(j-η)) - max 0 (coord b.h*y-(j+η))) -
      (max 0 (coord b.l*y-(j-η)) - max 0 (coord b.l*y-(j+η))) := by
  have hj' : (1 : ℚ) ≤ j := by exact_mod_cast hj
  rcases hy.eq_or_lt with h | h
  · subst y
    simp only [zero_mul, mul_zero]
    grind
  rw [Box.clip, mul_max_of_nonneg _ _ hy, mul_zero, mul_sub, mul_min_of_nonneg _ _ hy,
    mul_max_of_nonneg _ _ hy, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne',
    mul_comm y (coord b.h), mul_comm y (coord b.l)]
  exact clipped_diff (mul_le_mul_of_nonneg_right hl hy) (by linarith)

private theorem clip_linear (hc : Checked p) (hb : b ∈ p.boxes)
    (hj : j ∈ Icc 1 (2*Y+1)) (hl0 : 0 ≤ l) (hl : l ≤ y) (hr : y ≤ r)
    (h : ∀ t ∈ cuts p g Y, t ≤ l ∨ r ≤ t) (he : p.b₀/g ≤ 1/2) :
    (r-l)*(y*b.clip y (p.b₀/g) j) =
    (r-y)*(l*b.clip l (p.b₀/g) j) + (y-l)*(r*b.clip r (p.b₀/g) j) := by
  have hη := div_nonneg (base_bounds hc).1.le (Nat.cast_nonneg (α := ℚ) g)
  have hle := (fit_bounds (box_fits hc hb)).2.1.le
  have hsc := fun {x} (hx : 0 ≤ x) => scaled_clip hle hx hη he (mem_Icc.mp hj).1
  rw [hsc (hl0.trans hl), hsc hl0, hsc ((hl0.trans hl).trans hr)]
  have hh (s : ℕ) (hs : s ∈ p.edges) (a : ℚ)
      (ha : a = j+p.b₀/g ∨ a = j-p.b₀/g) :=
    hinge (a := a) (by linarith [(edge_bounds hc hs).1] : 0 < coord s) hl hr
      (h _ (mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
        ⟨s,hs,mem_biUnion.mpr ⟨j,hj,by rcases ha with rfl | rfl <;> simp⟩⟩))))
  have hl' := (edge_mem hb).1
  have hh' := (edge_mem hb).2
  linear_combination hh _ hh' _ (Or.inr rfl) - hh _ hh' _ (Or.inl rfl)
    - hh _ hl' _ (Or.inr rfl) + hh _ hl' _ (Or.inl rfl)

private theorem tested (hb : Breakpoints p g Y)
    (hy : y ∈ cuts p g Y) (h0 : 0 ≤ y) (hY : y ≤ Y) :
    y * p.occupied g Y y ≤ y * p.cost := by
  rcases h0.eq_or_lt with rfl | hy0
  · simp
  apply mul_le_mul_of_nonneg_left _ hy0.le
  rcases hY.eq_or_lt with rfl | hyY
  · exact hb.2.2.2.1
  rw [cuts, mem_insert, mem_insert] at hy
  obtain ⟨s,hs,hjs⟩ := mem_biUnion.mp ((hy.resolve_left hy0.ne').resolve_left hyY.ne)
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hjs
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl | rfl
  · exact hb.2.2.2.2 s hs j hj _ (List.mem_cons_self ..) hy0 hyY
  · simp only [sub_eq_add_neg] at hy0 hyY ⊢
    exact hb.2.2.2.2 s hs j hj (-(p.b₀/g)) (by simp) hy0 hyY

theorem interpolate (hc : Checked p) (hb : Breakpoints p g Y)
    (he : p.b₀/g ≤ 1/2) (hy : 0 < y) (hyY : y ≤ Y) :
    p.occupied g Y y ≤ p.cost := by
  obtain ⟨l,hl,r,hr,hl0,hly,hyr,hrY,h⟩ := bracket
    (show (0 : ℚ) ∈ cuts p g Y by simp [cuts]) (by simp [cuts] : (Y : ℚ) ∈ cuts p g Y) hy.le hyY
  have hL := tested hb hl hl0 (hly.trans hyY)
  have hR := tested hb hr (hy.le.trans hyr) hrY
  rcases hly.eq_or_lt with rfl | hlt
  · exact le_of_mul_le_mul_left hL hy
  have eq : (r-l)*(y*p.occupied g Y y) =
      (r-y)*(l*p.occupied g Y l) + (y-l)*(r*p.occupied g Y r) := by
    have ho (x : ℚ) : p.occupied g Y x = boxes p (fun b => b.weight * b.lifts g *
        ∑ j ∈ Icc 1 (2*Y+1), b.clip x (p.b₀/g) j) := rfl
    simp only [ho]
    simp only [← boxes_mul, ← boxes_add]
    apply boxes_congr
    intro b hb'
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    linear_combination (b.weight * b.lifts g) * clip_linear hc hb' hj hl0 hly hyr h he
  apply le_of_mul_le_mul_left _ hy
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hlt.trans_le hyr))
  rw [eq]
  exact (add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hyr))
    (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hly))).trans_eq (by ring)

end Spectrum.Work1

/-! A bounded primitive of density minus occupation. Summation by parts
charges only positive jumps, even when several box edges coincide. -/
namespace Spectrum.Work1
open Finset

variable {p : Profile} {b : Box} {n g Y : ℕ} {t η y : ℚ}

def work (p : Profile) (g n : ℕ) (y : ℚ) : ℚ :=
  boxes p fun b => b.weight * b.lifts g * ∑ j ∈ Icc 1 n, b.clip y (p.b₀/g) j

def ramp (t η : ℚ) (j : ℕ) :=
  max 0 (t-(j-η)) - max 0 (t-(j+η))

def error (n : ℕ) (t η : ℚ) :=
  2*η*t - ∑ j ∈ Icc 1 n, ramp t η j

/-- Compare each occupied length to the ramps on the two adjacent unit periods. -/
private theorem ramp_bounds (h0 : 0 ≤ η) (he : η ≤ 1/2) (t : ℚ) (j : ℕ) :
    2*η*(max 0 (t-j) - max 0 (t-j-1)) ≤ ramp t η j ∧
    ramp t η j ≤ 2*η*(max 0 (t-j+1) - max 0 (t-j)) := by
  unfold ramp
  generalize (j : ℚ) = x
  constructor
  · by_cases h : t ≤ x
    · rw [max_eq_left (by linarith : t-x ≤ 0), max_eq_left (by linarith : t-x-1 ≤ 0)]
      simp only [sub_self, mul_zero, sub_nonneg]
      exact max_le_max le_rfl (by linarith)
    rw [max_eq_right (by linarith : 0 ≤ t-x), max_eq_right (by linarith : 0 ≤ t-(x-η))]
    rcases le_total t (x+η) with h' | h'
    · rw [max_eq_left (by linarith : t-(x+η) ≤ 0), max_eq_left (by linarith : t-x-1 ≤ 0)]
      nlinarith [mul_nonneg (show 0 ≤ 1-2*η by linarith) (show 0 ≤ t-x by linarith)]
    rw [max_eq_right (by linarith : 0 ≤ t-(x+η))]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right 0 (t-x-1)) h0]
  · by_cases h : x ≤ t
    · rw [max_eq_right (by linarith : 0 ≤ t-x+1), max_eq_right (by linarith : 0 ≤ t-x),
        max_eq_right (by linarith : 0 ≤ t-(x-η))]
      linarith [le_max_right 0 (t-(x+η))]
    rw [max_eq_left (by linarith : t-x ≤ 0), max_eq_left (by linarith : t-(x+η) ≤ 0)]
    rcases le_total t (x-η) with h' | h'
    · rw [max_eq_left (by linarith : t-(x-η) ≤ 0), sub_zero, sub_zero]
      exact mul_nonneg (by positivity) (le_max_left _ _)
    rw [max_eq_right (by linarith : 0 ≤ t-(x-η)), max_eq_right (by linarith : 0 ≤ t-x+1)]
    nlinarith [mul_nonneg (show 0 ≤ 1-2*η by linarith) (show 0 ≤ x-t by linarith)]

private theorem telescope (n : ℕ) (t c : ℚ) :
    (∑ j ∈ Icc 1 n, c*(max 0 (t-j+1) - max 0 (t-j))) =
      c*(max 0 t - max 0 (t-n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.cast_succ, show t-((n : ℚ)+1)+1 = t-n by ring]
    ring

theorem error_bounds (h0 : 0 ≤ η) (he : η ≤ 1/2) (ht : 0 ≤ t) (hn : t ≤ n) :
    0 ≤ error n t η ∧ error n t η ≤ 2*η := by
  unfold error
  constructor
  · apply sub_nonneg.mpr
    refine (sum_le_sum (s := Icc 1 n) (fun j _ => (ramp_bounds h0 he t j).2)).trans_eq ?_
    rw [telescope, max_eq_right ht, max_eq_left (sub_nonpos.mpr hn), sub_zero]
  · have h : 2*η*(max 0 (t-1) - max 0 (t-1-n)) ≤ ∑ j ∈ Icc 1 n, ramp t η j := by
      rw [← telescope]
      apply sum_le_sum
      intro j _
      rw [show t-1-j+1 = t-j by ring, show t-1-j = t-j-1 by ring]
      exact (ramp_bounds h0 he t j).1
    rw [max_eq_left (by linarith : t-1-n ≤ 0)] at h
    linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (t-1)) h0]

theorem jumps (p : Profile) (g : ℕ) (E : ℕ → ℚ) :
    boxes p (fun b => b.weight * b.lifts g * (E b.l - E b.h)) =
      ∑ s ∈ p.edges, E s * p.jump g s := by
  let f := fun (b : Box) (s : ℕ) => E s * (b.weight * b.lifts g *
    ((if b.l = s then 1 else 0) - (if b.h = s then 1 else 0)))
  calc
    _ = boxes p (fun b => ∑ s ∈ p.edges, f b s) := by
      apply boxes_congr
      intro b hb
      obtain ⟨hl,hh⟩ := edge_mem hb
      simp [f, mul_sub, mul_ite, sum_sub_distrib, hl, hh]
      ring
    _ = _ := by
      rw [boxes_sum]
      apply sum_congr rfl
      intro s _
      exact boxes_mul p (E s) _

theorem variation_bound (hc : Checked p) (hy : 0 < y) (hn : 2*y ≤ n)
    (he : p.b₀/g ≤ 1/2) :
    y*work p g n y ≤ 2*(p.b₀/g) * (y * p.area g + p.variation g) := by
  let η := p.b₀/g
  have hη : 0 ≤ η := div_nonneg (base_bounds hc).1.le (by positivity)
  let E := fun s => error n (coord s*y) η
  have hE (s : ℕ) (hs : s ∈ p.edges) : 0 ≤ E s ∧ E s ≤ 2*η := by
    obtain ⟨hl,hh⟩ := edge_bounds hc hs
    apply error_bounds hη he (by unfold coord; positivity)
    nlinarith
  have hj : ∑ s ∈ p.edges, E s * p.jump g s ≤ 2*η * p.variation g := by
    rw [Profile.variation, mul_sum]
    apply sum_le_sum
    intro s hs
    exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (hE s hs).1).trans
      (mul_le_mul_of_nonneg_right (hE s hs).2 (le_max_left _ _))
  rw [mul_add]
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl hj)
  rw [← jumps]
  have ha : p.area g = boxes p (fun b => b.weight * b.lifts g * b.length) := rfl
  rw [work, ha, ← boxes_mul, ← boxes_mul, ← boxes_mul, ← boxes_add]
  apply boxes_congr
  intro b hb
  have hl := (fit_bounds (box_fits hc hb)).2.1.le
  have eq : y * (∑ j ∈ Icc 1 n, b.clip y (p.b₀/g) j) =
      2*η * (y * b.length) + (E b.l-E b.h) := by
    rw [mul_sum]
    have hh : ∀ j ∈ Icc 1 n, y*b.clip y (p.b₀/g) j =
        ramp (coord b.h*y) η j - ramp (coord b.l*y) η j :=
      fun j hj => scaled_clip hl hy.le hη he (mem_Icc.mp hj).1
    rw [sum_congr rfl hh, sum_sub_distrib]
    unfold E error Box.length
    ring
  linear_combination b.weight * b.lifts g * eq

theorem finite_bound (hc : Checked p) (hb : Breakpoints p g Y) (hy : 0 < y)
    (he : p.b₀/g ≤ 1/2) :
    work p g (2*⌈y⌉₊+1) y ≤ p.cost := by
  rcases le_total y (Y : ℚ) with h | h
  · refine le_trans ?_ (interpolate hc hb he hy h)
    change work p g _ y ≤ work p g (2*Y+1) y
    apply boxes_mono
    intro b _
    apply mul_le_mul_of_nonneg_left _ (by unfold Box.weight; positivity)
    have hc' := Nat.ceil_le.mpr h
    apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
    exact fun _ _ _ => le_max_left _ _
  have hn : 2*y ≤ ((2*⌈y⌉₊+1 : ℕ) : ℚ) := by push_cast; linarith [Nat.le_ceil y]
  have hv : 0 ≤ p.variation g := sum_nonneg fun _ _ => le_max_left _ _
  have hY : (0 : ℚ) < Y := by exact_mod_cast hb.1
  apply le_of_mul_le_mul_left _ hy
  refine (variation_bound hc hy hn he).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.2.2.1 hy.le)
  rw [mul_left_comm y, mul_add y]
  apply mul_le_mul_of_nonneg_left _ (by have := (base_bounds hc).1; positivity)
  apply add_le_add le_rfl
  rw [← mul_div_assoc, le_div_iff₀ hY, mul_comm y]
  exact mul_le_mul_of_nonneg_left h hv

end Spectrum.Work1

/-! The large-gcd estimate on each positive arc. -/
namespace Spectrum.Work1
open Finset

variable {p : Profile} {b : Box} {g j i : ℕ} {u η y : ℚ}

def active (b : Box) (u : ℚ) : Prop := coord b.l < u ∧ u ≤ coord b.h
instance (b : Box) (u : ℚ) : Decidable (active b u) := by unfold active; infer_instance

def height (p : Profile) (g : ℕ) (u : ℚ) :=
  boxes p fun b => if active b u then b.weight * b.lifts g else 0

def column (p : Profile) (g : ℕ) (y : ℚ) (j : ℕ) :=
  boxes p fun b => b.weight * b.lifts g * b.clip y (p.b₀/g) j

theorem work_columns (p : Profile) (g n : ℕ) (y : ℚ) :
    work p g n y = ∑ j ∈ Icc 1 n, column p g y j := by
  simp only [work, mul_sum, boxes_sum, column]

theorem lifts_le (hf : Fits p b) (hg : 40 < g) :
    (b.lifts g : ℚ) ≤ g*(b.width+1/40) := by
  have hd := hf.2.2.2.1.trans_le hf.2.2.2.2.1
  have h : b.lifts g*b.d ≤ g*b.c+b.d :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have h' : (b.lifts g : ℚ)*b.d ≤ g*b.c+b.d := by exact_mod_cast h
  have hg' : (40 : ℚ) ≤ g := by exact_mod_cast hg.le
  unfold Box.width
  rw [mul_add, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hg' (Nat.cast_nonneg (α := ℚ) b.d)]

theorem height_bound (hc : Checked p) (hg : 40 < g) (u : ℚ) :
    80/39*u*height p g u ≤ 1001/1000*g := by
  by_cases he : ∃ b ∈ p.boxes, active b u
  · obtain ⟨b,hb,hu⟩ := he
    let S := p.edges.filter fun s => u ≤ coord s
    have hn : S.Nonempty := ⟨b.h, mem_filter.mpr ⟨(edge_mem hb).2, hu.2⟩⟩
    let s := S.min' hn
    have hs : s ∈ p.edges ∧ u ≤ coord s := mem_filter.mp (S.min'_mem hn)
    have h0 : 0 ≤ u := by linarith [(fit_bounds (box_fits hc hb)).1, hu.1]
    have hm : height p g u ≤ g * p.envelope s := by
      have eq : p.envelope s = boxes p (fun b => if b.l < s ∧ s ≤ b.h then
        b.weight * (b.width + 1/40) else 0) := rfl
      rw [height, eq, ← boxes_mul]
      apply boxes_mono
      intro c hc'
      have hf := box_fits hc hc'
      obtain ⟨-, -, -, hv, -, hw⟩ := fit_bounds hf
      split
      next ha =>
        have hl : c.l < s := by
          have := ha.1.trans_le hs.2
          unfold coord at this
          rw [div_lt_div_iff_of_pos_right (by norm_num)] at this
          exact_mod_cast this
        have hh : s ≤ c.h := S.min'_le _ (mem_filter.mpr ⟨(edge_mem hc').2,ha.2⟩)
        rw [ite_eq_left (And.intro hl hh), mul_left_comm]
        exact mul_le_mul_of_nonneg_left (lifts_le hf hg) hw.le
      next => split <;> positivity
    have hh : 0 ≤ height p g u := by
      refine le_trans (b := boxes p (fun _ => 0)) ?_ (boxes_mono ?_)
      · simp [boxes]
      · intro c _
        split
        · unfold Box.weight; positivity
        · exact le_rfl
    calc
      _ ≤ 80/39*coord s*(g*p.envelope s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (by norm_num)) hm hh
          (by unfold coord; positivity)
      _ = 80/39*coord s*p.envelope s*g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hc.2.2.2.2.2.2.2.2.2.1 s hs.1) (by positivity)
  · have hz : height p g u = boxes p (fun _ => 0) :=
      boxes_congr fun b hb => ite_eq_right (fun hu => he ⟨b,hb,hu⟩)
    rw [hz]
    simp [boxes]

/-- For j ≥ i, the envelope bounds one arc by cost/i. -/
theorem column_bound (hc : Checked p) (hg : 40 < g) (hy : 0 < y)
    (hij : i ≤ j) (hj : 1 ≤ j) :
    i * column p g y j ≤ p.cost := by
  let η := p.b₀/g
  have hη : 0 < η := div_pos (base_bounds hc).1 (by positivity)
  have he : η ≤ 1/40 := by
    rw [show η = p.b₀/g by rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(base_bounds hc).2, (show (40 : ℚ) ≤ g by exact_mod_cast hg.le)]
  have hj' : (1 : ℚ) ≤ j := by exact_mod_cast hj
  let l := (j-η)/y
  let r := (j+η)/y
  let E := insert l (insert r (p.edges.image coord))
  obtain ⟨G⟩ := grid_exists E
  have hl : l ∈ E := mem_insert_self ..
  have hr : r ∈ E := mem_insert_of_mem (mem_insert_self ..)
  have eq : column p g y j =
      ∑ u ∈ E, (if arc y η j u then G.d u else 0)*height p g u := by
    unfold height
    simp only [← boxes_mul, ← boxes_sum]
    apply boxes_congr
    intro b hb
    have hmem : ∀ s ∈ p.edges, coord s ∈ E := fun s hs =>
      mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hs))
    rw [← G.clip (b := b) (hmem _ (edge_mem hb).1) (hmem _ (edge_mem hb).2)
      (y := y) (η := η) (j := j) hl hr, mul_sum]
    apply sum_congr rfl
    intro u _
    unfold active
    split_ifs <;> grind
  have hlen : (∑ u ∈ E, if arc y η j u then G.d u else 0) = 2*η/y := by
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hy.le
    have hlr : l ≤ r := div_le_div_of_nonneg_right (by linarith) hy.le
    exact (G.length hl hr hl0).trans (by rw [max_eq_right (sub_nonneg.mpr hlr)]; unfold l r; ring)
  rw [eq, mul_sum]
  calc
    _ ≤ ∑ u ∈ E, (if arc y η j u then G.d u else 0) * (1001/1000*g*y/2) := by
      apply sum_le_sum
      intro u hu
      by_cases ha : arc y η j u
      · rw [ite_eq_left ha, mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (G.pos u hu)
        have hi : (i : ℚ) ≤ j := by exact_mod_cast hij
        have hx := (div_lt_iff₀ hy).mp ha.1
        have hu' : (i : ℚ)*39/40 ≤ u*y := by linarith
        by_cases hneg : height p g u ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by positivity)
        linarith [mul_le_mul_of_nonneg_right hu' (lt_of_not_ge hneg).le,
          mul_le_mul_of_nonneg_right (height_bound hc hg u) hy.le]
      · simp [ha]
    _ = _ := by
      rw [← sum_mul, hlen, Profile.cost]
      unfold η
      field_simp

theorem large_bound (hc : Checked p) (hg : 40 < g) (hy : 0 < y) (n : ℕ) :
    work p g n y ≤ p.cost := by
  let η := p.b₀/g
  let S := (Icc 1 n).filter fun j : ℕ => y-η ≤ j ∧ (j : ℚ) ≤ 187/100*y+η
  have eq : work p g n y = ∑ j ∈ S, column p g y j := by
    rw [work_columns]
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj h
    have hno : ¬(y-η ≤ j ∧ (j : ℚ) ≤ 187/100*y+η) := fun he => h (mem_filter.mpr ⟨hj,he⟩)
    refine Eq.trans (b := boxes p fun _ => 0) (boxes_congr ?_) (by simp [boxes])
    intro b hb
    obtain ⟨hl, -, hh, -⟩ := fit_bounds (box_fits hc hb)
    suffices hclip : b.clip y η j = 0 by rw [show p.b₀/g = η by rfl,hclip,mul_zero]
    apply max_eq_left
    rw [sub_nonpos]
    by_contra! hlt
    have h1 := (le_max_left _ _).trans_lt (hlt.trans_le (min_le_right _ _))
    have h2 := (le_max_right _ _).trans_lt (hlt.trans_le (min_le_left _ _))
    apply hno
    constructor
    · linarith [(lt_div_iff₀ hy).mp (hl.trans_lt h1)]
    · linarith [(div_lt_iff₀ hy).mp (h2.trans_le hh)]
  rw [eq]
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]; exact (cost_pos hc).le
  let i := S.min' h
  have hi : i ∈ S := S.min'_mem h
  have hi1 := (mem_Icc.mp (mem_filter.mp hi).1).1
  have he : η ≤ 1/40 := by
    unfold η
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(base_bounds hc).2, (show (40 : ℚ) ≤ g by exact_mod_cast hg.le)]
  have hcard : S.card ≤ i := by
    have hsub : S ⊆ Ico i (2*i) := by
      intro j hj
      apply mem_Ico.mpr
      refine ⟨S.min'_le _ hj, ?_⟩
      have hi' : (1 : ℚ) ≤ i := by exact_mod_cast hi1
      have hj' : (j : ℚ) < 2*i := by
        linarith [(mem_filter.mp hi).2.1, (mem_filter.mp hj).2.2]
      exact_mod_cast hj'
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < i by exact_mod_cast (show 0 < i by omega))
  rw [mul_sum]
  calc
    _ ≤ ∑ _j ∈ S, p.cost := sum_le_sum fun j hj => column_bound hc hg hy
      (S.min'_le _ hj) (mem_Icc.mp (mem_filter.mp hj).1).1
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (cost_pos hc).le

end Spectrum.Work1

/-! For a single insertion the gcd and the frequency are fixed across all boxes. -/
namespace Spectrum.Work1
open Finset

variable {p : Profile} {b : Box} {g q j : ℕ} {y η : ℚ}

def indices (q g : ℕ) (y : ℚ) :=
  (Icc 1 (2*⌈y⌉₊+1)).filter fun j => g ≠ 1 ∨ q%2 = 1 ∨ j%2 = 1

def charge (p : Profile) (q g : ℕ) (y : ℚ) (b : Box) :=
  b.weight * b.lifts g * ∑ j ∈ indices q g y, b.clip y (p.b₀/g) j

def endpoints (J : Finset ℕ) (y η : ℚ) : Finset ℚ :=
  J.biUnion fun j => {((j : ℚ)-η)/y, ((j : ℚ)+η)/y}

theorem endpoints_mem {J : Finset ℕ} (hj : j ∈ J) (y η : ℚ) :
    ((j : ℚ)-η)/y ∈ endpoints J y η ∧ ((j : ℚ)+η)/y ∈ endpoints J y η :=
  ⟨mem_biUnion.mpr ⟨j,hj,by simp⟩, mem_biUnion.mpr ⟨j,hj,by simp⟩⟩

theorem Grid.total {E : Finset ℚ} (G : Grid E) (hf : Fits p b)
    (hl : coord b.l ∈ E) (hh : coord b.h ∈ E) :
    (∑ u ∈ E, if active b u then G.d u else 0) = b.length := by
  have h := fit_bounds hf
  exact (G.length hl hh (by unfold coord; positivity)).trans (max_eq_right (sub_nonneg.mpr h.2.1.le))

theorem arc_card (hy : 0 < y) (hη : η ≤ 1) (hs : g = 1 ∨ η ≤ 1/2) (u : ℚ) :
    ((indices q g y).filter fun j => arc y η j u).card ≤ 1+q%2 := by
  let S := (indices q g y).filter fun j => arc y η j u
  have close (i) (hi : i ∈ S) (j) (hj : j ∈ S) : (i : ℚ) < j+2*η := by
    linarith [(div_lt_iff₀ hy).mp (mem_filter.mp hi).2.1,
      (le_div_iff₀ hy).mp (mem_filter.mp hj).2.2]
  by_cases he : q%2 = 0
  · rw [he,add_zero]
    apply card_le_one.mpr
    intro i hi j hj
    have h1 := close i hi j hj
    have h2 := close j hj i hi
    rcases hs with rfl | hs
    · have h3 := (mem_filter.mp (mem_filter.mp hi).1).2
      have h4 := (mem_filter.mp (mem_filter.mp hj).1).2
      have : i < j+2 := by exact_mod_cast (show (i : ℚ) < j+2 by linarith)
      have : j < i+2 := by exact_mod_cast (show (j : ℚ) < i+2 by linarith)
      omega
    · have : i < j+1 := by exact_mod_cast (show (i : ℚ) < j+1 by linarith)
      have : j < i+1 := by exact_mod_cast (show (j : ℚ) < i+1 by linarith)
      omega
  · rw [← card_range (1+q%2)]
    apply card_le_card_of_injOn (fun j => j%2)
    · intro i _
      rw [mem_coe,mem_range]; change i%2 < 1+q%2; omega
    · intro i hi j hj hij
      have h1 := close i hi j hj
      have h2 := close j hj i hi
      change i%2 = j%2 at hij
      have : i < j+2 := by exact_mod_cast (show (i : ℚ) < j+2 by linarith)
      have : j < i+2 := by exact_mod_cast (show (j : ℚ) < i+2 by linarith)
      omega

theorem disjoint_cost (hf : Fits p b) (hy : 0 < y) (hη : η ≤ 1) (hs : g = 1 ∨ η ≤ 1/2) :
    (∑ j ∈ indices q g y, b.clip y η j) ≤ (1+((q%2 : ℕ) : ℚ))*b.length := by
  let J := indices q g y
  let E := insert (coord b.l) (insert (coord b.h) (endpoints J y η))
  obtain ⟨G⟩ := grid_exists E
  have hl : coord b.l ∈ E := mem_insert_self ..
  have hh : coord b.h ∈ E := mem_insert_of_mem (mem_insert_self ..)
  have hclip (j) (hj : j ∈ J) : b.clip y η j =
      ∑ u ∈ E, if active b u ∧ arc y η j u then G.d u else 0 := by
    obtain ⟨h1,h2⟩ := endpoints_mem hj y η
    exact (G.clip hl hh (mem_insert_of_mem (mem_insert_of_mem h1))
      (mem_insert_of_mem (mem_insert_of_mem h2))).symm
  rw [sum_congr rfl hclip, sum_comm, ← G.total hf hl hh, mul_sum]
  apply sum_le_sum
  intro u hu
  by_cases h : active b u
  · simp only [h,true_and,ite_true, ← sum_filter, sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (G.pos _ hu)
    exact_mod_cast arc_card (q := q) hy hη hs u
  · simp [h]

/-- The cost of one speed over all boxes, with the parity factor. -/
theorem charge_le (hc : Checked p) (hg : 1 ≤ g) (hy : 0 < y) (q : ℕ) :
    boxes p (charge p q g y) ≤ p.cost*(1+((q%2 : ℕ) : ℚ)) := by
  have hε : (1 : ℚ) ≤ 1+((q%2 : ℕ) : ℚ) := by simp
  have hwork : boxes p (charge p q g y) ≤ work p g (2*⌈y⌉₊+1) y := by
    apply boxes_mono
    intro b _
    apply mul_le_mul_of_nonneg_left _ (by unfold Box.weight; positivity)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_left _ _)
  have hcost := le_mul_of_one_le_right (cost_pos hc).le hε
  by_cases hl : 40 < g
  · exact hwork.trans ((large_bound hc hl hy _).trans hcost)
  have he : p.b₀/g ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (base_bounds hc).2.trans (by exact_mod_cast hg)
  have area (hs : g = 1 ∨ p.b₀/g ≤ 1/2) (ha : p.area g ≤ p.cost) :
      boxes p (charge p q g y) ≤ p.cost*(1+((q%2 : ℕ) : ℚ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
    have harea : p.area g = boxes p (fun b => b.weight * b.lifts g * b.length) := rfl
    rw [harea, mul_comm (boxes p _), ← boxes_mul]
    apply boxes_mono
    intro b hb
    unfold charge
    rw [mul_left_comm (1+_)]
    exact mul_le_mul_of_nonneg_left (disjoint_cost (box_fits hc hb) hy he hs)
      (by unfold Box.weight; positivity)
  by_cases hsmall : g = 1 ∧ p.lo < 3
  · obtain ⟨rfl,hlo⟩ := hsmall
    apply area (Or.inl rfl)
    refine le_trans ?_ (hc.2.2.2.2.2.2.2.2.1 hlo)
    apply boxes_mono
    intro b hb
    have hf := box_fits hc hb
    have h1 := hf.2.2.2.1
    have h2 := hf.2.2.2.2.1
    have h3 : b.lifts 1 = 1 := by
      have hd := h1.trans_le h2
      rw [Box.lifts, one_mul]
      apply le_antisymm
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul hd]; omega
      · rw [Nat.le_div_iff_mul_le hd]; omega
    simp [h3]
  have hs : g ≠ 1 ∨ 3 ≤ p.lo := or_iff_not_imp_left.mpr fun h =>
    le_of_not_gt fun hlo => hsmall ⟨not_not.mp h,hlo⟩
  have hhalf : p.b₀/g ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rcases hs with h | h
    · have : (2 : ℚ) ≤ g := by exact_mod_cast (show 2 ≤ g by omega)
      linarith [(base_bounds hc).2]
    · have hb : p.b₀ ≤ 1/2 := by
        rw [Profile.b₀, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith [(show (1 : ℚ) ≤ g by exact_mod_cast hg)]
  rcases hc.2.2.2.2.2.2.2.2.2.2 g hg (by omega) hs with ha | ⟨Y,hY⟩
  · exact area (Or.inr hhalf) ha
  exact hwork.trans ((finite_bound hc hY hy hhalf).trans hcost)

end Spectrum.Work1
