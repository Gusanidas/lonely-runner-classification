module

public import HalfPeriod
public import Spectrum.Contracts
public import Reduction.SumBound

@[expose] public section

namespace Spectrum.Work29.Dense
open Reduction Finset

/-- Length of the intersection of two closed real intervals. -/
noncomputable def clip (l r u v : ℝ) : ℝ := max 0 (min v r - max u l)

private theorem clip_nonneg (l r u v : ℝ) : 0 ≤ clip l r u v := le_max_left _ _

private theorem clip_le_len {l r u v : ℝ} (h : u ≤ v) :
    clip l r u v ≤ v-u :=
  max_le (sub_nonneg.mpr h) (sub_le_sub (min_le_left _ _) (le_max_left _ _))

private theorem clip_le_left (l r u v : ℝ) : clip l r u v ≤ max 0 (r-u) :=
  max_le_max_left _ (sub_le_sub (min_le_right _ _) (le_max_left _ _))

private theorem clip_le_right (l r u v : ℝ) : clip l r u v ≤ max 0 (v-l) :=
  max_le_max_left _ (sub_le_sub (min_le_left _ _) (le_max_right _ _))

private theorem clip_le_span {l r u v : ℝ} (h : l ≤ r) :
    clip l r u v ≤ r-l :=
  max_le (sub_nonneg.mpr h) (sub_le_sub (min_le_right _ _) (le_max_right _ _))

private theorem clip_zero_of_right (l r u v : ℝ) (h : r ≤ u) : clip l r u v = 0 :=
  le_antisymm ((clip_le_left l r u v).trans_eq (max_eq_left (sub_nonpos.mpr h)))
    (clip_nonneg ..)

private theorem clip_zero_of_left (l r u v : ℝ) (h : v ≤ l) : clip l r u v = 0 :=
  le_antisymm ((clip_le_right l r u v).trans_eq (max_eq_left (sub_nonpos.mpr h)))
    (clip_nonneg ..)

private noncomputable def ramp (w t : ℝ) := min w (max 0 t)

private theorem clip_hinge {l r u v : ℝ} (lr : l ≤ r) (uv : u ≤ v) :
    clip l r u v = ramp (v-u) (r-u) - ramp (v-u) (l-u) := by
  unfold clip ramp
  simp only [min_def,max_def]
  split_ifs <;> linarith

private theorem clip_split {l r u v w : ℝ} (lr : l ≤ r) (uv : u ≤ v) (vw : v ≤ w) :
    clip l r u w = clip l r u v + clip l r v w := by
  rw [clip_hinge lr (uv.trans vw),clip_hinge lr uv,clip_hinge lr vw]
  have aux (x : ℝ) : ramp (w-u) (x-u) = ramp (v-u) (x-u)+ramp (w-v) (x-v) := by
    unfold ramp
    simp only [min_def,max_def]
    split_ifs <;> linarith
  rw [aux r,aux l]
  ring

private theorem ramp_sum {x w : ℝ} (xp : 0 ≤ x) (hw : 0 ≤ w) (w1 : w ≤ 1)
    (n : ℕ) (large : ⌊x⌋₊+1 ≤ n) :
    ∑ j ∈ range n, ramp w (x-j) = (⌊x⌋₊ : ℝ)*w + min w (x-⌊x⌋₊) := by
  let m := ⌊x⌋₊
  have ml : (m : ℝ) ≤ x := Nat.floor_le xp
  have mu : x < (m : ℝ)+1 := Nat.lt_floor_add_one x
  rw [← sum_range_add_sum_Ico _ large,sum_range_succ]
  have first : ∑ j ∈ range m, ramp w (x-j) = (m : ℝ)*w := by
    have eq : ∑ _j ∈ range m, w = (m : ℝ)*w := by rw [sum_const,card_range,nsmul_eq_mul]
    rw [← eq]
    apply sum_congr rfl
    intro j hj
    have hi : (j : ℝ)+1 ≤ m := by exact_mod_cast (show j+1 ≤ m from mem_range.mp hj)
    unfold ramp
    rw [max_eq_right (by linarith),min_eq_left (by linarith)]
  have tail : ∑ j ∈ Ico (m+1) n, ramp w (x-j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hi : (m : ℝ)+1 ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    unfold ramp
    rw [max_eq_left (by linarith),min_eq_right hw]
  rw [first,tail,add_zero]
  change (m : ℝ)*w + ramp w (x-m) = _
  unfold ramp
  rw [max_eq_right (sub_nonneg.mpr ml)]

private theorem discrepancy {w s : ℝ} (hw : 0 ≤ w) (w1 : w ≤ 1) (hs : 0 ≤ s) (s1 : s ≤ 1) :
    0 ≤ min w s-w*s ∧ min w s-w*s ≤ w*(1-w) := by
  rcases le_total w s with h | h
  · rw [min_eq_left h]
    constructor <;> nlinarith [mul_nonneg hw (sub_nonneg.mpr s1),mul_le_mul_of_nonneg_left h hw]
  · rw [min_eq_right h]
    constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.mpr w1),
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr w1)]

/-- Periodic bands of width at most one have a one-period discrepancy. -/
private theorem periodic_clip {l r s w : ℝ} (lr : l ≤ r) (sl : s ≤ l)
    (hw : 0 ≤ w) (w1 : w ≤ 1) (n : ℕ) :
    ∑ j ∈ range n, clip l r (s+j) (s+j+w) ≤ w*(r-l)+w*(1-w) := by
  let N := max n (max ⌊l-s⌋₊ ⌊r-s⌋₊+1)
  have incl := range_mono (le_max_left n (max ⌊l-s⌋₊ ⌊r-s⌋₊+1))
  apply (sum_le_sum_of_subset_of_nonneg incl (fun j _ _ => clip_nonneg ..)).trans
  have clip_eq (j : ℕ) : clip l r (s+j) (s+j+w) =
      ramp w ((r-s)-j) - ramp w ((l-s)-j) := by
    rw [clip_hinge lr (le_add_of_nonneg_right hw)]
    congr 2 <;> ring
  simp_rw [clip_eq]
  rw [sum_sub_distrib,ramp_sum (by linarith : 0 ≤ r-s) hw w1 N (by
    have := le_max_right n (max ⌊l-s⌋₊ ⌊r-s⌋₊+1)
    have := le_max_right ⌊l-s⌋₊ ⌊r-s⌋₊
    omega),ramp_sum (by linarith : 0 ≤ l-s) hw w1 N (by
    have := le_max_right n (max ⌊l-s⌋₊ ⌊r-s⌋₊+1)
    have := le_max_left ⌊l-s⌋₊ ⌊r-s⌋₊
    omega)]
  have frac t (ht : 0 ≤ t-s) : 0 ≤ t-s-⌊t-s⌋₊ ∧ t-s-⌊t-s⌋₊ ≤ 1 := by
    exact ⟨by linarith [Nat.floor_le ht],by linarith [Nat.lt_floor_add_one (t-s)]⟩
  have dl := discrepancy hw w1 (frac l (by linarith)).1 (frac l (by linarith)).2
  have dr := discrepancy hw w1 (frac r (by linarith)).1 (frac r (by linarith)).2
  nlinarith only [dl.1,dr.2]

private theorem shifted_periodic {l r s w : ℝ} (lr : l ≤ r) (sl : s ≤ l)
    (hw : 0 ≤ w) (w1 : w ≤ 1) (n : ℕ) :
    ∑ j ∈ range n, clip l r (s+(j+1 : ℝ)) (s+(j+1 : ℝ)+w) ≤ w*(r-l)+w*(1-w) := by
  have bound := periodic_clip lr sl hw w1 (n+1)
  rw [sum_range_succ'] at bound
  push_cast at bound
  simp only [add_zero] at bound
  linarith only [bound,clip_nonneg l r s (s+w)]

/-- Clip the positive integer centers to the normalized half-period. -/
noncomputable def annular (y a : ℝ) (j : ℕ) :=
  clip (y/2) y ((j+1 : ℝ)-a) ((j+1 : ℝ)+a)

private theorem annular_nonneg (y a : ℝ) (j : ℕ) : 0 ≤ annular y a j := clip_nonneg ..

private theorem annular_tail {y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (a1 : 2*a ≤ 1) (n : ℕ) :
    ∑ j ∈ range n, annular y a j ≤ a*y+2*a := by
  have h := shifted_periodic (show y/2 ≤ y by linarith) (show -a ≤ y/2 by linarith)
    (show 0 ≤ 2*a by positivity) a1 n
  have eq (j : ℕ) : annular y a j = clip (y/2) y (-a+(j+1 : ℝ)) (-a+(j+1 : ℝ)+2*a) := by
    unfold annular
    congr 1 <;> ring
  simp_rw [eq]
  nlinarith only [h,sq_nonneg a]

private theorem truncate {y a : ℝ} {n m : ℕ} (hm : y ≤ (m : ℝ)+1-a) :
    ∑ j ∈ range n, annular y a j ≤ ∑ j ∈ range m, annular y a j := by
  rcases le_total n m with nm | mn
  · exact sum_le_sum_of_subset_of_nonneg (range_mono nm) (fun j _ _ => annular_nonneg y a j)
  · rw [← sum_range_add_sum_Ico _ mn]
    have tail : ∑ j ∈ Ico m n, annular y a j = 0 := by
      apply sum_eq_zero
      intro j hj
      have le : (m : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
      exact clip_zero_of_right _ _ _ _ (by linarith)
    rw [tail,add_zero]

theorem odd_annulus {y a g : ℝ} (hy : 0 < y) (ha : 0 < a) (a1 : a ≤ 1/3)
    (hg : 3 ≤ g) (half : 1/2 ≤ g*a) (n : ℕ) :
    (g+1)/2*(∑ j ∈ range n, annular y a j) ≤ 8/7*(g*a)*y := by
  apply LowSpectrum.odd_overlap hg ha a1 half hy
  · intro top
    have h := truncate (y := y) (a := a) (n := n) (m := 1) (by push_cast; linarith)
    simp only [sum_range_one] at h
    have hlen := clip_le_len (l := y/2) (r := y) (show 1-a ≤ 1+a by linarith)
    have hl := clip_le_left (y/2) y (1-a) (1+a)
    unfold annular at h
    simp only [Nat.cast_zero,zero_add] at h
    apply h.trans
    rw [show y-(1-a) = y-1+a by ring] at hl
    rw [max_min_distrib_left]
    exact le_min (hlen.trans (by rw [show 1+a-(1-a) = 2*a by ring]; exact le_max_right _ _)) hl
  · intro low high
    have h := truncate (y := y) (a := a) (n := n) (m := 2) (by push_cast; linarith)
    simp only [sum_range_succ,sum_range_zero,zero_add,annular] at h
    norm_num at h
    have h1 := clip_le_right (y/2) y (1-a) (1+a)
    have h2 := clip_le_left (y/2) y (2-a) (2+a)
    rw [max_eq_right (by linarith)] at h1 h2
    simp only [annular]
    linarith only [h,h1,h2]
  · intro low high
    have h := truncate (y := y) (a := a) (n := n) (m := 2) (by push_cast; linarith)
    simp only [sum_range_succ,sum_range_zero,zero_add,annular] at h
    norm_num at h
    have h1 := (clip_le_right (y/2) y (1-a) (1+a)).trans
      (max_le (by linarith) (by linarith) : max 0 (1+a-y/2) ≤ a/2)
    have h2 := clip_le_len (l := y/2) (r := y) (show 2-a ≤ 2+a by linarith)
    simp only [annular]
    linarith only [h,h1,h2]
  · intro low high
    have h := truncate (y := y) (a := a) (n := n) (m := 3) (by push_cast; linarith)
    simp only [sum_range_succ,sum_range_zero,zero_add,annular] at h
    norm_num at h
    have h1 := clip_zero_of_left (y/2) y (1-a) (1+a) (by linarith)
    have h2 := clip_le_len (l := y/2) (r := y) (show 2-a ≤ 2+a by linarith)
    have h3 := clip_le_len (l := y/2) (r := y) (show 3-a ≤ 3+a by linarith)
    simp only [annular]
    linarith only [h,h1,h2,h3]
  · intro low high
    have h := truncate (y := y) (a := a) (n := n) (m := 4) (by push_cast; linarith)
    simp only [sum_range_succ,sum_range_zero,zero_add,annular] at h
    norm_num at h
    have h1 := clip_zero_of_left (y/2) y (1-a) (1+a) (by linarith)
    have h2 := (clip_le_right (y/2) y (2-a) (2+a)).trans
      (max_le (by linarith) (by linarith) : max 0 (2+a-y/2) ≤ 3*a/2)
    have h3 := clip_le_len (l := y/2) (r := y) (show 3-a ≤ 3+a by linarith)
    have h4 := (clip_le_left (y/2) y (4-a) (4+a)).trans
      (max_le (by linarith) (by linarith) : max 0 (y-(4-a)) ≤ a)
    simp only [annular]
    linarith only [h,h1,h2,h3,h4]
  · exact fun _ => annular_tail hy.le ha.le (by linarith) n

private noncomputable def overlap (y b : ℝ) (j : ℕ) :=
  clip (y/2) y ((j+2 : ℝ)-b) ((j+1 : ℝ)+b)

private theorem unit_pieces {y b : ℝ} (hy : 0 ≤ y) (hb : 1/2 ≤ b) (n : ℕ) :
    ∑ j ∈ range n, annular y b j ≤ y/2 + ∑ j ∈ range n, overlap y b j := by
  have eq (j : ℕ) :
      annular y b j = clip (y/2) y (-b+(j+1 : ℝ)) (-b+(j+1 : ℝ)+1) + overlap y b j := by
    unfold annular overlap
    convert clip_split (l := y/2) (r := y) (u := (j+1 : ℝ)-b)
      (v := (j+2 : ℝ)-b) (w := (j+1 : ℝ)+b)
      (by linarith) (by linarith) (by linarith) using 3 <;> ring
  simp_rw [eq]
  rw [sum_add_distrib]
  have h := shifted_periodic (show y/2 ≤ y by linarith) (show -b ≤ y/2 by linarith)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) n
  linarith only [h]

private theorem overlap_truncate {y b : ℝ} {n m : ℕ} (hm : y ≤ (m : ℝ)+2-b) :
    ∑ j ∈ range n, overlap y b j ≤ ∑ j ∈ range m, overlap y b j := by
  rcases le_total n m with nm | mn
  · exact sum_le_sum_of_subset_of_nonneg (range_mono nm) (fun j _ _ => clip_nonneg ..)
  · rw [← sum_range_add_sum_Ico _ mn]
    have tail : ∑ j ∈ Ico m n, overlap y b j = 0 := by
      apply sum_eq_zero
      intro j hj
      have le : (m : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
      exact clip_zero_of_right _ _ _ _ (by linarith)
    rw [tail,add_zero]

theorem unit_annulus {y b : ℝ} (hy : 0 < y) (hb : 1/2 ≤ b) (b1 : b ≤ 1) (n : ℕ) :
    ∑ j ∈ range n, annular y b j ≤ 8/7*b*y := by
  have pieces := unit_pieces hy.le hb n
  have unit_overlap_width (j : ℕ) :
      overlap y b j ≤ min (2*b-1) (max 0 (y-((j+2 : ℝ)-b))) := by
    unfold overlap
    exact le_min ((clip_le_len (by linarith)).trans_eq (by ring)) (clip_le_left ..)
  apply LowSpectrum.unit_overlap hb b1 hy
  · intro high
    have h := overlap_truncate (y := y) (b := b) (n := n) (m := 0) (by push_cast; linarith)
    simp only [sum_range_zero] at h
    linarith only [pieces,h]
  · intro low high
    have h := overlap_truncate (y := y) (b := b) (n := n) (m := 1) (by push_cast; linarith)
    simp only [sum_range_one] at h
    have tmp := unit_overlap_width 0
    simp only [Nat.cast_zero,zero_add] at tmp
    rw [max_eq_right (by linarith),show y-(2-b) = y-1-(1-b) by ring] at tmp
    linarith only [pieces,h,tmp]
  · intro low high
    apply le_min
    · have h := truncate (y := y) (a := b) (n := n) (m := 3) (by push_cast; linarith)
      simp only [sum_range_succ,sum_range_zero,zero_add,annular] at h
      norm_num at h
      have h3 := clip_le_left (y/2) y (3-b) (3+b)
      rw [max_eq_right (by linarith)] at h3
      have h1 := clip_le_right (y/2) y (1-b) (1+b)
      rcases le_total 0 (1+b-y/2) with hpos | hneg
      · rw [max_eq_right hpos] at h1
        have h2 := clip_le_span (u := 2-b) (v := 2+b) (show y/2 ≤ y by linarith)
        simp only [annular]
        linarith only [h,h1,h2,h3]
      · rw [max_eq_left hneg] at h1
        have h2 := clip_le_len (l := y/2) (r := y) (show 2-b ≤ 2+b by linarith)
        simp only [annular]
        linarith only [h,h1,h2,h3,b1]
    · have h := overlap_truncate (y := y) (b := b) (n := n) (m := 2) (by push_cast; linarith)
      simp only [sum_range_succ,sum_range_zero,zero_add] at h
      have h1 := (unit_overlap_width 0).trans (min_le_left _ _)
      have h2 := unit_overlap_width 1
      norm_num only [Nat.cast_one,show (1:ℝ)+2 = 3 by norm_num] at h2
      rw [max_eq_right (by linarith),show y-(3-b) = y-2-(1-b) by ring] at h2
      linarith only [h,pieces,h1,h2]
  · intro large
    have h := shifted_periodic (show y/2 ≤ y by linarith) (show 1-b ≤ y/2 by linarith)
      (show 0 ≤ 2*b-1 by linarith) (show 2*b-1 ≤ 1 by linarith) n
    have eq (j : ℕ) : overlap y b j =
        clip (y/2) y ((1-b)+(j+1 : ℝ)) ((1-b)+(j+1 : ℝ)+(2*b-1)) := by
      unfold overlap
      congr 1 <;> ring
    simp_rw [eq] at pieces
    nlinarith only [h,pieces]

theorem annular_cost {y b : ℝ} (hy : 0 < y) (hb : 1/2 ≤ b) (b1 : b ≤ 1)
    {g : ℕ} (gp : 0 < g) (n : ℕ) :
    (↑((g+1)/2 : ℕ) : ℝ) * (∑ j ∈ range n, annular y (b/g) j) ≤ 8/7*b*y := by
  by_cases one : g = 1
  · subst g
    simpa using unit_annulus hy hb b1 n
  let a : ℝ := b/g
  have ap : 0 < a := by unfold a; positivity
  have gg : (g : ℝ)*a = b := by unfold a; field_simp
  have sumPos : 0 ≤ ∑ j ∈ range n, annular y a j := sum_nonneg fun j _ => annular_nonneg y a j
  by_cases even : g%2 = 0
  · have fact : (↑((g+1)/2 : ℕ) : ℝ) ≤ g/2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show ((g+1)/2)*2 ≤ g by omega)
    have bound : ∑ j ∈ range n, annular y a j ≤ 2*a*y := by
      have le := sum_window_le (δ := 1) (ρ := a) (C := y) (by norm_num) ap.le hy.le n
      simp only [mul_one,div_one] at le
      apply le_trans _ le
      apply sum_le_sum
      intro j _
      unfold annular clip
      exact max_le_max_left _ (sub_le_sub_left
        (max_le_max_left _ (show (0 : ℝ) ≤ y/2 by positivity)) _)
    calc
      _ ≤ (g : ℝ)/2*(2*a*y) := mul_le_mul fact bound sumPos (by positivity)
      _ = b*y := by rw [← gg]; ring
      _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ b by linarith) hy.le]
  · have g3 : (3 : ℝ) ≤ g := by exact_mod_cast (show 3 ≤ g by omega)
    have ap' : a ≤ 1/3 := by unfold a; rw [div_le_iff₀ (by positivity)]; linarith
    have fact : (↑((g+1)/2 : ℕ) : ℝ) ≤ (g+1)/2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show ((g+1)/2)*2 ≤ g+1 by omega)
    change _ * (∑ j ∈ range n, annular y a j) ≤ _
    have h := (mul_le_mul_of_nonneg_right fact sumPos).trans
      (odd_annulus hy ap ap' g3 (gg ▸ hb) n)
    rwa [gg] at h

end Spectrum.Work29.Dense
