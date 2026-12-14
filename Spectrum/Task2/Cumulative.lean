module

public import Spectrum.Task2.ArcTest
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Spectrum.Work2.Arc
open Finset

def piece (x d r j : ℕ) := min (2*r) (x+r-j*d)

/-- All positive arcs strictly preceding k are complete. The kth arc
may be clipped and all later arcs have zero intersection. -/
theorem cumulative_eq {x d r J : ℕ} (hd : 0 < d) (sep : 2*r ≤ d)
    (last : (x+r)/d ≤ J) :
    cumulative x d r = ∑ j ∈ Icc 1 J, piece x d r j := by
  let k := (x+r)/d
  have hk : k*d ≤ x+r := Nat.div_mul_le_self _ _
  change k*(r+r) - (k*d+r-x) = _
  have trunc : ∑ j ∈ Icc 1 k, piece x d r j = ∑ j ∈ Icc 1 J, piece x d r j := by
    apply sum_subset (Icc_subset_Icc le_rfl last)
    intro i hi hn
    have gt : k < i := by simp only [mem_Icc] at hi hn; omega
    have := (Nat.div_lt_iff_lt_mul hd).mp gt
    unfold piece
    omega
  rw [← trunc]
  by_cases hz : k = 0
  · simp [hz]
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_succ_top (Nat.pos_of_ne_zero hz)]
  have full : ∑ j ∈ Ico 1 k, piece x d r j = (k-1)*(2*r) := by
    rw [sum_congr (g := fun _ => 2*r) rfl (by
      intro i hi
      have h := Nat.mul_le_mul_right d (show i+1 ≤ k from (mem_Ico.mp hi).2)
      rw [Nat.succ_mul] at h
      unfold piece
      omega)]
    simp
  rw [full, Nat.sub_mul, one_mul, ← two_mul]
  have := Nat.le_mul_of_pos_left (2*r) (Nat.pos_of_ne_zero hz)
  unfold piece
  omega

private theorem clipped (l h u v : ℚ) (lh : l ≤ h) (uv : u ≤ v) :
    max 0 (min h v - max l u) =
      min (v-u) (max 0 (h-u)) - min (v-u) (max 0 (l-u)) := by
  rcases le_total h u with h₁ | h₁
  · rw [max_eq_left (by linarith : h-u ≤ 0), max_eq_left (by linarith : l-u ≤ 0),
      sub_self, max_eq_left (by have := min_le_left h v; have := le_max_right l u; linarith)]
  rcases le_total v l with h₂ | h₂
  · rw [max_eq_right (by linarith : 0 ≤ h-u), max_eq_right (by linarith : 0 ≤ l-u),
      min_eq_left (by linarith : v-u ≤ h-u), min_eq_left (by linarith : v-u ≤ l-u),
      sub_self, max_eq_left (by have := min_le_right h v; have := le_max_left l u; linarith)]
  rw [max_eq_right (by linarith : 0 ≤ h-u), max_eq_right (sub_nonneg.mpr
    (le_min (max_le lh h₁) (max_le h₂ uv)))]
  rcases le_total h v with hh | hh <;> rcases le_total l u with hl | hl <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

private theorem cast_piece (x d r j : ℕ) :
    (piece x d r j : ℚ) = min (2*(r : ℚ)) (max 0 ((x:ℚ)+r-j*d)) := by
  unfold piece
  rw [Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
  by_cases h : j*d ≤ x+r
  · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_mul, max_eq_right]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  have hh : (x:ℚ)+r ≤ j*d := by exact_mod_cast le_of_not_ge h
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, max_eq_left (sub_nonpos.mpr hh)]

theorem scaled_piece {b : Box} {n d r : ℕ} (hn : 0 < n) (hd : 0 < d) (lh : b.l < b.h)
    (j : ℕ) :
    b.clip (100000*(n:ℚ)/d) ((r:ℚ)/d) j * (100000*n) =
    (piece (b.h*n) d r j : ℚ) - piece (b.l*n) d r j := by
  have h : (0:ℚ) < 100000*n := by positivity
  have edge (s : ℕ) : coord s * (100000*n) = ((s*n : ℕ) : ℚ) := by
    unfold coord
    rw [Nat.cast_mul]
    ring
  have up : ((j:ℚ)+r/d)/(100000*n/d)*(100000*n) = (j:ℚ)*d+r := by field_simp
  have dn : ((j:ℚ)-r/d)/(100000*n/d)*(100000*n) = (j:ℚ)*d-r := by field_simp
  rw [Box.clip, max_mul_of_nonneg _ _ h.le, zero_mul, sub_mul, min_mul_of_nonneg _ _ h.le,
    max_mul_of_nonneg _ _ h.le, edge, edge, up, dn, clipped, cast_piece, cast_piece]
  · congr 2 <;> (congr 1; ring1)
  · exact_mod_cast Nat.mul_le_mul_right n lh.le
  · linarith [(show (0:ℚ) ≤ r by positivity)]

end Spectrum.Work2.Arc
