module

public import Spectrum.Task2.ArcTest
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Spectrum.Work2.Arc

/-- Accumulate entering and leaving heights in millionths before subtracting. -/
def heightAt (s g : ℕ) (f : Box → ℕ) : List Box → ℕ
  | [] => 0
  | b :: bs => cond (Nat.beq (f b) s) (b.w*b.lifts g + heightAt s g f bs) (heightAt s g f bs)

def rises (p : Profile) (g : ℕ) : ℕ :=
  ∑ s ∈ p.edges, (heightAt s g Box.l p.boxes - heightAt s g Box.h p.boxes)

theorem jump_eq (p : Profile) (s g : ℕ) :
    p.jump g s = ((heightAt s g Box.l p.boxes : ℚ) - heightAt s g Box.h p.boxes) / 1000000 := by
  unfold Profile.jump
  induction p.boxes with
  | nil => simp [heightAt]
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases l : b.l = s <;> by_cases h : b.h = s <;>
      simp [heightAt, l, h, Nat.beq_eq, Box.weight] <;> ring

theorem variation_eq (p : Profile) (g : ℕ) : p.variation g = (rises p g : ℚ)/1000000 := by
  rw [Profile.variation, rises, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [jump_eq, ← div_eq_mul_inv]
  by_cases h : heightAt s g Box.h p.boxes ≤ heightAt s g Box.l p.boxes
  · rw [Nat.cast_sub h, max_eq_right]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by decide)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_div, max_eq_left]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h)) (by decide)

def fast (p : Profile) (P Q g Y : ℕ) :=
  if Y = 0 then decide ((g = 1 ∧ p.lo < 3) ∨ p.area g ≤ p.cost)
  else decide (0 < Q ∧ p.b₀ = (P : ℚ) / Q ∧ 2*P ≤ Q*g ∧ Y ≤ 1024 ∧
    2*(p.b₀ / g)*(p.area g + ((rises p g : ℚ)/1000000) / Y) ≤ p.cost) && endpoints p P Q g Y

theorem prepend {p : Profile} {P Q g y : ℕ} {ys : List ℕ}
    (h : fast p P Q g y = true) (tail : batch p P Q (g+1) ys = true) :
    batch p P Q g (y :: ys) = true := by
  rw [batch, Bool.and_eq_true]
  refine ⟨?_,tail⟩
  simpa only [test, fast, variation_eq] using h

end Spectrum.Work2.Arc
