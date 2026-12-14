module

public import Reduction.Window

@[expose] public section

/-! Elimination in RECTANGLES.md. A t is the largest deficit among
regular rows with multiplier at least t, or zero for the empty class.
T t is the count. The sieve and local mass inequality are inputs. -/
namespace Reduction.LowSpectrum.Rectangles

noncomputable def factor (t : ℕ) : ℝ :=
  if t = 2 then 1/15 else if t = 3 then 1/4 else (t : ℝ)/6

theorem elimination {M β : ℝ} (T A : ℕ → ℝ)
    (pos : 0 < M) (nonneg : 0 ≤ β) (small : 10000000 * β < 24*M)
    (many : M/40 - β ≤ T 2)
    (size : ∀ t, 2 ≤ t → T t ≤ A t)
    (double : 2 * A 2 < M)
    (higher : ∀ t : ℕ, 3 ≤ t → 25*(t : ℝ)*A t < 14*M)
    (step : ∀ t u : ℕ, (t = 2 ∨ t = 3 ∨ 6 ≤ t) → 2 ≤ u → u ≤ 149 →
      ((u : ℝ)-1)*A t < M →
      min (factor t * A t) (3*M/50) ≤ 15*(T u + β)) : False := by
  have last : T 149 + β < 61*M/10000000 := by
    have hh := higher 149 (by decide)
    norm_num at hh
    have h := step 149 149 (by decide) (by decide) (by decide) (by
      norm_num
      linarith only [hh,pos])
    norm_num [factor] at h
    rcases h with h | h <;>
      linarith only [h,hh,pos,small,size 149 (by decide)]
  have forward (t u : ℕ) (ht : t = 3 ∨ 6 ≤ t) (hu : 2 ≤ u) (lim : u ≤ 149)
      (near : 14*(u-1) ≤ 25*t) (g : 1/4 ≤ factor t)
      (strong : M/10000 ≤ factor t * A t) : M/10000 < T u := by
    by_cases h : 148 * A t < M
    · have h1 := step t 149 (by omega) (by decide) (by decide) (by norm_num; exact h)
      rcases min_le_iff.mp h1 with h1 | h1 <;> linarith only [strong,h1,last,pos]
    · have a : M/148 ≤ A t := by linarith only [h]
      have h2 := step t u (by omega) hu lim (by
        have hb : 14*((u : ℝ)-1) ≤ 25*(t : ℝ) := by
          rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ u)]
          exact_mod_cast near
        have hmul := mul_le_mul_of_nonneg_right hb (by linarith only [a,pos] : 0 ≤ A t)
        linarith only [hmul,higher t (by omega)])
      have lower := mul_le_mul g a (by positivity) (by linarith only [g])
      rcases min_le_iff.mp h2 with h2 | h2 <;> linarith only [lower,h2,small,pos]
  have h6 : M/10000 < T 6 := by
    by_cases h : 5*A 2 < M
    · have hh := step 2 6 (by decide) (by decide) (by decide) (by norm_num; exact h)
      norm_num [factor] at hh
      rcases hh with hh | hh <;>
        linarith only [hh,size 2 (by decide),many,small,pos]
    · have hh := step 2 3 (by decide) (by decide) (by decide) (by norm_num; exact double)
      norm_num [factor] at hh
      apply forward 3 6 (by decide) (by decide) (by decide) (by decide)
        (by norm_num [factor])
      norm_num [factor]
      rcases hh with hh | hh <;>
        linarith only [hh,h,size 3 (by decide),small,pos]
  have next (t u : ℕ) (ht : 6 ≤ t) (hu : 2 ≤ u) (lim : u ≤ 149)
      (near : 14*(u-1) ≤ 25*t) (big : M/10000 < T t) : M/10000 < T u := by
    have g : 1 ≤ factor t := by
      simp only [factor, ite_eq_right (show t ≠ 2 by omega), ite_eq_right (show t ≠ 3 by omega)]
      have h : (6 : ℝ) ≤ t := by exact_mod_cast ht
      linarith only [h]
    apply forward t u (by omega) hu lim near (by linarith only [g])
    have h := mul_le_mul g (big.le.trans (size t (by omega))) (by positivity)
      (by linarith only [g])
    linarith only [h]
  have h11 := next 6 11 (by decide) (by decide) (by decide) (by decide) h6
  have h20 := next 11 20 (by decide) (by decide) (by decide) (by decide) h11
  have h36 := next 20 36 (by decide) (by decide) (by decide) (by decide) h20
  have h65 := next 36 65 (by decide) (by decide) (by decide) (by decide) h36
  have h117 := next 65 117 (by decide) (by decide) (by decide) (by decide) h65
  have h149 := next 117 149 (by decide) (by decide) (by decide) (by decide) h117
  linarith only [h149,last,nonneg,pos]

end Reduction.LowSpectrum.Rectangles

#print axioms Reduction.LowSpectrum.Rectangles.elimination
