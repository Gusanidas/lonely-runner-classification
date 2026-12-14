module

public import Rectangles

@[expose] public section

/-! Dense range for the shifted count M. A jump from 2 to 36 avoids
assuming the earlier inverse theorem at density 1/40. -/

namespace Spectrum
open Reduction.LowSpectrum.Rectangles

/-- Data required from the sieve and the restricted windows.
T counts regular holes, A is the maximum shifted deficit in each class. -/
structure Chain (M β : ℝ) (T A : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ β
  small : 10000000 * β < 24*M
  many : M/128 - β ≤ T 2
  size : ∀ t, 2 ≤ t → T t ≤ A t
  double : 2 * A 2 < M
  higher : ∀ t : ℕ, 3 ≤ t → 25*(t : ℝ)*A t < 14*M
  step : ∀ t u : ℕ, (t = 2 ∨ t = 3 ∨ 6 ≤ t) → 2 ≤ u → u ≤ 149 →
    ((u : ℝ)-1)*A t < M →
    min (factor t * A t) (3*M/50) ≤ 15*(T u + β)

/-- The initial count can be lowered from M/40 - β to M/128 - β. -/
theorem eliminate128 {M β : ℝ} {T A : ℕ → ℝ} (pos : 0 < M)
    (h : Chain M β T A) : False := by
  have step (t u : ℕ) (ht : t = 2 ∨ t = 3 ∨ 6 ≤ t)
      (hu : 2 ≤ u) (hu' : u ≤ 149) (ha : ((u : ℝ)-1)*A t < M) :
      min (factor t * A t) (3*M/50) ≤ 15*(A u + β) :=
    (h.step t u ht hu hu' ha).trans (by linarith only [h.size u hu])
  by_cases far : M/40 ≤ A 2
  · exact elimination A A pos h.nonneg h.small (by linarith only [far,h.nonneg])
      (fun _ _ => le_rfl) h.double h.higher step
  -- Otherwise 35*A₂ < M. Work back from the last class.
  have last : A 149 + β < 61*M/10000000 := by
    have hh := h.higher 149 (by decide)
    norm_num at hh
    have e := step 149 149 (by decide) (by decide) (by decide) (by
      norm_num
      linarith only [hh,pos])
    norm_num [factor] at e
    rcases e with e | e <;> linarith only [e,hh,h.small,pos]
  have back (t u : ℕ) (ht : 6 ≤ t) (hu : 2 ≤ u) (hu' : u ≤ 149)
      (near : 14 * ((u : ℝ) - 1) ≤ 25 * t) (bound : A u + β < M/250) :
      (t : ℝ) * A t ≤ 90 * (A u + β) := by
    have ha : ((u : ℝ)-1)*A t < M := by
      rcases le_total 0 (A t) with p | p
      · have hmul := mul_le_mul_of_nonneg_right near p
        linarith only [hmul,h.higher t (by omega)]
      · have h2 : (2 : ℝ) ≤ u := by exact_mod_cast hu
        exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by linarith) p) pos
    have e := step t u (by omega) hu hu' ha
    rw [factor, ite_eq_right (by omega), ite_eq_right (by omega), min_le_iff] at e
    rcases e with e | e <;> linarith only [e,bound]
  have b117 := back 117 149 (by decide) (by decide) (by decide)
    (by norm_num) (by linarith only [last,pos])
  norm_num at b117
  have b65 := back 65 117 (by decide) (by decide) (by decide)
    (by norm_num) (by linarith only [b117,last,h.small,pos])
  norm_num at b65
  have b36 := back 36 65 (by decide) (by decide) (by decide)
    (by norm_num) (by linarith only [b65,b117,last,h.small,pos])
  norm_num at b36
  have jump := step 2 36 (by decide) (by decide) (by decide) (by
    norm_num
    linarith only [far,pos])
  norm_num [factor] at jump
  rcases jump with e | e <;>
    linarith only [e,h.many,h.size 2 (by decide),b36,b65,b117,last,h.small,pos]

end Spectrum
