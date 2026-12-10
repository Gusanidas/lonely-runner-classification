module

public import Reduction.Statement
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.GCD.Basic

/-! Definitions for the reduction from arbitrary insertions to small pairs
(classification paper, §§1 and 4). `N` counts all runners, `V` is the set of
moving speeds. Nothing here assumes `V.card = N - 1`.

`distance`, `Strict` and `insertions` are in `Reduction/Statement.lean`, with
the other definitions that the final statement uses. -/

@[expose] public section

namespace Reduction

/-- The coordinate `t = p/q + x/(qN)` of §1. -/
noncomputable def time (N q p : ℕ) (x : ℝ) : ℝ :=
  (p : ℝ) / q + x / ((q : ℝ) * N)

/-- The weight `f_Y` of §4: the window at `F` has `x`-length `C * weight Y F`, `C = 2d/Y`. -/
noncomputable def weight (Y z : ℝ) : ℝ := max 0 (min (1 / 2) ((Y / z - 1) / 2))

/-- Inverse parameters for the hole `N - d`. -/
def units (N d : ℕ) : Finset ℕ := (Finset.Ico d N).filter (Nat.Coprime · (N - d))

end Reduction
