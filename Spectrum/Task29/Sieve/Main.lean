module

public import Spectrum.Task29.Sieve.Units
public import Spectrum.Task29.Sieve.MomentData
public import Spectrum.Task29.Sieve.SubsetCheck

@[expose] public section

namespace Spectrum.Work29.Sieve
open Reduction Finset

theorem rare_ratio29 {M : ℕ} (I : Finset ℕ)
    (bad : ∀ q ∈ I, 0 < q ∧ q < M ∧ 139/25 < ratioA (2*q)) :
    (I.card : ℝ) ≤ (17633955/10^12 : ℝ)*M := by
  obtain ⟨rows, cap, exponents, hcap, check, covers, total⟩ := checked_table
  exact rare_ratio_by_table I bad rows cap exponents hcap check covers total

theorem exceptional : ExceptionalGoal29 := by
  classical
  intro M big I bad
  have mp : (0 : ℝ) < M := by
    exact_mod_cast (show 0 < M by unfold cutoff29 at big; omega)
  let A := I.filter (fun q => 139/25 < ratioA (2*q))
  let B := I.filter (fun q => ¬ 139/25 < ratioA (2*q))
  have count : I.card = A.card+B.card := (card_filter_add_card_filter_not _).symm
  have a := rare_ratio29 A (by
    intro q hq
    obtain ⟨mem,high⟩ := mem_filter.mp hq
    exact ⟨(bad _ mem).1,(bad _ mem).2.1,high⟩)
  have b := Work3.rare_tail79 (M := M) (I := B) (by exact_mod_cast mp) (by
    intro q hq
    obtain ⟨mem,nhi⟩ := mem_filter.mp hq
    obtain ⟨qp,qm,nreg⟩ := bad _ mem
    exact ⟨qp,qm,lt_of_not_ge (fun tail => nreg ⟨le_of_not_gt nhi,tail⟩)⟩)
  rw [count,Nat.cast_add]
  linarith only [a,b,mp]

end Spectrum.Work29.Sieve
