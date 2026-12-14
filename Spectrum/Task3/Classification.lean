module

public import Spectrum.Task3.Counting
public import Spectrum.Task3.Restore
public import Spectrum.Task3.Moment
public import Spectrum.Task3.PaperBounds

@[expose] public section

namespace Spectrum.Work3
open Reduction Finset

theorem interval_units {M a : ℕ} (ha : 0 < a) (ham : a < M)
    (hb : tail79 (M-a) ≤ 7/5) : UnitEstimate M a (paperError M) := by
  classical
  intro H hn hh
  have hq : 0 < M-a := by omega
  let m := ⌈H⌉₊
  have sub : sift (primes (M-a)) a m 1 ⊆ trials M a H := by
    intro F hf
    obtain ⟨i,_,s⟩ := mem_sift.mp hf
    obtain ⟨af,fm⟩ := mem_Ico.mp i
    have lt : (↑(F-a) : ℝ) < H := Nat.lt_ceil.mp (by omega : F-a < m)
    have fm' : F-a < M-a := by
      have : (↑(F-a) : ℝ) < ↑(M-a) := by linarith
      exact_mod_cast this
    have cp : F.Coprime (M-a) := by
      apply Nat.coprime_of_dvd
      intro p hp pf pq
      refine s p ?_ pf
      by_cases small : p < 149
      · exact mem_union_left _ (Nat.mem_primesBelow.mpr ⟨small,hp⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hp.mem_primeFactors pq hq.ne',by omega⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨af,by omega⟩,cp⟩,?_,?_⟩
    · rw [Nat.cast_sub af] at lt
      linarith
    intro l hl lim
    apply Nat.coprime_of_dvd
    intro p hp pf pl
    have := Nat.le_of_dvd (by omega : 0 < l) pl
    exact s p (mem_union_left _ (Nat.mem_primesBelow.mpr ⟨by omega,hp⟩)) pf
  have ceil : H ≤ (m : ℝ) := Nat.le_ceil H
  apply le_trans _ ((paper_units (M := M) a m hq (by omega) hb).trans
    (Nat.cast_le.mpr (card_le_card sub)))
  linarith

theorem sieve : SieveEstimate := by
  classical
  intro M big
  refine ⟨paperError M, by unfold paperError; split <;> positivity, ?_⟩
  intro I hi
  have hm : 149 ≤ M := by unfold cutoff at big; omega
  let J := I.image (M-·)
  have eq : J.card = I.card := by
    apply card_image_of_injOn
    intro a ha b hb h
    have := (hi a ha).2.1
    have := (hi b hb).2.1
    change M-a = M-b at h
    omega
  let R := fun q : ℕ => ratioA (2*q) ≤ 153/25
  have spec (q : ℕ) (hq : q ∈ J) : 0 < q ∧ q < M ∧ (R q → 7/5 < tail79 q) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    obtain ⟨ap,am,neg⟩ := hi a ha
    exact ⟨by omega,by omega,fun el => lt_of_not_ge fun hb => neg ⟨Or.inr el,interval_units ap am hb⟩⟩
  let A := J.filter (fun q => ¬ R q)
  let B := J.filter R
  have count : B.card+A.card = I.card := (card_filter_add_card_filter_not (s := J) R).trans eq
  have ar := rare_ratio hm A (by
    intro q h
    obtain ⟨hJ,neg⟩ := mem_filter.mp h
    exact ⟨(spec q hJ).1,(spec q hJ).2.1,neg⟩)
  have br := rare_tail79 (M := M) (by omega) B (by
    intro q h
    obtain ⟨hJ,el⟩ := mem_filter.mp h
    obtain ⟨pos,lt,imp⟩ := spec q hJ
    exact ⟨pos,lt,imp el⟩)
  have cr : (B.card : ℝ)+A.card = I.card := by exact_mod_cast count
  have mr : (3234846615 : ℝ) ≤ M := by exact_mod_cast big
  unfold paperError
  split
  · linarith only [mr,ar,br,cr]
  next large =>
    have m : (2 : ℝ)^63 ≤ M := by exact_mod_cast (not_lt.mp large)
    have err := Real.rpow_le_self_of_one_le
      ((one_le_div (by norm_num : (0 : ℝ) < 2^63)).mpr m)
      (by norm_num : (↑(6 : ℕ) : ℝ)⁻¹ ≤ 1)
    linarith only [mr,ar,br,cr,err]

theorem dense : LocalGoal → DenseGoal := dense_of_sieve sieve

theorem classification : ClassificationStep := ⟨dense,restore⟩

end Spectrum.Work3
