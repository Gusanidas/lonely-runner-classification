module

public import Spectrum.Task29.Sieve.Conditioning

@[expose] public section

namespace Spectrum.Work29.Sieve
open Reduction Finset

def chosenClass (I : Finset ℕ) (row : MomentRow) : Finset ℕ :=
  I.filter fun q => selected q = row.factors

private theorem row_sound (cap : ℕ → ℕ) (exponents : List ℕ) (row : MomentRow)
    (hcap : ∀ k ∈ exponents, k ≤ 160 ∧ eulerTest k (cap k) = true)
    (check : rowTest cap exponents row = true)
    {M : ℕ} (I : Finset ℕ) (bad : ∀ q ∈ I, 0 < q ∧ q < M ∧ 139/25 < ratioA (2*q)) :
    ((chosenClass I row).card : ℝ) ≤ (M : ℝ) * (row.cost/(costScale : ℝ)) := by
  simp only [rowTest,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨sub,exp⟩,cost⟩ := check
  have cell (q : ℕ) (hq : q ∈ chosenClass I row) :
      0 < q ∧ q < M ∧ selected q = row.factors ∧ 139/25 < ratioA (2*q) := by
    obtain ⟨h,eq⟩ := mem_filter.mp hq
    obtain ⟨qp,qm,too⟩ := bad q h
    exact ⟨qp,qm,eq,too⟩
  have bound := conditioned_count sub (hcap _ exp).1 (hcap _ exp).2 cell
  have costR := (Rat.cast_le (K := ℝ)).mpr cost
  have castProd (S : Finset ℕ) :
      ((∏ p ∈ S, (p : ℚ)/(p-1) : ℚ) : ℝ) = ∏ p ∈ S, (p : ℝ)/(p-1) := by
    push_cast
    rfl
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,castProd] at costR
  unfold baseRatio at bound
  exact bound.trans (by
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left costR (by positivity))

theorem rare_ratio_by_table {M : ℕ} (I : Finset ℕ)
    (bad : ∀ q ∈ I, 0 < q ∧ q < M ∧ 139/25 < ratioA (2*q))
    (rows : List MomentRow) (cap : ℕ → ℕ) (exponents : List ℕ)
    (hcap : ∀ k ∈ exponents, k ≤ 160 ∧ eulerTest k (cap k) = true)
    (check : rows.all (rowTest cap exponents) = true)
    (covers : ∀ D ⊆ smallPrimes, D ∈ rows.map MomentRow.factors)
    (total : (rows.map MomentRow.cost).sum ≤ 17633955*10^6) :
    (I.card : ℝ) ≤ (17633955/10^12 : ℝ)*M := by
  let union := fun rows : List MomentRow => (rows.map (chosenClass I)).foldr (· ∪ ·) ∅
  have upper (l : List MomentRow) (checks : l.all (rowTest cap exponents) = true) :
      ((union l).card : ℝ) ≤ (M : ℝ)*((l.map MomentRow.cost).sum/(costScale : ℝ)) := by
    induction l with
    | nil => simp [union]
    | cons row rest ih =>
      rw [List.all_cons,Bool.and_eq_true] at checks
      have h := row_sound cap exponents row hcap checks.1 I bad
      have u := ih checks.2
      have le := ((Nat.cast_le (α := ℝ)).mpr) (card_union_le (chosenClass I row) (union rest))
      change ((chosenClass I row ∪ union rest).card : ℝ) ≤
        (M : ℝ)*((row.cost + (rest.map MomentRow.cost).sum : ℕ)/(costScale : ℝ))
      rw [Nat.cast_add] at le
      rw [Nat.cast_add,add_div,mul_add]
      exact le.trans (add_le_add h u)
  have contains (l : List MomentRow) (row : MomentRow) (hr : row ∈ l) :
      chosenClass I row ⊆ union l := by
    induction l with
    | nil => cases hr
    | cons first tail ih =>
      rcases List.mem_cons.mp hr with rfl | rem
      · exact subset_union_left
      · exact (ih rem).trans subset_union_right
  have all : I ⊆ union rows := by
    intro q hq
    obtain ⟨row,hr,eq⟩ := List.mem_map.mp (covers (selected q) (filter_subset _ _))
    exact contains rows row hr (mem_filter.mpr ⟨hq,eq.symm⟩)
  have totalR : ((rows.map MomentRow.cost).sum : ℝ) ≤ 17633955*10^6 := by exact_mod_cast total
  calc
    _ ≤ ((union rows).card : ℝ) := by exact_mod_cast card_le_card all
    _ ≤ _ := upper rows check
    _ ≤ _ := by
      rw [mul_comm (17633955/10^12 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_of_nonneg_right totalR (by positivity : 0 ≤ (costScale : ℝ))).trans_eq
        (by norm_num [costScale])

end Spectrum.Work29.Sieve
