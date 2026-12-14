module

public import Spectrum.Task29.Dense.Rows
public import Spectrum.Task1.Arithmetic
public import Reduction.UnitCount

@[expose] public section

namespace Spectrum.Work29.Dense
open Reduction Finset

noncomputable def layers (b : ℝ) (j : ℕ) : ℝ :=
  if j < 128 then 1/(1+b*(j+1)/128)-1/2 else 0

private theorem layer_nonneg {b : ℝ} (hb : 0 ≤ b) (h1 : b ≤ 1) (j : ℕ) :
    0 ≤ layers b j := by
  unfold layers
  split
  next hj =>
    have jR : (j : ℝ)+1 ≤ 128 := by exact_mod_cast (show j+1 ≤ 128 by omega)
    have den : 0 < 1+b*((j : ℝ)+1)/128 := by positivity
    rw [sub_nonneg, le_div_iff₀ den]
    nlinarith [mul_le_mul_of_nonneg_left jR hb]
  next => rfl

private theorem layer_decreases {b : ℝ} (hb : 0 ≤ b) (h1 : b ≤ 1) (j : ℕ) :
    layers b (j+1) ≤ layers b j := by
  by_cases hj : j+1 < 128
  · have hj' : j < 128 := by omega
    rw [layers,ite_eq_left hj,layers,ite_eq_left hj']
    push_cast
    apply sub_le_sub_right
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · rw [layers,ite_eq_right hj]
    exact layer_nonneg hb h1 j

private theorem difference_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, (f j - f (j+1))*(j+1 : ℝ) = (∑ j ∈ range n, f j) - n*f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    push_cast
    ring

private theorem length_sum (f : ℕ → ℝ) {m n : ℕ} (mn : m ≤ n) :
    ∑ j ∈ Ico m n, (f j-f (j+1)) = f m-f n := by
  have h (n : ℕ) : ∑ j ∈ range n, (f j-f (j+1)) = f 0-f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  rw [sum_Ico_eq_sub _ mn,h,h]
  ring

set_option maxRecDepth 8192 in
/-- Bound the loss from the initial-segment error by its product with
the initial weight, independently of the number of rectangles. -/
theorem layered_weight {a b d E : ℝ} {S : Finset ℕ} (ap : 0 < a)
    (bp : 0 < b) (b1 : b ≤ 1) (_den : 0 ≤ d) (err : 0 ≤ E)
    (mem : ∀ F ∈ S, a ≤ (F : ℝ) ∧ (F : ℝ) < a*(1+b))
    (initialSegments : ∀ j : ℕ, j < 128 → d*(a*b*((j : ℝ)+1)/128)-E ≤
      ((S.filter (fun (F : ℕ) => (F : ℝ) < a*(1+b*((j : ℝ)+1)/128))).card : ℝ)) :
    d*(a*b/128)*(∑ j ∈ range 128, layers b j) - E/2 ≤
      ∑ F ∈ S, (a/(F : ℝ)-1/2) := by
  classical
  let δ := fun j => layers b j - layers b (j+1)
  let B := fun (j : ℕ) (F : ℕ) => (F : ℝ) < a*(1+b*((j : ℝ)+1)/128)
  have dpos (j : ℕ) : 0 ≤ δ j := sub_nonneg.mpr (layer_decreases bp.le b1 j)
  have last : layers b 128 = 0 := by simp [layers]
  have ds : ∑ j ∈ range 128, δ j = layers b 0 := by
    simpa [δ,last] using length_sum (layers b) (m := 0) (n := 128) (by decide)
  have initial : layers b 0 ≤ 1/2 := by
    simp only [layers,Nat.zero_lt_succ,ite_true,Nat.cast_zero,zero_add,mul_one]
    have hh : 1/(1+b/128) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have pieces (F : ℕ) (hF : F ∈ S) :
      ∑ j ∈ range 128, (if B j F then δ j else 0) ≤ a/(F : ℝ)-1/2 := by
    have lastYes : B 127 F := by
      change (F : ℝ) < a*(1+b*((127 : ℝ)+1)/128)
      convert (mem F hF).2 using 1; ring
    have yes : ∃ j, B j F := ⟨127,lastYes⟩
    let j := Nat.find yes
    have jle : j ≤ 127 := Nat.find_min' yes lastYes
    have jb : B j F := Nat.find_spec yes
    have yes_iff (i : ℕ) : B i F ↔ j ≤ i := by
      refine ⟨Nat.find_min' yes,fun hi => jb.trans_le ?_⟩
      change a*(1+b*((j : ℝ)+1)/128) ≤ a*(1+b*((i : ℝ)+1)/128)
      gcongr
    rw [← sum_filter]
    have eq : (range 128).filter (fun i => B i F) = Ico j 128 := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico,yes_iff]
      tauto
    rw [eq,show (∑ i ∈ Ico j 128, δ i) = layers b j - layers b 128 from
      length_sum _ (by omega),last,sub_zero,layers,ite_eq_left (by omega : j < 128)]
    apply sub_le_sub_right
    have fp : (0 : ℝ) < F := ap.trans_le (mem F hF).1
    rw [div_le_div_iff₀ (by positivity) fp,one_mul]
    exact jb.le
  calc
    _ ≤ ∑ j ∈ range 128, δ j * (d*(a*b*((j : ℝ)+1)/128)-E) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul]
      have telescope := difference_sum (layers b) 128
      simp only [last,mul_zero,sub_zero] at telescope
      have eq : ∑ j ∈ range 128, δ j*(d*(a*b*((j : ℝ)+1)/128)) =
          d*(a*b/128)*(∑ j ∈ range 128, layers b j) := by
        rw [← telescope,mul_sum]
        apply sum_congr rfl
        intro j _
        unfold δ
        ring
      rw [eq,ds]
      nlinarith only [mul_le_mul_of_nonneg_right initial err]
    _ ≤ ∑ j ∈ range 128, δ j * ((S.filter (fun F => B j F)).card : ℝ) := by
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (initialSegments j (mem_range.mp hj)) (dpos j)
    _ = ∑ F ∈ S, ∑ j ∈ range 128, (if B j F then δ j else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum pieces

set_option maxRecDepth 8192 in
theorem layer_constants :
    (19/100 : ℝ) ≤ (∑ j ∈ range 128, layers 1 j)/128 ∧
    (19/200 : ℝ) ≤ (∑ j ∈ range 128, layers (1/4) j)/512 := by
  have first : (19/100 : ℚ) ≤
      (∑ j ∈ range 128, (1/(1+((j : ℚ)+1)/128)-1/2))/128 := by
    decide +kernel
  have second : (19/200 : ℚ) ≤
      (∑ j ∈ range 128, (1/(1+((j : ℚ)+1)/512)-1/2))/512 := by
    decide +kernel
  constructor
  · have hh := (Rat.cast_le (K := ℝ)).mpr first
    push_cast at hh
    convert hh using 2
    apply sum_congr rfl
    intro j hj
    simp [layers,mem_range.mp hj]
  · have hh := (Rat.cast_le (K := ℝ)).mpr second
    push_cast at hh
    convert hh using 2
    apply sum_congr rfl
    intro j hj
    rw [layers,ite_eq_left (mem_range.mp hj)]
    ring

end Spectrum.Work29.Dense
