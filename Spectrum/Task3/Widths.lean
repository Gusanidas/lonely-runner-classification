module

public import Spectrum.Task3.NonBlock

@[expose] public section

namespace Spectrum.Work3
open Reduction LowSpectrum.Rectangles Finset

/-- The class of admissible inverse parameters is fixed across the
nested intervals, so both lengths can use the same error estimate. -/
noncomputable def trials (M a : ℕ) (H : ℝ) : Finset ℕ := by
  classical
  exact (units M a).filter fun F => (F : ℝ) < a + H ∧
    ∀ l : ℕ, 2 ≤ l → l < 149 → F.Coprime l

def UnitEstimate (M a : ℕ) (E : ℝ) : Prop :=
  ∀ H : ℝ, 0 ≤ H → 2*H ≤ (↑(M-a) : ℝ) →
    H/13 - E ≤ ((trials M a H).card : ℝ)

def Threshold (t : ℕ) : Prop := t = 2 ∨ t = 3 ∨ 6 ≤ t

noncomputable def width (M a t : ℕ) : ℝ :=
  if t = 2 then a/5 else min ((t : ℝ)*a/3) (3*M/25)

variable {M a k t : ℕ} {E : ℝ}

theorem trial_mem {F : ℕ} {H : ℝ} (h : F ∈ trials M a H) :
    F ∈ units M a ∧ (F : ℝ) < a + H ∧
    ∀ l : ℕ, 2 ≤ l → l < 149 → F.Coprime l := by
  classical
  exact mem_filter.mp h

theorem width_bounds (ab : 100*a < 44*M) :
    0 ≤ width M a t ∧ 3*width M a t ≤ (↑(M-a) : ℝ) := by
  have h : 100*(a : ℝ) < 44*M := by exact_mod_cast ab
  rw [Nat.cast_sub (by omega : a ≤ M)]
  unfold width
  split <;> constructor
  · positivity
  · linarith
  · positivity
  · linarith [min_le_right ((t : ℝ)*a/3) (3*(M : ℝ)/25)]

theorem trial_window {e F : ℕ} (b : PreliminaryBound M a k) (tk : t ≤ k)
    (ht : Threshold t) (largest : t = 2 → e ≤ a) (hf : F ∈ trials M a (width M a t)) :
    Trial M a e F := by
  have h := (trial_mem hf).2.1
  by_cases two : t = 2
  · rw [width,ite_eq_left two] at h
    exact Or.inl ⟨largest two,by exact_mod_cast (show 5*(F : ℝ) < 6*a by linarith)⟩
  rw [width,ite_eq_right two] at h
  have h3 : 3 ≤ k := by unfold Threshold at ht; omega
  rcases b with ⟨eq,_⟩ | ⟨_,bound⟩
  · omega
  rw [mul_assoc] at bound
  have := Nat.mul_le_mul_right a h3
  exact Or.inr ⟨by omega,by exact_mod_cast (show 100*(F : ℝ) < 100*a+12*M by
    linarith [min_le_right ((t : ℝ)*a/3) (3*(M : ℝ)/25)])⟩

private theorem price {F : ℕ} {c H : ℝ} (ha : 0 < a)
    (hf : F ∈ trials M a H) (hc : c ≤ 1/2)
    (bound : (2*c+1)*F ≤ (k : ℝ)*a) : c ≤ weight (k*a) F := by
  have af := (mem_Ico.mp (mem_filter.mp (trial_mem hf).1).1).1
  have fp : (0 : ℝ) < F := by exact_mod_cast ha.trans_le af
  apply le_max_of_le_right
  apply le_min hc
  linarith [(le_div_iff₀ fp).mpr bound]

private theorem total_price {S : Finset ℕ} {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ x ∈ S, c ≤ f x) : c*S.card ≤ ∑ x ∈ S, f x := by
  simpa [mul_comm] using (sum_le_sum h)

private theorem nested_price {S T : Finset ℕ} {f : ℕ → ℝ} (sub : T ⊆ S)
    (base : ∀ x ∈ S, 1/4 ≤ f x) (extra : ∀ x ∈ T, 1/2 ≤ f x) :
    ((S.card : ℝ)+T.card)/4 ≤ ∑ x ∈ S, f x := by
  have h2 := total_price (S := S \ T) (f := f) (c := 1/4)
    (fun x hx => base x (mem_sdiff.mp hx).1)
  have h3 := total_price extra
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at h2
  linarith [sum_sdiff sub (f := f)]

/-- The first part of a capped triple receives an extra quarter of
weight. Its length is min(H,a/2). This uses only two unit counts. -/
theorem weighted_trials (ha : 0 < a) (b : PreliminaryBound M a k)
    (ht : Threshold t) (tk : t ≤ k) (en : 0 ≤ E) (count : UnitEstimate M a E) :
    min (factor t * a) (3*(M : ℝ)/50) / 13 - E/2 ≤
      ∑ F ∈ trials M a (width M a t), weight (k*a) F := by
  have ab := (preliminary_bounds b).2.1
  obtain ⟨hw,hq⟩ := width_bounds (t := t) ab
  have cnt := count _ hw (by linarith)
  have ar : (0 : ℝ) < a := by exact_mod_cast ha
  have kr : (t : ℝ)*a ≤ (k : ℝ)*a := by exact_mod_cast Nat.mul_le_mul_right a tk
  rcases ht with rfl | rfl | high
  · have prices (F : ℕ) (hf : F ∈ trials M a (width M a 2)) :
        (1 : ℝ)/3 ≤ weight (k*a) F := by
      apply price ha hf (by norm_num)
      have h := (trial_mem hf).2.1
      norm_num [width] at h kr
      linarith
    refine le_trans ?_ (total_price prices)
    norm_num [width,factor] at cnt ⊢
    linarith [min_le_left ((1:ℝ)/15*a) (3*(M : ℝ)/50)]
  · let H := width M a 3
    let D := min H ((a : ℝ)/2)
    have heq : H = min (a : ℝ) (3*(M : ℝ)/25) := by
      norm_num [H,width,show 3*(a : ℝ)/3 = a by ring]
    have dh : D ≤ H := min_le_left _ _
    have dc := count D (le_min hw (by positivity)) (by unfold H at dh; linarith)
    have sub : trials M a D ⊆ trials M a H := by
      intro F h
      obtain ⟨mem,lt,cop⟩ := trial_mem h
      exact mem_filter.mpr ⟨mem,lt.trans_le (add_le_add_right dh _),cop⟩
    have prices (F : ℕ) (hf : F ∈ trials M a H) : (1 : ℝ)/4 ≤ weight (k*a) F := by
      apply price ha hf (by norm_num)
      have h := (trial_mem hf).2.1
      have hh : H ≤ a := heq.le.trans (min_le_left _ _)
      norm_num at kr
      linarith
    have extra (F : ℕ) (hf : F ∈ trials M a D) : (1 : ℝ)/2 ≤ weight (k*a) F := by
      apply price ha hf le_rfl
      have h := (trial_mem hf).2.1
      have hd : D ≤ (a : ℝ)/2 := min_le_right _ _
      norm_num at kr
      linarith
    have total : (a : ℝ) ≤ H+D := by
      have hb : 300*(a : ℝ) < 56*M := by
        rcases b with ⟨eq,_⟩ | ⟨_,b⟩
        · omega
        rw [mul_assoc] at b
        have := Nat.mul_le_mul_right a tk
        exact_mod_cast (show 300*a < 56*M by omega)
      unfold D
      rw [heq]
      rcases min_choice (a : ℝ) (3*(M : ℝ)/25) with h | h <;> rw [h] <;>
        rw [← sub_le_iff_le_add', le_min_iff] <;> constructor <;> linarith
    refine le_trans ?_ (nested_price sub prices extra)
    change H/13 - E ≤ _ at cnt
    norm_num [factor]
    linarith only [cnt,dc,total,min_le_left ((1:ℝ)/4*a) (3*(M : ℝ)/50)]
  · have prices (F : ℕ) (hf : F ∈ trials M a (width M a t)) :
        (1 : ℝ)/2 ≤ weight (k*a) F := by
      apply price ha hf le_rfl
      have h := (trial_mem hf).2.1
      rw [width, ite_eq_right (by omega)] at h
      have hh : 6*(a : ℝ) ≤ (t : ℝ)*a := by exact_mod_cast Nat.mul_le_mul_right a high
      linarith [min_le_left ((t : ℝ)*a/3) (3*(M : ℝ)/25)]
    refine le_trans ?_ (total_price prices)
    rw [factor,ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [width,ite_eq_right (by omega)] at cnt ⊢
    rcases min_choice ((t : ℝ)*a/3) (3*(M : ℝ)/25) with h | h <;>
      rw [h] at cnt ⊢ <;>
      linarith only [cnt,min_le_left ((t : ℝ)/6*a) (3*(M : ℝ)/50),
        min_le_right ((t : ℝ)/6*a) (3*(M : ℝ)/50)]

end Spectrum.Work3
