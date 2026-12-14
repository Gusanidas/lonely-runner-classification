module

public import Spectrum.Task29.Assembly
public import Spectrum.Task1.Main

@[expose] public section

namespace Spectrum.Work29.Local
open Reduction Finset Work1 MeasureTheory

variable {p : Profile} {b : Box} {M a q F c w : ℕ} {u : ℚ} {V : Speeds}

theorem center (pos : ∀ v ∈ V, 0 < v) (ha : Hole M V a) (hn : ¬ Preliminary M V a)
    (hv : w ∈ V) (hd : M-a ∣ w) : (M-a : ℕ) ≤ (w : ℚ) * (a / threshold M a) := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 2 ≤ k := by
    have hw := pos _ hv
    rcases k with _ | _ | k
    · simp at hw
    · simp [ha.2.2] at hv
    · omega
  rw [mul_comm] at hv
  rw [Nat.cast_mul, ← mul_div_assoc, le_div_iff₀ (threshold_pos M ha.1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (threshold_le hn hk hv) (by positivity)

theorem trial_cover (h : Input29 M V) (ha : Hole M V a) (hn : ¬ Preliminary M V a)
    (hq : 0 < q) (hm : M = q+a) (hc : Checked p) (hz : p.covers (a / (q : ℚ)))
    (hf : Fits p b) (hu : active b u) (f : ℕ → ℕ) (hfi : ∀ F, F.Coprime q → q ∣ f F * F + 1)
    (hF : F ∈ trials b a q) :
    ∃ w ∈ insertions (M+1) V, ∃ j ∈ indices q (Nat.gcd q w) (freq M a q w),
      arc (freq M a q w) (p.b₀/Nat.gcd q w) j u ∧ q ∣ f F*w + Nat.gcd q w*j := by
  let x := a / threshold M a * u
  have hu1 := (fit_bounds hf).1.trans hu.1.le
  have hx0 : 0 ≤ x := by
    have := threshold_pos M ha.1
    have : 0 < u := by linarith
    unfold x; positivity
  have hxF : x * F ≤ a := by
    rw [show x * F = (a : ℚ) * (u*F)/threshold M a by unfold x; ring,
      div_le_iff₀ (threshold_pos M ha.1)]
    exact mul_le_mul_of_nonneg_left (fit_trial hc hf hq hm hz hF hu.2) (by positivity)
  have hcent (w) (hw : w ∈ V) (hd : q ∣ w) : (q : ℚ) ≤ w*x := by
    have he : M-a = q := by omega
    have hh := Local.center h.valid.1 ha hn hw (he.symm ▸ hd)
    rw [he] at hh
    unfold x
    rw [← mul_assoc]
    exact hh.trans (le_mul_of_one_le_right (by have := threshold_pos M ha.1; positivity) hu1)
  have hd := hfi F (mem_filter.mp hF).2.1
  have bad : ¬ ∀ w ∈ V, 1/(M : ℝ) ≤ distance w (time M q (f F) x) :=
    fun H => h.low ⟨_,H⟩
  push Not at bad
  obtain ⟨w,hw,hbad⟩ := bad
  have hwM : M+1 ≤ w := by
    by_contra! hlt
    have hfa := (mem_Ioo.mp (mem_filter.mp hF).1).1
    exact hbad.not_ge (retained hq hm ha.1 hfa hd (h.valid.1 _ hw) (by omega)
      (by exact_mod_cast hx0) (by exact_mod_cast hxF) (fun d => by exact_mod_cast hcent w hw d))
  exact ⟨w,mem_filter.mpr ⟨hw,hwM⟩,bad_arc hc hq ha.1 hm hz
    (hu.2.trans (fit_bounds hf).2.2.1) (h.valid.1 _ hw) (coprime_of_dvd_succ hd)
      hx0 (hcent w hw) hbad⟩


theorem point_cost (h : Input29 M V) (ha : Hole M V a) (hn : ¬ Preliminary M V a)
    (hq : 0 < q) (hm : M = q+a) (hc : Checked p) (hz : p.covers (a / (q : ℚ)))
    (hf : Fits p b) (hu : active b u) :
    (b.units a q : ℚ) ≤ ∑ w ∈ insertions (M+1) V,
      ∑ j ∈ indices q (Nat.gcd q w) (freq M a q w),
        if arc (freq M a q w) (p.b₀/Nat.gcd q w) j u then (b.lifts (Nat.gcd q w) : ℚ) else 0 := by
  obtain ⟨f,hf'⟩ := centers hq
  have hc' := fun F hF => (hf' F hF).2
  let S := trials b a q
  let J := fun w => (indices q (Nat.gcd q w) (freq M a q w)).filter
    fun j => arc (freq M a q w) (p.b₀/Nat.gcd q w) j u
  let T := fun w j => S.filter fun F => q ∣ f F*w + Nat.gcd q w*j
  have hs : S ⊆ (insertions (M+1) V).biUnion fun w => (J w).biUnion (T w) := by
    intro F hF
    obtain ⟨w,hw,j,hj,hju,hd⟩ := Local.trial_cover h ha hn hq hm hc hz hf hu f hc' hF
    exact mem_biUnion.mpr ⟨w,hw,mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,hju⟩,
      mem_filter.mpr ⟨hF,hd⟩⟩⟩
  have hle : S.card ≤ ∑ w ∈ insertions (M+1) V,
      ∑ _j ∈ J w, b.lifts (Nat.gcd q w) := by
    refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun w _ => ?_))
    refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
    apply lift_count (d := a) (hf.2.2.2.1.trans_le hf.2.2.2.2.1) hq S f
    intro F hF
    obtain ⟨hi,hcop,hd⟩ := mem_filter.mp hF
    exact ⟨(mem_Ioo.mp hi).1.le,by rw [mul_comm]; exact hd,hc' _ hcop⟩
  simp only [J,sum_filter] at hle
  exact_mod_cast hle

theorem box_cost (h : Input29 M V) (ha : Hole M V a) (hn : ¬ Preliminary M V a)
    (hq : 0 < q) (hm : M = q+a) (hc : Checked p) (hz : p.covers (a / (q : ℚ)))
    (hf : Fits p b) :
    b.weight*b.length*b.units a q ≤ ∑ w ∈ insertions (M+1) V,
      charge p q (Nat.gcd q w) (freq M a q w) b := by
  let W := insertions (M+1) V
  let y := freq M a q
  let g := Nat.gcd q
  let J := fun w => indices q (g w) (y w)
  let E := insert (coord b.l) (insert (coord b.h)
    (W.biUnion fun w => endpoints (J w) (y w) (p.b₀/g w)))
  obtain ⟨G⟩ := grid_exists E
  have hl : coord b.l ∈ E := mem_insert_self ..
  have hh : coord b.h ∈ E := mem_insert_of_mem (mem_insert_self ..)
  let d := fun u => if active b u then G.d u else 0
  let A := fun w j u => if arc (y w) (p.b₀/g w) j u then (b.lifts (g w) : ℚ) else 0
  have aux : (∑ u ∈ E, d u * b.units a q) ≤
      ∑ u ∈ E, d u * (∑ w ∈ W, ∑ j ∈ J w, A w j u) := by
    apply sum_le_sum
    intro u hu
    by_cases hact : active b u
    · have hd : 0 ≤ d u := by simpa [d,hact] using G.pos u hu
      exact mul_le_mul_of_nonneg_left (Local.point_cost h ha hn hq hm hc hz hf hact) hd
    · simp [d,hact]
  have hw : b.weight*(∑ u ∈ E, d u * b.units a q) = b.weight*b.length*b.units a q := by
    rw [← sum_mul, ← G.total hf hl hh,mul_assoc]
  rw [← hw]
  refine (mul_le_mul_of_nonneg_left aux (by unfold Box.weight; positivity)).trans_eq ?_
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw'
  rw [sum_comm,charge,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hmem : endpoints (J w) (y w) (p.b₀/g w) ⊆ E :=
    fun _ hx => mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨w,hw',hx⟩))
  obtain ⟨h1,h2⟩ := endpoints_mem hj (y w) (p.b₀/g w)
  have hclip := G.clip hl hh (hmem h1) (hmem h2)
  change _ = b.weight * b.lifts (g w) * b.clip (y w) (p.b₀/g w) j
  rw [← hclip,mul_sum]
  apply sum_congr rfl
  intro u _
  unfold d A active
  split_ifs <;> grind

theorem window_upper (h : Input29 M V) (ha : Hole M V a) (hn : ¬ Preliminary M V a)
    (hq : 0 < q) (hm : M = q+a) (hc : Checked p) (hz : p.covers (a / (q : ℚ))) :
    p.windowMass a q ≤ p.cost * (1 + ((q%2 : ℕ) : ℚ)) * (((M+1)/29 : ℕ) : ℚ) := by
  let W := insertions (M+1) V
  let C := fun w => charge p q (Nat.gcd q w) (freq M a q w)
  calc
    _ ≤ boxes p (fun b => ∑ w ∈ W, C w b) := by
      apply boxes_mono
      exact fun b hb => Local.box_cost h ha hn hq hm hc hz (box_fits hc hb)
    _ = ∑ w ∈ W, boxes p (C w) := boxes_sum p W (fun b w => C w b)
    _ ≤ ∑ _w ∈ W, p.cost * (1 + ((q%2 : ℕ) : ℚ)) := by
      apply sum_le_sum
      intro w hw
      exact charge_le hc (Nat.gcd_pos_of_pos_left w hq)
        (freq_pos ha.1 hq (by omega) (h.valid.1 _ (mem_filter.mp hw).1)) q
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      have hcard : W.card ≤ (M+1)/29 := by
        rw [Nat.le_div_iff_mul_le (by decide),mul_comm]; exact h.valid.2.2
      have := cost_pos hc
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

end Spectrum.Work29.Local
