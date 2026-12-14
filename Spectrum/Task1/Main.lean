module

public import Spectrum.Task1.Occupation
public import Spectrum.Task1.Arithmetic

@[expose] public section

/-! Turn failure of a partner into a cover, then sum first over the trial
parameters and finally over the insertions. -/
namespace Spectrum.Work1
open Reduction Finset

variable {p : Profile} {b : Box} {M a q F c w : ℕ} {u : ℚ} {V : Speeds}

def freq (M a q w : ℕ) : ℚ := a / threshold M a * w / (Nat.gcd q w * (M : ℚ))

theorem freq_pos (ha : 0 < a) (hq : 0 < q) (hM : 0 < M) (hw : 0 < w) :
    0 < freq M a q w := by
  have := threshold_pos M ha
  have := Nat.gcd_pos_of_pos_left w hq
  unfold freq
  positivity

theorem parity (hc : c.Coprime q) {j : ℕ} (hd : q ∣ c*w + Nat.gcd q w*j) :
    Nat.gcd q w ≠ 1 ∨ q%2 = 1 ∨ j%2 = 1 := by
  by_cases hg : Nat.gcd q w = 1
  swap
  · exact Or.inl hg
  by_cases he : 2 ∣ q
  swap
  · exact Or.inr (Or.inl (by omega))
  have ho := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hc.coprime_dvd_right he))
  have hw := Nat.odd_iff.mp (Nat.coprime_two_right.mp ((show q.Coprime w from hg).symm.coprime_dvd_right he))
  have h := he.trans hd
  rw [hg,one_mul] at h
  have hcw : c*w%2 = 1 := by rw [Nat.mul_mod, ho, hw]
  omega

theorem base_le (hc : Checked p) (hq : 0 < q) (hm : M = q+a)
    (hz : p.covers (a / (q : ℚ))) : q / (M : ℚ) ≤ p.b₀ := by
  have hl := hc.1
  have hm' : (M : ℚ) = q+a := by exact_mod_cast hm
  have hM : (0 : ℚ) < M := by linarith [(show (0 : ℚ) < q by positivity), Nat.cast_nonneg (α := ℚ) a]
  rw [Profile.b₀, div_le_div_iff₀ hM (by positivity)]
  linarith [(le_div_iff₀ (by positivity : (0 : ℚ) < q)).mp hz.1]

theorem bad_arc (hc : Checked p) (hq : 0 < q) (ha : 0 < a) (hm : M = q+a)
    (hz : p.covers (a / (q : ℚ))) (hu : u ≤ 187/100) (hw : 0 < w)
    (hcp : c.Coprime q) (hx : 0 ≤ (a / threshold M a * u : ℚ))
    (hcw : q ∣ w → (q : ℚ) ≤ w * (a / threshold M a * u))
    (bad : distance w (time M q c (↑(a / threshold M a * u : ℚ))) < 1 / (M : ℝ)) :
    ∃ j ∈ indices q (Nat.gcd q w) (freq M a q w),
      arc (freq M a q w) (p.b₀/Nat.gcd q w) j u ∧ q ∣ c*w + Nat.gcd q w*j := by
  obtain ⟨j,hj,hd,hh⟩ := displacement hq (by omega : q < M) hw hcp
    (by exact_mod_cast hx) (fun d => by exact_mod_cast hcw d) bad
  let g := Nat.gcd q w
  let y := freq M a q w
  have hg : 0 < g := Nat.gcd_pos_of_pos_left w hq
  have hM : 0 < M := by omega
  have hy : 0 < y := freq_pos ha hq hM hw
  have hh' : |a / threshold M a * u * w - (↑(g*j) : ℚ) * M| < q := by
    exact_mod_cast hh
  have hxy : |u*y-j| < p.b₀/g := by
    have he : u*y-j = (a / threshold M a * u * w - (↑(g*j) : ℚ) * M)/(g*(M : ℚ)) := by
      change u*(a / threshold M a * w / (g * (M : ℚ))) - j = _
      rw [Nat.cast_mul]; field_simp
    rw [he,abs_div,abs_of_pos (by positivity : (0 : ℚ) < g*M)]
    apply lt_of_lt_of_le (div_lt_div_of_pos_right hh' (by positivity))
    rw [mul_comm (g : ℚ), ← div_div]
    exact div_le_div_of_nonneg_right (base_le hc hq hm hz) (by positivity)
  obtain ⟨h1,h2⟩ := abs_lt.mp hxy
  have hle : p.b₀/g ≤ 1 := (div_le_one (by positivity)).mpr
    ((base_bounds hc).2.trans (by exact_mod_cast (show 1 ≤ g by omega)))
  have htop : (j : ℚ) ≤ 2*↑⌈y⌉₊+1 := by
    nlinarith [Nat.le_ceil y]
  refine ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,by exact_mod_cast htop⟩,parity hcp hd⟩, ?_,hd⟩
  change arc y (p.b₀/g) j u
  exact ⟨(div_lt_iff₀ hy).mpr (by linarith), (le_div_iff₀ hy).mpr (by linarith)⟩

theorem trial_cover (h : Input M V) (ha : Hole M V a) (hn : ¬ Preliminary M V a)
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
    have hh := center h ha hn hw (he.symm ▸ hd)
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


theorem point_cost (h : Input M V) (ha : Hole M V a) (hn : ¬ Preliminary M V a)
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
    obtain ⟨w,hw,j,hj,hju,hd⟩ := trial_cover h ha hn hq hm hc hz hf hu f hc' hF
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

theorem box_cost (h : Input M V) (ha : Hole M V a) (hn : ¬ Preliminary M V a)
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
      exact mul_le_mul_of_nonneg_left (point_cost h ha hn hq hm hc hz hf hact) hd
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

theorem window_upper (h : Input M V) (ha : Hole M V a) (hn : ¬ Preliminary M V a)
    (hq : 0 < q) (hm : M = q+a) (hc : Checked p) (hz : p.covers (a / (q : ℚ))) :
    p.windowMass a q ≤ p.cost * (1 + ((q%2 : ℕ) : ℚ)) * (((M+1)/32 : ℕ) : ℚ) := by
  let W := insertions (M+1) V
  let C := fun w => charge p q (Nat.gcd q w) (freq M a q w)
  calc
    _ ≤ boxes p (fun b => ∑ w ∈ W, C w b) := by
      apply boxes_mono
      exact fun b hb => box_cost h ha hn hq hm hc hz (box_fits hc hb)
    _ = ∑ w ∈ W, boxes p (C w) := boxes_sum p W (fun b w => C w b)
    _ ≤ ∑ _w ∈ W, p.cost * (1 + ((q%2 : ℕ) : ℚ)) := by
      apply sum_le_sum
      intro w hw
      exact charge_le hc (Nat.gcd_pos_of_pos_left w hq)
        (freq_pos ha.1 hq (by omega) (h.valid.1 _ (mem_filter.mp hw).1)) q
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      have hcard : W.card ≤ (M+1)/32 := by
        rw [Nat.le_div_iff_mul_le (by decide),mul_comm]; exact h.valid.2.2
      have := cost_pos hc
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

end Spectrum.Work1

/-! From the two bounds on the total mass to the least available partner. -/
namespace Spectrum.Work1
open Reduction

variable {M q a : ℕ} {V : Speeds} {p : Profile}

theorem quick_of_short (h : 32*101*2^q.primeFactors.card + 99*(1+q%2)*(q+1) <
    32*(19*q.totient)) : Quick q := by
  have hr : (32 : ℝ)*101*2^q.primeFactors.card + 99*(1+((q%2 : ℕ) : ℝ))*(q+1) <
      32*(19*(q.totient : ℝ)) := by exact_mod_cast h
  unfold Quick
  linarith [show (0 : ℝ) ≤ (1+((q%2 : ℕ) : ℝ))*(q+1) by positivity]

theorem budget (hq : 0 < q) (hm : M = q+a) (hc : Checked p) (hz : p.covers (a / (q : ℚ))) :
    32 * p.cost * (((M+1)/32 : ℕ) : ℚ) ≤ 26/5 * p.mass * (q+1) := by
  have hp := hc.2.2.2.2.2.2.2.1
  have hpos := cost_pos hc
  have hmass := hc.2.2.2.2.2.1
  have hM : (M : ℚ) = q+a := by exact_mod_cast hm
  have hM0 : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hz' := (div_lt_iff₀ (by positivity : (0 : ℚ) < q)).mp hz.2
  have hpc : p.cost * M ≤ 26/5 * p.mass * q := by
    have hle : (M : ℚ) ≤ (1+p.hi)*q := by linarith
    exact (mul_le_mul_of_nonneg_left hle hpos.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hp (by positivity))
  have h1 : p.cost ≤ 26/5*p.mass := by
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < q)
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show q ≤ M by omega)) hpos.le) hpc
  have hd : (((M+1)/32 : ℕ) : ℚ) * 32 ≤ M+1 := by exact_mod_cast Nat.div_mul_le_self (M+1) 32
  linarith [mul_le_mul_of_nonneg_left hd hpos.le]

theorem quick_contradiction (h : Input M V) (ha : Hole M V a)
    (hn : ¬ Preliminary M V a) (hq : 0 < q) (hm : M = q+a) (hc : Checked p)
    (hz : p.covers (a / (q : ℚ))) (ht : Quick q) : False := by
  have hlow := mass_lower hc hq a
  have hupp := window_upper h ha hn hq hm hc hz
  have hmass := hc.2.2.2.2.2.1
  have htotal := hc.2.2.2.2.2.2.1
  have hε : (0 : ℚ) ≤ 1+((q%2 : ℕ) : ℚ) := by positivity
  have hb : 19*p.total ≤ 101*p.mass := by linarith
  have ht' : 19*(26/5 : ℚ)*(1+((q%2 : ℕ) : ℚ))*(q+1) <
      32*(19*(q.totient : ℚ)-101*2^q.primeFactors.card) := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact ht
  linarith only [hlow,hupp,mul_le_mul_of_nonneg_right (budget hq hm hc hz) hε,
    mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℚ) ≤ 2^q.primeFactors.card),
    mul_lt_mul_of_pos_left ht' (by linarith : 0 < p.mass)]

/-- Checked profiles force a least preliminary partner for every eligible hole. -/
theorem result : Spectrum.Task1 := by
  rintro ⟨ps,hps,hcover,hshort⟩ M V h a ha he
  let q := M-a
  have hq : 0 < q := Nat.sub_pos_of_lt ha.2.1
  have hqM : q < M := Nat.sub_lt (by omega) ha.1
  have hm : M = q+a := (Nat.sub_add_cancel ha.2.1.le).symm
  by_cases hf : 6*q ≤ M
  · exact (full_period h ha he hf).elim
  by_contra hn
  by_cases ht : Quick q
  · have h5 : (a : ℚ)/q < 5 := by
      rw [div_lt_iff₀ (by positivity)]
      exact_mod_cast (show a < 5*q by omega)
    obtain ⟨p,hp,hz⟩ := hcover _ (by positivity) h5
    exact quick_contradiction h ha hn hq hm (hps p hp) hz ht
  have hsmall : q < 50000 := lt_of_not_ge fun hq' => ht (quick_large hq' he)
  rcases hshort q M hq hsmall hqM h.size (lt_of_not_ge hf)
    (le_of_not_gt fun hh => ht (quick_of_short hh)) with ⟨h30,hs⟩ | ⟨p,hp,hz,hlt⟩
  · exact hn (exceptional h ha h30 hs)
  rw [show M-q = a by omega] at hz hlt
  exact hlt.not_ge (window_upper h ha hn hq hm (hps p hp) hz)

end Spectrum.Work1
