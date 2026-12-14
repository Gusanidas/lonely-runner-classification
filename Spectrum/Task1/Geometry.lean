module

public import Spectrum.Contracts
public import HalfPeriod

@[expose] public section

/-! The least multiplier, and the geometry common to all the boxes of a profile. -/
namespace Spectrum.Work1
open Reduction Finset

variable {M a q k w F : ℕ} {V : Speeds} {p : Profile} {b : Box}

/-- A successful witness bounds the least available multiplier, including a possible double. -/
theorem least_partner (hk : 2 ≤ k) (hm : M ≤ k*(M-a)) (hv : k*(M-a) ∈ V)
    (hb : PreliminaryBound M a k) : Preliminary M V a := by
  classical
  let P := fun j : ℕ => 2 ≤ j ∧ M ≤ j*(M-a) ∧ j*(M-a) ∈ V
  have h : ∃ j, P j := ⟨k, hk, hm, hv⟩
  obtain ⟨hj, hjm, hjv⟩ := Nat.find_spec h
  have hle := Nat.find_min' h (show P k from ⟨hk, hm, hv⟩)
  refine ⟨Nat.find h, hj, hjm, hjv, ?_, fun i hi hlt him hiv =>
    Nat.find_min h hlt ⟨hi, him, hiv⟩⟩
  rcases hb with ⟨rfl, ha⟩ | ⟨h3, ha⟩
  · exact Or.inl ⟨by omega, ha⟩
  rw [mul_assoc] at ha
  by_cases he : Nat.find h = 2
  · have := Nat.mul_le_mul_right a h3
    exact Or.inl ⟨he, by omega⟩
  have := Nat.mul_le_mul_right a hle
  exact Or.inr ⟨by omega, by rw [mul_assoc]; omega⟩

/-- The scale of a trial is a/Y. -/
def threshold (M a : ℕ) : ℚ :=
  if 100*a < 44*M then max (3*a) (14/25*M) else 2*a

theorem two_le_threshold (M a : ℕ) : 2*(a : ℚ) ≤ threshold M a := by
  unfold threshold
  split
  · exact le_trans (by linarith [(Nat.cast_nonneg (α := ℚ) a)]) (le_max_left _ _)
  · exact le_rfl

theorem threshold_pos (M : ℕ) (ha : 0 < a) : 0 < threshold M a :=
  lt_of_lt_of_le (by positivity) (two_le_threshold M a)

/-- Failure gives a bound even for retained multiples. -/
theorem threshold_le (hn : ¬ Preliminary M V a)
    (hk : 2 ≤ k) (hv : k*(M-a) ∈ V) : threshold M a ≤ (k : ℚ)*a := by
  unfold threshold
  split
  next h =>
    have hm : M ≤ k*(M-a) := by
      have := Nat.mul_le_mul_right (M-a) hk
      omega
    have hb : ¬ PreliminaryBound M a k := fun hb => hn (least_partner hk hm hv hb)
    have h3 : 3 ≤ k := by
      by_contra! hlt
      exact hb (Or.inl ⟨by omega, h⟩)
    have h56 : 56*M ≤ 100*k*a := le_of_not_gt fun he => hb (Or.inr ⟨h3, he⟩)
    have h56' : 56*(M : ℚ) ≤ 100*k*a := by exact_mod_cast h56
    exact max_le (by exact_mod_cast Nat.mul_le_mul_right a h3) (by linarith)
  next => exact_mod_cast Nat.mul_le_mul_right a hk

theorem center (h : Input M V) (ha : Hole M V a) (hn : ¬ Preliminary M V a)
    (hv : w ∈ V) (hd : M-a ∣ w) : (M-a : ℕ) ≤ (w : ℚ) * (a / threshold M a) := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 2 ≤ k := by
    have hw := h.valid.1 _ hv
    rcases k with _ | _ | k
    · simp at hw
    · simp [ha.2.2] at hv
    · omega
  rw [mul_comm] at hv
  rw [Nat.cast_mul, ← mul_div_assoc, le_div_iff₀ (threshold_pos M ha.1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (threshold_le hn hk hv) (by positivity)

theorem fit_bounds (hf : Fits p b) :
    1 ≤ coord b.l ∧ coord b.l < coord b.h ∧ coord b.h ≤ 187/100 ∧
    0 < b.width ∧ b.width ≤ 1 ∧ 0 < b.weight := by
  obtain ⟨hl, hlh, hh, hc, hcd, hw, -⟩ := hf
  have hd := hc.trans_le hcd
  unfold coord Box.width Box.weight
  refine ⟨?_, ?_, ?_, by positivity, ?_, by positivity⟩
  · rw [le_div_iff₀ (by norm_num), one_mul]; exact_mod_cast hl
  · gcongr
  · rw [div_le_iff₀ (by norm_num)]
    norm_num
    exact_mod_cast hh
  · rw [div_le_one (by positivity)]; exact_mod_cast hcd

theorem fit_at_ratio (hc : Checked p) (hf : Fits p b) {z : ℚ} (hz : p.covers z) :
    coord b.h * (z + b.width) ≤
      if z < 11/14 then max (3*z) (14/25*(1+z)) else 2*z := by
  have ht := hf.2.2.2.2.2.2
  dsimp only at ht
  obtain ⟨-, -, hh, hv, hv', -⟩ := fit_bounds hf
  have hlo := hz.1
  by_cases hl : p.lo < 11/14
  · rw [ite_eq_left hl] at ht
    have hhi := hc.2.2.2.1.resolve_right (not_le.mpr hl)
    rw [ite_eq_left (hz.2.trans_le hhi)]
    rcases le_total (14/61) z with h | h
    · apply le_trans _ (le_max_left _ _)
      nlinarith [mul_nonneg (sub_nonneg.mpr (max_le hlo h))
        (show 0 ≤ 3 - coord b.h by linarith)]
    · rw [max_eq_right (hlo.trans h)] at ht
      apply le_trans _ (le_max_right _ _)
      obtain ⟨hl',hlh,-⟩ := fit_bounds hf
      nlinarith [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ coord b.h - 14/25 by linarith)]
  · rw [ite_eq_right hl, max_eq_left (by linarith : 14/61 ≤ p.lo)] at ht
    rw [ite_eq_right (by linarith : ¬z < 11/14)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 2 - coord b.h by linarith)]

def trials (b : Box) (a q : ℕ) : Finset ℕ :=
  (Ioo a (a+q)).filter fun f => f.Coprime q ∧ (f-a)*b.d < q*b.c

theorem fit_trial (hc : Checked p) (hf : Fits p b) (hq : 0 < q) (hm : M = q+a)
    (hz : p.covers (a / (q : ℚ))) (hF : F ∈ trials b a q)
    {u : ℚ} (hu : u ≤ coord b.h) : u * F ≤ threshold M a := by
  have hd := hf.2.2.2.1.trans_le hf.2.2.2.2.1
  obtain ⟨hi, -, hdv⟩ := mem_filter.mp hF
  have hfa := (mem_Ioo.mp hi).1
  have hq' : (0 : ℚ) < q := by positivity
  have h1 : (F : ℚ) ≤ (a/(q : ℚ) + b.width)*q := by
    rw [add_mul, div_mul_cancel₀ _ hq'.ne', ← sub_le_iff_le_add', Box.width,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (b.c : ℚ)]
    rw [← Nat.cast_sub hfa.le]
    exact_mod_cast hdv.le
  have hfit := fit_at_ratio hc hf hz
  have he : (a : ℚ)/q < 11/14 ↔ 100*a < 44*M := by
    rw [div_lt_div_iff₀ hq' (by norm_num)]
    norm_cast
    omega
  have hM : (M : ℚ) = q+a := by exact_mod_cast hm
  calc
    _ ≤ coord b.h * F := mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ coord b.h * ((a/(q : ℚ) + b.width)*q) :=
      mul_le_mul_of_nonneg_left h1 (by unfold coord; positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_right hfit hq'.le)
      rw [if_congr he rfl rfl, threshold]
      split
      · rw [max_mul_of_nonneg _ _ hq'.le, hM]
        apply max_le_max <;> apply le_of_eq <;> field_simp
      · apply le_of_eq; field_simp

end Spectrum.Work1

/-! A strict obstruction has positive displacement. The modular condition controls
the top speed as well as the smaller retained speeds. -/
namespace Spectrum.Work1
open Reduction Finset

lemma exists_center {q F : ℕ} (hq : 0 < q) (h : F.Coprime q) :
    ∃ c, c < q ∧ q ∣ c * F + 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨(-((ZMod.unitOfCoprime F h)⁻¹ : (ZMod q)ˣ) : ZMod q).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have h1 : (((ZMod.unitOfCoprime F h)⁻¹ : (ZMod q)ˣ) : ZMod q) * (F : ZMod q) = 1 := by
    have := (ZMod.unitOfCoprime F h).inv_mul
    rwa [ZMod.coe_unitOfCoprime] at this
  rw [neg_mul, h1]; ring

lemma coprime_of_dvd_succ {q c F : ℕ} (h : q ∣ c * F + 1) : c.Coprime q := by
  have h1 : Nat.gcd c q ∣ c * F := Dvd.dvd.mul_right (Nat.gcd_dvd_left c q) F
  have h2 : Nat.gcd c q ∣ c * F + 1 := (Nat.gcd_dvd_right c q).trans h
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)


variable {M a q w F c : ℕ} {V : Speeds}

theorem centers (hq : 0 < q) : ∃ f : ℕ → ℕ, ∀ F, F.Coprime q →
    f F < q ∧ q ∣ f F * F + 1 := by
  have aux : ∀ F, ∃ c : ℕ, Nat.Coprime F q → c < q ∧ q ∣ c * F + 1 := by
    intro F
    by_cases h : F.Coprime q
    · obtain ⟨c, hc⟩ := exists_center hq h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  exact Classical.axiomOfChoice aux

/-- Strict version of Reduction.bad_point, before rescaling. -/
theorem displacement {N p : ℕ} {x : ℝ}
    (hq : 0 < q) (hqN : q < N) (hw : 0 < w) (hp : p.Coprime q)
    (hx0 : 0 ≤ x) (center : q ∣ w → (q : ℝ) ≤ w * x)
    (bad : distance w (time N q p x) < 1 / (N : ℝ)) :
    ∃ j : ℕ, 0 < j ∧ q ∣ p * w + Nat.gcd q w * j ∧
      |x * w - ((Nat.gcd q w * j : ℕ) : ℝ) * N| < q := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hNR : (0:ℝ) < N := by exact_mod_cast (lt_trans hq hqN)
  unfold distance at bad
  set a : ℤ := round ((w:ℝ) * time N q p x) with ha
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = a * q - p * w := ⟨_, rfl⟩
  have key : |x * w - (M:ℝ) * N| < q := by
    have h : x * w - (M:ℝ) * N = ((w:ℝ) * time N q p x - a) * (q * N) := by
      rw [hM]; unfold time; push_cast; field_simp; ring
    rw [h, abs_mul, abs_of_pos (mul_pos hqR hNR)]
    calc _ < 1/(N:ℝ) * (q*N) := mul_lt_mul_of_pos_right bad (by positivity)
      _ = q := by field_simp
  obtain ⟨k1, k2⟩ := abs_lt.mp key
  rcases lt_trichotomy M 0 with hneg | hzero | hpos
  · exfalso
    have h1 : (M:ℝ) ≤ -1 := by
      have : M ≤ -1 := by omega
      exact_mod_cast this
    have hqN' : (q:ℝ) < N := by exact_mod_cast hqN
    nlinarith [mul_nonneg hx0 hwR.le, mul_nonneg (sub_nonneg.mpr h1) hNR.le]
  · exfalso
    have hdiv : q ∣ w := by
      have h1 : (q:ℤ) ∣ (p:ℤ) * w := ⟨a, by rw [hM] at hzero; linarith⟩
      have h2 : q ∣ p * w := by exact_mod_cast h1
      exact hp.symm.dvd_of_dvd_mul_left h2
    have := center hdiv
    rw [hzero] at k2
    simp at k2
    linarith
  · have hg : ((Nat.gcd q w : ℕ):ℤ) ∣ M := by
      rw [hM]
      exact dvd_sub
        (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q w)) a)
        (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q w)) p)
    obtain ⟨k, hk⟩ := hg
    have hgpos : (0:ℤ) < (Nat.gcd q w : ℕ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left w hq
    have hkpos : 0 < k := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k = j + 1 := ⟨(k-1).toNat, by omega⟩
    refine ⟨j+1, by omega, ?_, ?_⟩
    · have : (q:ℤ) ∣ ((p * w + Nat.gcd q w * (j+1) : ℕ) : ℤ) :=
        ⟨a, by push_cast; rw [← hj, ← hk, hM]; ring⟩
      exact_mod_cast this
    · have hG : (((Nat.gcd q w * (j+1) : ℕ)) : ℝ) = (M:ℝ) := by
        rw [hk, hj]; push_cast; ring
      rwa [hG]

/-- A hit would require w ≤ jF, making its displacement at least q. -/
theorem retained (hq : 0 < q) (hm : M = q+a) (ha : 0 < a) (hF : a < F)
    (hc : q ∣ c*F+1) (hw : 0 < w) (hwM : w ≤ M)
    {x : ℝ} (hx : 0 ≤ x) (hxF : x*F ≤ a) (hcw : q ∣ w → (q : ℝ) ≤ w*x) :
    1 / (M : ℝ) ≤ distance w (time M q c x) := by
  by_contra! bad
  obtain ⟨j,hj,hd,he⟩ := displacement hq (by omega : q < M) hw
    (coprime_of_dvd_succ hc) hx hcw bad
  generalize hmj : Nat.gcd q w * j = m at hd he
  have hmp : 0 < m := hmj ▸ Nat.mul_pos (Nat.gcd_pos_of_pos_left w hq) hj
  have hwf : w ≤ F*m := by
    by_contra! hlt
    have hdiv := (Nat.modEq_iff_dvd' hlt.le).mp (LowSpectrum.hit_modEq hc hd).symm
    have := Nat.le_mul_of_pos_right F hmp
    have := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
    omega
  have hwf' : (w : ℝ) ≤ F*m := by exact_mod_cast hwf
  have hm' : (M : ℝ) = q+a := by exact_mod_cast hm
  have hqm : (q : ℝ) ≤ q*m := by exact_mod_cast Nat.le_mul_of_pos_right q hmp
  rw [hm'] at he
  linarith [(abs_lt.mp he).1, mul_le_mul_of_nonneg_left hwf' hx,
    mul_le_mul_of_nonneg_right hxF (Nat.cast_nonneg (α := ℝ) m)]

/-- The two finite exceptions use one centre and two tests, x = 0 and x = 1/k. -/
theorem exceptional (h : Input M V) (ha : Hole M V a) (he : M-a = 30)
    (hs : M = 31 ∨ M = 32) : Preliminary M V a := by
  have ha' := ha.1
  have hc : 30 ∣ 17*7+1 := by decide
  have hr : (insertions (M+1) V).card = 1 := by
    have := h.valid.2.2
    have := h.edited
    omega
  obtain ⟨w,hw⟩ := card_eq_one.mp hr
  have hwV : w ∈ V ∧ M+1 ≤ w := mem_filter.mp (hw.symm ▸ mem_singleton_self w :
    w ∈ insertions (M+1) V)
  have splitV : ∀ v ∈ V, v = w ∨ (v ≤ M ∧ ¬30 ∣ v) := by
    intro v hv
    by_cases hvM : M+1 ≤ v
    · have hv' : v ∈ insertions (M+1) V := mem_filter.mpr ⟨hv, hvM⟩
      rw [hw] at hv'
      exact Or.inl (mem_singleton.mp hv')
    · have := h.valid.1 _ hv
      have hn := ha.2.2
      rw [he] at hn
      refine Or.inr ⟨by omega, ?_⟩
      intro hd
      have : v = 30 := by omega
      exact hn (this ▸ hv)
  have hd : 30 ∣ w := by
    by_contra hn
    apply h.low
    refine ⟨time M 30 17 0, fun v hv => ?_⟩
    have hvd : ¬30 ∣ v := by rcases splitV v hv with rfl | hh; exact hn; exact hh.2
    by_contra! bad
    obtain ⟨j, hj, -, he'⟩ := displacement (by decide : 0 < 30) (by omega : 30 < M)
      (h.valid.1 _ hv) (coprime_of_dvd_succ hc) (le_refl (0 : ℝ))
      (fun hd => (hvd hd).elim) bad
    have hm : (1 : ℝ) ≤ ↑(Nat.gcd 30 v * j) := by
      exact_mod_cast (show 1 ≤ Nat.gcd 30 v * j from Nat.mul_pos (Nat.gcd_pos_of_pos_left v (by decide : 0 < 30)) hj)
    have hMr : (31 : ℝ) ≤ M := by exact_mod_cast h.size
    rw [Nat.cast_ofNat] at he'
    nlinarith [(abs_lt.mp he').1]
  obtain ⟨k,rfl⟩ := hd
  have hk : 2 ≤ k := by omega
  have hk7 : k*a < 7 := by
    by_contra! hn
    have hk' : (0 : ℝ) < k := by positivity
    apply h.low
    refine ⟨time M 30 17 (1/k), fun v hv => ?_⟩
    rcases splitV v hv with rfl | ⟨hvM, hvd⟩
    · by_contra! bad
      have eq : ((30*k : ℕ) : ℝ) * (1/k) = 30 := by push_cast; field_simp
      obtain ⟨j,hj,-,he'⟩ := displacement (by decide : 0 < 30) (by omega : 30 < M)
        (h.valid.1 _ hv) (coprime_of_dvd_succ hc) (by positivity)
        (fun _ => by simpa using eq.ge) bad
      have h2 : (2 : ℝ) ≤ ↑(Nat.gcd 30 (30*k) * j) := by
        rw [Nat.gcd_eq_left (dvd_mul_right 30 k)]
        exact_mod_cast (show 2 ≤ 30*j by omega)
      have hMr : (31 : ℝ) ≤ M := by exact_mod_cast h.size
      rw [Nat.cast_ofNat] at he'
      nlinarith [(abs_lt.mp he').1]
    · apply retained (by decide) (by omega) ha' (by omega) hc (h.valid.1 _ hv) hvM
        (by positivity) _ (fun d => (hvd d).elim)
      rw [one_div_mul_eq_div, div_le_iff₀ hk', mul_comm]
      exact_mod_cast hn
  refine least_partner (k := k) hk ?_ ?_ ?_
  · rw [he, mul_comm]; omega
  · rw [he, mul_comm]; exact hwV.1
  · by_cases h2 : k = 2
    · exact Or.inl ⟨h2, by omega⟩
    exact Or.inr ⟨by omega, by rw [mul_assoc]; omega⟩


/-- Adapt the short-period injection to a general rational width c/d. -/
theorem lift_count {m d : ℕ} {b : Box} (hD' : 0 < b.d) (hq : 0 < q)
    (S : Finset ℕ) (p : ℕ → ℕ)
    (hF : ∀ F ∈ S, d ≤ F ∧ b.d * (F-d) < q*b.c ∧ q ∣ p F * F + 1) :
    (S.filter (fun F => q ∣ p F * w + m)).card ≤ b.lifts (Nat.gcd q w) := by
  let D := b.d
  have hD : 0 < D := hD'
  let g := Nat.gcd q w
  let L := q / g
  have lg : L * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q w)
  have hL : 0 < L := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q w))
    (Nat.gcd_pos_of_pos_left w hq)
  rw [← card_range (b.lifts (Nat.gcd q w))]
  apply card_le_card_of_injOn (fun F => (F-d)/L)
  · intro F h
    obtain ⟨hs, -⟩ := mem_filter.mp h
    have half := (hF F hs).2.1
    rw [Finset.mem_coe, mem_range, Nat.div_lt_iff_lt_mul hL]
    have hceil : g*b.c ≤ D * (b.lifts (Nat.gcd q w)) := by
      unfold g Box.lifts
      change Nat.gcd q w*b.c ≤ D * ((Nat.gcd q w*b.c + D - 1) / D)
      have := Nat.div_add_mod (Nat.gcd q w * b.c + D - 1) D
      have := Nat.mod_lt (Nat.gcd q w * b.c + D - 1) hD
      omega
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le D)
    calc
      D * (F-d) < q*b.c := half
      _ = L * (g*b.c) := by rw [← mul_assoc,lg]
      _ ≤ L * (D * (b.lifts (Nat.gcd q w))) := Nat.mul_le_mul_left L hceil
      _ = _ := by ring
  · intro F h G h' heq
    obtain ⟨hs, hm⟩ := mem_filter.mp h
    obtain ⟨hs', hm'⟩ := mem_filter.mp h'
    have hmod : p F * w + m ≡ p G * w + m [MOD q] :=
      (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr hm').symm
    have hp : p F ≡ p G [MOD L] :=
      Nat.ModEq.cancel_right_div_gcd hq (Nat.ModEq.add_right_cancel' m hmod)
    have hdiv : L ∣ q := ⟨g, lg.symm⟩
    have hf := (hF F hs).2.2
    have hg := (hF G hs').2.2
    have hcop : Nat.gcd L (p G) = 1 := by
      have h₁ : Nat.gcd L (p G) ∣ p G * G := (Nat.gcd_dvd_right _ _).mul_right _
      have h₂ := (Nat.gcd_dvd_left L (p G)).trans (hdiv.trans hg)
      exact Nat.dvd_one.mp ((Nat.dvd_add_right h₁).mp h₂)
    have he : p G * F + 1 ≡ p G * G + 1 [MOD L] :=
      ((hp.symm.mul_right F).add_right 1).trans
        ((Nat.modEq_zero_iff_dvd.mpr (hdiv.trans hf)).trans
          (Nat.modEq_zero_iff_dvd.mpr (hdiv.trans hg)).symm)
    have hfg := Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 he)
    have hfg' : F-d ≡ G-d [MOD L] := by
      apply Nat.ModEq.add_right_cancel' d
      rw [Nat.sub_add_cancel (hF F hs).1, Nat.sub_add_cancel (hF G hs').1]
      exact hfg
    have h₁ := Nat.div_add_mod (F-d) L
    have h₂ := Nat.div_add_mod (G-d) L
    have hmEq : (F-d)%L = (G-d)%L := hfg'
    change (F-d)/L = (G-d)/L at heq
    rw [heq, hmEq] at h₁
    have := (hF F hs).1
    have := (hF G hs').1
    omega

end Spectrum.Work1

/-! Exact finite integration of rational step functions. At every cut we use the
value from the left. This makes the envelope convention (l,h] automatic. -/
namespace Spectrum.Work1
open Finset

variable {p : Profile} {b : Box}

def boxes (p : Profile) (f : Box → ℚ) := (p.boxes.map f).sum

theorem boxes_mono {f g : Box → ℚ} (h : ∀ b ∈ p.boxes, f b ≤ g b) :
    boxes p f ≤ boxes p g := by
  unfold boxes
  generalize p.boxes = l at *
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem boxes_congr {f g : Box → ℚ} (h : ∀ b ∈ p.boxes, f b = g b) :
    boxes p f = boxes p g := by rw [boxes, boxes, List.map_congr_left h]

theorem boxes_add (p : Profile) (f g : Box → ℚ) :
    boxes p (fun b => f b + g b) = boxes p f + boxes p g := by
  unfold boxes
  induction p.boxes with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem boxes_mul (p : Profile) (c : ℚ) (f : Box → ℚ) :
    boxes p (fun b => c * f b) = c * boxes p f := by
  unfold boxes
  induction p.boxes with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem boxes_sum {ι : Type} (p : Profile) (s : Finset ι) (f : Box → ι → ℚ) :
    boxes p (fun b => ∑ i ∈ s, f b i) = ∑ i ∈ s, boxes p (fun b => f b i) := by
  unfold boxes
  induction p.boxes with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

theorem box_fits (hc : Checked p) (hb : b ∈ p.boxes) : Fits p b :=
  hc.2.2.2.2.1 b hb

theorem edge_mem (hb : b ∈ p.boxes) : b.l ∈ p.edges ∧ b.h ∈ p.edges := by
  simp only [Profile.edges, List.mem_toFinset, List.mem_flatMap]
  exact ⟨⟨b, hb, by simp⟩, ⟨b, hb, by simp⟩⟩

theorem edge_bounds (hc : Checked p) {s : ℕ} (hs : s ∈ p.edges) :
    1 ≤ coord s ∧ coord s ≤ 187/100 := by
  simp only [Profile.edges, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  obtain ⟨b, hb, he⟩ := hs
  obtain ⟨hl,hlh,hh,-⟩ := fit_bounds (box_fits hc hb)
  rcases he with rfl | rfl
  · exact ⟨hl,hlh.le.trans hh⟩
  · exact ⟨hl.trans hlh.le, hh⟩

theorem cost_pos (hc : Checked p) : 0 < p.cost := by
  have := hc.1
  unfold Profile.cost Profile.b₀
  positivity

theorem base_bounds (hc : Checked p) : 0 < p.b₀ ∧ p.b₀ ≤ 1 := by
  have := hc.1
  unfold Profile.b₀
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- Lengths of the cells ending at the cuts in E. -/
structure Grid (E : Finset ℚ) where
  d : ℚ → ℚ
  pos : ∀ u ∈ E, 0 ≤ d u
  cdf : ∀ s ∈ E, (∑ u ∈ E, if u ≤ s then d u else 0) = max 0 s

theorem grid_exists (E : Finset ℚ) : Nonempty (Grid E) := by
  induction E using Finset.induction_on_max with
  | empty => exact ⟨⟨fun _ => 0, by simp, by simp⟩⟩
  | insert a E ha ih =>
    obtain ⟨G⟩ := ih
    have hn : a ∉ E := fun h => (ha _ h).false
    let D := max 0 a - ∑ u ∈ E, G.d u
    have hD : 0 ≤ D := by
      apply sub_nonneg.mpr
      rcases E.eq_empty_or_nonempty with rfl | hE
      · simp
      have hm := G.cdf _ (E.max'_mem hE)
      rw [sum_congr rfl (g := fun u => G.d u) (fun u hu =>
        ite_eq_left (E.le_max' u hu))] at hm
      rw [hm]
      exact max_le_max le_rfl (ha _ (E.max'_mem hE)).le
    let d := fun u => if u = a then D else G.d u
    have hd : ∀ u ∈ E, d u = G.d u := fun u hu => ite_eq_right (ha u hu).ne
    refine ⟨⟨d, ?_, ?_⟩⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | h
      · simpa [d] using hD
      · rw [hd u h]; exact G.pos _ h
    · intro s hs
      rw [sum_insert hn]
      rcases mem_insert.mp hs with rfl | h
      · rw [sum_congr rfl (g := fun u => G.d u) (fun u hu => by
          rw [ite_eq_left (ha u hu).le,hd u hu])]
        simp [d,D]
      · rw [ite_eq_right (not_le.mpr (ha _ h)), zero_add, ← G.cdf s h]
        exact sum_congr rfl fun u hu => by rw [hd _ hu]

variable {E : Finset ℚ}
theorem Grid.length (G : Grid E) {l h : ℚ} (hl : l ∈ E) (hh : h ∈ E) (hl0 : 0 ≤ l) :
    (∑ u ∈ E, if l < u ∧ u ≤ h then G.d u else 0) = max 0 (h-l) := by
  rcases le_total l h with he | he
  · rw [max_eq_right (sub_nonneg.mpr he)]
    have hl' := G.cdf _ hl
    have hh' := G.cdf _ hh
    rw [max_eq_right hl0] at hl'
    rw [max_eq_right (hl0.trans he)] at hh'
    refine Eq.trans ?_ (congrArg₂ (· - ·) hh' hl')
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro u hu
    split_ifs <;> grind
  · rw [max_eq_left (sub_nonpos.mpr he)]
    exact sum_eq_zero fun u hu => ite_eq_right (by grind)

def arc (y η : ℚ) (j : ℕ) (u : ℚ) : Prop :=
  (j-η)/y < u ∧ u ≤ (j+η)/y

instance (y η : ℚ) (j : ℕ) (u : ℚ) : Decidable (arc y η j u) := by
  unfold arc; infer_instance

theorem Grid.clip (G : Grid E) {y η : ℚ} {j : ℕ} (hl : coord b.l ∈ E)
    (hh : coord b.h ∈ E) (hj : (j-η)/y ∈ E) (hk : (j+η)/y ∈ E) :
    (∑ u ∈ E, if (coord b.l < u ∧ u ≤ coord b.h) ∧ arc y η j u then G.d u else 0)
      = b.clip y η j := by
  have hm : max (coord b.l) ((j-η)/y) ∈ E := by rcases max_choice (coord b.l) ((j-η)/y) with h | h <;> rw [h] <;> assumption
  have hn : min (coord b.h) ((j+η)/y) ∈ E := by rcases min_choice (coord b.h) ((j+η)/y) with h | h <;> rw [h] <;> assumption
  rw [Box.clip, ← G.length hm hn (le_max_of_le_left (by unfold coord; positivity))]
  simp only [max_lt_iff, le_min_iff, arc, and_assoc, and_left_comm, and_comm]

end Spectrum.Work1
