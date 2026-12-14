module

public import Spectrum.Task4.Coordinates

@[expose] public section

/-! Exact Farey calculation for a single replacement, including the
identity replacement at the top. -/
namespace Spectrum.Work4
open Reduction Finset

variable {M q f k : ℕ} {t L : ℝ} {p : ℤ}

theorem partner_safe (h : (q : ℝ)*t - p = L / k) (hk : 0 < k)
    (small : 2*L ≤ 1) : L ≤ distance (k*q) t := by
  let z := round (((k*q : ℕ) : ℝ)*t)
  have eq : ((k*q : ℕ) : ℝ)*t = ((k : ℤ)*p : ℤ) + (L : ℝ) := by
    push_cast
    have h' := (eq_div_iff (by positivity : (k : ℝ) ≠ 0)).mp h
    linarith
  change L ≤ |((k*q : ℕ) : ℝ)*t - z|
  rw [eq]
  rcases le_or_gt z ((k : ℤ)*p) with le | gt
  · have hz : (z : ℝ) ≤ ((k : ℤ)*p : ℤ) := by exact_mod_cast le
    exact le_trans (by linarith) (le_abs_self _)
  · have hz : (((k : ℤ)*p : ℤ) : ℝ)+1 ≤ z := by
      exact_mod_cast (show (k : ℤ)*p+1 ≤ z by omega)
    exact le_trans (by linarith) (neg_le_abs _)

def replaceSpeed (M q k : ℕ) : Speeds := insert (k*q) ((Icc 1 M).erase q)

theorem one_peak (hq : 2 ≤ q) (qm : q ≤ M) (large : M < 2*q)
    (hk : 1 ≤ k) (first : FirstUnit M (M-q) f)
    (cap : f ≤ k*(M-q+1)) :
    Peak (replaceSpeed M q k) ((k : ℝ)/(k*q+f)) := by
  have hp : 0 < q := by omega
  have hfp : 0 < f := by have := first.1; omega
  have denom : 0 < (k : ℝ)*q+f := by positivity
  let x := (k : ℝ)/(k*q+f)
  have xp : 0 < x := by unfold x; positivity
  have eq : x*((k : ℝ)*q+f) = k := div_mul_cancel₀ _ denom.ne'
  have base : 1 ≤ x*((M : ℝ)+1) := by
    have br : (k : ℝ)*q+f ≤ k*((M : ℝ)+1) := by
      exact_mod_cast (show k*q+f ≤ k*(M+1) by
        rw [show M+1 = q+(M-q+1) by omega, mul_add]; omega)
    apply le_of_mul_le_mul_right _ (show 0 < (k : ℝ) by positivity)
    nlinarith only [eq, mul_le_mul_of_nonneg_left br xp.le]
  constructor
  · have cp := Nat.isCoprime_iff_coprime.mpr first.2.1
    rw [Nat.sub_sub_self qm] at cp
    obtain ⟨u,z,huz⟩ := cp
    let p := -u
    have inv : (f : ℤ)*p+1 = z*q := by unfold p; linarith
    let t := ((p : ℝ)+x/k)/q
    have hy : (q : ℝ)*t - p = x/k := by unfold t; field_simp; ring
    refine ⟨t, ?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · apply partner_safe hy hk
      have qr : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have : 2*(k : ℝ) ≤ k*q+f := by nlinarith
      apply le_of_mul_le_mul_right _ denom
      nlinarith only [eq, this]
    obtain ⟨ne, hv⟩ := mem_erase.mp hv
    obtain ⟨vp, vm⟩ := mem_Icc.mp hv
    refine retained_gap hp inv hy (by positivity) xp.le ?_ vp
      (by have := first.1; omega) ?_
    · apply le_of_mul_le_mul_right _ (show 0 < (k : ℝ) by positivity)
      rw [add_mul, mul_assoc (f : ℝ), div_mul_cancel₀ _ (by positivity)]
      linarith only [eq]
    · rintro ⟨d,rfl⟩
      rcases d with _ | _ | d
      · simp at vp
      · simp at ne
      · nlinarith
  · rintro ⟨t, ht⟩
    obtain ⟨s,p,r,good,rp,rm,cp,pos,bd⟩ := orient (show 0 < M by omega) t
    have hr : r = q := by
      by_contra ne
      have mem : r ∈ replaceSpeed M q k :=
        mem_insert_of_mem (mem_erase.mpr ⟨ne,mem_Icc.mpr ⟨rp,rm⟩⟩)
      have g : x < |(r : ℝ)*s - p| := (ht r mem).trans_le (good r p)
      rw [abs_of_nonneg pos] at g
      linarith only [base, bd, mul_lt_mul_of_pos_right g (by positivity : 0 < (M : ℝ)+1)]
    subst r
    let y := (q : ℝ)*s - p
    have g : x < (k : ℝ)*y := by
      rw [← partner_gap (t := s) (p := p) (q := q) rfl pos k]
      exact (ht _ (mem_insert_self _ _)).trans_le (good _ _)
    obtain ⟨F,lo,hi,cF,z,inv⟩ := inverse_window rp cp (M-q+1)
    have ne : F ≠ q := by
      rintro rfl
      simp [Nat.Coprime] at cF
      omega
    have mem : F ∈ replaceSpeed M q k :=
      mem_insert_of_mem (mem_erase.mpr ⟨ne,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
    have le : f ≤ F := by
      by_contra! lt
      apply first.2.2 F lo lt
      rwa [Nat.sub_sub_self qm]
    have fy : (F : ℝ)*y ≤ 1 := by
      have lm : (F : ℝ) ≤ M := by exact_mod_cast (show F ≤ M by omega)
      unfold y
      nlinarith
    have far : x*q < 1 - F*y := by
      rw [← forward_gap rp inv (t := s) rfl fy]
      exact mul_lt_mul_of_pos_right ((ht _ mem).trans_le (good _ _)) (by positivity)
    have fyle : (f : ℝ)*y ≤ F*y := mul_le_mul_of_nonneg_right (by exact_mod_cast le) pos
    nlinarith only [eq, mul_lt_mul_of_pos_left g (show 0 < (f : ℝ) by positivity),
      mul_lt_mul_of_pos_left (show x*q < 1 - f*y by linarith only [far,fyle])
        (by positivity : 0 < (k : ℝ))]

theorem realize_one (hM : 31 ≤ M) (hq : 2 ≤ q) (qm : q ≤ M) (large : M < 2*q)
    (hk : 1 ≤ k) (first : FirstUnit M (M-q) f)
    (lo : k*(M-q) < f) (hi : f ≤ k*(M-q+1)) :
    ∃ V, Valid M V ∧ (insertions (M+1) V).card ≤ 1 ∧ Low M V ∧
      Peak V ((k : ℝ)/(k*q+f)) := by
  let V := replaceSpeed M q k
  have peak := one_peak hq qm large hk first hi
  have ins : (insertions (M+1) V).card ≤ 1 := by
    refine le_trans ?_ (card_singleton (k*q)).le
    apply card_le_card
    intro v hv
    obtain ⟨h,hu⟩ := mem_filter.mp hv
    rcases mem_insert.mp h with h | h
    · exact mem_singleton.mpr h
    · have := (mem_Icc.mp (mem_erase.mp h).2).2
      omega
  have out : k*q ∉ (Icc 1 M).erase q := by
    intro h
    obtain ⟨ne,hm⟩ := mem_erase.mp h
    have := (mem_Icc.mp hm).2
    by_cases one : k = 1
    · simp [one] at ne
    · have := Nat.mul_le_mul_right q (show 2 ≤ k by omega)
      omega
  refine ⟨V, ⟨?_,?_,by omega⟩, ins, ?_, peak⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | h
    · positivity
    · exact (mem_Icc.mp (mem_erase.mp h).2).1
  · unfold V replaceSpeed
    rw [card_insert_of_notMem out, card_erase_of_mem (mem_Icc.mpr ⟨by omega, qm⟩),
      Nat.card_Icc]
    omega
  · have lt : (k : ℝ)/(k*q+f) < 1/(M : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast (show k*M < k*q+f by rw [Nat.mul_sub] at lo; omega)
    rintro ⟨t,ht⟩
    exact peak.2 ⟨t, fun v hv => lt.trans_le (ht v hv)⟩

theorem singleton : SingletonGoal := by
  rintro M hM x (⟨k,hk,rfl⟩ | ⟨a,k,f,ha,hma,hk,prod,first,lo,hi,rfl⟩)
  · have first : FirstUnit M (M-M) 1 := by simp [FirstUnit]; omega
    simpa using realize_one hM (by omega : 2 ≤ M) le_rfl (by omega) hk first
      (by simp) (by simpa using hk)
  · have eq : M-(M-a) = a := by omega
    exact realize_one hM (show 2 ≤ M-a by omega) (by omega) (by omega)
      (by omega : 1 ≤ k) (by rwa [eq]) (by rwa [eq]) (by rw [eq]; exact hi.le)

end Spectrum.Work4
