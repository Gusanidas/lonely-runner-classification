module

public import Spectrum.Task4.Descent

@[expose] public section

/-! An upper bound from two active speeds. Inside a cell with fixed
integer parts, maximize the separation by intersecting affine bounds.
The Bézout identity at the crossing will identify a unit directly. -/
namespace Spectrum.Work4
open Reduction Finset

variable {M v w a k q F : ℕ} {V : Speeds} {K : ℕ → ℕ} {x L t : ℝ}

/-- Integer relation at an intersection of opposite slopes. -/
def Cross (v w : ℕ) (L : ℝ) : Prop :=
  ∃ i j : ℤ, ((v : ℝ)+w)*L = ((v : ℤ)*i + w*j : ℤ)

theorem Cross.symm (c : Cross v w L) : Cross w v L := by
  obtain ⟨i,j,h⟩ := c
  exact ⟨j,i,by rw [add_comm, h,add_comm]⟩

private lemma within {v : ℕ} {n : ℤ} (left : L ≤ (v : ℝ)*t-n)
    (right : L ≤ (n : ℝ)+1-v*t) : L ≤ distance v t := by
  unfold distance
  set z := round ((v : ℝ)*t)
  rcases le_or_gt z n with le | gt
  · have h : (z : ℝ) ≤ n := by exact_mod_cast le
    exact le_trans (by linarith) (le_abs_self _)
  · have h : (n : ℝ)+1 ≤ z := by exact_mod_cast (show n+1 ≤ z by omega)
    exact le_trans (by linarith) (neg_le_abs _)

/-- Improve a strict witness to an attained crossing. There is no
global compactness hypothesis, and the two indices may coincide. -/
theorem crossing (pos : ∀ v ∈ V, 0 < v) (ne : V.Nonempty)
    (strict : ∃ t, ∀ v ∈ V, x < distance v t) :
    ∃ L, x < L ∧ Reaches V L ∧ ∃ v ∈ V, ∃ w ∈ V, Cross v w L := by
  obtain ⟨t,good⟩ := strict
  let n (i : ℕ) := ⌊(i : ℝ)*t⌋
  let B (i j : ℕ) := ((i : ℝ)*((n j : ℝ)+1) - j*(n i : ℝ))/((i : ℝ)+j)
  have rp (i : ℕ) (hi : i ∈ V) : 0 < (i : ℝ) := by exact_mod_cast pos i hi
  have left (i : ℕ) (hi : i ∈ V) : x < (i : ℝ)*t - n i := by
    have h := (good i hi).trans_le (round_le _ (n i))
    rwa [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at h
  have right (i : ℕ) (hi : i ∈ V) : x < (n i : ℝ)+1-i*t := by
    have h := (good i hi).trans_le (round_le _ (n i+1))
    rw [Int.cast_add,Int.cast_one,abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one _))] at h
    linarith
  obtain ⟨⟨v,w⟩,mem,minimal⟩ := exists_min_image (V ×ˢ V) (fun p => B p.1 p.2) (ne.product ne)
  obtain ⟨hv,hw⟩ := mem_product.mp mem
  let L := B v w
  have vp := rp v hv
  have wp := rp w hw
  have eq : ((v : ℝ)+w)*L = v*((n w : ℝ)+1)-w*(n v : ℝ) :=
    mul_div_cancel₀ _ (by positivity)
  have best (i j : ℕ) (hi : i ∈ V) (hj : j ∈ V) :
      L*((i : ℝ)+j) ≤ i*((n j : ℝ)+1) - j*(n i : ℝ) :=
    (le_div_iff₀ (add_pos (rp i hi) (rp j hj))).mp (minimal (i,j) (mem_product.mpr ⟨hi,hj⟩))
  refine ⟨L,?_,?_,v,hv,w,hw,n w+1,-n v,?_⟩
  · apply lt_of_mul_lt_mul_left _ (add_pos vp wp).le
    nlinarith only [eq,mul_lt_mul_of_pos_left (left v hv) wp,
      mul_lt_mul_of_pos_left (right w hw) vp]
  · let s := (L+(n v : ℝ))/v
    have sv : (v : ℝ)*s = L+(n v : ℝ) := mul_div_cancel₀ _ vp.ne'
    have sw : (w : ℝ)*s = (n w : ℝ)+1-L := by
      apply mul_left_cancel₀ vp.ne'
      nlinarith only [eq,congrArg (fun z : ℝ => (w : ℝ)*z) sv]
    refine ⟨s, fun i hi => within (n := n i) ?_ ?_⟩
    · apply le_of_mul_le_mul_left _ wp
      nlinarith only [best i w hi hw,congrArg (fun z : ℝ => (i : ℝ)*z) sw]
    · apply le_of_mul_le_mul_left _ vp
      nlinarith only [best v i hv hi,congrArg (fun z : ℝ => (i : ℝ)*z) sv]
  · push_cast
    linarith only [eq]

/-- At a level between the top and the threshold, every changed speed
(including the top) lies less than half a unit below its multiplier. -/
def High (M : ℕ) (K : ℕ → ℕ) (v : ℕ) : Prop :=
  v = K 1*M ∨ ∃ a, Row M K a ∧ v = K (a+1)*(M-a)

theorem speed_split (pair : Paired M V K) (hv : v ∈ V) :
    v < M ∨ High M K v := by
  rw [pair.image] at hv
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
  obtain ⟨lo,hi⟩ := mem_Ico.mp hd
  by_cases top : d = 1
  · exact Or.inr (Or.inl (by simp [top]))
  have pos := pair.positive d lo (by omega)
  by_cases one : K d = 1
  · left; rw [one,one_mul]; omega
  refine Or.inr (Or.inr ⟨d-1,⟨by omega,by omega,?_⟩,?_⟩)
  · rw [Nat.sub_add_cancel lo]; omega
  · rw [Nat.sub_add_cancel lo,show M-(d-1) = M+1-d by omega]

structure Between (M : ℕ) (K : ℕ → ℕ) (L : ℝ) : Prop where
  size : 31 ≤ M
  pos : 0 < L
  above : (K 1 : ℝ) < (K 1*M+1)*L
  below : (M : ℝ)*L < 1

theorem Between.base (h : Between M K L) (kp : 1 ≤ K 1) :
    1 < ((M : ℝ)+1)*L := by
  have k : (1 : ℝ) ≤ K 1 := by exact_mod_cast kp
  nlinarith only [h.above,h.below,mul_le_mul_of_nonneg_left (sub_nonneg.mpr h.below.le)
    (sub_nonneg.mpr k)]

theorem Between.high (h : Between M K L) (pair : Paired M V K) (hv : High M K v) :
    ∃ k : ℕ, (k : ℝ)-1/2 < v*L ∧ (v : ℝ)*L < k ∧
      ((v = K 1*M ∧ k = K 1) ∨ ∃ a, Row M K a ∧ v = k*(M-a) ∧ k = K (a+1)) := by
  have hm := h.size
  have kp := pair.positive 1 (by omega) (by omega)
  have lp := h.pos
  rcases hv with rfl | ⟨a,r,rfl⟩
  · refine ⟨K 1,?_,?_,.inl ⟨rfl,rfl⟩⟩ <;> rw [Nat.cast_mul]
    · have ml : (31 : ℝ) ≤ M := by exact_mod_cast hm
      nlinarith [h.below,h.above]
    · nlinarith only [mul_lt_mul_of_pos_left h.below (show (0 : ℝ) < K 1 by positivity)]
  · have k := r.2.2
    have b : 2*(K (a+1) : ℝ)*(a+1) ≤ M := by exact_mod_cast (row_bound pair r).1
    refine ⟨K (a+1),?_,?_,.inr ⟨a,r,rfl,rfl⟩⟩ <;> rw [Nat.cast_mul,Nat.cast_sub r.2.1.le]
    · nlinarith only [mul_lt_mul_of_pos_left (h.base kp) (show (0 : ℝ) < K (a+1) by positivity),
        mul_le_mul_of_nonneg_right b lp.le,h.below]
    · nlinarith only [mul_lt_mul_of_pos_left h.below (show (0 : ℝ) < K (a+1) by positivity),
        show 0 ≤ (K (a+1) : ℝ)*a*L by positivity]

private lemma gap_integer {z : ℤ} {k : ℕ} (lo : (k : ℝ)-1 < z) (hi : (z : ℝ) < k+1) :
    z = k := by
  have a : (k : ℤ)-1 < z := by exact_mod_cast lo
  have b : z < (k : ℤ)+1 := by exact_mod_cast hi
  omega

private lemma no_two_small (h : Between M K L) (kp : 1 ≤ K 1)
    (vp : 0 < v) (wp : 0 < w) (vm : v < M) (wm : w < M)
    (c : Cross v w L) : False := by
  obtain ⟨i,j,eq⟩ := c
  have lp := h.pos
  have vl : (v : ℝ) < M := by exact_mod_cast vm
  have wl : (w : ℝ) < M := by exact_mod_cast wm
  have one : (v : ℤ)*i+w*j = (↑(1 : ℕ) : ℤ) := by
    apply gap_integer <;> rw [← eq,Nat.cast_one]
    · have : 0 < ((v : ℝ)+w)*L := by positivity
      linarith
    · nlinarith [h.below]
  rw [one,Int.cast_natCast,Nat.cast_one] at eq
  rcases le_or_gt (v+w) M with le | gt
  · have vr : (v : ℝ)+w ≤ M := by exact_mod_cast le
    nlinarith [h.below]
  · have vr : (M : ℝ)+1 ≤ v+w := by exact_mod_cast (show M+1 ≤ v+w by omega)
    nlinarith [h.base kp]

private lemma no_two_high (h : Between M K L) (pair : Paired M V K)
    (vh : High M K v) (wh : High M K w) (c : Cross v w L) : False := by
  obtain ⟨i,j,eq⟩ := c
  obtain ⟨k,kl,ku,_⟩ := h.high pair vh
  obtain ⟨l,ll,lu,_⟩ := h.high pair wh
  have g : (v : ℤ)*i+w*j = (↑(k+l : ℕ) : ℤ) := by
    apply gap_integer <;> rw [← eq,Nat.cast_add] <;> linarith
  rw [g,Int.cast_natCast,Nat.cast_add] at eq
  linarith

/-- Exactly one active speed is a retained speed below M. Its value F
also serves as the inverse parameter for the active row. -/
theorem active_row (h : Between M K L) (valid : Valid M V) (pair : Paired M V K)
    (active : ∃ v ∈ V, ∃ w ∈ V, Cross v w L) :
    ∃ a F : ℕ, Row M K a ∧ 0 < F ∧
      ((F : ℝ) + ↑(K (a+1)*(M-a) : ℕ))*L = K (a+1) ∧
      ∃ i j : ℤ, (F : ℤ)*i + ↑(K (a+1)*(M-a) : ℕ)*j = K (a+1) := by
  have hm := h.size
  have kp := pair.positive 1 (by omega) (by omega)
  have mix : ∃ v w, 0 < v ∧ v < M ∧ High M K w ∧ Cross v w L := by
    obtain ⟨v,hv,w,hw,c⟩ := active
    have vp := valid.1 _ hv
    have wp := valid.1 _ hw
    rcases speed_split pair hv with vm | vh <;> rcases speed_split pair hw with wm | wh
    · exact (no_two_small h kp vp wp vm wm c).elim
    · exact ⟨v,w,vp,vm,wh,c⟩
    · exact ⟨w,v,wp,wm,vh,c.symm⟩
    · exact (no_two_high h pair vh wh c).elim
  obtain ⟨v,w,vp,vm,wh,i,j,eq⟩ := mix
  obtain ⟨k,kl,ku,wk⟩ := h.high pair wh
  have lp := h.pos
  have vl : (v : ℝ) < M := by exact_mod_cast vm
  have g : (v : ℤ)*i+w*j = k := by
    apply gap_integer <;> rw [← eq] <;> nlinarith [h.below]
  rw [g,Int.cast_natCast] at eq
  rcases wk with ⟨rfl,rfl⟩ | ⟨a,r,rfl,rfl⟩
  · rw [Nat.cast_mul] at eq
    have one : (1 : ℝ) ≤ v := by exact_mod_cast vp
    nlinarith [h.above]
  · exact ⟨a,v,r,vp,eq,i,j,g⟩

/-- Cancel the common divisor in the integer relation. The remaining
factor of F is coprime to the missing speed q. -/
theorem crossing_unit (fp : 0 < F) {i j : ℤ}
    (eq : (F : ℤ)*i + ↑(k*q : ℕ)*j = k) : (F/F.gcd k).Coprime q := by
  let g := F.gcd k
  let b := F/g
  let c := k/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ fp
  have ef : (g : ℤ)*b = F := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left F k)
  have ek : (g : ℤ)*c = k := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right F k)
  rw [Nat.cast_mul,← ef,← ek] at eq
  have ed : (b : ℤ)*i = c*(1-(q : ℤ)*j) := by
    apply mul_left_cancel₀ (by positivity : (g : ℤ) ≠ 0)
    linear_combination eq
  have bc : IsCoprime (b : ℤ) (c : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd gp)
  obtain ⟨z,hz⟩ := bc.dvd_of_dvd_mul_left (show (b : ℤ) ∣ c*(1-(q : ℤ)*j) from ⟨i,ed.symm⟩)
  apply Nat.isCoprime_iff_coprime.mp
  change IsCoprime (b : ℤ) (q : ℤ)
  exact ⟨z,j,by linarith⟩

theorem full_unit (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1))
    (lo : K (a+1)*a < F) (hi : F < K (a+1)*(a+1))
    (cop : (F/F.gcd (K (a+1))).Coprime (M-a)) : F.Coprime (M-a) := by
  let k := K (a+1)
  let g := F.gcd k
  let b := F/g
  have kp : 2 ≤ k := r.2.2
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gb : g*b = F := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have gk : g ∣ k := Nat.gcd_dvd_right _ _
  have le := Nat.le_of_dvd (by omega : 0 < k) gk
  change k*a < F at lo
  change F < k*(a+1) at hi
  have one : g = 1 := by
    by_contra ne
    have two : 2 ≤ g := by omega
    have ab : a < b := by
      by_contra! h
      have := Nat.mul_le_mul le h
      omega
    have three : 3 ≤ k := by
      by_contra! lt
      rw [show g = 2 by omega] at gb
      rw [show k = 2 by omega] at hi
      omega
    have lt : k*a < b := unit_exclusion hm valid pair low r gt three ab cop
    have := Nat.mul_le_mul_right b two
    nlinarith [Nat.le_mul_of_pos_right k r.1]
  change b.Coprime (M-a) at cop
  rw [one,one_mul] at gb
  rwa [← gb]

theorem crossing_bounds (h : Between M K L) (pair : Paired M V K) (r : Row M K a)
    (fp : 0 < F) (eq : ((F : ℝ) + ↑(K (a+1)*(M-a) : ℕ))*L = K (a+1)) :
    K (a+1)*a < F ∧ F < K (a+1)*(a+1) ∧ K 1 < K (a+1) ∧
      L = (K (a+1) : ℝ)/(K (a+1)*((M-a : ℕ) : ℝ)+F) := by
  have hm := h.size
  have hp := pair.positive 1 (by omega) (by omega)
  have k := r.2.2
  have kp : (0 : ℝ) < K (a+1) := by positivity
  have lp := h.pos
  rw [Nat.cast_mul] at eq
  have val : L = (K (a+1) : ℝ)/(K (a+1)*((M-a : ℕ) : ℝ)+F) := by
    apply (eq_div_iff (by positivity : (K (a+1) : ℝ)*((M-a : ℕ) : ℝ)+F ≠ 0)).mpr
    linarith only [eq]
  have large : (K 1 : ℝ)/(K 1*M+1) < L :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith only [h.above])
  have hi := candidate_upper hp r.2.1 (large.trans_eq val) (show 0 < K (a+1) by omega)
  rw [Nat.cast_sub r.2.1.le] at eq
  have lo : K (a+1)*a < F := by
    have l : (K (a+1) : ℝ)*a < F := by
      apply lt_of_mul_lt_mul_right _ lp.le
      linarith only [eq,mul_lt_mul_of_pos_left h.below kp]
    exact_mod_cast l
  refine ⟨lo,hi,?_,val⟩
  by_contra! le
  have le' : (K (a+1) : ℝ) ≤ K 1 := by exact_mod_cast le
  have gap : (K (a+1) : ℝ)*a+1 ≤ F := by
    exact_mod_cast (show K (a+1)*a+1 ≤ F by omega)
  nlinarith only [eq,h.above,mul_le_mul_of_nonneg_right gap lp.le,
    mul_le_mul_of_nonneg_right le' (sub_nonneg.mpr h.below.le)]

theorem upper (M : ℕ) (V : Speeds) (K : ℕ → ℕ) (hm : 31 ≤ M) (valid : Valid M V)
    (pair : Paired M V K) (low : Low M V) (x : ℝ)
    (tx : (K 1 : ℝ)/(K 1*M+1) ≤ x) (strict : ∃ t, ∀ v ∈ V, x < distance v t) :
    ∃ y, Candidate M K y ∧ x < y := by
  classical
  have kp := pair.positive 1 (by omega) (by omega)
  have ne : V.Nonempty := card_pos.mp (by rw [valid.2.1]; omega)
  obtain ⟨L,xl,reach,active⟩ := crossing valid.1 ne strict
  have large := tx.trans_lt xl
  have h : Between M K L := by
    refine ⟨hm,lt_trans (by positivity) large,?_,?_⟩
    · rw [mul_comm _ L]
      exact (div_lt_iff₀ (by positivity)).mp large
    · by_contra! ge
      have le : 1/(M : ℝ) ≤ L := (div_le_iff₀ (by positivity)).mpr (by linarith)
      obtain ⟨t,g⟩ := reach
      exact low ⟨t,fun v hv => le.trans (g v hv)⟩
  obtain ⟨a,F,r,fp,eq,i,j,bez⟩ := active_row h valid pair active
  obtain ⟨lo,hi,gt,val⟩ := crossing_bounds h pair r fp eq
  have cop := full_unit hm valid pair low r gt lo hi (crossing_unit fp bez)
  have hk := r.2.2
  by_cases two : K (a+1) = 2
  · have f : F = 2*a+1 := by rw [two] at lo hi; omega
    refine ⟨L,Or.inr (Or.inr ⟨by omega,?_,a,r,two,by rwa [← f]⟩),xl⟩
    rw [val,two,f,Nat.cast_sub r.2.1.le]
    push_cast
    congr 1
    ring
  have ex : ∃ f, a < f ∧ f.Coprime (M-a) :=
    ⟨F,(Nat.le_mul_of_pos_left a (by omega : 0 < K (a+1))).trans_lt lo,cop⟩
  let f := Nat.find ex
  have first : FirstUnit M a f := ⟨(Nat.find_spec ex).1,(Nat.find_spec ex).2,
    fun j aj jf cj => Nat.find_min ex jf ⟨aj,cj⟩⟩
  have le : f ≤ F := Nat.find_min' ex ⟨(Nat.le_mul_of_pos_left a
    (by omega : 0 < K (a+1))).trans_lt lo,cop⟩
  have lf : L ≤ (K (a+1) : ℝ)/(K (a+1)*((M-a : ℕ) : ℝ)+f) := by
    rw [val]
    have : 0 < f := by have := first.1; omega
    gcongr
  exact ⟨_,Or.inr (Or.inl ⟨a,f,r,by omega,first,rfl,large.trans_le lf⟩),xl.trans_le lf⟩

end Spectrum.Work4

namespace Spectrum.Work4
open Reduction

variable {M a F v q : ℕ} {K : ℕ → ℕ} {V : Speeds} {L t : ℝ} {z p : ℤ}

/-- The correction l - v L is less than half a period for all
accelerated speeds. At a failed endpoint the integer part vanishes. -/
theorem phase_constraint (fp : 0 < F) (inv : (F : ℤ)*p+1 = z*q)
    (ht : t*F = (z : ℝ)-L) (fl : (F : ℝ)*L < 1/2)
    (bad : distance v t < L) {l : ℕ} (lower : (l : ℝ)-1/2 < v*L)
    (upper : (v : ℝ)*L < l) :
    (F : ℤ) ∣ (v : ℤ)-l*q ∧ (l : ℝ)-v*L < F*L := by
  let b := round ((v : ℝ)*t)
  let j : ℤ := v*z-b*F-l
  have near : |(j : ℝ) + ((l : ℝ)-v*L)| < F*L := by
    have scale : ((v : ℝ)*t-b)*F = (j : ℝ) + ((l : ℝ)-v*L) := by
      unfold j
      push_cast
      linear_combination (v : ℝ)*ht
    rw [← scale,abs_mul,abs_of_pos (show (0 : ℝ) < F by positivity),mul_comm (F : ℝ) L]
    exact mul_lt_mul_of_pos_right bad (by positivity)
  obtain ⟨le,ri⟩ := abs_lt.mp near
  have je : j = 0 := by
    have h1 : (-1 : ℤ) < j := by exact_mod_cast (show (-1 : ℝ) < j by linarith)
    have h2 : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
    omega
  constructor
  · refine ⟨b*q-v*p,?_⟩
    unfold j at je
    linear_combination (v : ℤ)*inv + (q : ℤ)*je
  · simpa [je] using ri

theorem small_safe (pair : Paired M V K) (r : Row M K a)
    (lo : a < F) (inv : (F : ℤ)*p+1 = z*↑(M-a : ℕ))
    (ht : t*F = (z : ℝ)-L) (h : Between M K L) (vp : 0 < v) (vm : v < M)
    (mem : v ∈ V) : L ≤ distance v t := by
  let q := M-a
  have am := r.2.1
  have qp : 0 < q := by omega
  have fp : 0 < F := by omega
  have ir : (F : ℝ)*p+1 = (z : ℝ)*q := by exact_mod_cast inv
  have y : (F : ℝ)*((q : ℝ)*t-p) + q*L = 1 := by
    linear_combination (q : ℝ)*ht - ir
  have pos : 0 ≤ (q : ℝ)*t-p := by
    apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < F by positivity)
    have qm : (q : ℝ) ≤ M := by exact_mod_cast (Nat.sub_le M a)
    linarith only [y,h.below,mul_le_mul_of_nonneg_right qm h.pos.le]
  refine retained_gap qp inv rfl pos h.pos.le y.le vp (by omega) ?_
  rintro ⟨d,hd⟩
  have small := (row_bound pair r).2
  have de : d = 1 := by
    have dp : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hd; omega)
    by_contra ne
    have := Nat.mul_le_mul_left q (show 2 ≤ d by omega)
    omega
  rw [de,mul_one] at hd
  have ret := pair.retained (a+1) (by omega) (by omega)
  rw [show M+1-(a+1) = v by omega] at ret
  have := ret.mp mem
  have := r.2.2
  omega

/-- An earlier partner can only cause the exempt triple obstruction.
It cannot occur above the target's closed window. -/
theorem high_safe (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1))
    (lo : K (a+1)*a < F) (cop : F.Coprime (M-a))
    (inv : (F : ℤ)*p+1 = z*↑(M-a : ℕ)) (ht : t*F = (z : ℝ)-L)
    (h : Between M K L) (fl : (F : ℝ)*L < 1/2)
    (eq : ((F : ℝ) + ↑(K (a+1)*(M-a) : ℕ))*L = K (a+1))
    (vh : High M K v) : L ≤ distance v t := by
  by_contra! bad
  have am := r.2.1
  have af := (Nat.le_mul_of_pos_left a (by have := r.2.2; omega : 0 < K (a+1))).trans_lt lo
  obtain ⟨l,left,right,wk⟩ := h.high pair vh
  obtain ⟨dvd,lt⟩ := phase_constraint (by omega) inv ht fl bad left right
  rcases wk with ⟨rfl,rfl⟩ | ⟨e,s,rfl,rfl⟩
  · apply top_free hm valid pair low r gt af cop
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_mul,Nat.cast_sub am.le] at dvd
    rw [Nat.cast_mul]
    convert dvd using 1
    ring
  have em := s.2.1
  have ep := s.1
  have kp := s.2.2
  have diff : (F : ℤ) ∣ (K (e+1) : ℤ)*(a-e : ℤ) := by
    rw [Nat.cast_mul,Nat.cast_sub em.le,Nat.cast_sub am.le] at dvd
    convert dvd using 1
    ring
  have short : K (e+1)*e < F := by
    rw [Nat.cast_mul,Nat.cast_sub em.le] at lt
    have sr : (K (e+1) : ℝ)*e < F := by
      apply lt_of_mul_lt_mul_right _ h.pos.le
      nlinarith only [lt,mul_lt_mul_of_pos_left h.below
        (show (0 : ℝ) < K (e+1) by positivity)]
    exact_mod_cast sr
  rcases lt_trichotomy e a with ea | same | ae
  · have d : F ∣ K (e+1)*(a-e) := by
      apply Int.ofNat_dvd.mp
      rwa [Nat.cast_mul,Nat.cast_sub ea.le]
    obtain ⟨two,_,ex⟩ := descent hm valid pair low r gt F e ⟨af,cop,s,ea,d,short⟩
    rw [two] at lo
    omega
  · subst e
    linarith only [eq,lt]
  · have d : F ∣ K (e+1)*(e-a) := by
      apply Int.ofNat_dvd.mp
      rw [Nat.cast_mul,Nat.cast_sub ae.le,← neg_sub,mul_neg]
      exact dvd_neg.mpr diff
    have le := Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt ae)) d
    exact short.not_ge (le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

theorem row_reaches (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1))
    (lo : K (a+1)*a < F) (cop : F.Coprime (M-a))
    (val : L = (K (a+1) : ℝ)/(K (a+1)*((M-a : ℕ) : ℝ)+F))
    (large : (K 1 : ℝ)/(K 1*M+1) < L) : Reaches V L := by
  have hp := pair.positive 1 (by omega) (by omega)
  have am := r.2.1
  have kp := r.2.2
  have fp : 0 < F := by omega
  have lp : 0 < L := lt_trans (by positivity) large
  have eq : ((F : ℝ) + ↑(K (a+1)*(M-a) : ℕ))*L = K (a+1) := by
    rw [Nat.cast_mul,add_comm,val,mul_div_cancel₀ _ (by positivity)]
  have h : Between M K L := by
    refine ⟨hm,lp,?_,?_⟩
    · rw [mul_comm _ L]
      exact (div_lt_iff₀ (by positivity)).mp large
    · rw [Nat.cast_mul,Nat.cast_sub am.le] at eq
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) (K (a+1)))
      nlinarith only [eq,mul_lt_mul_of_pos_right
        (show (K (a+1) : ℝ)*a < F by exact_mod_cast lo) lp]
  have fl : (F : ℝ)*L < 1/2 := by
    have hi := candidate_upper hp am (large.trans_eq val) (show 0 < K (a+1) by omega)
    have bound := (row_bound pair r).1
    have fm : 2*(F : ℝ) < M := by exact_mod_cast (show 2*F < M by nlinarith)
    nlinarith only [mul_lt_mul_of_pos_right fm lp,h.below]
  obtain ⟨u,z,hu⟩ := Nat.isCoprime_iff_coprime.mpr cop
  have inv : (F : ℤ)*(-u)+1 = z*↑(M-a : ℕ) := by linarith
  let t := ((z : ℝ)-L)/F
  have ht : t*F = (z : ℝ)-L := div_mul_cancel₀ _ (by positivity)
  refine ⟨t,fun v hv => ?_⟩
  rcases speed_split pair hv with vm | vh
  · exact small_safe pair r ((Nat.le_mul_of_pos_left a (by omega : 0 < K (a+1))).trans_lt lo)
      inv ht h (valid.1 v hv) vm hv
  · exact high_safe hm valid pair low r gt lo cop inv ht h fl eq vh

theorem attain (M : ℕ) (V : Speeds) (K : ℕ → ℕ) (hm : 31 ≤ M) (valid : Valid M V)
    (pair : Paired M V K) (low : Low M V) (x : ℝ) (cand : Candidate M K x)
    (large : (K 1 : ℝ)/(K 1*M+1) < x) : Reaches V x := by
  rcases cand with eq | ⟨a,f,r,gt,first,val,_⟩ | ⟨one,val,a,r,two,cop⟩
  · exact (large.ne eq.symm).elim
  · have k : K 1 < K (a+1) := by omega
    exact row_reaches hm valid pair low r k
      (unit_exclusion hm valid pair low r k (by omega) first.1 first.2.1)
      first.2.1 val large
  · refine row_reaches hm valid pair low r (by omega) (by rw [two]; omega) cop ?_ large
    rw [two,val,Nat.cast_sub r.2.1.le]
    push_cast
    congr 1
    ring

end Spectrum.Work4
