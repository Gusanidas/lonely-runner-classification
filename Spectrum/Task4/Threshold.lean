module

public import Spectrum.Task4.Coordinates
public import TopRule
public import Adjacent
public import Top

@[expose] public section

/-! Threshold trials, sufficiency of both arithmetic tests and the finite candidate set. -/

namespace Spectrum.Work4
open Reduction

variable {M a e k F : ℕ} {V : Speeds} {K : ℕ → ℕ}

theorem speed_mem (pair : Paired M V K) (he : e < M) : K (e+1)*(M-e) ∈ V := by
  rw [pair.image]
  exact Finset.mem_image.mpr ⟨e+1, Finset.mem_Ico.mpr ⟨by omega,by omega⟩,
    by rw [show M+1-(e+1) = M-e by omega]⟩

theorem row_bound (pair : Paired M V K) (r : Row M K a) :
    2*K (a+1)*(a+1) ≤ M ∧ 4*a < M := by
  obtain ⟨ha,hm,hk⟩ := r
  have h := pair.product (a+1) (by omega) (by omega) hk
  constructor <;> nlinarith

theorem row_of_absent (pair : Paired M V K) (ha : 0 < a) (hm : a < M)
    (absent : M-a ∉ V) : Row M K a := by
  have ret := pair.retained (a+1) (by omega) (by omega)
  rw [show M+1-(a+1) = M-a by omega] at ret
  have := mt ret.mpr absent
  have := pair.positive (a+1) (by omega) (by omega)
  exact ⟨ha,hm,by omega⟩

def Safe (M : ℕ) (V : Speeds) (s : ℝ) : Prop :=
  ∀ v ∈ V, ∀ w : ℤ, 1 ≤ |(v : ℝ)*s - w| * M

/-- Dirichlet at order M can return M itself. In this case the top
forces a nonzero error, so its inverse gives a bad denominator below M. -/
theorem bad_below (hm : 31 ≤ M) (pair : Paired M V K)
    (reach : Reaches V (1/(M : ℝ))) :
    ∃ (s : ℝ) (p : ℤ) (q : ℕ), Safe M V s ∧ 0 < q ∧ q < M ∧
      IsCoprime p (q : ℤ) ∧ 0 ≤ (q : ℝ)*s - p ∧ ((q : ℝ)*s - p)*M < 1 := by
  obtain ⟨t,ht⟩ := reach
  obtain ⟨s,p,q,good,hq,qm,cp,pos,bd⟩ := orient (show 0 < M by omega) t
  have safe : Safe M V s := fun v hv w =>
    (div_le_iff₀ (by positivity : 0 < (M : ℝ))).mp ((ht v hv).trans (good v w))
  have lt : ((q : ℝ)*s - p)*M < 1 := by nlinarith
  rcases qm.eq_or_lt with rfl | h
  · have top : K 1*q ∈ V := by simpa using speed_mem pair (show 0 < q by omega)
    have g := safe _ top ((K 1 : ℤ)*p)
    rw [partner_gap rfl pos] at g
    have strict : 0 < (q : ℝ)*s - p := by
      apply lt_of_le_of_ne pos
      intro eq
      rw [← eq] at g
      norm_num at g
    obtain ⟨F,lo,hi,cf,z,inv⟩ := inverse_window hq cp 1
    have fm : F < q := by
      by_contra! h
      have fe : F = q := by omega
      rw [fe] at cf
      simp [Nat.Coprime] at cf
      omega
    have red : IsCoprime (-z) (F : ℤ) := by
      refine IsCoprime.neg_left ⟨(q : ℤ), -p, ?_⟩
      linarith
    have flow : (F : ℝ)*((q : ℝ)*s-p) < 1 := by
      have hf : (F : ℝ) < q := by exact_mod_cast fm
      nlinarith
    have new : ((F : ℝ)*(-s) - (-z : ℤ))*q = 1 - F*((q : ℝ)*s-p) := by
      have hi : (F : ℝ)*p+1 = (z : ℝ)*q := by exact_mod_cast inv
      push_cast
      linarith
    refine ⟨-s,-z,F,?_,lo,fm,red,?_,?_⟩
    · intro v hv w
      have gg := safe v hv (-w)
      rw [Int.cast_neg] at gg
      rw [mul_neg, ← abs_neg, neg_sub, sub_neg_eq_add, add_comm]
      simpa only [sub_neg_eq_add] using gg
    · apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (q : ℝ))
      linarith
    · linarith [mul_pos (show (0 : ℝ) < F by positivity) strict]
  · exact ⟨s,p,q,safe,hq,h,cp,pos,lt⟩

/-- The continuous variable is R/M in TOP_RULE. Only the positive
branch is possible for the target. -/
structure Trial (M : ℕ) (K : ℕ → ℕ) (a F : ℕ) (w : ℝ) : Prop where
  row : Row M K a
  lo : a ≤ F
  cop : F.Coprime (M-a)
  nonneg : 0 ≤ w
  target : (F : ℝ) ≤ (K (a+1) : ℝ)*a - ↑(K (a+1)*(M-a) : ℕ)*w
  safe : ∀ e, e < M → F ∣ K (e+1)*(a-e) → e ≤ a →
    (F : ℝ) ≤ |(K (e+1) : ℝ)*e - ↑(K (e+1)*(M-e) : ℕ)*w|

theorem trial_of_reaches (hm : 31 ≤ M) (pair : Paired M V K)
    (even : ∀ a, Row M K a → Even (M-a)) (reach : Reaches V (1/(M : ℝ))) :
    ∃ a F w, Trial M K a F w := by
  obtain ⟨s,p,q,safe,hq,qm,cp,pos,bd⟩ := bad_below hm pair reach
  let a := M-q
  have aq : M-a = q := by omega
  have row : Row M K a := by
    apply row_of_absent pair (by omega) (by omega)
    rw [aq]
    intro h
    exact bd.not_ge (by simpa [abs_of_nonneg pos] using safe q h p)
  obtain ⟨F,lo,hi,cf,z,inv⟩ := inverse_window hq cp a
  have fp : 0 < F := by omega
  have fm : F < M := by omega
  have mem : F ∈ V := by
    by_contra absent
    have r := row_of_absent pair (a := M-F) (by omega) (by omega)
      (by rwa [Nat.sub_sub_self fm.le])
    have ef := even _ r
    have eq := even _ row
    rw [Nat.sub_sub_self fm.le] at ef
    rw [aq] at eq
    exact Nat.prime_two.coprime_iff_not_dvd.mp
      (cf.coprime_dvd_left (even_iff_two_dvd.mp ef)) (even_iff_two_dvd.mp eq)
  let w := ((z : ℝ)-F*s)*M-1
  have ir : (F : ℝ)*p+1 = (z : ℝ)*q := by exact_mod_cast inv
  have wr : (q : ℝ)*w = a - F*(((q : ℝ)*s-p)*M) := by
    have ar : (a : ℝ)+q = M := by exact_mod_cast (show a+q=M by omega)
    unfold w
    linear_combination -(M : ℝ)*ir - ar
  have wp : 0 ≤ w := by
    have hf : (F : ℝ) < M := by exact_mod_cast fm
    have neg : (F : ℝ)*s-z ≤ 0 := by
      apply nonpos_of_mul_nonpos_left _ (by positivity : (0 : ℝ) < q)
      nlinarith
    have g := safe F mem z
    rw [abs_of_nonpos neg] at g
    unfold w
    linarith
  refine ⟨a,F,w,row,lo,by rwa [aq],wp,?_,?_⟩
  · have h := speed_mem pair row.2.1
    rw [aq] at h ⊢
    have g := safe _ h ((K (a+1) : ℤ)*p)
    rw [partner_gap rfl pos] at g
    push_cast
    nlinarith only [congrArg (fun x : ℝ => (K (a+1) : ℝ)*x) wr,
      mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) F)]
  · intro e em dvd le
    obtain ⟨c,hc⟩ := dvd
    let l := K (e+1)
    let v := l*(M-e)
    have vc : (v : ℤ) = (l : ℤ)*q + F*c := by
      have hd : (l : ℤ)*((a : ℤ)-e) = F*c := by
        rw [← Nat.cast_sub le]; exact_mod_cast hc
      have sum : (M : ℤ) = q+a := by omega
      unfold v
      rw [Nat.cast_mul,Nat.cast_sub em.le]
      linear_combination hd + (l : ℤ)*sum
    let b := (l : ℤ)*p+c*z
    have bi : (v : ℤ)*z = b*F + l := by
      unfold b
      linear_combination z*vc - (l : ℤ)*inv
    have br : (v : ℝ)*z = (b : ℝ)*F + l := by exact_mod_cast bi
    have vr : (v : ℝ) = (l : ℝ)*(M-e : ℝ) := by
      unfold v; rw [Nat.cast_mul, Nat.cast_sub em.le]
    have eq : (l : ℝ)*e - (v : ℝ)*w = ((v : ℝ)*s-b)*M*F := by
      unfold w
      linear_combination -(M : ℝ)*br + vr
    change (F : ℝ) ≤ |(l : ℝ)*e - (v : ℝ)*w|
    rw [eq, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M),
      abs_of_pos (by positivity : (0 : ℝ) < F)]
    exact le_mul_of_one_le_left (by positivity) (safe v (speed_mem pair em) b)

end Spectrum.Work4

namespace Spectrum.Work4
open Reduction Finset

variable {M a F : ℕ} {V : Speeds} {K : ℕ → ℕ} {w : ℝ}

theorem Trial.cap (tr : Trial M K a F w) : F ≤ K (a+1)*a := by
  have h := tr.target.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) tr.nonneg))
  exact_mod_cast h

theorem Trial.top (tr : Trial M K a F w) (dvd : F ∣ K 1*a) :
    (F : ℝ) ≤ (K 1 : ℝ)*M*w := by
  have h := tr.safe 0 (by have := tr.row.2.1; omega) (by simpa using dvd) (by omega)
  have pos := tr.nonneg
  simpa [abs_of_nonneg (by positivity : 0 ≤ (K 1 : ℝ)*M*w)] using h

theorem retained_sufficient (hm : 31 ≤ M) (pair : Paired M V K)
    (top : K 1 = 1) (test : RetainedTest M K) : Low M V := by
  intro reach
  obtain ⟨a,F,w,tr⟩ := trial_of_reaches hm pair (fun a r => (test a r).1) reach
  obtain ⟨ha,am,hk⟩ := tr.row
  obtain ⟨bound,small⟩ := row_bound pair tr.row
  have tgt := tr.target
  rw [Nat.cast_mul,Nat.cast_sub am.le] at tgt
  have wp := tr.nonneg
  rcases tr.lo.eq_or_lt with eq | lt
  · subst F
    have g := tr.top (dvd_mul_left _ _)
    rw [top,Nat.cast_one,one_mul] at g
    have cap : (K (a+1) : ℝ)*a < M := by
      exact_mod_cast (show K (a+1)*a < M by nlinarith)
    have ar : (0 : ℝ) < a := by positivity
    have mr : (a : ℝ) < M := by exact_mod_cast am
    have kr : (0 : ℝ) < K (a+1) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left tgt (Nat.cast_nonneg (α := ℝ) M),
      mul_le_mul_of_nonneg_left g (show 0 ≤ (K (a+1) : ℝ)*(M-a) by
        exact mul_nonneg kr.le (sub_nonneg.mpr mr.le)), mul_lt_mul_of_pos_right cap ar]
  obtain ⟨double,triple,ex⟩ := (test a tr.row).2 F lt tr.cap tr.cop
  have g := tr.safe 1 (by omega) (by rw [triple,← ex]; exact dvd_mul_left _ _) ha
  rw [double,Nat.cast_ofNat] at tgt
  rw [triple,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_ofNat,mul_one] at g
  have exr : 2*(F : ℝ) = 3*(a-1 : ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub ha]
    exact_mod_cast ex
  have fl : (a : ℝ) < F := by exact_mod_cast lt
  have al : (4 : ℝ)*a < M := by exact_mod_cast small
  have mp : (0 : ℝ) < M := by positivity
  have ml : (31 : ℝ) ≤ M := by exact_mod_cast hm
  have upper : 3*((M : ℝ)-1)*w < F+3 := by
    have fw : (2 : ℝ)*((M : ℝ)-a)*w ≤ 2*a-F := by linarith
    have aux : (3 : ℝ)*M*w ≤ 2*(2*a-F : ℝ) := by
      nlinarith only [fw,mul_le_mul_of_nonneg_right al.le wp]
    nlinarith
  rcases le_abs.mp g with h | h <;> nlinarith

/-- Convert a closed real endpoint to the integer comparisons in Kept. -/
theorem kept_of_endpoint {e : ℕ} (listed : Listed M K a F e)
    (wp : 0 ≤ w) (eq : (K (e+1) : ℝ)*e - ↑(K (e+1)*(M-e) : ℕ)*w = F)
    (tgt : (F : ℝ) ≤ (K (a+1) : ℝ)*a - ↑(K (a+1)*(M-a) : ℕ)*w)
    (safe : ∀ i, Listed M K a F i →
      (F : ℝ) ≤ |(K (i+1) : ℝ)*i - ↑(K (i+1)*(M-i) : ℕ)*w|) :
    Kept M K a F e ∧ w * ↑(K (e+1)*(M-e) : ℕ) = ↑(K (e+1)*e-F : ℕ) := by
  let d := K (e+1)*(M-e)
  let n := K (e+1)*e-F
  have dp : 0 < d := Nat.mul_pos (by have := listed.1.2.2; omega)
    (Nat.sub_pos_of_lt listed.1.2.1)
  have le : F ≤ K (e+1)*e := by
    exact_mod_cast (show (F : ℝ) ≤ K (e+1)*(e : ℝ) by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) wp])
  have wn : w*(d : ℝ) = n := by
    unfold n d
    rw [Nat.cast_sub le,Nat.cast_mul (m := K (e+1)) (n := e)]
    linarith
  refine ⟨⟨listed,le,?_,?_⟩,wn⟩
  · have l : F ≤ K (a+1)*a := by
      exact_mod_cast tgt.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) wp))
    change n*K (a+1)*(M-a) ≤ d*(K (a+1)*a-F)
    rw [mul_assoc]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_mul (m := d),Nat.cast_sub l,Nat.cast_mul (m := K (a+1)) (n := a),
      ← wn]
    nlinarith only [mul_le_mul_of_nonneg_right tgt (Nat.cast_nonneg (α := ℝ) d)]
  · intro i hi
    let v := K (i+1)*(M-i)
    let h := K (i+1)*i
    change F*d + v*n ≤ h*d ∨ F*d + h*d ≤ v*n
    have g : (F : ℝ) ≤ |(h : ℝ) - v*w| := by simpa only [h,Nat.cast_mul,v] using safe i hi
    rcases le_abs.mp g with pos | neg
    · left
      exact_mod_cast (show (F : ℝ)*d+v*n ≤ (h : ℝ)*d by
        rw [← wn]; nlinarith only [mul_le_mul_of_nonneg_right pos (Nat.cast_nonneg (α := ℝ) d)])
    · right
      exact_mod_cast (show (F : ℝ)*d+(h : ℝ)*d ≤ (v : ℝ)*n by
        rw [← wn]; nlinarith only [mul_le_mul_of_nonneg_right neg (Nat.cast_nonneg (α := ℝ) d)])

theorem changed_sufficient (hm : 31 ≤ M) (pair : Paired M V K)
    (test : ChangedTest M K) : Low M V := by
  classical
  intro reach
  have even (a : ℕ) (r : Row M K a) : Even (M-a) :=
    even_iff_two_dvd.mpr ((test a r).2.2.1 2 Nat.prime_two r.2.2)
  obtain ⟨a,F,w,tr⟩ := trial_of_reaches hm pair even reach
  have lt : F < K (a+1)*a := by
    refine tr.cap.lt_of_ne fun eq => ?_
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show K (a+1) ≠ 1 by
      have := tr.row.2.2; omega)
    have pf : p ∣ F := eq.symm ▸ pd.mul_right a
    exact pp.coprime_iff_not_dvd.mp (tr.cop.coprime_dvd_left pf)
      ((test a tr.row).2.2.1 p pp (Nat.le_of_dvd (by have := tr.row.2.2; omega) pd))
  let S := (range M).filter (Listed M K a F)
  have mem (i : ℕ) : i ∈ S ↔ Listed M K a F i :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_range.mpr h.1.2.1,h⟩⟩
  let H (i : ℕ) : ℝ := (K (i+1) : ℝ)*i
  let D (i : ℕ) : ℝ := ↑(K (i+1)*(M-i) : ℕ)
  have pos (i : ℕ) (hi : i ∈ S) : 0 < D i := by
    obtain ⟨_,im,hk⟩ := ((mem i).mp hi).1
    have := Nat.sub_pos_of_lt im
    unfold D
    positivity
  have hit : a ∈ S := (mem a).mpr ⟨tr.row,le_rfl,by simp⟩
  have good (i : ℕ) (hi : i ∈ S) : (F : ℝ) ≤ |H i - D i*w| := by
    obtain ⟨r,le,dvd⟩ := (mem i).mp hi
    exact tr.safe i r.2.1 dvd le
  obtain ⟨e,he,y,wy,eq,tgt,all⟩ := LowSpectrum.endpoint_ge (h := H) pos hit tr.target good
  obtain ⟨kept,yn⟩ := kept_of_endpoint ((mem e).mp he) (tr.nonneg.trans wy) eq tgt
    (fun i hi => all i ((mem i).mpr hi))
  obtain ⟨dvd,cap⟩ := (test a tr.row).2.2.2 F tr.lo lt tr.cop e kept
  have bound : (F : ℝ) ≤ K 1*M*y := (tr.top dvd).trans
    (mul_le_mul_of_nonneg_left wy (by positivity))
  rw [mul_assoc F] at cap
  have cap' : (K 1 : ℝ)*M*↑(K (e+1)*e-F : ℕ) < (F : ℝ)*D e := by
    unfold D; exact_mod_cast cap
  change y*D e = _ at yn
  rw [← yn, ← mul_assoc] at cap'
  exact cap'.not_ge (mul_le_mul_of_nonneg_right bound (pos e he).le)

end Spectrum.Work4

namespace Spectrum.Work4
open Reduction Finset

variable {M a k f : ℕ} {V : Speeds} {K : ℕ → ℕ}

/-- Split off the top and all changed rows. The optional exclusion
of M-1 is used by the adjacent-hole witness. -/
theorem speed_cases (pair : Paired M V K) {v : ℕ} (hv : v ∈ V) :
    (0 < v ∧ v < M) ∨ v = K 1*M ∨
    ∃ l e : ℕ, 2 ≤ l ∧ 0 < e ∧ e < M ∧ 2*l*(e+1) < M+1 ∧ v = l*(M-e) := by
  rw [pair.image] at hv
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
  obtain ⟨lo,hi⟩ := mem_Ico.mp hd
  by_cases top : d = 1
  · exact Or.inr (Or.inl (by simp [top]))
  by_cases ret : K d = 1
  · left; rw [ret,one_mul]; omega
  have pos := pair.positive d lo (by omega)
  have hk : 2 ≤ K d := by omega
  refine Or.inr (Or.inr ⟨K d,d-1,hk,by omega,by omega,?_,?_⟩)
  · rw [Nat.sub_add_cancel lo]
    exact pair.product d (by omega) (by omega) hk
  · rw [show M-(d-1) = M+1-d by omega]

theorem adjacent_excluded (hm : 31 ≤ M) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (r : Row M K a) : 2 ≤ a := by
  by_contra! h
  have eq : a = 1 := by have := r.1; omega
  subst a
  have absent : M-1 ∉ V := by
    have ret := pair.retained 2 (by omega) (by omega)
    rw [show M+1-2 = M-1 by omega] at ret
    exact mt ret.mp (by have : 2 ≤ K 2 := r.2.2; omega)
  apply low
  have rows : ∀ v ∈ V, (0 < v ∧ v+2 ≤ M) ∨ v = K 1*M ∨
      ∃ l e : ℕ, 2 ≤ l ∧ 0 < e ∧ e < M ∧ 2*l*(e+1) < M+1 ∧ v = l*(M-e) := by
    intro v hv
    rcases speed_cases pair hv with ⟨vp,vm⟩ | rest
    · have ne : v ≠ M-1 := by rintro rfl; contradiction
      exact Or.inl ⟨vp,by omega⟩
    · exact Or.inr rest
  exact ⟨_,LowSpectrum.adjacent_witness (by omega : 3 ≤ M) ch V rows⟩

theorem top_reaches (hm : 31 ≤ M) (pair : Paired M V K) :
    Reaches V ((K 1 : ℝ)/(K 1*M+1)) := by
  have hp := pair.positive 1 (by omega) (by omega)
  rcases hp.eq_or_lt with one | ch
  · rw [← one,Nat.cast_one,one_mul,← Nat.cast_add_one]
    refine ⟨1/((M+1 : ℕ) : ℝ),?_⟩
    intro v hv
    rw [pair.image] at hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    obtain ⟨lo,hi⟩ := mem_Ico.mp hd
    refine LonelyRunner.baseline_time (K := K) ?_ lo hi
    intro e he hem
    have pos := pair.positive e he (by omega)
    refine ⟨pos,?_⟩
    by_cases ret : K e = 1
    · simpa [ret] using hem
    have ne : e ≠ 1 := by rintro rfl; omega
    have := pair.product e (by omega) (by omega) (by omega)
    nlinarith
  · exact ⟨_,(LowSpectrum.top_witness (by omega : 2 ≤ M) ch V
      (fun _ hv => speed_cases pair hv)).2⟩

theorem candidate_upper (hp : 1 ≤ K 1) (am : a < M)
    (large : (K 1 : ℝ)/(K 1*M+1) < (k : ℝ)/(k*((M-a : ℕ) : ℝ)+f))
    (hk : 0 < k) : f < k*(a+1) := by
  have := Nat.sub_pos_of_lt am
  rw [div_lt_div_iff₀ (by positivity) (by positivity), Nat.cast_sub am.le] at large
  by_contra! h
  have h' : (k : ℝ)*(a+1) ≤ f := by exact_mod_cast h
  nlinarith only [large,mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) (K 1)),
    mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ K 1 by exact_mod_cast hp)
      (Nat.cast_nonneg (α := ℝ) k)]

theorem candidate_level (hm : 31 ≤ M) (pair : Paired M V K) (low : Low M V)
    {x : ℝ} (cand : Candidate M K x) (reach : Reaches V x) : Level M x := by
  have hp := pair.positive 1 (by omega) (by omega)
  rcases cand with eq | ⟨a,f,r,gt,first,rfl,large⟩ | ⟨_,eq,_⟩
  · exact Or.inl ⟨K 1,hp,eq⟩
  · obtain ⟨bound,small⟩ := row_bound pair r
    obtain ⟨ha,am,hk⟩ := r
    have lt : (K (a+1) : ℝ)/(K (a+1)*((M-a : ℕ) : ℝ)+f) < 1/(M : ℝ) := by
      by_contra! ge
      obtain ⟨t,ht⟩ := reach
      exact low ⟨t,fun v hv => ge.trans (ht v hv)⟩
    have := Nat.sub_pos_of_lt am
    rw [div_lt_div_iff₀ (by positivity) (by positivity),Nat.cast_sub am.le] at lt
    refine Or.inr ⟨a,K (a+1),f,ha,by omega,by omega,bound,first,?_,
      candidate_upper hp am large (by omega),rfl⟩
    exact_mod_cast (show (K (a+1) : ℝ)*a < f by nlinarith)
  · exact Or.inl ⟨2,by decide,by simpa using eq⟩

theorem greatest_candidate (hm : 31 ≤ M) (pair : Paired M V K) :
    ∃ x, IsGreatest {y | Candidate M K y} x := by
  classical
  let T := (K 1 : ℝ)/(K 1*M+1)
  let value (p : ℕ × ℕ) := (K (p.1+1) : ℝ)/(K (p.1+1)*((M-p.1 : ℕ) : ℝ)+p.2)
  let S := insert T (insert (2/(2*(M : ℝ)+1)) (((range M) ×ˢ (range M)).image value))
  have sub (x : ℝ) (cx : Candidate M K x) : x ∈ S := by
    rcases cx with eq | ⟨a,f,r,_,_,rfl,large⟩ | ⟨_,eq,_⟩
    · exact mem_insert.mpr (Or.inl eq)
    · obtain ⟨bound,_⟩ := row_bound pair r
      have lt := candidate_upper (pair.positive 1 (by omega) (by omega)) r.2.1 large
        (by have := r.2.2; omega)
      refine mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨(a,f),?_,rfl⟩))
      exact mem_product.mpr ⟨mem_range.mpr r.2.1,mem_range.mpr (by nlinarith)⟩
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl eq))
  have ct : Candidate M K T := Or.inl rfl
  obtain ⟨x,hx,le⟩ := exists_max_image (S.filter (Candidate M K)) id
    ⟨T,mem_filter.mpr ⟨sub T ct,ct⟩⟩
  exact ⟨x,(mem_filter.mp hx).2,fun y hy => le y (mem_filter.mpr ⟨sub y hy,hy⟩)⟩

end Spectrum.Work4
