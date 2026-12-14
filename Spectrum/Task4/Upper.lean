module

public import Spectrum.Levels

@[expose] public section

/-! An upper bound for the exact peak, independent of the descent and
attainment arguments. The threshold 1/M gives a pair of disjoint constraints
in the cell of a strict witness. Their integer numerator determines a row.
For a multiplier above two, only a unit no larger than the retained speed
is needed to bound the witness by a candidate. -/

namespace Spectrum.Work4
namespace Upper
open Reduction Finset

variable {M u v w n k a : ℕ} {V : Speeds} {K : ℕ → ℕ} {x : ℝ}

/-- In the cell containing the witness, choose the last left endpoint
at level 1/M. Some speed must already be past its right endpoint there.
The two endpoints were in the opposite order at level x. -/
theorem separating_pair (hm : 0 < M) (pos : ∀ v ∈ V, 0 < v) (ne : V.Nonempty)
    (low : Low M V) (hx : 0 ≤ x) (strict : ∃ t, ∀ v ∈ V, x < distance v t) :
    ∃ u ∈ V, ∃ w ∈ V, ∃ n : ℕ, u.gcd w ∣ n ∧
      x * ↑(u+w : ℕ) < n ∧ n*M < u+w := by
  obtain ⟨t,good⟩ := strict
  let b (v : ℕ) := ⌊(v : ℝ)*t⌋
  let left (v : ℕ) := ((b v : ℝ) + 1/M) / v
  obtain ⟨u,hu,last⟩ := exists_max_image V left ne
  have up : (0 : ℝ) < u := by exact_mod_cast pos u hu
  have fails : ¬∀ w ∈ V, 1/(M : ℝ) ≤ distance w (left u) := fun h => low ⟨_,h⟩
  push Not at fails
  obtain ⟨w,hw,fail⟩ := fails
  have wp : (0 : ℝ) < w := by exact_mod_cast pos w hw
  have late : (b w : ℝ)+1-1/M < (w : ℝ)*left u := by
    let r := round ((w : ℝ)*left u)
    change |(w : ℝ)*left u - r| < 1/(M : ℝ) at fail
    have lower := (div_le_iff₀ wp).mp (last w hw)
    have hr : b w < r := by
      have h : (b w : ℝ) < r := by linarith only [lower,(abs_lt.mp fail).2]
      exact_mod_cast h
    have h : (b w : ℝ)+1 ≤ r := by exact_mod_cast (show b w + 1 ≤ r by omega)
    linarith only [h,(abs_lt.mp fail).1]
  let m : ℤ := (u : ℤ)*(b w + 1) - w*b u
  have lo : x * ↑(u+w : ℕ) < (m : ℝ) := by
    have h := (good u hu).trans_le (round_le _ (b u))
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at h
    have g := (good w hw).trans_le (round_le _ (b w + 1))
    rw [Int.cast_add,Int.cast_one,abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one _))] at g
    unfold m
    push_cast
    linarith only [mul_lt_mul_of_pos_left h wp, mul_lt_mul_of_pos_left g up]
  have hi : (m : ℝ)*M < ↑(u+w : ℕ) := by
    unfold left at late
    field_simp at late
    unfold m
    push_cast
    linarith only [late]
  have mp : 0 ≤ m := by
    have : (0 : ℝ) ≤ m := (show 0 ≤ x * ↑(u+w : ℕ) by positivity).trans lo.le
    exact_mod_cast this
  have div : (↑(u.gcd w) : ℤ) ∣ m := by
    have du : (↑(u.gcd w) : ℤ) ∣ u := by exact_mod_cast Nat.gcd_dvd_left u w
    have dw : (↑(u.gcd w) : ℤ) ∣ w := by exact_mod_cast Nat.gcd_dvd_right u w
    exact dvd_sub (dvd_mul_of_dvd_left du _) (dvd_mul_of_dvd_left dw _)
  rw [← Int.toNat_of_nonneg mp] at div lo hi
  exact ⟨u,hu,w,hw,m.toNat,by exact_mod_cast div,by exact_mod_cast lo,by exact_mod_cast hi⟩

variable {κ s l : ℕ}

/-- A top or a row speed has a multiplier k. At the top level its
product with that level is less than half a unit short of k. -/
private structure Large (M : ℕ) (K : ℕ → ℕ) (v k : ℕ) : Prop where
  le : v ≤ k*M
  close : 2*(k*(K 1*M+1)) ≤ 2*(K 1*v) + K 1*M
  kind : k = K 1 ∨ ∃ a, Row M K a ∧ k = K (a+1) ∧ v = k*(M-a)

private theorem split_speed (hm : 2 ≤ M) (pair : Paired M V K) (hv : v ∈ V) :
    v ≤ M ∨ ∃ k, Large M K v k := by
  rw [pair.image] at hv
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
  obtain ⟨lo,hi⟩ := mem_Ico.mp hd
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [show M+1-(a+1) = M-a by omega]
  by_cases top : a = 0
  · subst a
    rw [Nat.sub_zero]
    exact .inr ⟨K 1,le_rfl,by nlinarith only [Nat.mul_le_mul_left (K 1) hm],.inl rfl⟩
  have hk := pair.positive (a+1) lo (by omega)
  by_cases one : K (a+1) = 1
  · left; rw [one,one_mul]; omega
  have row : Row M K a := ⟨by omega,by omega,by omega⟩
  have b : 2*K (a+1)*(a+1) ≤ M :=
    Nat.le_of_lt_succ (pair.product _ (by omega) (by omega) row.2.2)
  have kt := pair.positive 1 (by omega) (by omega)
  refine .inr ⟨K (a+1),Nat.mul_le_mul_left _ (Nat.sub_le _ _),?_,.inr ⟨a,row,rfl,rfl⟩⟩
  have sum : K (a+1)*(M-a)+K (a+1)*a = K (a+1)*M := by
    rw [← Nat.left_distrib,Nat.sub_add_cancel row.2.1.le]
  nlinarith only [Nat.mul_le_mul_left (K 1) b,congrArg (K 1 * ·) sum,
    Nat.le_mul_of_pos_left (K (a+1)) kt]

/-- Adding the two half-unit margins costs less than a whole unit. -/
private lemma index_le (above : κ*s < n*(κ*M+1))
    (close : k*(κ*M+1) ≤ κ*s + κ*M) : k ≤ n := by
  by_contra! h
  have := Nat.mul_le_mul_right (κ*M+1) (show n+1 ≤ k by omega)
  rw [add_mul,one_mul] at this
  omega

private lemma not_both_large (above : K 1*(u+w) < n*(K 1*M+1)) (below : n*M < u+w)
    (left : Large M K u k) (right : Large M K w l) : False := by
  have h : k+l ≤ n := index_le above (by
    rw [add_mul,mul_add (K 1) u w]
    have := left.close
    have := right.close
    omega)
  have le := Nat.mul_le_mul_right M h
  rw [add_mul] at le
  have := left.le
  have := right.le
  omega

/-- The numerator exceeds the top multiplier, and the denominator
differs from n*M by a positive integer strictly smaller than n. -/
private lemma bounds (kp : 1 ≤ κ) (above : κ*s < n*(κ*M+1)) (below : n*M < s) :
    κ < n ∧ s < n*M+n := by
  constructor
  · nlinarith only [above,Nat.mul_le_mul_left κ (show n*M+1 ≤ s by omega)]
  · apply Nat.lt_of_mul_lt_mul_left (a := κ)
    nlinarith only [above,Nat.le_mul_of_pos_left n kp]

/-- Cancelling the gcd of the two speeds gives a unit modulo the
missing speed q. It is enough that the reduced speed still exceeds a. -/
theorem reduced_unit {q : ℕ} (kp : 0 < k) (lo : k*a < v) (div : v.gcd (k*q) ∣ k) :
    ∃ b, a < b ∧ b ≤ v ∧ b.Coprime q := by
  let g := v.gcd (k*q)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have dv : g ∣ v := Nat.gcd_dvd_left _ _
  have dq : q ∣ (k*q)/g := Nat.dvd_div_of_mul_dvd (Nat.mul_dvd_mul_right div q)
  refine ⟨v/g,?_,Nat.div_le_self _ _,(Nat.coprime_div_gcd_div_gcd gp).of_dvd_right dq⟩
  by_contra! h
  have le := Nat.mul_le_mul (Nat.le_of_dvd kp div) h
  rw [Nat.mul_div_cancel' dv] at le
  exact lo.not_ge le

private theorem row_candidate (r : Row M K a) (gt : K 1 < K (a+1))
    (lo : K (a+1)*a < v) (hi : v < K (a+1)*(a+1))
    (div : v.gcd (K (a+1)*(M-a)) ∣ K (a+1)) (kp : 1 ≤ K 1)
    (tx : (K 1 : ℝ)/(K 1*M+1) ≤ x)
    (strict : x * ↑(v+K (a+1)*(M-a) : ℕ) < K (a+1)) :
    ∃ y, Candidate M K y ∧ x < y := by
  have hk := r.2.2
  by_cases two : K (a+1) = 2
  · rw [two] at lo hi div strict
    have eq : v = 2*a+1 := by omega
    have dv := Nat.gcd_dvd_left v (2*(M-a))
    have one : v.gcd (2*(M-a)) ∣ 1 :=
      (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left div a)).mpr (by rwa [← eq])
    have cop : v.Coprime (M-a) :=
      (Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one one)).of_dvd_right
        (dvd_mul_left _ 2)
    refine ⟨_,.inr (.inr ⟨by omega,rfl,a,r,two,by rwa [← eq]⟩),?_⟩
    rw [show v+2*(M-a) = 2*M+1 by have := r.2.1; omega] at strict
    push_cast at strict
    exact (lt_div_iff₀ (by positivity)).mpr strict
  obtain ⟨b,ab,bv,cop⟩ := reduced_unit (by omega) lo div
  have ex : ∃ f, a < f ∧ f.Coprime (M-a) := ⟨b,ab,cop⟩
  let f := Nat.find ex
  have first : FirstUnit M a f :=
    ⟨(Nat.find_spec ex).1,(Nat.find_spec ex).2,fun j aj jf cj => Nat.find_min ex jf ⟨aj,cj⟩⟩
  have fv : f ≤ v := (Nat.find_min' ex ⟨ab,cop⟩).trans bv
  have fp : 0 < f := by have := first.1; omega
  have xp : 0 ≤ x := le_trans (by positivity) tx
  have lt : x < (K (a+1) : ℝ)/(K (a+1)*((M-a : ℕ) : ℝ)+f) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    rw [Nat.cast_add,Nat.cast_mul,add_comm (v : ℝ)] at strict
    exact lt_of_le_of_lt (by gcongr) strict
  exact ⟨_,.inr (.inl ⟨a,f,r,by omega,first,rfl,tx.trans_lt lt⟩),lt⟩

private theorem mixed (kp : 1 ≤ K 1) (tx : (K 1 : ℝ)/(K 1*M+1) ≤ x)
    (small : v ≤ M) (big : Large M K w k) (div : v.gcd w ∣ n)
    (strict : x * ↑(v+w : ℕ) < n) (above : K 1*(v+w) < n*(K 1*M+1))
    (below : n*M < v+w) : ∃ y, Candidate M K y ∧ x < y := by
  obtain ⟨gt,cap⟩ := bounds kp above below
  have kn : k = n := by
    apply le_antisymm (index_le above ?_)
    · by_contra! lt
      have le := Nat.mul_le_mul_right M (show k+1 ≤ n by omega)
      rw [add_mul,one_mul] at le
      have := big.le
      omega
    · have := big.close
      rw [mul_add (K 1) v w]
      omega
  subst k
  obtain ⟨a,row,eq,rfl⟩ := big.kind.resolve_left gt.ne'
  subst n
  have sum : K (a+1)*(M-a)+K (a+1)*a = K (a+1)*M := by
    rw [← Nat.left_distrib,Nat.sub_add_cancel row.2.1.le]
  exact row_candidate row gt (by omega) (by rw [mul_add,mul_one]; omega) div kp tx strict

/-- Neither the number of edits nor the cardinality of V is used in
the bound. Positivity and nonemptiness already follow from the pairing. -/
theorem upper (hm : 2 ≤ M) (pair : Paired M V K) (low : Low M V)
    (tx : (K 1 : ℝ)/(K 1*M+1) ≤ x) (strict : ∃ t, ∀ v ∈ V, x < distance v t) :
    ∃ y, Candidate M K y ∧ x < y := by
  have kp := pair.positive 1 (by omega) (by omega)
  have pos : ∀ v ∈ V, 0 < v := by
    rw [pair.image]
    intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    obtain ⟨lo,hi⟩ := mem_Ico.mp hd
    exact Nat.mul_pos (pair.positive d lo (by omega)) (by omega)
  have ne : V.Nonempty := by
    rw [pair.image,Finset.image_nonempty]
    exact ⟨1,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨u,hu,w,hw,n,div,h,below⟩ :=
    separating_pair (by omega) pos ne low (le_trans (by positivity) tx) strict
  have above : K 1*(u+w) < n*(K 1*M+1) := by
    have c := lt_of_le_of_lt (mul_le_mul_of_nonneg_right tx
      (Nat.cast_nonneg (α := ℝ) (u+w))) h
    rw [div_mul_eq_mul_div] at c
    exact_mod_cast (div_lt_iff₀ (by positivity)).mp c
  rcases split_speed hm pair hu with su | ⟨k,bu⟩ <;>
    rcases split_speed hm pair hw with sw | ⟨l,bw⟩
  · have gt := (bounds kp above below).1
    have := Nat.mul_le_mul_right M (show 2 ≤ n by omega)
    omega
  · exact mixed kp tx su bw div h above below
  · rw [Nat.gcd_comm] at div
    rw [Nat.add_comm u w] at h above below
    exact mixed kp tx sw bu div h above below
  · exact (not_both_large above below bu bw).elim

end Upper

/-- The upper-bound premise of the per-set peak rule. -/
theorem upper_of_strict :
    ∀ M V K, 31 ≤ M → Valid M V → Paired M V K → Low M V →
      ∀ x, (K 1 : ℝ)/(K 1*M+1) ≤ x → (∃ t, ∀ v ∈ V, x < Reduction.distance v t) →
        ∃ y, Candidate M K y ∧ x < y := by
  intro M V K hm _ pair low x tx strict
  exact Upper.upper (by omega) pair low tx strict

end Spectrum.Work4
