module

public import Spectrum.Task29.Rule.Descent
public import Spectrum.Task4.Peak

@[expose] public section

namespace Spectrum.Work29.Rule
open Reduction Finset Work4

variable {M a e F : ℕ} {V : Speeds} {K : ℕ → ℕ}
variable {v : ℕ} {L t : ℝ} {z p : ℤ}

theorem high_safe (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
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

theorem row_reaches (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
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

theorem attain (M : ℕ) (V : Speeds) (K : ℕ → ℕ) (hm : 31 ≤ M) (valid : Valid29 M V)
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

end Spectrum.Work29.Rule
