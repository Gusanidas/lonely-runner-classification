module

public import Spectrum.Task29.Rule.Attainment
public import Spectrum.Task4.Main
public import Spectrum.Task4.Upper

@[expose] public section

namespace Spectrum.Work29.Rule
open Reduction Finset Work4

variable {M a e F : ℕ} {V : Speeds} {K : ℕ → ℕ}
variable {w : ℝ}

theorem shifted_block (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (r : Row M K a) (lo : a ≤ F)
    (cop : F.Coprime (M-a)) (wp : 0 ≤ w)
    (tgt : (F : ℝ) ≤ (K (a+1) : ℝ)*a - ↑(K (a+1)*(M-a) : ℕ)*w)
    (safe : ∀ i, Listed M K a F i →
      (F : ℝ) ≤ |(K (i+1) : ℝ)*i - ↑(K (i+1)*(M-i) : ℕ)*w|)
    (room : (K 1 : ℝ)*M*w + F ≤ M ∨
        (F ∣ K 1*a ∧ (K 1 : ℝ)*M*w + F ≤ (F : ℝ)*M)) :
    F ∣ K 1*a ∧ (K 1 : ℝ)*M*w < F := by
  have cap : F ≤ K (a+1)*a := by
    exact_mod_cast tgt.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) wp))
  have wa : (M : ℝ)*w ≤ a := by
    have am := r.2.1
    have hk := r.2.2
    have bound := (row_bound pair r).1
    have ka : (K (a+1) : ℝ)*a ≤ M := by exact_mod_cast (show K (a+1)*a ≤ M by nlinarith)
    have fa : (a : ℝ) ≤ F := by exact_mod_cast lo
    have mr : (a : ℝ) < M := by exact_mod_cast am
    rw [Nat.cast_mul,Nat.cast_sub am.le] at tgt
    apply le_of_mul_le_mul_left _ (show 0 < (K (a+1) : ℝ)*(M-a) from
      mul_pos (by positivity) (sub_pos.mpr mr))
    nlinarith only [mul_le_mul_of_nonneg_left tgt (Nat.cast_nonneg (α := ℝ) M),
      mul_le_mul_of_nonneg_right ka (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_right fa (Nat.cast_nonneg (α := ℝ) M)]
  have rooms (i : ℕ) (s : i = 0 ∨ Row M K i) :
      (K (i+1)*(M-i) : ℕ) * w + F ≤ (M : ℝ) + (K (i+1) : ℝ)*i ∨
      (i = 0 ∧ F ∣ K 1*a ∧ (K 1 : ℝ)*M*w + F ≤ (F : ℝ)*M) := by
    rcases s with rfl | s
    · simpa using room
    left
    have b : (K (i+1) : ℝ)*a + F ≤ M := by
      exact_mod_cast (show K (i+1)*a + F ≤ M by
        have := cross_bound hm valid pair low ch r s; omega)
    rw [Nat.cast_mul,Nat.cast_sub s.2.1.le]
    nlinarith only [b,mul_le_mul_of_nonneg_left wa (Nat.cast_nonneg (α := ℝ) (K (i+1))),
      show 0 ≤ (K (i+1) : ℝ)*i*w by positivity,show 0 ≤ (K (i+1) : ℝ)*i by positivity]
  obtain ⟨i,s,ia,dvd,lt⟩ := endpoint_failure pair low r lo cap cop w wp wa rooms
  rcases s with rfl | s
  · exact ⟨by simpa using dvd,by
      simpa [abs_of_nonneg (by positivity : 0 ≤ (K 1 : ℝ)*M*w)] using lt⟩
  · exact (lt.not_ge (safe i ⟨s,ia,dvd⟩)).elim

/-- Integer endpoint tests give a real feasible point, even at n=0. -/
theorem changed_of_wrap (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (wrap : WrapBound M K) : ChangedTest M K := by
  intro a r
  refine ⟨adjacent_excluded hm pair low ch r,row_size hm pair low r,
    fun p pp le => changed_prime hm valid pair low ch r pp le,?_⟩
  intro F lo hi cop e kept
  obtain ⟨w,wp,wn,tgt,safe⟩ := endpoint_of_kept kept hi.le
  let d := K (e+1)*(M-e)
  let n := K (e+1)*e-F
  change w*(d : ℝ) = n at wn
  have dp : 0 < d := Nat.mul_pos (by have := kept.1.1.2.2; omega)
    (Nat.sub_pos_of_lt kept.1.1.2.1)
  obtain ⟨wide,narrow⟩ := wrap a r F lo hi cop e kept
  have room : (K 1 : ℝ)*M*w + F ≤ M ∨
      (F ∣ K 1*a ∧ (K 1 : ℝ)*M*w + F ≤ (F : ℝ)*M) := by
    by_cases bad : ∃ i, Listed M K a F i ∧ K (i+1)*i < F
    · left
      have h : (K 1 : ℝ)*M*n + F*(d : ℝ) ≤ M*(d : ℝ) := by
        exact_mod_cast narrow bad
      rw [← wn] at h
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (d : ℝ))
      linarith only [h]
    right
    refine ⟨?_,?_⟩
    · rcases blocked pair low r lo hi.le cop with div | ⟨i,s,ia,dvd,lt⟩
      · exact div
      · exact (bad ⟨i,⟨s,ia.le,dvd⟩,lt⟩).elim
    · have h : (K 1 : ℝ)*M*n + F*(d : ℝ) ≤ (F : ℝ)*M*d := by exact_mod_cast wide
      rw [← wn] at h
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (d : ℝ))
      linarith only [h]
  obtain ⟨div,lt⟩ := shifted_block hm valid pair low ch r lo cop wp tgt safe room
  refine ⟨div,?_⟩
  rw [mul_assoc F]
  change K 1*M*n < F*d
  have h : (K 1 : ℝ)*M*n < F*(d : ℝ) := by
    rw [← wn,← mul_assoc]
    exact mul_lt_mul_of_pos_right lt (by positivity)
  exact_mod_cast h
theorem multiplier_cap (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) {J : ℕ} (bound : ∀ i, Row M K i → K (i+1) ≤ J)
    (r : Row M K a) (lo : a ≤ F) (hi : F < K (a+1)*a) (cop : F.Coprime (M-a)) :
    ∃ d, Row M K d ∧ K 1 < K (d+1)*d*J := by
  obtain ⟨d,f,s,df,fl,cf,free⟩ := survivor pair r lo hi cop
  refine ⟨d,s,?_⟩
  by_contra! large
  let x := (f : ℝ)/((K 1 : ℝ)*M)
  have xp : 0 ≤ x := by unfold x; positivity
  have eq : (K 1 : ℝ)*M*x = f := by unfold x; field_simp
  have safe (i : ℕ) (listed : Listed M K d f i) :
      (f : ℝ) ≤ (K (i+1) : ℝ)*i - ↑(K (i+1)*(M-i) : ℕ)*x := by
    have lf : (f : ℝ)+1 ≤ (K (i+1) : ℝ)*i := by exact_mod_cast free i listed
    have cap : (K (i+1) : ℝ)*f ≤ K 1 := by
      exact_mod_cast (show K (i+1)*f ≤ K 1 by
        rw [mul_comm]; exact (Nat.mul_le_mul fl.le (bound i listed.1)).trans large)
    have move : (K (i+1) : ℝ)*M*x ≤ 1 := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (K 1 : ℝ))
      nlinarith only [cap,congrArg (fun y : ℝ => (K (i+1) : ℝ)*y) eq]
    rw [Nat.cast_mul,Nat.cast_sub listed.1.2.1.le]
    nlinarith only [lf,move,show 0 ≤ (K (i+1) : ℝ)*i*x by positivity]
  have b := (row_bound pair s).1
  have fm : (f : ℝ)+f ≤ M := by exact_mod_cast (show f+f ≤ M by nlinarith)
  have g := shifted_block hm valid pair low ch s df cf xp (safe d ⟨s,le_rfl,by simp⟩)
    (fun i h => (safe i h).trans (le_abs_self _)) (Or.inl (by linarith only [eq,fm]))
  exact g.2.ne eq
theorem wrap_of_sizes (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (sizes : SizeBounds M K) : WrapBound M K := by
  obtain ⟨J,U,bound,ju,uj,cubic⟩ := sizes
  intro a r F lo hi cop e kept
  obtain ⟨i,s,lt⟩ := multiplier_cap hm valid pair low ch (fun i h => (bound i h).1)
    r lo hi cop
  have top := lt.trans_le (Nat.mul_le_mul_right J (bound i s).2)
  have b := (row_bound pair r).1
  let d := K (e+1)*(M-e)
  let n := K (e+1)*e-F
  have le : M*n ≤ a*d := by
    have cap : n*K (a+1)*(M-a) ≤ d*(K (a+1)*a-F) := kept.2.2.1
    have am := r.2.1
    have hk := r.2.2
    have num : M*(K (a+1)*a-F) ≤ a*K (a+1)*(M-a) := by
      have h := Nat.mul_le_mul_right a (show K (a+1)*a ≤ M by nlinarith)
      have t := Nat.mul_le_mul_left M lo
      rw [Nat.mul_sub,Nat.mul_sub]
      have h₁ := Nat.sub_add_cancel (Nat.mul_le_mul_left M hi.le)
      have h₂ := Nat.sub_add_cancel (Nat.mul_le_mul_left (a*K (a+1)) am.le)
      nlinarith only [h,t,h₁,h₂]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0 < K (a+1))
      (Nat.sub_pos_of_lt am))
    nlinarith only [Nat.mul_le_mul_left M cap,Nat.mul_le_mul_left d num]
  have cost : K 1*M*n + F*d ≤ (K 1*a+F)*d := by
    nlinarith only [Nat.mul_le_mul_left (K 1) le]
  constructor
  · refine cost.trans (Nat.mul_le_mul_right d ?_)
    have := Nat.mul_le_mul_right F (show K 1+1 ≤ M by omega)
    nlinarith [Nat.mul_le_mul_left (K 1) lo]
  · intro bad
    refine cost.trans (Nat.mul_le_mul_right d ?_)
    have h3 := cubic a r F lo hi cop bad
    have au := (Nat.mul_le_mul_right a r.2.2).trans (bound a r).2
    have fu := hi.trans_le (bound a r).2
    have t : 2*K 1 ≤ U*U := by nlinarith only [Nat.mul_le_mul_left U ju,top]
    nlinarith only [h3,fu,Nat.mul_le_mul t au]
theorem wrap_one (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1)
    (one : ∀ i j, Row M K i → Row M K j → i = j) : WrapBound M K := by
  intro a r F lo hi cop e kept
  obtain ⟨w,wp,wn,tgt,_⟩ := endpoint_of_kept kept hi.le
  have b := (row_bound pair r).1
  have fm : F+F ≤ M := by nlinarith
  have small : (K 1 : ℝ)*M*w < F := by
    by_contra! ge
    let x := (F : ℝ)/((K 1 : ℝ)*M)
    have xw : x ≤ w := by
      apply (div_le_iff₀ (by positivity : 0 < (K 1 : ℝ)*M)).mpr
      linarith
    have xp : 0 ≤ x := by unfold x; positivity
    have eq : (K 1 : ℝ)*M*x = F := by unfold x; field_simp
    have tx : (F : ℝ) ≤ (K (a+1) : ℝ)*a - ↑(K (a+1)*(M-a) : ℕ)*x :=
      tgt.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left xw (Nat.cast_nonneg _)) _)
    have sx (i : ℕ) (h : Listed M K a F i) :
        (F : ℝ) ≤ |(K (i+1) : ℝ)*i - ↑(K (i+1)*(M-i) : ℕ)*x| := by
      rw [one i a h.1 r]
      exact tx.trans (le_abs_self _)
    have block := shifted_block hm valid pair low ch r lo cop xp tx sx
      (Or.inl (by rw [eq]; exact_mod_cast fm))
    exact block.2.ne eq
  let d := K (e+1)*(M-e)
  let n := K (e+1)*e-F
  change w*(d : ℝ) = n at wn
  have g : K 1*M*n ≤ F*d := by
    have h := mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg (α := ℝ) d)
    rw [mul_assoc _ w,wn] at h
    exact_mod_cast h
  have le : K 1*M*n + F*d ≤ M*d := by nlinarith only [g,Nat.mul_le_mul_right d fm]
  exact ⟨le.trans (Nat.mul_le_mul_right d
    (Nat.le_mul_of_pos_left M (r.1.trans_le lo))),fun _ => le⟩
theorem short_five (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (r : Row M K a) (small : a ≤ 14)
    (lo : a ≤ F) (hi : F < K (a+1)*a) (cop : F.Coprime (M-a)) (listed : Listed M K a F e)
    (short : K (e+1)*e < F) :
    12 ≤ a ∧ e < 5 ∧ 5 < K (e+1)*e ∧ ¬5 ∣ M-e := by
  obtain ⟨s,ea,dvd⟩ := listed
  have ep := adjacent_excluded hm pair low ch s
  have hk := s.2.2
  have am := r.2.1
  have fp : 0 < F := by omega
  have evena := changed_prime hm valid pair low ch r Nat.prime_two r.2.2
  have evene := changed_prime hm valid pair low ch s Nat.prime_two hk
  have odd := Nat.prime_two.coprime_iff_not_dvd.mp (cop.symm.of_dvd_left evena)
  have ea' : e < a := by
    refine ea.lt_of_ne ?_
    intro eq
    subst e
    omega
  let g := F.gcd (K (e+1))
  let b := F/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ fp
  have gf : g ∣ F := Nat.gcd_dvd_left _ _
  have gk : g ∣ K (e+1) := Nat.gcd_dvd_right _ _
  have gb : g*b = F := Nat.mul_div_cancel' gf
  have gl := Nat.le_of_dvd (show 0 < K (e+1) by omega) gk
  have eb : e < b := by
    by_contra! h
    have := Nat.mul_le_mul gl h
    omega
  have bd : b ∣ a-e := by
    apply (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left gp).mp
    rw [← mul_assoc,Nat.mul_div_cancel' gk,Nat.mul_div_cancel' gf]
    exact dvd
  have bf : b ∣ F := ⟨g,by rw [mul_comm,gb]⟩
  have be : b.Coprime (M-e) := by
    apply Nat.coprime_of_dvd
    intro p pp pb pm
    have pn := Nat.dvd_sub pm (pb.trans bd)
    rw [show M-e-(a-e) = M-a by omega] at pn
    exact pp.coprime_iff_not_dvd.mp (cop.of_dvd_left (pb.trans bf)) pn
  have kg : 3 ≤ K (e+1) := by
    have ne : g ≠ 1 := by
      intro one
      rw [one,one_mul] at gb
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt ea') bd
      omega
    have ne2 : g ≠ 2 := fun eq => odd (eq ▸ gf)
    omega
  have b3 : b ≠ 3 := by
    rintro eq
    rw [eq] at be
    exact Nat.prime_three.coprime_iff_not_dvd.mp be
      (changed_prime hm valid pair low ch s Nat.prime_three kg)
  have bo : ¬2 ∣ b := fun h => odd (h.trans bf)
  have ed : 2 ∣ a-e := by
    rw [show a-e = (M-e)-(M-a) by omega]; exact Nat.dvd_sub evene evena
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt ea')
    ((Nat.prime_two.coprime_iff_not_dvd.mpr bo).mul_dvd_of_dvd_of_dvd ed bd)
  have eq : b = 5 := by omega
  rw [eq] at be
  exact ⟨by omega,by omega,by nlinarith,(by decide : Nat.Prime 5).coprime_iff_not_dvd.mp be⟩

theorem even_product (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (r : Row M K a)
    (large : 18 ≤ K (a+1)*a) :
    let u := K (a+1)*a
    u*u ≤ 2*M ∧ (30 ≤ u → u^3 + 4*u ≤ 4*M) := by
  intro u
  let m := u/2
  obtain ⟨b,cover⟩ := prime_cover hm pair low
  have data := abundant (show 9 ≤ m by omega)
  let S := (band m).erase b
  have count : (band m).card ≤ S.card + 1 := by
    unfold S
    by_cases hb : b ∈ band m
    · rw [card_erase_of_mem hb]; omega
    · rw [erase_eq_of_notMem hb]; omega
  have info (p : ℕ) (h : p ∈ S) : m < p ∧ p.Prime ∧ p ∣ M-a := by
    obtain ⟨ne,h⟩ := mem_erase.mp h
    obtain ⟨l,g,pp⟩ := mem_band.mp h
    have := Nat.mul_le_mul_right a r.2.2
    exact ⟨l,pp,cover a r p pp (by omega) (by omega) ne⟩
  have even := changed_prime hm valid pair low ch r Nat.prime_two r.2.2
  have lower (n : ℕ) (c : n ≤ S.card) : 2*(m+1)^n ≤ M := by
    have ne : 2 ∉ S := fun h => by have := (info 2 h).1; omega
    have dvd : (∏ p ∈ insert 2 S, p) ∣ M-a := by
      apply prod_primes_dvd
      · intro p h
        rcases mem_insert.mp h with rfl | h
        · exact Nat.prime_two.prime
        · exact (info _ h).2.1.prime
      · intro p h
        rcases mem_insert.mp h with rfl | h
        · exact even
        · exact (info _ h).2.2
    rw [prod_insert ne] at dvd
    refine le_trans ?_ ((Nat.le_of_dvd (Nat.sub_pos_of_lt r.2.1) dvd).trans (Nat.sub_le _ _))
    apply Nat.mul_le_mul_left
    refine (Nat.pow_le_pow_right (by omega : 0 < m+1) c).trans ?_
    rw [← prod_const]
    exact prod_le_prod fun p hp => (info p hp).1
  have h := data.1
  have u2 : u ≤ 2*m+1 := by omega
  constructor
  · nlinarith [lower 2 (by omega)]
  · intro l
    have := data.2.1 (by omega)
    have big := lower 3 (by omega)
    nlinarith only [big,Nat.pow_le_pow_left u2 3,u2,Nat.zero_le (m^2),Nat.zero_le m]

private theorem bigger_than_210 {q : ℕ} (pos : 0 < q) (d2 : 2 ∣ q) (d3 : 3 ∣ q)
    (d5 : 5 ∣ q) (alt : 7 ∣ q ∨ 11 ∣ q) : 210 ≤ q := by
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd d2 d3
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 d5
  rcases alt with h | h
  · exact Nat.le_of_dvd pos ((show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h)
  · have := Nat.le_of_dvd pos ((show Nat.Coprime 30 11 by decide).mul_dvd_of_dvd_of_dvd d30 h)
    omega

theorem sizes (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (a e : ℕ) (r : Row M K a) (s : Row M K e)
    (ne : a ≠ e) : SizeBounds M K := by
  classical
  let S := (range M).filter (Row M K)
  have mem (i : ℕ) : i ∈ S ↔ Row M K i :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.2.1,h⟩⟩
  have someRow : S.Nonempty := ⟨a,(mem a).mpr r⟩
  obtain ⟨j,hj,jmax⟩ := exists_max_image S (fun i => K (i+1)) someRow
  obtain ⟨u,hu,umax⟩ := exists_max_image S (fun i => K (i+1)*i) someRow
  let J := K (j+1)
  let U := K (u+1)*u
  have jr := (mem j).mp hj
  have ur := (mem u).mp hu
  have bound (i : ℕ) (h : Row M K i) : K (i+1) ≤ J ∧ K (i+1)*i ≤ U :=
    ⟨jmax _ ((mem i).mpr h),umax _ ((mem i).mpr h)⟩
  have ju : 2*J ≤ U := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left J (adjacent_excluded hm pair low ch jr)).trans (bound j jr).2
  have big := two_row_size valid pair ch r s ne
  obtain ⟨b,cover⟩ := prime_cover hm pair low
  refine ⟨J,U,bound,ju,?_,?_⟩
  · by_cases h : 18 ≤ U
    · have hsq : U*U ≤ 2*M := (even_product hm valid pair low ch ur h).1
      nlinarith only [hsq,Nat.mul_le_mul_left U ju]
    by_cases hj : J ≤ 5
    · exact (Nat.mul_le_mul (by omega : U ≤ 17) hj).trans (by omega)
    have jp := adjacent_excluded hm pair low ch jr
    have kj : J*j ≤ U := (bound j jr).2
    have j2 : j = 2 := by
      by_contra ne
      have := Nat.mul_le_mul (show 6 ≤ J by omega) (show 3 ≤ j by omega)
      omega
    have div (p : ℕ) (pp : p.Prime) (le : p ≤ 6) : p ∣ M-j :=
      changed_prime hm valid pair low ch jr pp (le.trans (show 6 ≤ J by omega))
    have alt : 7 ∣ M-j ∨ 11 ∣ M-j := by
      have gt : 11 < K (j+1)*j := by change 11 < J*j; nlinarith
      by_cases nb : 7 = b
      · exact Or.inr (cover j jr 11 (by decide) (by omega) gt (by omega))
      · exact Or.inl (cover j jr 7 (by decide) (by omega) (by omega) nb)
    have := bigger_than_210 (Nat.sub_pos_of_lt jr.2.1) (div 2 (by decide) (by decide))
      (div 3 (by decide) (by decide)) (div 5 (by decide) (by decide)) alt
    exact (Nat.mul_le_mul (by omega : U ≤ 17) (by omega : J ≤ 8)).trans (by omega)
  · intro d rd f lo hi cop bad
    by_cases large : 30 ≤ U
    · exact (even_product hm valid pair low ch ur (by change 18 ≤ U; omega)).2 large
    have cap := (bound d rd).2
    have hk := Nat.mul_le_mul_right d rd.2.2
    obtain ⟨i,listed,short⟩ := bad
    obtain ⟨hd,il,ig,miss⟩ := short_five hm valid pair low ch rd (by omega) lo hi cop listed short
    have beq : b = 5 := by
      by_contra h
      exact miss (cover i listed.1 5 (by decide) il ig (Ne.symm h))
    have d17 := cover d rd 17 (by decide) (by omega) (by omega) (by omega)
    have d19 := cover d rd 19 (by decide) (by omega) (by omega) (by omega)
    have d23 := cover d rd 23 (by decide) (by omega) (by omega) (by omega)
    have prod := (show Nat.Coprime 17 19 by decide).mul_dvd_of_dvd_of_dvd d17 d19
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt rd.2.1)
      ((show Nat.Coprime (17*19) 23 by decide).mul_dvd_of_dvd_of_dvd prod d23)
    have := Nat.pow_le_pow_left (show U ≤ 29 by omega) 3
    omega
theorem changed_iff {M : ℕ} {K : ℕ → ℕ} {V : Speeds}
    (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K) (ch : 2 ≤ K 1) :
    Low M V ↔ ChangedTest M K := by
  refine ⟨fun low => changed_of_wrap hm valid pair low ch ?_,changed_sufficient hm pair⟩
  by_cases one : ∀ i j, Row M K i → Row M K j → i = j
  · exact wrap_one hm valid pair low ch one
  push Not at one
  obtain ⟨a,e,r,s,ne⟩ := one
  exact wrap_of_sizes hm valid pair low ch (sizes hm valid pair low ch a e r s ne)
theorem retained_descent (M : ℕ) (V : Speeds) (K : ℕ → ℕ)
    (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K) (low : Low M V)
    (top : K 1 = 1) : RetainedDescent M K := by
  intro a r F lo _ cop e s ea dvd lt
  exact descent hm valid pair low r (by have := r.2.2; omega) F e ⟨lo,cop,s,ea,dvd,lt⟩
/-- The old candidate predicates give the maximum throughout the new strip. -/
theorem result : RuleStripGoal29 := by
  intro M V K hm valid _ pair
  constructor
  · constructor
    · intro low
      have kp := pair.positive 1 (by omega) (by omega)
      by_cases top : K 1 = 1
      · exact Or.inl ⟨top,retained_of_descent pair low top
          (Rule.retained_descent M V K hm valid pair low top)⟩
      have ch : 2 ≤ K 1 := by omega
      exact Or.inr ⟨ch,(Rule.changed_iff hm valid pair ch).mp low⟩
    · rintro (⟨top,test⟩ | ⟨_,test⟩)
      · exact retained_sufficient hm pair top test
      · exact changed_sufficient hm pair test
  · intro low
    obtain ⟨x,best⟩ := greatest_candidate hm pair
    have le : (K 1 : ℝ)/(K 1*M+1) ≤ x := best.2 (show Candidate M K _ from Or.inl rfl)
    have reach : Reaches V x := by
      rcases le.eq_or_lt with eq | lt
      · rw [← eq]; exact top_reaches hm pair
      · exact Rule.attain M V K hm valid pair low x best.1 lt
    refine ⟨x,⟨reach,?_⟩,best,candidate_level hm pair low best.1 reach⟩
    intro strict
    obtain ⟨y,cy,lt⟩ := Work4.Upper.upper (by omega) pair low le strict
    exact lt.not_ge (best.2 cy)

end Spectrum.Work29.Rule
