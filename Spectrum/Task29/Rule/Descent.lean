module

public import Spectrum.Task29.Rule.Restrictions
public import Spectrum.Task4.Descent

@[expose] public section

namespace Spectrum.Work29.Rule
open Reduction Finset Work4

variable {M a e F : ℕ} {V : Speeds} {K : ℕ → ℕ}

theorem row_prime (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) {p : ℕ} (pp : p.Prime) (le : p ≤ K (a+1)) :
    p ∣ M-a := by
  have pos := pair.positive 1 (by omega) (by omega)
  by_cases top : K 1 = 1
  · exact retained_prime pair low top r pp le
  exact changed_prime hm valid pair low (by omega) r pp le

theorem top_free (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1))
    (lo : a < F) (cop : F.Coprime (M-a)) : ¬ F ∣ K 1*a := by
  have cp : F.Coprime (K 1) := by
    apply Nat.coprime_of_dvd
    intro p pp pf pk
    have le := Nat.le_of_dvd (pair.positive 1 (by omega) (by omega)) pk
    exact pp.coprime_iff_not_dvd.mp (cop.of_dvd_left pf)
      (row_prime hm valid pair low r pp (le.trans gt.le))
  exact fun d => lo.not_ge (Nat.le_of_dvd r.1 (cp.dvd_of_dvd_mul_left d))
theorem obstruction_of_unit (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1))
    (lo : a < F) (hi : F ≤ K (a+1)*a) (cop : F.Coprime (M-a)) :
    ∃ e, Obstruction M K a F e := by
  obtain ⟨e,s,ea,dvd,lt⟩ := (blocked pair low r lo.le hi cop).resolve_left
    (top_free hm valid pair low r gt lo cop)
  exact ⟨e,lo,cop,s,ea,dvd,lt⟩
theorem factors (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1)) (prior : Prior M K a)
    (obs : Obstruction M K a F e) :
    ∃ h, Factors M K a F e (base F (K (e+1))) h := by
  obtain ⟨lo,cop,s,ea,dvd,short⟩ := obs
  have ep := s.1
  have am := r.2.1
  have hk := r.2.2
  have hl := s.2.2
  let l := K (e+1)
  let g := F.gcd l
  let b := F/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gf : g ∣ F := Nat.gcd_dvd_left _ _
  have gl : g ∣ l := Nat.gcd_dvd_right _ _
  have gb : g*b = F := Nat.mul_div_cancel' gf
  have gle := Nat.le_of_dvd (show 0 < l by omega) gl
  have eb : e < b := by
    by_contra! le
    have : g*b ≤ K (e+1)*e := Nat.mul_le_mul gle le
    omega
  have bd : b ∣ a-e := by
    apply (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left gp).mp
    rw [← mul_assoc,Nat.mul_div_cancel' gl,Nat.mul_div_cancel' gf]
    exact dvd
  have bf : b ∣ F := ⟨g,by rw [mul_comm,gb]⟩
  have be : b.Coprime (M-e) := by
    apply Nat.coprime_of_dvd
    intro p pp pb pm
    have pn := Nat.dvd_sub pm (pb.trans bd)
    rw [show M-e-(a-e) = M-a by omega] at pn
    exact pp.coprime_iff_not_dvd.mp (cop.of_dvd_left (pb.trans bf)) pn
  obtain ⟨h,eq⟩ := bd
  have hp : 0 < h := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at eq; omega)
  have hg : h < g := Nat.lt_of_mul_lt_mul_left (a := b) (by rw [mul_comm b g,gb]; omega)
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show g ≠ 1 by omega)
  have pm := pp.coprime_iff_not_dvd.mp (cop.of_dvd_left (pd.trans gf))
  have klt : K (a+1) < p := lt_of_not_ge fun le =>
    pm (row_prime hm valid pair low r pp le)
  have ple := Nat.le_of_dvd gp pd
  have large : K (a+1) < K (e+1) := klt.trans_le (ple.trans gle)
  have earlier := prior e ea s (gt.trans large) (by omega)
  have big := earlier b eb be
  have primes (u : ℕ) (pu : u.Prime) (rg : u ≤ l ∨ e < u ∧ u ≤ l*e) : u ∣ M-e := by
    rcases rg with le | ⟨le,hi⟩
    · exact row_prime hm valid pair low s pu le
    by_contra nd
    exact hi.not_gt (earlier u le (pu.coprime_iff_not_dvd.mpr nd))
  have even : 2 ∣ h := by
    have da := row_prime hm valid pair low r Nat.prime_two hk
    have de := row_prime hm valid pair low s Nat.prime_two hl
    have d := Nat.dvd_sub de da
    rw [show M-e-(M-a) = a-e by omega,eq] at d
    exact (Nat.prime_two.dvd_mul.mp d).resolve_left
      (Nat.prime_two.coprime_iff_not_dvd.mp (be.symm.of_dvd_left de))
  refine ⟨h,am,⟨lo,cop,s,ea,dvd,short⟩,bf,be,big,eq,by omega,even,by omega,large,
    ⟨p,pp,pm,pd.trans gl⟩,primes,?_⟩
  intro one three
  have gg : g = 3 := by omega
  have hh : h = 2 := by omega
  rw [hh] at eq
  rw [gg] at gb
  unfold Exception
  subst e
  exact ⟨by omega,three,by omega⟩
theorem only_triple (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1)) (prior : Prior M K a)
    (obs : Obstruction M K a F e) : e = 1 ∧ K (e+1) = 3 := by
  classical
  by_contra non
  have bad : ∃ n, ∃ G j, Obstruction M K a G j ∧ ¬(j = 1 ∧ K (j+1) = 3) ∧
      base G (K (j+1)) = n := ⟨_,F,e,obs,non,rfl⟩
  obtain ⟨G,j,o,ne,beq⟩ := Nat.find_spec bad
  obtain ⟨h,data⟩ := factors hm valid pair low r gt prior o
  obtain ⟨p,pp,nd,_⟩ := data.missing
  have ex : ∃ P : ℕ, P.Prime ∧ ¬P ∣ M-a := ⟨p,pp,nd⟩
  let P := Nat.find ex
  have least : LeastMissing (M-a) P :=
    ⟨(Nat.find_spec ex).1,(Nat.find_spec ex).2,fun _ pr miss => Nat.find_min' ex ⟨pr,miss⟩⟩
  obtain ⟨i,u,lo,hi,cu,seed⟩ := data.select least ne
  have cp := (least.1.coprime_iff_not_dvd.mpr least.2.1).pow_left i
  obtain ⟨d,other⟩ := obstruction_of_unit hm valid pair low r gt lo
    (hi.le.trans (Nat.mul_le_mul_right a r.2.2)) (cp.mul_left cu)
  obtain ⟨t,otherData⟩ := factors hm valid pair low r gt prior other
  let c := base (P^i*u) (K (d+1))
  have lower : base G (K (j+1)) ≤ c := by
    by_cases triple : d = 1 ∧ K (d+1) = 3
    · have ht := otherData.h2
      have ht' := otherData.lt
      have eq : a-d = c*t := otherData.eq
      rw [show t = 2 by omega] at eq
      have := Nat.mul_le_mul_left (base G (K (j+1))) data.h2
      have := data.eq
      have := o.2.2.1.1
      omega
    rw [beq]
    exact Nat.find_min' bad ⟨_,_,other,triple,rfl⟩
  have pc : P ∣ M-d := otherData.primes P least.1 (.inl (otherData.least least).1)
  have cd : c ∣ u := ((otherData.cop.coprime_dvd_right pc).pow_right i).dvd_of_dvd_mul_left otherData.div
  have hc : 1 < c := lt_of_le_of_lt (Nat.mul_pos (by have := otherData.lt; omega)
    other.2.2.1.1) otherData.big
  rcases seed with small | ⟨p5,du⟩
  · have up : 0 < u := Nat.pos_of_ne_zero (by intro eq; rw [eq,mul_zero] at lo; omega)
    exact small.not_ge (lower.trans (Nat.le_of_dvd up cd))
  have p7 := otherData.primes 7 (by decide) (.inl (otherData.six least p5).2)
  rw [p5] at pc
  have cpow : c.Coprime ((5*7)^3) :=
    ((otherData.cop.coprime_dvd_right pc).mul_right (otherData.cop.coprime_dvd_right p7)).pow_right 3
  have one := cpow.dvd_of_dvd_mul_left (by simpa using cd.trans du : c ∣ (5*7)^3 * 1)
  exact hc.not_ge (Nat.le_of_dvd (by decide) one)

/-- No restriction on the upper endpoint F. This is needed at the
candidate time as well as at the low threshold. -/
theorem descent (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1)) :
    ∀ F e, Obstruction M K a F e → Exception K a F := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    have prior : Prior M K a := by
      intro e ea s larger three b eb cop
      by_contra! cap
      obtain ⟨j,obs⟩ := obstruction_of_unit hm valid pair low s larger eb cap cop
      have := (ih e ea s larger b j obs).1
      omega
    intro F e obs
    have triple := only_triple hm valid pair low r gt prior obs
    obtain ⟨_,data⟩ := factors hm valid pair low r gt prior obs
    exact data.except triple.1 triple.2

theorem unit_exclusion (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1)) (three : 3 ≤ K (a+1))
    (lo : a < F) (cop : F.Coprime (M-a)) : K (a+1)*a < F := by
  by_contra! hi
  obtain ⟨e,obs⟩ := obstruction_of_unit hm valid pair low r gt lo hi cop
  have := (descent hm valid pair low r gt F e obs).1
  omega

end Spectrum.Work29.Rule
