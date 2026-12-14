module

public import Spectrum.Task4.Restrictions
public import Singleton

@[expose] public section

/-! The open lower endpoint in SINGLETON §5. The induction only needs
the unit exclusion for larger multipliers at earlier rows. -/
namespace Spectrum.Work4

variable {M a e k l h P D F : ℕ} {K : ℕ → ℕ} {V : Speeds}

theorem row_prime (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) {p : ℕ} (pp : p.Prime) (le : p ≤ K (a+1)) :
    p ∣ M-a := by
  have pos := pair.positive 1 (by omega) (by omega)
  by_cases top : K 1 = 1
  · exact retained_prime pair low top r pp le
  exact changed_prime hm valid pair low (by omega) r pp le

theorem top_free (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1))
    (lo : a < F) (cop : F.Coprime (M-a)) : ¬ F ∣ K 1*a := by
  have cp : F.Coprime (K 1) := by
    apply Nat.coprime_of_dvd
    intro p pp pf pk
    have le := Nat.le_of_dvd (pair.positive 1 (by omega) (by omega)) pk
    exact pp.coprime_iff_not_dvd.mp (cop.of_dvd_left pf)
      (row_prime hm valid pair low r pp (le.trans gt.le))
  exact fun d => lo.not_ge (Nat.le_of_dvd r.1 (cp.dvd_of_dvd_mul_left d))

def Obstruction (M : ℕ) (K : ℕ → ℕ) (a F e : ℕ) : Prop :=
  a < F ∧ F.Coprime (M-a) ∧ Row M K e ∧ e < a ∧
    F ∣ K (e+1)*(a-e) ∧ K (e+1)*e < F

def Exception (K : ℕ → ℕ) (a F : ℕ) : Prop :=
  K (a+1) = 2 ∧ K 2 = 3 ∧ 2*F = 3*(a-1)

theorem obstruction_of_unit (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1))
    (lo : a < F) (hi : F ≤ K (a+1)*a) (cop : F.Coprime (M-a)) :
    ∃ e, Obstruction M K a F e := by
  obtain ⟨e,s,ea,dvd,lt⟩ := (blocked pair low r lo.le hi cop).resolve_left
    (top_free hm valid pair low r gt lo cop)
  exact ⟨e,lo,cop,s,ea,dvd,lt⟩

namespace OpenSelection
open LonelyRunner.ShortInterval

def Allowed (e l h u : ℕ) : Prop :=
  u.Prime ∧ (u ≤ l ∨ e < u ∧ u ≤ l*e) ∧ ¬u ∣ h

def Hit (e l h P D : ℕ) : Prop :=
  ∃ i u : ℕ, Allowed e l h u ∧ D < P^i*u ∧ P^i*u < 2*D

-- The scale and chain arguments from LonelyRunner.Selection with
-- strict e < u. For e > l the earlier closed endpoint u = e is unusable.
private lemma scale {A B : ℕ} (p : 1 < P) (b : 0 < B) (a : B ≤ A) :
    ∃ i : ℕ, A < P^i * B ∧ P^i * B ≤ A * P := by
  have ex : ∃ i : ℕ, A < P^i * B :=
    ⟨A, (Nat.lt_pow_self p).trans_le (Nat.le_mul_of_pos_right _ b)⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases eq : Nat.find ex with
  | zero => simp only [pow_zero,one_mul]; exact a.trans (Nat.le_mul_of_pos_right _ (by omega))
  | succ i =>
    have prev : P^i * B ≤ A := le_of_not_gt (Nat.find_min ex (m := i) (by omega))
    rw [pow_succ, mul_right_comm]
    exact Nat.mul_le_mul_right _ prev


private theorem tall (he : 8 ≤ e) (el : l < e) (hh : 2 ≤ h) (hl : h < l)
    (pp : P.Prime) (pl : P ≤ l) (hd : l*e ≤ D) : Hit e l h P D := by
  obtain ⟨i,low,high⟩ := scale (A := 7*D) (B := 5*(l*e)) pp.one_lt
    (by have lp : 0 < l := by omega
        exact Nat.mul_pos (by decide) (Nat.mul_pos lp (by omega))) (by omega)
  let c := P^i
  have cp : 0 < c := pow_pos pp.pos i
  have ce : 5*(c*e) ≤ 7*D := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < l)
    calc
      _ = P^i * (5*(l*e)) := by unfold c; ring
      _ ≤ 7*D*P := high
      _ ≤ 7*D*l := Nat.mul_le_mul_left _ pl
  let n := max e (D/c)
  obtain ⟨u, up, nu, un⟩ := gap n (he.trans (le_max_left _ _))
  have eu := (le_max_left e (D/c)).trans_lt nu
  have du := (Nat.div_lt_iff_lt_mul cp).mp ((le_max_right e (D/c)).trans_lt nu)
  have um : u < l*e := by
    have small : 7*n < 5*(l*e) := by
      unfold n
      rcases le_total e (D/c) with h1 | h1
      · rw [max_eq_right h1]
        apply lt_of_mul_lt_mul_left _ cp.le
        have dv := Nat.mul_div_le D c
        change 7*D < c * (5*(l*e)) at low
        nlinarith
      · rw [max_eq_left h1]
        nlinarith
    omega
  refine ⟨i,u,⟨up,Or.inr ⟨eu,um.le⟩,fun dvd => ?_⟩,by rw [mul_comm]; exact du,?_⟩
  · have := Nat.le_of_dvd (by omega : 0 < h) dvd
    omega
  · change c*u < 2*D
    have last := Nat.mul_le_mul_left c un
    have cn : 5*(c*n) ≤ 7*D := by
      unfold n
      rcases le_total e (D/c) with a | a
      · rw [max_eq_right a]; linarith [Nat.mul_div_le D c]
      · rwa [max_eq_left a]
    nlinarith [Nat.mul_pos cp (by omega : 0 < e)]


private lemma chain {a b c : ℕ} (pp : P.Prime)
    (aa : Allowed e l h a) (ab : Allowed e l h b) (ac : Allowed e l h c)
    (ba : b < 2*a) (cb : c < 2*b) (wrap : P*a < 2*c) (last : c < D) :
    Hit e l h P D := by
  obtain ⟨i,lo,hi⟩ := scale (A := D) (B := c) pp.one_lt ac.1.pos (by omega)
  by_cases ca : D < P^i*a
  · refine ⟨i,a,aa,ca,?_⟩
    apply lt_of_mul_lt_mul_right _ pp.pos.le
    calc
      P^i*a*P = P^i*(P*a) := by ring
      _ < P^i*(2*c) := Nat.mul_lt_mul_of_pos_left wrap (pow_pos pp.pos i)
      _ = 2*(P^i*c) := by ring
      _ ≤ 2*(D*P) := Nat.mul_le_mul_left _ hi
      _ = 2*D*P := by ring
  by_cases bb : D < P^i*b
  · exact ⟨i,b,ab,bb,by linarith [Nat.mul_lt_mul_of_pos_left ba (pow_pos pp.pos i)]⟩
  exact ⟨i,c,ac,by omega,by linarith [Nat.mul_lt_mul_of_pos_left cb (pow_pos pp.pos i)]⟩


theorem select (he : 2 ≤ e) (hh : 2 ≤ h) (hl : h < l) (even : 2 ∣ h)
    (pp : P.Prime) (least : ∀ p : ℕ, p.Prime → ¬ p ∣ h → P ≤ p)
    (pl : P ≤ l) (hd : l*e ≤ D) : Hit e l h P D := by
  by_cases el : e ≤ l
  · obtain ⟨i,u,⟨pr,rg,nd⟩,lo,hi⟩ :=
      LonelyRunner.Selection.hit he hh hl even pp least pl hd
    exact ⟨i,u,⟨pr,by omega,nd⟩,lo,hi⟩
  by_cases big : 8 ≤ e
  · exact tall big (by omega) hh hl pp pl hd
  have p3 := least 3 Nat.prime_three (by omega)
  have me := Nat.mul_le_mul_right e (show 3 ≤ l by omega)
  by_cases first : e = 4
  · have u : Allowed e l h 5 := ⟨by decide,by omega,by omega⟩
    have v : Allowed e l h 7 := ⟨by decide,by omega,by omega⟩
    have w : Allowed e l h 11 := ⟨by decide,by omega,by omega⟩
    exact chain pp u v w (by decide) (by decide) (by omega) (by omega)
  by_cases middle : e ≤ 6
  · have u : Allowed e l h 7 := ⟨by decide,by omega,by omega⟩
    have v : Allowed e l h 13 := ⟨by decide,by omega,by omega⟩
    exact chain pp u v v (by decide) (by decide) (by omega) (by omega)
  have u : Allowed e l h 11 := ⟨by decide,by omega,by omega⟩
  have v : Allowed e l h 19 := ⟨by decide,by omega,by omega⟩
  exact chain pp u v v (by decide) (by decide) (by omega) (by omega)

end OpenSelection

/-- Units at earlier rows with larger multipliers lie beyond the
whole closed window. -/
def Prior (M : ℕ) (K : ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ e, e < a → Row M K e → K 1 < K (e+1) → 3 ≤ K (e+1) →
    ∀ b, e < b → b.Coprime (M-e) → K (e+1)*e < b

def base (F l : ℕ) := F / F.gcd l

structure Factors (M : ℕ) (K : ℕ → ℕ) (a F e b h : ℕ) : Prop where
  am : a < M
  obs : Obstruction M K a F e
  div : b ∣ F
  cop : b.Coprime (M-e)
  big : K (e+1)*e < b
  eq : a-e = b*h
  h2 : 2 ≤ h
  even : 2 ∣ h
  lt : h < K (e+1)
  larger : K (a+1) < K (e+1)
  missing : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ M-a ∧ p ∣ K (e+1)
  primes : ∀ p : ℕ, p.Prime → (p ≤ K (e+1) ∨ e < p ∧ p ≤ K (e+1)*e) → p ∣ M-e
  except : e = 1 → K (e+1) = 3 → Exception K a F

variable {b : ℕ}

theorem Factors.transfer (data : Factors M K a F e b h) {p : ℕ} (pp : p.Prime)
    (rg : p ≤ K (e+1) ∨ e < p ∧ p ≤ K (e+1)*e) : p ∣ M-a ↔ p ∣ h := by
  have pe := data.primes p pp rg
  have am := data.am
  have ea := data.obs.2.2.2.1
  have pb := pp.coprime_iff_not_dvd.mp (data.cop.symm.of_dvd_left pe)
  have iff : p ∣ a-e ↔ p ∣ h := by rw [data.eq, pp.dvd_mul, or_iff_right pb]
  rw [← iff, ← Nat.dvd_sub_iff_right (show a-e ≤ M-e by omega) pe,
    show M-e-(a-e) = M-a by omega]

theorem factors (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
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

def LeastMissing (q P : ℕ) : Prop :=
  P.Prime ∧ ¬P ∣ q ∧ ∀ p : ℕ, p.Prime → ¬p ∣ q → P ≤ p

theorem Factors.least (data : Factors M K a F e b h) (least : LeastMissing (M-a) P) :
    P ≤ K (e+1) ∧ LeastMissing h P := by
  obtain ⟨p,pp,pm,pd⟩ := data.missing
  have pl := (least.2.2 p pp pm).trans (Nat.le_of_dvd
    (by have := data.lt; omega : 0 < K (e+1)) pd)
  refine ⟨pl,least.1,mt (data.transfer least.1 (.inl pl)).mpr least.2.1,?_⟩
  intro u pu nd
  by_cases le : u ≤ K (e+1)
  · exact least.2.2 u pu (mt (data.transfer pu (.inl le)).mp nd)
  · omega

theorem Factors.six (data : Factors M K a F e b h) (least : LeastMissing (M-a) P)
    (five : P = 5) : 6 ∣ h ∧ 7 ≤ K (e+1) := by
  have prev := (data.least least).2.2.2
  have three : 3 ∣ h := by by_contra nd; have := prev _ Nat.prime_three nd; omega
  have := data.even
  have := data.h2
  have := data.lt
  constructor <;> omega

theorem Factors.select (data : Factors M K a F e b h) (least : LeastMissing (M-a) P)
    (ne : ¬(e = 1 ∧ K (e+1) = 3)) :
    ∃ i u : ℕ, a < P^i*u ∧ P^i*u < 2*a ∧ u.Coprime (M-a) ∧
      (u < b ∨ (P = 5 ∧ u ∣ (5*7)^3)) := by
  obtain ⟨pl,pp,nd,prev⟩ := data.least least
  have h2 := data.h2
  have hl := data.lt
  have even := data.even
  have ep := data.obs.2.2.1.1
  have big := data.big
  have eq := data.eq
  have size := Nat.le_mul_of_pos_right (K (e+1)) ep
  have hd : K (e+1)*e ≤ a := by have := Nat.le_mul_of_pos_right b (by omega : 0 < h); omega
  have usePrime (i u : ℕ) (pu : u.Prime) (rg : u ≤ K (e+1) ∨ e < u ∧ u ≤ K (e+1)*e)
      (nu : ¬u ∣ h) (lo : a < P^i*u) (hi : P^i*u < 2*a) :
      a < P^i*u ∧ P^i*u < 2*a ∧ u.Coprime (M-a) ∧ (u < b ∨ (P = 5 ∧ u ∣ (5*7)^3)) :=
    ⟨lo,hi,pu.coprime_iff_not_dvd.mpr (mt (data.transfer pu rg).mp nu),.inl (by omega)⟩
  by_cases one : e = 1
  · have p3 : 3 ≤ P := by
      have := pp.two_le
      have p2 : P ≠ 2 := by intro h; subst P; contradiction
      omega
    have five : 5 ≤ K (e+1) := by
      obtain ⟨u,pu,nu,ud⟩ := data.missing
      have le := least.2.2 u pu nu
      have ule := Nat.le_of_dvd (by omega : 0 < K (e+1)) ud
      by_contra! lt
      have : K (e+1) = 4 := by omega
      rw [this] at ud
      have h4 : (4 : ℕ) = 2^2 := rfl
      rw [h4] at ud
      have := Nat.le_of_dvd (by decide : 0 < 2) (pu.dvd_of_dvd_pow ud)
      omega
    have start (six : 6 ∣ h) : 67 ≤ a := by
      have two := data.primes 2 Nat.prime_two (.inl (by omega))
      have three := data.primes 3 Nat.prime_three (.inl (by omega))
      have nb2 := Nat.prime_two.coprime_iff_not_dvd.mp (data.cop.symm.of_dvd_left two)
      have nb3 := Nat.prime_three.coprime_iff_not_dvd.mp (data.cop.symm.of_dvd_left three)
      have := Nat.mul_le_mul (show 11 ≤ b by omega) (show 6 ≤ h by omega)
      omega
    obtain ⟨i,u,seed,lo,hi⟩ := LonelyRunner.LowSpectrum.firstRow pp p3 nd h2 hl
      prev five (size.trans hd) start
    refine ⟨i,u,?_⟩
    rcases seed with ⟨pu,le,nh⟩ | ⟨p5,n7,cases⟩
    · exact usePrime i u pu (.inl le) nh lo hi
    have le := (data.six least p5).2
    have cu : u ∣ (5*7)^3 := by rcases cases with rfl | rfl | rfl | rfl <;> decide
    have c5 : Nat.Coprime 5 (M-a) := by rw [← p5]; exact pp.coprime_iff_not_dvd.mpr least.2.1
    have c7 := (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr
      (mt (data.transfer (by decide : Nat.Prime 7) (.inl le)).mp n7)
    exact ⟨lo,hi,((c5.mul_left c7).pow_left 3).of_dvd_left cu,.inr ⟨p5,cu⟩⟩
  obtain ⟨i,u,⟨pu,rg,nh⟩,lo,hi⟩ := OpenSelection.select (by omega : 2 ≤ e)
    h2 hl even pp prev pl hd
  exact ⟨i,u,usePrime i u pu rg nh lo hi⟩

theorem only_triple (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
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
theorem descent (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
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

theorem unit_exclusion (hm : 31 ≤ M) (valid : Valid M V) (pair : Paired M V K)
    (low : Low M V) (r : Row M K a) (gt : K 1 < K (a+1)) (three : 3 ≤ K (a+1))
    (lo : a < F) (cop : F.Coprime (M-a)) : K (a+1)*a < F := by
  by_contra! hi
  obtain ⟨e,obs⟩ := obstruction_of_unit hm valid pair low r gt lo hi cop
  have := (descent hm valid pair low r gt F e obs).1
  omega

end Spectrum.Work4
