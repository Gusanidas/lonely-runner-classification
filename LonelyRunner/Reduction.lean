module

public import LonelyRunner.Tight

/-! The mixed-multiplier descent, separated from the proof of the arithmetic
input in Selection.lean. -/

@[expose] public section

namespace LonelyRunner

/-- Integer version of the prime selection lemma in note 23 §4. -/
def PrimeSelection : Prop :=
  ∀ e l h P D : ℕ, 2 ≤ e → 2 ≤ h → h < l → 2 ∣ h →
    P.Prime → ¬ P ∣ h → (∀ p : ℕ, p.Prime → ¬ p ∣ h → P ≤ p) →
    P ≤ l → l*e ≤ D →
    ∃ i u : ℕ, u.Prime ∧ (u ≤ l ∨ e ≤ u ∧ u < l*e) ∧ ¬ u ∣ h ∧
      D ≤ P^i*u ∧ P^i*u < 2*D

variable {N d e F : ℕ} {K : ℕ → ℕ}

/-- Strip off gcd(F,k), leaving a divisor of d-e that is a unit at N-e.
Minimality of d forces this cofactor beyond the whole earlier window. -/
private lemma cofactor (fam : Family N K) (u : UnitIn N K d F)
    (first : ∀ e, e < d → ∀ f, ¬ UnitIn N K e f) (bl : Blocks K d F e) :
    ∃ b h : ℕ, b ∣ F ∧ b.Coprime (N-e) ∧ K e * e ≤ b ∧
      d-e = b*h ∧ 0 < h ∧ h < K e := by
  obtain ⟨hd, hdN, df, _, cp⟩ := u
  obtain ⟨he, ed, le, dvd⟩ := bl
  have hk := (fam e he (ed.trans hdN)).2.2.1
  let g := F.gcd (K e)
  let b := F/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gf : g ∣ F := Nat.gcd_dvd_left _ _
  have gk : g ∣ K e := Nat.gcd_dvd_right _ _
  have gb : g*b = F := Nat.mul_div_cancel' gf
  have gkle := Nat.le_of_dvd hk gk
  have eb : e ≤ b := by
    by_contra! lt
    have := Nat.mul_lt_mul_of_pos_left lt gp
    have := Nat.mul_le_mul_right e gkle
    omega
  have bd : b ∣ d-e := by
    apply (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left gp).mp
    rw [← mul_assoc, Nat.mul_div_cancel' gk, Nat.mul_div_cancel' gf]
    exact dvd
  have bf : b ∣ F := ⟨g, by rw [mul_comm, gb]⟩
  have be : b.Coprime (N-e) := by
    apply Nat.coprime_of_dvd
    intro p prime pb pne
    have pd := Nat.dvd_trans pb bd
    have pn := Nat.dvd_sub pne pd
    rw [show N-e-(d-e) = N-d by omega] at pn
    exact prime.coprime_iff_not_dvd.mp (cp.of_dvd_left (Nat.dvd_trans pb bf)) pn
  have bound : K e * e ≤ b := by
    by_contra! lt
    exact first e ed b ⟨he, ed.trans hdN, eb, lt, be⟩
  obtain ⟨h, eq⟩ := bd
  have pos : 0 < h := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at eq; omega)
  have lt : h < g := Nat.lt_of_mul_lt_mul_left (a := b) (by rw [mul_comm b g, gb]; omega)
  exact ⟨b, h, bf, be, bound, eq, pos, lt.trans_le gkle⟩

/-- A blocker always has a multiplier with some prime factor missing at q. -/
private lemma missing_prime (fam : Family N K) (u : UnitIn N K d F)
    (bl : Blocks K d F e) : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ N-d ∧ p ≤ K e := by
  obtain ⟨p, hp, pf, pk⟩ := Nat.Prime.not_coprime_iff_dvd.mp (bl.shared u.2.2.1)
  have hk := (fam e bl.1 (bl.2.1.trans u.2.1)).2.2.1
  exact ⟨p, hp, hp.coprime_iff_not_dvd.mp (u.2.2.2.2.of_dvd_left pf), Nat.le_of_dvd hk pk⟩

/-- Once the first failing row is fixed, minimize the cost k*e of any
blocker of any unit in that row. A second unit then contradicts minimality. -/
private theorem eliminate (sel : PrimeSelection) (fam : Family N K)
    (blockedAt : ∀ f, UnitIn N K d f → ∃ j, Blocks K d f j)
    (first : ∀ e, e < d → ∀ f, ¬ UnitIn N K e f) (start : UnitIn N K d F) : False := by
  classical
  have blocked : ∃ M, ∃ f e, UnitIn N K d f ∧ Blocks K d f e ∧ M = K e*e := by
    obtain ⟨e, bl⟩ := blockedAt _ start
    exact ⟨_, F, e, start, bl, rfl⟩
  obtain ⟨f,e,u,bl,minEq⟩ := Nat.find_spec blocked
  obtain ⟨b,h,_,be,bound,eq,hpos,hlt⟩ := cofactor fam u first bl
  obtain ⟨r,hr,rnd,rle⟩ := missing_prime fam u bl
  have ex : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ N-d := ⟨r,hr,rnd⟩
  let P := Nat.find ex
  have pp : P.Prime := (Nat.find_spec ex).1
  have nd : ¬ P ∣ N-d := (Nat.find_spec ex).2
  have pl : P ≤ K e := (Nat.find_min' ex ⟨hr,rnd⟩).trans rle
  obtain ⟨he, ed, _, _⟩ := bl
  obtain ⟨hd, hdN, df, fd, _⟩ := u
  have en := ed.trans hdN
  have earlier (j : ℕ) (hj : 0 < j) (jd : j < d) (p : ℕ) (pr : p.Prime)
      (le : p ≤ K j) : p ∣ N-j := by
    obtain ⟨i, lo, hi⟩ := power_in_window hj pr.one_lt
    by_contra nd
    exact first j jd (p^i) ⟨hj,jd.trans hdN,lo,hi.trans_le (Nat.mul_le_mul_right j le),
      (pr.coprime_iff_not_dvd.mpr nd).pow_left i⟩
  have e2 : 2 ≤ e := by
    by_contra! lt
    have : e = 1 := by omega
    subst e
    exact first 1 ed 1 ⟨by decide, en, le_rfl, by simpa using hr.one_lt.trans_le rle,
      Nat.coprime_one_left _⟩
  have kd : 2 ≤ K d := by nlinarith
  have equiv (p : ℕ) (hp : p.Prime) (pe : p ∣ N-e) : p ∣ N-d ↔ p ∣ h := by
    have pb : ¬ p ∣ b := hp.coprime_iff_not_dvd.mp (be.symm.of_dvd_left pe)
    have hh : p ∣ d-e ↔ p ∣ h := by rw [eq, hp.dvd_mul, or_iff_right pb]
    rw [← hh, ← Nat.dvd_sub_iff_right (show d-e ≤ N-e by omega) pe,
      show N-e-(d-e) = N-d by omega]
  have small (p : ℕ) (hp : p.Prime) (le : p ≤ K e) : p ∣ N-d ↔ p ∣ h :=
    equiv p hp (earlier e he ed p hp le)
  have evenD : 2 ∣ N-d := by
    by_contra odd
    obtain ⟨i, lo, hi⟩ := power_in_window hd (show 1 < (2 : ℕ) by decide)
    have ui : UnitIn N K d (2^i) := ⟨hd, hdN, lo, hi.trans_le (Nat.mul_le_mul_right d kd),
      (Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left i⟩
    obtain ⟨j, bj⟩ := blockedAt _ ui
    have jk : 2 ≤ K j := by
      obtain ⟨s,sp,_,sl⟩ := missing_prime fam ui bj
      exact sp.two_le.trans sl
    have ej := earlier j bj.1 bj.2.1 2 Nat.prime_two jk
    obtain ⟨c,_,cd,cj,cl,_,_,_⟩ := cofactor fam ui first bj
    have cop := (cj.coprime_dvd_right ej).pow_right i
    have one := Nat.le_of_dvd (by decide : 0 < 1)
      (cop.dvd_of_dvd_mul_left (by simpa using cd : c ∣ 2^i * 1))
    have := Nat.le_mul_of_pos_right (K j) bj.1
    omega
  have even := (small 2 Nat.prime_two (by omega)).mp evenD
  have ph : ¬ P ∣ h := mt (small P pp pl).mpr nd
  have least (p : ℕ) (hp : p.Prime) (np : ¬ p ∣ h) : P ≤ p := by
    by_cases le : p ≤ K e
    · exact Nat.find_min' ex ⟨hp, mt (small p hp le).mp np⟩
    · omega
  have md : K e*e ≤ d := by
    have := Nat.le_mul_of_pos_right b hpos
    omega
  obtain ⟨i,w,wp,range,wh,lo,hi⟩ :=
    sel e (K e) h P d e2 (by omega) hlt even pp ph least pl md
  have we : w ∣ N-e := by
    rcases range with le | ⟨low,high⟩
    · exact earlier e he ed w wp le
    · by_contra nd
      exact first e ed w ⟨he,en,low,high,wp.coprime_iff_not_dvd.mpr nd⟩
  have wn : ¬ w ∣ N-d := mt (equiv w wp we).mp wh
  have wlt : w < K e * e := by
    rcases range with le | pair
    · nlinarith
    · exact pair.2
  have unit : UnitIn N K d (P^i*w) := by
    refine ⟨hd, hdN, lo, hi.trans_le (Nat.mul_le_mul_right d kd), ?_⟩
    exact ((pp.coprime_iff_not_dvd.mpr nd).pow_left i).mul_left
      (wp.coprime_iff_not_dvd.mpr wn)
  obtain ⟨j, bj⟩ := blockedAt _ unit
  have minimal : Nat.find blocked ≤ K j*j := Nat.find_min' blocked ⟨_,j,unit,bj,rfl⟩
  obtain ⟨c,_,cd,cj,cl,_,_,_⟩ := cofactor fam unit first bj
  obtain ⟨s,sp,sn,sl⟩ := missing_prime fam unit bj
  have pj : P ≤ K j := (Nat.find_min' ex ⟨sp,sn⟩).trans sl
  have pd := earlier j bj.1 bj.2.1 P pp pj
  have cw := ((cj.coprime_dvd_right pd).pow_right i).dvd_of_dvd_mul_left cd
  have := Nat.le_of_dvd wp.pos cw
  omega

/-- Find a survivor in the first failing interval, independent of later rows. -/
theorem survivor_of_selection (sel : PrimeSelection) (fam : Family N K)
    (first : ∀ e, e < d → ∀ f, ¬ UnitIn N K e f) (start : UnitIn N K d F) :
    ∃ f, UnitIn N K d f ∧ ∀ j, ¬ Blocks K d f j := by
  by_contra! none
  exact eliminate sel fam none first start

theorem gw_of_selection (sel : PrimeSelection) (fam : Family N K)
    (ns : ¬ Strict N K) : GW N K := by
  classical
  intro d F u
  have fails : ∃ j f, UnitIn N K j f := ⟨d,F,u⟩
  obtain ⟨f,hf⟩ := Nat.find_spec fails
  exact eliminate sel fam (fun _ => blocker_of_not_strict fam ns)
    (fun _ lt _ t => Nat.find_min fails lt ⟨_,t⟩) hf

end LonelyRunner
