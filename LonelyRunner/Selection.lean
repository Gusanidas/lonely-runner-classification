module

public import LonelyRunner.Reduction
public import LonelyRunner.PrimeGap
import Mathlib.Tactic.NormNum.Prime

/-! A proof of the prime-selection lemma of note 23.
The short interval bound is proved in PrimeGap.lean. -/

@[expose] public section
namespace LonelyRunner
namespace Selection

open ShortInterval

variable {e l h P D : ℕ}

def Allowed (e l h u : ℕ) : Prop :=
  u.Prime ∧ (u ≤ l ∨ e ≤ u ∧ u < l*e) ∧ ¬ u ∣ h

def Hit (e l h P D : ℕ) : Prop :=
  ∃ i u : ℕ, Allowed e l h u ∧ D < P^i*u ∧ P^i*u < 2*D

/-- Stop at the first strict crossing, keeping both integer bounds. -/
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

private lemma two_primes {n : ℕ} (hn : 8 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ q < 2*n := by
  obtain ⟨p,hp,np,pn⟩ := gap n hn
  obtain ⟨q,hq,pq,qp⟩ := gap p (by omega)
  exact ⟨p,q,hp,hq,np,pq,by omega⟩

/-- For large P, the primes below P already have large product.
Use just 2, 3 and two primes between P/2 and P. -/
private lemma size (prime : P.Prime) (hl : 56 ≤ l) (hpos : 2 ≤ h) (hlt : h < l) (even : 2 ∣ h)
    (least : ∀ p : ℕ, p.Prime → ¬ p ∣ h → P ≤ p) :
    P*P ≤ l ∧ 8*P ≤ l := by
  have prev (p : ℕ) (pr : p.Prime) (lt : p < P) : p ∣ h :=
    by by_contra nd; exact lt.not_ge (least p pr nd)
  by_cases small : P ≤ 7
  · exact ⟨(Nat.mul_le_mul small small).trans (by omega), by omega⟩
  have three := prev 3 (by norm_num) (by omega)
  have five := prev 5 (by norm_num) (by omega)
  have seven := prev 7 (by norm_num) (by omega)
  by_cases med : P ≤ 14
  · exact ⟨(Nat.mul_le_mul med med).trans (by omega), by omega⟩
  have big : 16 ≤ P := by
    by_contra! lt
    have notp : ¬ Nat.Prime 15 := by norm_num
    exact notp (by rwa [show 15 = P by omega])
  obtain ⟨p,q,pp,qp,lt,pq,qu⟩ := two_primes (n := P/2) (by omega)
  have cp := (Nat.coprime_primes pp qp).mpr pq.ne
  have div := cp.mul_dvd_of_dvd_of_dvd (prev p pp (by omega)) (prev q qp (by omega))
  have aux (r : ℕ) (pr : r.Prime) (hr : 6 < r) : Nat.Coprime 6 r :=
    (pr.coprime_iff_not_dvd.mpr (fun dvd => hr.not_ge (Nat.le_of_dvd (by decide) dvd))).symm
  have all := ((aux p pp (by omega)).mul_right (aux q qp (by omega))).mul_dvd_of_dvd_of_dvd
    (by omega : 6 ∣ h) div
  have bound := Nat.le_of_dvd (by omega : 0 < h) all
  have prod := Nat.mul_le_mul (show P ≤ 2*p by omega) (show P ≤ 2*q by omega)
  constructor <;> nlinarith

/-- When e is large the primes in [e,l*e) alone suffice. -/
theorem tall (he : 8 ≤ e) (el : l < e) (hh : 2 ≤ h) (hl : h < l)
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
  refine ⟨i,u,⟨up,Or.inr ⟨eu.le,um⟩,fun dvd => ?_⟩,by rw [mul_comm]; exact du,?_⟩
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

/-- In this range every prime below 2*l is eligible unless it divides h. -/
theorem wide (el : e ≤ l) (he : 2 ≤ e) (hl : 56 ≤ l)
    (hh : 2 ≤ h) (hlt : h < l) (even : 2 ∣ h) (pp : P.Prime)
    (least : ∀ p : ℕ, p.Prime → ¬ p ∣ h → P ≤ p) (hd : l*e ≤ D) :
    Hit e l h P D := by
  obtain ⟨sq, eight⟩ := size pp hl hh hlt even least
  obtain ⟨i,low,high⟩ := scale (A := D) (B := l) pp.one_lt (by omega)
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < e)).trans hd)
  let c := P^i
  have cp : 0 < c := pow_pos pp.pos i
  have div (j : ℕ) (le : j*P ≤ l) : j ≤ D/c := by
    apply (Nat.le_div_iff_mul_le cp).mpr
    apply le_of_mul_le_mul_right _ pp.pos
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right c le).trans (by rw [mul_comm l c]; exact high)
  obtain ⟨p,q,hp,hq,np,pq,qn⟩ := two_primes (div 8 eight)
  have top : D/c < l := (Nat.div_lt_iff_lt_mul cp).mpr (by rw [mul_comm]; exact low)
  have prod : l < p*q := by
    have dp := (Nat.div_lt_iff_lt_mul cp).mp np
    have pq' := (div P sq).trans_lt (np.trans pq)
    apply lt_of_mul_lt_mul_left _ cp.le
    calc
      c*l ≤ D*P := high
      _ < p*c*P := Nat.mul_lt_mul_of_pos_right dp pp.pos
      _ ≤ c*(p*q) := by rw [mul_comm p c, mul_assoc]; gcongr
  have get (u : ℕ) (pr : u.Prime) (lo : D/c < u) (up : u < 2*(D/c)) (nd : ¬ u ∣ h) :
      Hit e l h P D := by
    have rng : u ≤ l ∨ e ≤ u ∧ u < l*e := by
      have := Nat.mul_le_mul_left l he
      omega
    refine ⟨i,u,⟨pr,rng,nd⟩,?_,?_⟩
    · rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul cp).mp lo
    · change c*u < 2*D
      have := Nat.mul_lt_mul_of_pos_left up cp
      linarith [Nat.mul_div_le D c]
  by_cases ph : p ∣ h
  · apply get q hq (np.trans pq) qn
    intro qh
    have both := ((Nat.coprime_primes hp hq).mpr pq.ne).mul_dvd_of_dvd_of_dvd ph qh
    have := Nat.le_of_dvd (by omega : 0 < h) both
    omega
  · exact get p hp np (pq.trans qn) ph

/-- Three primes suffice if their doubling intervals overlap, including
the wrap from the last prime to P times the first. Repetitions are allowed. -/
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

/-- Five chains cover the whole residual range. The divisions of h and
the membership of the listed primes are checked by integer arithmetic. -/
private lemma small (he : 2 ≤ e) (hh : 2 ≤ h) (hl : h < l) (even : 2 ∣ h)
    (pp : P.Prime) (least : ∀ p : ℕ, p.Prime → ¬ p ∣ h → P ≤ p) (hd : l*e ≤ D)
    (limit : l < 56) (range : e ≤ l ∨ e < 8) : Hit e l h P D := by
  have minM : 2*l ≤ l*e := by rw [mul_comm]; exact Nat.mul_le_mul_left l he
  by_cases a : ¬ 3 ∣ h
  · have bound := least 3 (by norm_num) a
    by_cases b : (¬ 5 ∣ h) ∧ (5 ≤ l ∨ e ≤ 5)
    · have u : Allowed e l h 3 := ⟨by norm_num, .inl (by omega), a⟩
      have v : Allowed e l h 5 := ⟨by norm_num, by omega, b.1⟩
      exact chain pp u v v (by decide) (by decide) (by omega) (by omega)
    · have prod : 13 < l*e := by
        by_cases dv : 5 ∣ h
        · omega
        · have := Nat.mul_le_mul (show 3 ≤ l by omega) (show 6 ≤ e by omega)
          omega
      have u : Allowed e l h 7 := ⟨by norm_num, by omega, by omega⟩
      have v : Allowed e l h 13 := ⟨by norm_num, by omega, by omega⟩
      exact chain pp u v v (by decide) (by decide) (by omega) (by omega)
  · by_cases b : ¬ 5 ∣ h
    · have bound := least 5 (by norm_num) b
      by_cases c : 7 ∣ h
      · have u : Allowed e l h 11 := ⟨by norm_num, by omega, by omega⟩
        have v : Allowed e l h 19 := ⟨by norm_num, by omega, by omega⟩
        have w : Allowed e l h 37 := ⟨by norm_num, by omega, by omega⟩
        exact chain pp u v w (by decide) (by decide) (by omega) (by omega)
      · have u : Allowed e l h 5 := ⟨by norm_num, by omega, b⟩
        have v : Allowed e l h 7 := ⟨by norm_num, by omega, c⟩
        have w : Allowed e l h 13 := ⟨by norm_num, by omega, by omega⟩
        exact chain pp u v w (by decide) (by decide) (by omega) (by omega)
    · have bound := least 7 (by norm_num) (by omega)
      have u : Allowed e l h 17 := ⟨by norm_num, by omega, by omega⟩
      have v : Allowed e l h 31 := ⟨by norm_num, by omega, by omega⟩
      have w : Allowed e l h 61 := ⟨by norm_num, by omega, by omega⟩
      exact chain pp u v w (by decide) (by decide) (by omega) (by omega)

/-- Both endpoints can be excluded, so rounding a real target down is safe. -/
theorem hit (he : 2 ≤ e) (hh : 2 ≤ h) (hl : h < l) (even : 2 ∣ h)
    (pp : P.Prime) (least : ∀ p : ℕ, p.Prime → ¬ p ∣ h → P ≤ p)
    (pl : P ≤ l) (hd : l*e ≤ D) : Hit e l h P D := by
  by_cases el : e ≤ l
  · by_cases big : 56 ≤ l
    · exact wide el he big hh hl even pp least hd
    · exact small he hh hl even pp least hd (by omega) (.inl el)
  · by_cases big : 8 ≤ e
    · exact tall big (by omega) hh hl pp pl hd
    · exact small he hh hl even pp least hd (by omega) (.inr (by omega))

end Selection

/-- The integer selection lemma used in the mixed-multiplier descent. -/
theorem primeSelection : PrimeSelection := by
  intro e l h P D he hh hl even pp _ least pl hd
  obtain ⟨i,u,⟨pr,rg,nd⟩,lo,hi⟩ := Selection.hit he hh hl even pp least pl hd
  exact ⟨i,u,pr,rg,nd,lo.le,hi⟩

/-- Note 23 §4 with a real target D, even with strict lower endpoint. -/
theorem primeSelection_real {e l h P : ℕ} {D : ℝ} (he : 2 ≤ e) (hh : 2 ≤ h)
    (hl : h < l) (even : 2 ∣ h) (pp : P.Prime) (least : ∀ p : ℕ, p.Prime → ¬ p ∣ h → P ≤ p)
    (pl : P ≤ l) (hd : ↑(l*e : ℕ) ≤ D) :
    ∃ i u : ℕ, u.Prime ∧ (u ≤ l ∨ e ≤ u ∧ u < l*e) ∧ ¬ u ∣ h ∧
      D < ↑(P^i*u : ℕ) ∧ ↑(P^i*u : ℕ) < 2*D := by
  have pos : 0 ≤ D := le_trans (Nat.cast_nonneg _) hd
  obtain ⟨i,u,⟨pr,rg,nd⟩,lo,hi⟩ :=
    Selection.hit he hh hl even pp least pl (Nat.le_floor hd)
  refine ⟨i,u,pr,rg,nd,?_,?_⟩
  · exact (Nat.floor_lt pos).mp lo
  · exact lt_of_lt_of_le (show ↑(P^i*u : ℕ) < (2 : ℝ)*↑⌊D⌋₊ by exact_mod_cast hi)
      (by linarith [Nat.floor_le pos])

end LonelyRunner
