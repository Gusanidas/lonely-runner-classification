module

public import LonelyRunner.Selection
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! The e = 1 selection step in SINGLETON.md. A prime in the old
selection lemma could be larger than the first row's entire product.
Here we only use primes up to l, or products of 5 and 7 in one case. -/

namespace LonelyRunner.LowSpectrum

open ShortInterval

variable {l h P D : ℕ}

def Seed (l h P u : ℕ) : Prop :=
  (u.Prime ∧ u ≤ l ∧ ¬ u ∣ h) ∨
  (P = 5 ∧ ¬ 7 ∣ h ∧ (u = 125 ∨ u = 175 ∨ u = 245 ∨ u = 343))

def Trial (l h P D : ℕ) : Prop :=
  ∃ i u : ℕ, Seed l h P u ∧ D < P^i*u ∧ P^i*u < 2*D

private lemma cross {A B : ℕ} (pp : P.Prime) (pos : 0 < B) (le : B ≤ A) :
    ∃ i : ℕ, A < P^i * B ∧ P^i * B ≤ A * P := by
  have ex : ∃ i : ℕ, A < P^i * B :=
    ⟨A, (Nat.lt_pow_self pp.one_lt).trans_le (Nat.le_mul_of_pos_right _ pos)⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases eq : Nat.find ex with
  | zero => simp only [pow_zero, one_mul]; exact le.trans (Nat.le_mul_of_pos_right _ pp.pos)
  | succ i =>
    have prev : P^i * B ≤ A := le_of_not_gt (Nat.find_min ex (m := i) (by omega))
    rw [pow_succ, mul_right_comm]
    exact Nat.mul_le_mul_right _ prev

private lemma chain {a b c d : ℕ} (pp : P.Prime)
    (aa : Seed l h P a) (ab : Seed l h P b) (ac : Seed l h P c) (ad : Seed l h P d)
    (ba : b < 2*a) (cb : c < 2*b) (dc : d < 2*c)
    (wrap : P*a < 2*d) (last : d ≤ D) : Trial l h P D := by
  obtain ⟨i,lo,hi⟩ := cross pp (B := d) (by omega) last
  by_cases ca : D < P^i*a
  · refine ⟨i,a,aa,ca,?_⟩
    apply lt_of_mul_lt_mul_right _ pp.pos.le
    calc
      P^i*a*P = P^i*(P*a) := by ring
      _ < P^i*(2*d) := Nat.mul_lt_mul_of_pos_left wrap (pow_pos pp.pos i)
      _ = 2*(P^i*d) := by ring
      _ ≤ 2*(D*P) := Nat.mul_le_mul_left _ hi
      _ = 2*D*P := by ring
  by_cases bb : D < P^i*b
  · exact ⟨i,b,ab,bb,by linarith [Nat.mul_lt_mul_of_pos_left ba (pow_pos pp.pos i)]⟩
  by_cases cc : D < P^i*c
  · exact ⟨i,c,ac,cc,by linarith [Nat.mul_lt_mul_of_pos_left cb (pow_pos pp.pos i)]⟩
  exact ⟨i,d,ad,lo,by linarith [Nat.mul_lt_mul_of_pos_left dc (pow_pos pp.pos i)]⟩

private lemma composite (pp : P.Prime) (eq : P = 5) (h7 : ¬ 7 ∣ h)
    (hd : 67 ≤ D) : Trial l h P D := by
  have a : Seed l h P 125 := .inr ⟨eq, h7, by decide⟩
  have b : Seed l h P 175 := .inr ⟨eq, h7, by decide⟩
  have c : Seed l h P 245 := .inr ⟨eq, h7, by decide⟩
  have d : Seed l h P 343 := .inr ⟨eq, h7, by decide⟩
  by_cases big : 343 ≤ D
  · exact chain pp a b c d (by decide) (by decide) (by decide) (by omega) big
  by_cases lo : D < 125
  · exact ⟨0,125,a,by simp; omega,by simp; omega⟩
  by_cases mid : D < 175
  · exact ⟨0,175,b,by simp; omega,by simp; omega⟩
  by_cases hi : D < 245
  · exact ⟨0,245,c,by simp; omega,by simp; omega⟩
  exact ⟨0,343,d,by simp; omega,by simp; omega⟩

private lemma two {n : ℕ} (hn : 8 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ q < 2*n := by
  obtain ⟨p,hp,np,pn⟩ := gap n hn
  obtain ⟨q,hq,pq,qp⟩ := gap p (by omega)
  exact ⟨p,q,hp,hq,np,pq,by omega⟩

private lemma size (bound : 484 ≤ l)
    (hh : 2 ≤ h) (hl : h < l) (least : ∀ p : ℕ, p.Prime → ¬ p ∣ h → P ≤ p) :
    4*(P*P) ≤ l ∧ 16*P ≤ l := by
  have prev (p : ℕ) (pr : p.Prime) (lt : p < P) : p ∣ h :=
    by by_contra nd; exact lt.not_ge (least p pr nd)
  by_cases small : P ≤ 11
  · have := Nat.mul_le_mul small small
    omega
  have a := prev 2 (by norm_num) (by omega)
  have b := prev 3 (by norm_num) (by omega)
  have c := prev 5 (by norm_num) (by omega)
  have d := prev 7 (by norm_num) (by omega)
  have f := prev 11 (by norm_num) (by omega)
  by_cases med : P ≤ 15
  · have := Nat.mul_le_mul med med
    omega
  obtain ⟨p,q,pr,qr,np,pq,qn⟩ := two (n := P/2) (by omega)
  have cp := (Nat.coprime_primes pr qr).mpr pq.ne
  have div := cp.mul_dvd_of_dvd_of_dvd (prev p pr (by omega)) (prev q qr (by omega))
  have aux (r : ℕ) (hr : r.Prime) (lt : 5 < r) : Nat.Coprime 30 r := by
    change Nat.Coprime (2*3*5) r
    have step (w : ℕ) (hw : 0 < w) (ltw : w < r) : Nat.Coprime w r :=
      (hr.coprime_iff_not_dvd.mpr (fun dv => ltw.not_ge (Nat.le_of_dvd hw dv))).symm
    exact ((step 2 (by decide) (by omega)).mul_left (step 3 (by decide) (by omega))).mul_left
      (step 5 (by decide) lt)
  have all := ((aux p pr (by omega)).mul_right (aux q qr (by omega))).mul_dvd_of_dvd_of_dvd
    (by omega : 30 ∣ h) div
  have lim := Nat.le_of_dvd (by omega : 0 < h) all
  have prod := Nat.mul_le_mul (show P ≤ 2*p by omega) (show P ≤ 2*q by omega)
  constructor <;> nlinarith

private lemma large (pp : P.Prime) (hh : 2 ≤ h) (hl : h < l)
    (least : ∀ p : ℕ, p.Prime → ¬ p ∣ h → P ≤ p) (hd : l ≤ D) (big : 484 ≤ l) :
    Trial l h P D := by
  obtain ⟨sq,eight⟩ := size big hh hl least
  obtain ⟨i,low,high⟩ := cross (A := 2*D) (B := l) pp (by omega) (by omega)
  let c := P^i
  have cp : 0 < c := pow_pos pp.pos i
  have div (j : ℕ) (le : 2*j*P ≤ l) : j ≤ D/c := by
    apply (Nat.le_div_iff_mul_le cp).mpr
    apply le_of_mul_le_mul_right _ (show 0 < 2*P by have := pp.pos; omega)
    calc
      j*c*(2*P) = 2*j*P*c := by ring
      _ ≤ l*c := Nat.mul_le_mul_right c le
      _ ≤ D*(2*P) := by rw [mul_comm l c, ← mul_assoc, mul_comm D 2]; exact high
  obtain ⟨p,q,hp,hq,np,pq,qn⟩ := two (div 8 (by omega))
  have top : 2*(D/c) < l := by
    apply lt_of_mul_lt_mul_right _ cp.le
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self D c)).trans_lt (by rw [mul_comm l c]; exact low)
  have prod : l < p*q := by
    have dp := (Nat.div_lt_iff_lt_mul cp).mp np
    have pq' := (div (2*P) (by nlinarith)).trans_lt (np.trans pq)
    apply lt_of_mul_lt_mul_left _ cp.le
    calc
      c*l ≤ 2*D*P := high
      _ < 2*(p*c)*P := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left dp (by decide)) pp.pos
      _ ≤ c*(p*q) := by rw [show 2*(p*c)*P = c*(p*(2*P)) by ring]; gcongr
  have get (u : ℕ) (pr : u.Prime) (lo : D/c < u) (up : u < 2*(D/c)) (nd : ¬ u ∣ h) :
      Trial l h P D := by
    refine ⟨i,u,.inl ⟨pr,by omega,nd⟩,?_,?_⟩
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
  exact get p hp np (pq.trans qn) ph

set_option maxHeartbeats 1000000 in
private lemma three (pp : P.Prime) (bound : P ≤ 3) (a : 2 ∣ h) (b : ¬ 3 ∣ h)
    (hh : 2 ≤ h) (hl : h < l) (small : l < 484) (lo : 5 ≤ l) (hd : l ≤ D) :
    Trial l h P D := by
  by_cases c : ¬ 5 ∣ h
  · have u : Seed l h P 3 := .inl ⟨by norm_num,by omega,b⟩
    have v : Seed l h P 5 := .inl ⟨by norm_num,lo,c⟩
    exact chain pp u v v v (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases d : ¬ 7 ∣ h ∧ ¬ 11 ∣ h
  · have u : Seed l h P 7 := .inl ⟨by norm_num,by omega,d.1⟩
    have v : Seed l h P 11 := .inl ⟨by norm_num,by omega,d.2⟩
    exact chain pp u v v v (by decide) (by decide) (by decide) (by omega) (by omega)
  have u : Seed l h P 13 := .inl ⟨by norm_num,by omega,by omega⟩
  have v : Seed l h P 23 := .inl ⟨by norm_num,by omega,by omega⟩
  exact chain pp u v v v (by decide) (by decide) (by decide) (by omega) (by omega)

set_option maxHeartbeats 800000 in
/-- The short first row. The extra lower bound on D follows when
6 divides h and D = 1 + h*B, with B > l coprime to 6. -/
theorem firstRow (pp : P.Prime) (pl : 3 ≤ P) (nd : ¬ P ∣ h) (hh : 2 ≤ h) (hl : h < l)
    (least : ∀ p : ℕ, p.Prime → ¬ p ∣ h → P ≤ p) (lo : 5 ≤ l) (hd : l ≤ D)
    (hd' : 6 ∣ h → 67 ≤ D) : Trial l h P D := by
  by_cases big : 484 ≤ l
  · exact large pp hh hl least hd big
  have a : 2 ∣ h := by by_contra nd; have := least 2 (by norm_num) nd; omega
  by_cases b : ¬ 3 ∣ h
  · exact three pp (least 3 (by norm_num) b) a b hh hl (by omega) lo hd
  by_cases c : ¬ 5 ∣ h
  · have bound := least 5 (by norm_num) c
    by_cases d : ¬ 7 ∣ h
    · have p4 : P ≠ 4 := by intro eq; rw [eq] at pp; norm_num at pp
      have p3 : P ≠ 3 := by intro eq; rw [eq] at nd; contradiction
      exact composite pp (by omega) d (hd' (by omega))
    · have u : Seed l h P 13 := .inl ⟨by norm_num,by omega,by omega⟩
      have v : Seed l h P 23 := .inl ⟨by norm_num,by omega,by omega⟩
      have w : Seed l h P 37 := .inl ⟨by norm_num,by omega,by omega⟩
      exact chain pp u v w w (by decide) (by decide) (by decide) (by omega) (by omega)
  · by_cases d : ¬ 7 ∣ h
    · have bound := least 7 (by norm_num) d
      have u : Seed l h P 7 := .inl ⟨by norm_num,by omega,d⟩
      have v : Seed l h P 17 := .inl ⟨by norm_num,by omega,by omega⟩
      have w : Seed l h P 29 := .inl ⟨by norm_num,by omega,by omega⟩
      by_cases dv : 11 ∣ h
      · have f : Seed l h P 13 := .inl ⟨by norm_num,by omega,by omega⟩
        exact chain pp u f v w (by decide) (by decide) (by decide) (by omega) (by omega)
      have f : Seed l h P 11 := .inl ⟨by norm_num,by omega,dv⟩
      exact chain pp u f v w (by decide) (by decide) (by decide) (by omega) (by omega)
    · have hh' : h = 210 ∨ h = 420 := by omega
      clear a b c d
      have bound := least 11 (by norm_num) (by omega)
      have u : Seed l h P 11 := .inl ⟨by norm_num,by omega,by omega⟩
      have v : Seed l h P 19 := .inl ⟨by norm_num,by omega,by omega⟩
      have w : Seed l h P 37 := .inl ⟨by norm_num,by omega,by omega⟩
      have z : Seed l h P 67 := .inl ⟨by norm_num,by omega,by omega⟩
      exact chain pp u v w z (by decide) (by decide) (by decide) (by omega) (by omega)

end LonelyRunner.LowSpectrum

#print axioms LonelyRunner.LowSpectrum.firstRow
