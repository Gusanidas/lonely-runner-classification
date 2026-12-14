module

public import Spectrum.Contracts

@[expose] public section

/-! Dyadic primes. We keep the full product in the binomial coefficient
estimate, budgeting for the loss of one arbitrary prime. -/
namespace Spectrum.Work4
open Nat Finset

def band (m : ℕ) : Finset ℕ := (Ioo m (2*m)).filter Nat.Prime

theorem mem_band {p m : ℕ} : p ∈ band m ↔ m < p ∧ p < 2*m ∧ p.Prime := by
  simp only [band, mem_filter, mem_Ioo, and_assoc]

private theorem binom_bound {m : ℕ} (hm : 2 < m) :
    centralBinom m ≤ (2*m)^((2*m).sqrt) * 4^(2*m/3) * ∏ p ∈ band m, p := by
  let S := (range (2*m+1)).filter Nat.Prime
  let f (p : ℕ) := p ^ m.centralBinom.factorization p
  have eq : ∏ p ∈ S, f p = centralBinom m := by
    refine Eq.trans ?_ (prod_pow_factorization_centralBinom m)
    refine prod_filter_of_ne fun p _ h => ?_
    contrapose h
    simp [f, factorization_eq_zero_of_not_prime _ h]
  rw [← eq, ← prod_filter_mul_prod_filter_not S (· ≤ (2*m).sqrt),
    ← prod_filter_mul_prod_filter_not (S.filter (¬ · ≤ (2*m).sqrt)) (· ≤ m),
    mul_assoc]
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
  · refine (prod_le_prod fun p _ => (show f p ≤ 2*m from
      pow_factorization_choose_le (by omega))).trans ?_
    rw [prod_const]
    apply Nat.pow_le_pow_right (by omega)
    have hc : #(Icc 1 (2*m).sqrt) = (2*m).sqrt := by simp
    refine (card_le_card ?_).trans hc.le
    intro p hp
    obtain ⟨hs, h⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hs).2.pos,h⟩
  · refine le_trans ?_ (primorial_le_four_pow (2*m/3))
    let A := (S.filter (¬ · ≤ (2*m).sqrt)).filter (· ≤ m)
    have drop : ∏ p ∈ A with p ≤ 2*m/3, f p = ∏ p ∈ A, f p := by
      refine prod_filter_of_ne fun p hp h => ?_
      contrapose h
      have hpm := (mem_filter.mp hp).2
      simp [f, factorization_centralBinom_of_two_mul_self_lt_three_mul hm hpm (by omega)]
    rw [← drop]
    refine (prod_le_prod fun p hp => (?_ : f p ≤ p)).trans
      (prod_le_prod_of_subset_of_one_le ?_ fun p hp _ => (mem_filter.mp hp).2.pos)
    · obtain ⟨⟨⟨hs, hg⟩, _⟩, _⟩ := (by simpa only [A, mem_filter] using hp :
        ((p ∈ S ∧ ¬p ≤ (2*m).sqrt) ∧ p ≤ m) ∧ p ≤ 2*m/3)
      exact (Nat.pow_le_pow_right (mem_filter.mp hs).2.pos
        (factorization_choose_le_one (sqrt_lt'.mp (not_le.mp hg)))).trans (pow_one p).le
    · intro p hp
      obtain ⟨hp, h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2⟩
  · refine (prod_le_prod fun p hp => (?_ : f p ≤ p)).trans
      (prod_le_prod_of_subset_of_one_le ?_ fun p hp _ => (mem_band.mp hp).2.2.pos)
    · obtain ⟨hs, hg⟩ := mem_filter.mp (mem_filter.mp hp).1
      exact (Nat.pow_le_pow_right (mem_filter.mp hs).2.pos
        (factorization_choose_le_one (sqrt_lt'.mp (not_le.mp hg)))).trans (pow_one p).le
    · intro p hp
      obtain ⟨hs,h⟩ := mem_filter.mp hp
      obtain ⟨hr,pp⟩ := mem_filter.mp (mem_filter.mp hs).1
      have := mem_range.mp hr
      have ne : p ≠ 2*m := by rintro rfl; exact not_prime_mul (by decide) (by omega) pp
      exact mem_band.mpr ⟨by omega,by omega,pp⟩

private theorem bit_square (s : ℕ) (hs : 14 ≤ s) :
    (6*s+4)*(6*s+4) ≤ 2^(s-1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [show s+1-1 = s-1+1 by omega, pow_succ]
    nlinarith

private theorem budget {m : ℕ} (hm : 4096 ≤ m) :
    3 * ((2*m).sqrt + 2) * (2*m).size ≤ m ∧ 6*(2*m).size ≤ m := by
  let s := (2*m).size
  let r := (2*m).sqrt
  have hs : 14 ≤ s := Nat.lt_size.mpr (show 2^13 ≤ 2*m by omega)
  have hr : 6*s+4 ≤ r := Nat.le_sqrt.mpr ((bit_square s hs).trans
    (Nat.lt_size.mp (show s-1 < (2*m).size by omega)))
  have hr2 : r*r ≤ 2*m := Nat.sqrt_le _
  change 3*(r+2)*s ≤ m ∧ 6*s ≤ m
  constructor <;> nlinarith [Nat.mul_le_mul_right (r+2) hr]

def Abundant (m : ℕ) : Prop :=
  3 ≤ (band m).card ∧ (15 ≤ m → 4 ≤ (band m).card) ∧
  2^m * (2*m)^3 < (∏ p ∈ band m, p)^3

theorem large_abundant {m : ℕ} (hm : 4096 ≤ m) : Abundant m := by
  obtain ⟨cost, small⟩ := budget hm
  let P := ∏ p ∈ band m, p
  let B := (2*m)^(2*m).sqrt * 4^(2*m/3)
  have main : 4^m < m * (B*P) :=
    (four_pow_lt_mul_centralBinom m (by omega)).trans_le
      (Nat.mul_le_mul_left _ (binom_bound (by omega)))
  have cap := (lt_size_self (2*m)).le
  have exp : 2^m * (2*m)^3 * (m*B)^3 ≤ (4^m)^3 := by
    calc
      _ ≤ 2^m * (2^(2*m).size)^3 *
          (2^(2*m).size * ((2^(2*m).size)^(2*m).sqrt * 4^(2*m/3)))^3 := by
        unfold B
        have : m ≤ 2^(2*m).size := by omega
        gcongr
      _ ≤ (4^m)^3 := by
        simp only [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        rw [mul_assoc] at cost
        nlinarith [show 3*(2*m/3) ≤ 2*m by omega]
  have big : 2^m * (2*m)^3 < P^3 := by
    apply Nat.lt_of_mul_lt_mul_right
    refine exp.trans_lt ?_
    rw [← mul_pow, mul_comm P, mul_assoc]
    exact Nat.pow_lt_pow_left main (by decide)
  have card : 4 ≤ (band m).card := by
    by_contra! h
    have hp : P ≤ (2*m)^3 := by
      refine (prod_le_prod fun p hp => (mem_band.mp hp).2.1.le).trans ?_
      rw [prod_const]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have aux : (2*m)^6 ≤ 2^m := by
      refine (Nat.pow_le_pow_left cap 6).trans ?_
      rw [← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by decide) small
    apply big.not_ge
    calc
      _ ≤ ((2*m)^3)^3 := Nat.pow_le_pow_left hp _
      _ = (2*m)^6 * (2*m)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ aux
  exact ⟨by omega, fun _ => card, big⟩

theorem dyadic : DyadicGoal := by
  intro m hm
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.mp (large_abundant hm).1
  have triple (p q r : ℕ) (hp : p ∈ band m) (hq : q ∈ band m) (hr : r ∈ band m)
      (pq : p < q) (qr : q < r) :
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ m < p ∧ p < q ∧ q < r ∧ r < 2*m :=
    ⟨p,q,r,(mem_band.mp hp).2.2,(mem_band.mp hq).2.2,(mem_band.mp hr).2.2,
      (mem_band.mp hp).1,pq,qr,(mem_band.mp hr).2.1⟩
  rcases lt_or_gt_of_ne ab with h | h
  · rcases lt_or_gt_of_ne bc with i | i
    · exact triple _ _ _ ha hb hc h i
    rcases lt_or_gt_of_ne ac with j | j
    · exact triple _ _ _ ha hc hb j i
    · exact triple _ _ _ hc ha hb j h
  · rcases lt_or_gt_of_ne ac with i | i
    · exact triple _ _ _ hb ha hc h i
    rcases lt_or_gt_of_ne bc with j | j
    · exact triple _ _ _ hb hc ha j i
    · exact triple _ _ _ hc hb ha j h

end Spectrum.Work4
