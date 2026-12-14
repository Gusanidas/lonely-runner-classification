module

public import Spectrum.Task29.Contracts
public import Spectrum.Task29.Sieve.WheelData
public import Spectrum.Task3.Classification

@[expose] public section

namespace Spectrum.Work29.Sieve
open Reduction Finset Work3

private theorem count_range (n : ℕ) : Work2.Window.count 30030 n =
    ∑ i ∈ range n, if i.Coprime 30030 then 1 else 0 := by
  induction n with
  | zero => exact (sum_range_zero _).symm
  | succ i ih => rw [Work2.Window.count_succ, ih, sum_range_succ]

private theorem interval_card {a b : ℕ} (ab : a ≤ b) :
    ((Ico a b).filter (fun n => n.Coprime 30030)).card + Work2.Window.count 30030 a =
    Work2.Window.count 30030 b := by
  rw [count_range, count_range, card_filter, add_comm, sum_range_add_sum_Ico _ ab]

private theorem integer_wheel {a b : ℕ} (ab : a ≤ b) :
    |(((Ico a b).filter (fun n => n.Coprime 30030)).card : ℝ) -
      (5760/30030 : ℝ)*((b : ℝ)-a)| ≤ (106530+100770)/30030 := by
  have bounds n := Work2.Window.good wheelChecked (by decide) n
  have good n : n*5760 ≤ 30030 * Work2.Window.count 30030 n + 106530 ∧
      30030 * Work2.Window.count 30030 n ≤ n*5760 + 100770 := bounds n
  have realGood (n : ℕ) : (n : ℝ)*5760 ≤ 30030 * (Work2.Window.count 30030 n : ℝ) + 106530 ∧
      30030 * (Work2.Window.count 30030 n : ℝ) ≤ (n : ℝ)*5760 + 100770 := by
    exact_mod_cast good n
  have card : (((Ico a b).filter (fun n => n.Coprime 30030)).card : ℝ) +
      Work2.Window.count 30030 a = Work2.Window.count 30030 b := by exact_mod_cast interval_card ab
  rw [abs_le]
  constructor <;> linarith [(realGood a).1,(realGood a).2,(realGood b).1,(realGood b).2]

private theorem real_wheel {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) :
    |(((Ico ⌈l⌉₊ ⌈r⌉₊).filter (fun n => n.Coprime 30030)).card : ℝ) -
      (5760/30030 : ℝ)*(r-l)| ≤ 71/10 := by
  have b := abs_le.mp (integer_wheel (Nat.ceil_mono hr))
  have hl' := Nat.ceil_lt_add_one hl
  have hr' := Nat.ceil_lt_add_one (hl.trans hr)
  rw [abs_le]
  constructor <;> linarith [b.1,b.2,Nat.le_ceil l,Nat.le_ceil r]

private theorem sifts_wheel (n : ℕ) : sifts wheel n ↔ n.Coprime 30030 := by
  have factors : (30030 : ℕ).primeFactors = wheel := by decide +kernel
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp pn pW
    exact h p (factors ▸ hp.mem_primeFactors pW (by decide)) pn
  · intro h p hp pn
    have h' : p ∈ (30030 : ℕ).primeFactors := factors.symm ▸ hp
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,Nat.prime_of_mem_primeFactors h',pn,Nat.dvd_of_mem_primeFactors h'⟩ h

private theorem divided (a m d : ℕ) (hd : 0 < d) (cop : d.Coprime 30030) :
    sift wheel a m d =
      ((Ico ⌈(a : ℝ)/d⌉₊ ⌈((a : ℝ)+m)/d⌉₊).filter (fun n => n.Coprime 30030)).image (d*·) := by
  have hdp : (0 : ℝ) < d := by positivity
  ext x
  rw [mem_sift,mem_image]
  have aux (y : ℕ) : d*y ∈ Ico a (a+m) ↔
      y ∈ Ico ⌈(a : ℝ)/d⌉₊ ⌈((a : ℝ)+m)/d⌉₊ := by
    rw [mem_Ico,mem_Ico,Nat.ceil_le,Nat.lt_ceil,div_le_iff₀ hdp,lt_div_iff₀ hdp]
    rw [mul_comm (y : ℝ)]
    exact_mod_cast (Iff.rfl : (a ≤ d*y ∧ d*y < a+m) ↔ _)
  constructor
  · rintro ⟨hx,⟨y,rfl⟩,hW⟩
    exact ⟨y,mem_filter.mpr ⟨(aux y).mp hx, (Nat.coprime_mul_iff_left.mp ((sifts_wheel _).mp hW)).2⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hy,hW⟩ := mem_filter.mp hy
    exact ⟨(aux y).mpr hy,dvd_mul_right d y,(sifts_wheel _).mpr (cop.mul_left hW)⟩

private theorem wheel_error (a m d : ℕ) (hd : 0 < d) (free : sifts wheel d) :
    |((sift wheel a m d).card : ℝ) - m/(d : ℝ)*density wheel| ≤ 71/10 := by
  have h := real_wheel (l := (a : ℝ)/d) (r := ((a : ℝ)+m)/d) (by positivity)
    (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))
  rw [divided a m d hd ((sifts_wheel _).mp free), card_image_of_injective _
    (fun _ _ eq => Nat.eq_of_mul_eq_mul_left hd eq)]
  rw [add_div, add_sub_cancel_left, mul_comm] at h
  rw [add_div]
  have den : density wheel = (5760/30030 : ℝ) := by norm_num [density,wheel,prod_insert]
  simpa only [den] using h

private theorem wheel_lower (R : Finset ℕ) (a m : ℕ)
    (prime : ∀ p ∈ wheel ∪ R, p.Prime) (dis : Disjoint wheel R) :
    (m : ℝ)*density wheel*(1-∑ p ∈ R, 1/(p : ℝ)) - (R.card+1 : ℝ)*(71/10) ≤
      (sift (wheel ∪ R) a m 1).card := by
  classical
  have pr : ∀ p ∈ wheel, p.Prime := fun p h => prime _ (mem_union_left _ h)
  induction R using Finset.induction_on with
  | empty =>
    have h := wheel_error a m 1 (by decide)
      (fun p hp d => (pr p hp).one_lt.ne' (Nat.dvd_one.mp d))
    simp only [abs_le,Nat.cast_one,div_one] at h
    simp
    linarith
  | insert p R out ih =>
    have hp := prime p (mem_union_right _ (mem_insert_self _ _))
    have sub : wheel ∪ R ⊆ wheel ∪ insert p R :=
      union_subset_union (Subset.refl _) (subset_insert _ _)
    have old := ih (fun q h => prime q (sub h)) (dis.mono_right (subset_insert _ _))
    have s := wheel_error a m p hp.pos (by
      intro q h d
      have eq := (Nat.prime_dvd_prime_iff_eq (pr q h) hp).mp d
      exact disjoint_left.mp dis h (by simp [eq]))
    have smaller : sift (wheel ∪ R) a m (1*p) ⊆ sift wheel a m p := by
      intro n h
      obtain ⟨i,d,f⟩ := mem_sift.mp h
      exact mem_sift.mpr ⟨i,by simpa using d,fun q hq => f q (mem_union_left _ hq)⟩
    have eq := split_sift (wheel ∪ R) a m 1 p (by simp)
    rw [union_insert,card_insert_of_notMem out,sum_insert out]
    have le : ((sift (wheel ∪ R) a m (1*p)).card : ℝ) ≤ (sift wheel a m p).card :=
      by exact_mod_cast card_le_card smaller
    have eq' : ((sift (insert p (wheel ∪ R)) a m 1).card : ℝ) +
        (sift (wheel ∪ R) a m (1*p)).card = (sift (wheel ∪ R) a m 1).card := by exact_mod_cast eq
    rw [abs_le] at s
    push_cast
    simp only [div_eq_mul_inv] at s old ⊢
    linarith only [s.2,le,eq',old]

theorem wheel_units {q : ℕ} (size : (extra q).card ≤ 8) (a m : ℕ) :
    (m : ℝ)/13 - (28+(extra q).card+1 : ℝ)*(71/10) ≤ (sift (primes q) a m 1).card := by
  have dis := disjoint_extra q
  rw [split_primes,disjoint_union_left] at dis
  have union : primes q = wheel ∪ (rest ∪ extra q) := by rw [primes,split_primes,union_assoc]
  have sum : (∑ p ∈ rest ∪ extra q, 1/(p : ℝ)) ≤ 537/1000+8/149 := by
    rw [sum_union dis.2]
    apply add_le_add rest_sum
    have s : (∑ p ∈ extra q, 1/(p : ℝ)) ≤ ∑ _p ∈ extra q, (1 : ℝ)/149 := by
      refine sum_le_sum fun p h => one_div_le_one_div_of_le (by norm_num) ?_
      exact_mod_cast (mem_filter.mp h).2
    rw [sum_const,nsmul_eq_mul] at s
    have : ((extra q).card : ℝ) ≤ 8 := by exact_mod_cast size
    linarith
  have den : (1 : ℝ)/13 ≤ density wheel*(1-∑ p ∈ rest ∪ extra q, 1/(p : ℝ)) := by
    refine le_trans (b := (191/1000 : ℝ)*(1-(537/1000+8/149))) (by norm_num) ?_
    exact mul_le_mul wheel_density (by linarith) (by norm_num) (by linarith [wheel_density])
  rw [union]
  apply le_trans _ (wheel_lower (rest ∪ extra q) a m (union ▸ all_prime q)
    (disjoint_union_right.mpr ⟨wheel_rest,dis.1⟩))
  rw [card_union_of_disjoint dis.2,show rest.card = 28 by decide]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (α := ℝ) m)]

end Spectrum.Work29.Sieve
