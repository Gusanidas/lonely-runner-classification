module

public import Spectrum.Contracts

@[expose] public section

/-! Sieve the first six primes exactly. For the remaining primes,
subtract the number of surviving multiples of each prime. -/
namespace Spectrum.Work3
open Reduction Finset

-- The elementary discrepancy calculation from Reduction.UnitCount.
private lemma card_dvd_Ico_bound (a m d : ℕ) (hd : 0 < d) :
    |(((Ico a (a + m)).filter (fun F => d ∣ F)).card : ℝ) - (m : ℝ) / d| ≤ 1 := by
  have h := Nat.Ico_filter_modEq_card a (a + m) hd 0
  have e : (Ico a (a + m)).filter (fun F => d ∣ F) =
      (Ico a (a + m)).filter (fun x => x ≡ 0 [MOD d]) := by
    ext x; simp [Nat.modEq_zero_iff_dvd]
  rw [e]
  set N := ((Ico a (a + m)).filter (fun x => x ≡ 0 [MOD d])).card
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add] at h
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have h1 := Int.le_ceil (((a : ℚ) + m) / d)
  have h2 := Int.ceil_lt_add_one (((a : ℚ) + m) / d)
  have h3 := Int.le_ceil ((a : ℚ) / d)
  have h4 := Int.ceil_lt_add_one ((a : ℚ) / d)
  have hmono : ⌈(a : ℚ) / d⌉ ≤ ⌈((a : ℚ) + m) / d⌉ := by
    apply Int.ceil_mono
    apply div_le_div_of_nonneg_right _ hdq.le
    have : (0 : ℚ) ≤ m := by positivity
    linarith
  rw [max_eq_left (by omega)] at h
  have hsplit : ((a : ℚ) + m) / d = a / d + m / d := add_div _ _ _
  have hq : |(N : ℚ) - (m : ℚ) / d| ≤ 1 := by
    have hN : (N : ℚ) = ((⌈((a : ℚ) + m) / d⌉ - ⌈(a : ℚ) / d⌉ : ℤ) : ℚ) := by
      exact_mod_cast h
    rw [hN, abs_le]
    push_cast
    constructor <;> linarith
  have hcast : ((N : ℝ) - (m : ℝ) / d) = (((N : ℚ) - (m : ℚ) / d : ℚ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  exact_mod_cast hq

def sifts (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n

noncomputable def sift (P : Finset ℕ) (a m d : ℕ) : Finset ℕ := by
  classical
  exact (Ico a (a+m)).filter fun n => d ∣ n ∧ sifts P n

theorem mem_sift {P : Finset ℕ} {a m d n : ℕ} :
    n ∈ sift P a m d ↔ n ∈ Ico a (a+m) ∧ d ∣ n ∧ sifts P n := by
  classical
  exact mem_filter

noncomputable def density (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1-1/(p : ℝ))

theorem split_sift (P : Finset ℕ) (a m d p : ℕ) (cp : p.Coprime d) :
    (sift (insert p P) a m d).card + (sift P a m (d*p)).card =
      (sift P a m d).card := by
  classical
  have e1 : sift (insert p P) a m d = (sift P a m d).filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [mem_filter,mem_sift,sifts,forall_mem_insert]
    tauto
  have e2 : sift P a m (d*p) = (sift P a m d).filter (p ∣ ·) := by
    ext n
    simp only [mem_filter,mem_sift]
    constructor
    · rintro ⟨i,h,s⟩
      exact ⟨⟨i,dvd_of_mul_right_dvd h,s⟩,dvd_of_mul_left_dvd h⟩
    · rintro ⟨⟨i,h,s⟩,h'⟩
      exact ⟨i,cp.symm.mul_dvd_of_dvd_of_dvd h h',s⟩
  rw [e1,e2,add_comm,card_filter_add_card_filter_not]

theorem sieve_error (P : Finset ℕ) (a m d : ℕ) (hd : 0 < d)
    (prime : ∀ p ∈ P, p.Prime) (free : sifts P d) :
    |((sift P a m d).card : ℝ) - m/(d : ℝ)*density P| ≤ 2^P.card := by
  classical
  induction P using Finset.induction_on generalizing d with
  | empty =>
    simpa [sift,sifts,density] using card_dvd_Ico_bound a m d hd
  | insert p P out ih =>
    have hp := prime p (mem_insert_self _ _)
    have cp := hp.coprime_iff_not_dvd.mpr (free p (mem_insert_self _ _))
    have pr : ∀ q ∈ P, q.Prime := fun q h => prime q (mem_insert_of_mem h)
    have fr : sifts P d := fun q h => free q (mem_insert_of_mem h)
    have h1 := ih d hd pr fr
    have h2 := ih (d*p) (Nat.mul_pos hd hp.pos) pr (by
      intro q h div
      have eq := (Nat.prime_dvd_prime_iff_eq (pr q h) hp).mp
        (((pr q h).dvd_mul.mp div).resolve_left (fr q h))
      exact out (eq ▸ h))
    have eq : ((sift (insert p P) a m d).card : ℝ) + (sift P a m (d*p)).card =
        (sift P a m d).card := by exact_mod_cast split_sift P a m d p cp
    have den : density (insert p P) = (1-1/(p : ℝ))*density P := prod_insert out
    rw [card_insert_of_notMem out,pow_succ,den,abs_le]
    rw [abs_le] at h1 h2
    rw [Nat.cast_mul,← div_div] at h2
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    constructor <;> linarith only [h1,h2,eq]

theorem sieve_lower (P R : Finset ℕ) (a m : ℕ)
    (prime : ∀ p ∈ P ∪ R, p.Prime) (dis : Disjoint P R) :
    (m : ℝ)*density P*(1-∑ p ∈ R, 1/(p : ℝ)) - (R.card+1 : ℝ)*2^P.card ≤
      (sift (P ∪ R) a m 1).card := by
  have pr : ∀ p ∈ P, p.Prime := fun p h => prime _ (mem_union_left _ h)
  induction R using Finset.induction_on with
  | empty =>
    have h := sieve_error P a m 1 (by decide) pr
      (fun p hp d => (pr p hp).one_lt.ne' (Nat.dvd_one.mp d))
    simp only [abs_le,Nat.cast_one,div_one] at h
    simp
    linarith
  | insert p R out ih =>
    have hp := prime p (mem_union_right _ (mem_insert_self _ _))
    have sub : P ∪ R ⊆ P ∪ insert p R := union_subset_union (Subset.refl _) (subset_insert _ _)
    have old := ih (fun q h => prime q (sub h)) (dis.mono_right (subset_insert _ _))
    have s := sieve_error P a m p hp.pos pr (by
      intro q h d
      have eq := (Nat.prime_dvd_prime_iff_eq (pr q h) hp).mp d
      exact disjoint_left.mp dis h (by simp [eq]))
    have smaller : sift (P ∪ R) a m (1*p) ⊆ sift P a m p := by
      intro n h
      obtain ⟨i,d,f⟩ := mem_sift.mp h
      exact mem_sift.mpr ⟨i,by simpa using d,fun q hq => f q (mem_union_left _ hq)⟩
    have eq := split_sift (P ∪ R) a m 1 p (by simp)
    rw [union_insert,card_insert_of_notMem out,sum_insert out]
    have le : ((sift (P ∪ R) a m (1*p)).card : ℝ) ≤ (sift P a m p).card :=
      by exact_mod_cast card_le_card smaller
    have eq' : ((sift (insert p (P ∪ R)) a m 1).card : ℝ) + (sift (P ∪ R) a m (1*p)).card =
        (sift (P ∪ R) a m 1).card := by exact_mod_cast eq
    rw [abs_le] at s
    push_cast
    simp only [div_eq_mul_inv] at s old ⊢
    linarith only [s.2,le,eq',old]

end Spectrum.Work3
