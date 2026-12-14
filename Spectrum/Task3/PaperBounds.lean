module

public import Spectrum.Task3.Moduli

@[expose] public section

/-! The tail restriction and the two interval errors of RECTANGLES §4.
The lower branch weakens the wheel estimate to the stated constant. -/
namespace Spectrum.Work3
open Reduction Finset

noncomputable def tail79 (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors.filter (79 ≤ ·), ((p : ℝ)/(p-1))

theorem tail_comparison (q : ℕ) :
    ratioB q ≤ tail79 q ∧ tail79 q ≤ 21/20 * ratioB q := by
  let S := q.primeFactors.filter fun p => 79 ≤ p ∧ p ≤ 100
  let T := q.primeFactors.filter (100 < ·)
  let f := fun p : ℕ => (p : ℝ)/(p-1)
  have eq : q.primeFactors.filter (79 ≤ ·) = S ∪ T := by
    ext p
    simp only [S,T,mem_filter,mem_union]
    by_cases h : p ∈ q.primeFactors <;> simp [h]
    omega
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    exact fun p h g => (not_lt_of_ge (mem_filter.mp h).2.2) (mem_filter.mp g).2
  have one (p : ℕ) (h : 2 ≤ p) : 1 ≤ f p := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast h
    unfold f
    rw [one_le_div (by linarith)]
    linarith
  have sub : S ⊆ ({79,83,89,97} : Finset ℕ) := by
    intro p h
    obtain ⟨hp,lo,hi⟩ := mem_filter.mp h
    have := Nat.prime_of_mem_primeFactors hp
    interval_cases p <;> first | decide | contradiction
  have low : 1 ≤ ∏ p ∈ S, f p :=
    one_le_prod₀ fun p h => one p (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).two_le
  have up : ∏ p ∈ S, f p ≤ 21/20 := by
    apply le_trans (prod_le_prod_of_subset_of_one_le₀ sub
      (fun p h => zero_le_one.trans (one p (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).two_le))
      (fun p h _ => one p (by simp at h; omega)))
    norm_num [f,prod_insert]
  rw [tail79,eq,prod_union dis]
  change ratioB q ≤ (∏ p ∈ S, f p)*ratioB q ∧ _
  have pos := zero_le_one.trans (one_le_ratioB q)
  exact ⟨le_mul_of_one_le_left pos low,mul_le_mul_of_nonneg_right up pos⟩

theorem rare_tail79 {M : ℕ} (hm : 0 < M) (I : Finset ℕ)
    (bad : ∀ q ∈ I, 0 < q ∧ q < M ∧ 7/5 < tail79 q) :
    10^14*(I.card : ℝ) ≤ M := by
  have sub : I ⊆ Ico 1 M := fun q h => mem_Ico.mpr ⟨(bad q h).1,(bad q h).2.1⟩
  have lo : ∑ _q ∈ I, (4/3 : ℝ)^160 ≤ ∑ q ∈ I, wt M M q * ratioB q ^ 160 := by
    apply sum_le_sum
    intro q h
    obtain ⟨_,lt,high⟩ := bad q h
    have low : 4/3 ≤ ratioB q := by linarith [(tail_comparison q).2]
    have hw : wt M M q = 1 := by
      have pos : (0 : ℝ) < ↑(M-q) := by exact_mod_cast Nat.sub_pos_of_lt lt
      exact min_eq_left (one_le_pow₀ ((one_le_div pos).mpr (by exact_mod_cast Nat.sub_le M q)))
    rw [hw,one_mul]
    exact pow_le_pow_left₀ (by norm_num) low _
  have hi := lo.trans ((sum_le_sum_of_subset_of_nonneg sub (by
    intro q _ _
    exact mul_nonneg (wt_nonneg _ _ _) (pow_nonneg (zero_le_one.trans (one_le_ratioB q)) _))).trans
      (moment_B (N := M) (X := M) hm))
  rw [sum_const,nsmul_eq_mul] at hi
  linarith only [hi,min_le_left ((M : ℝ)*2981) (Real.sqrt M*2^347),Nat.cast_nonneg (α := ℝ) I.card]

theorem sixth_power {M n : ℕ} (big : 2^63 ≤ M) (bound : 149^n ≤ M) :
    (2^(34+n))^6*2^63 ≤ (2^43)^6*M := by
  by_cases low : n ≤ 9
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide) (by omega : 34+n ≤ 43)) _) big
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 9 ≤ n)
  apply le_trans _ (Nat.mul_le_mul_left _ bound)
  rw [← add_assoc,pow_add 2,pow_add 149,mul_pow,mul_assoc,mul_comm ((2^j)^6),← pow_mul 2 j 6,
    mul_comm j, pow_mul 2 6 j]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) j))

noncomputable def paperError (M : ℕ) : ℝ :=
  if M < 2^63 then 14268 else 2^43*((M : ℝ)/2^63)^((↑(6 : ℕ) : ℝ)⁻¹)

theorem paper_units {M q : ℕ} (a m : ℕ) (hq : 0 < q) (qm : q < M)
    (hb : tail79 q ≤ 7/5) :
    (m : ℝ)/13 - paperError M ≤ (sift (primes q) a m 1).card := by
  unfold paperError
  split
  next low => exact le_trans (by linarith) (lower_sieve a m hq (qm.trans low))
  next high =>
    have den : (1 : ℝ)/13 ≤ density (primes q) := by
      rw [primes,density,prod_union (disjoint_extra q)]
      exact le_trans (b := (7/65 : ℝ)*(5/7)) (by norm_num)
        (mul_le_mul prime_density (extra_density ((tail_comparison q).1.trans hb))
          (by norm_num) ((by norm_num : (0 : ℝ) ≤ 7/65).trans prime_density))
    have err : (2 : ℝ)^(primes q).card ≤ 2^43*((M : ℝ)/2^63)^((↑(6 : ℕ) : ℝ)⁻¹) := by
      rw [primes,card_union_of_disjoint (disjoint_extra q),split_primes,
        show (wheel ∪ rest).card = 34 by decide]
      apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
      rw [mul_pow,Real.rpow_inv_natCast_pow (by positivity) (by decide : (6 : ℕ) ≠ 0),
        ← mul_div_assoc,le_div_iff₀ (by positivity)]
      exact_mod_cast sixth_power (not_lt.mp high) ((extra_bound hq).trans qm.le)
    have h := sieve_error (primes q) a m 1 (by decide) (all_prime q)
      (fun p hp d => (all_prime q p hp).one_lt.ne' (Nat.dvd_one.mp d))
    rw [abs_le,Nat.cast_one,div_one] at h
    linarith only [h.1,err,mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (α := ℝ) m)]

end Spectrum.Work3
