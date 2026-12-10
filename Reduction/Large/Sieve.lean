module

public import Reduction.Large.Defs

/-! §6, "In any initial segment of `d` the congruence `d ≡ N (mod a)` has count at
most the length divided by `a`, plus one. Summing over weight levels …".

The paper expands `D(q)^160 = ∑_{a ∣ q} c(a)` and sums over squarefree `a`. Here
the same bound is proved by induction on the set of primes, which avoids sums
over squarefree integers: adding a prime `p` to `P` replaces the sum over
multiples of `a` by itself plus `c(p)` times the sum over multiples of `a p`.
The "plus one" is carried by an arbitrary `φ` with `φ(a) ≥ 1` for `a < N` and
`φ(a p) ≤ φ(a) κ(p)`; the two uses are `φ(a) = N/a` and `φ(a) = √(N/a)`
(Rankin's trick). -/

@[expose] public section

namespace Reduction

open Finset

/-- Block comparison: `a` times the sum of `w` over the multiples `a, 2a, …, (J-1)a`
is at most the sum of `w` over `[a, J a)`, for a weight that is monotone below `N`. -/
private lemma sieve_sum_blocks_le {N : ℕ} (w : ℕ → ℝ)
    (hmono : ∀ q q', 1 ≤ q → q ≤ q' → q' < N → w q ≤ w q') (a : ℕ) (ha : 1 ≤ a) :
    ∀ J : ℕ, 1 ≤ J → J * a ≤ N →
      (a : ℝ) * ∑ j ∈ Ico 1 J, w (j * a) ≤ ∑ m ∈ Ico a (J * a), w m := by
  intro J hJ
  induction J, hJ using Nat.le_induction with
  | base => intro _; simp
  | succ J hJ ih =>
    intro hN
    have hJa : J * a ≤ (J + 1) * a := Nat.mul_le_mul_right a (Nat.le_succ J)
    have h1 : a ≤ J * a := Nat.le_mul_of_pos_left a (by omega)
    have h1' : 1 ≤ J * a := le_trans ha h1
    have ih' := ih (le_trans hJa hN)
    have hblock : (a : ℝ) * w (J * a) ≤ ∑ m ∈ Ico (J * a) ((J + 1) * a), w m := by
      have hcard : (Ico (J * a) ((J + 1) * a)).card = a := by
        rw [Nat.card_Ico, add_one_mul]; omega
      have h := Finset.card_nsmul_le_sum (Ico (J * a) ((J + 1) * a)) w (w (J * a)) (by
        intro m hm
        rw [Finset.mem_Ico] at hm
        exact hmono (J * a) m h1' hm.1 (lt_of_lt_of_le hm.2 hN))
      rw [hcard, nsmul_eq_mul] at h
      exact h
    rw [Finset.sum_Ico_succ_top hJ, ← Finset.sum_Ico_consecutive w h1 hJa, mul_add]
    linarith

/-- Weighted count of the multiples of `a` below `N`, for a monotone weight in `[0, 1]`. -/
theorem sum_multiples_le {N : ℕ} (w : ℕ → ℝ) (U : ℝ)
    (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∀ q, w q ≤ 1)
    (hmono : ∀ q q', 1 ≤ q → q ≤ q' → q' < N → w q ≤ w q')
    (hU : ∑ q ∈ Ico 1 N, w q ≤ U) (a : ℕ) (ha : 1 ≤ a) :
    ∑ q ∈ (Ico 1 N).filter (a ∣ ·), w q ≤ U / a + (if a < N then 1 else 0) := by
  have hU0 : 0 ≤ U := le_trans (Finset.sum_nonneg (fun q _ => hw0 q)) hU
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  by_cases haN : a < N
  · rw [ite_eq_left haN]
    have hJ1 : 1 ≤ (N - 1) / a := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hJa : (N - 1) / a * a ≤ N - 1 := Nat.div_mul_le_self _ _
    have hJmax : ∀ k, k * a ≤ N - 1 → k ≤ (N - 1) / a :=
      fun k hk => (Nat.le_div_iff_mul_le (by omega)).2 hk
    generalize (N - 1) / a = J at hJ1 hJa hJmax
    have hset : (Ico 1 N).filter (a ∣ ·) = (Ico 1 (J + 1)).image (· * a) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
      constructor
      · rintro ⟨⟨hq1, hqN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, mul_comm k a⟩
        · rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp at hq1
          · exact hk
        · have hk : k * a ≤ N - 1 := by rw [mul_comm]; omega
          have := hJmax k hk
          omega
      · rintro ⟨j, ⟨hj1, hjJ⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_left a j⟩
        · exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
        · have : j * a ≤ J * a := Nat.mul_le_mul_right a (by omega)
          omega
    have hinj : ∀ x ∈ Ico 1 (J + 1), ∀ y ∈ Ico 1 (J + 1), x * a = y * a → x = y :=
      fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right (by omega) hxy
    rw [hset, Finset.sum_image hinj, Finset.sum_Ico_succ_top hJ1]
    have hblk := sieve_sum_blocks_le w hmono a ha J hJ1 (by omega)
    have hsub : ∑ m ∈ Ico a (J * a), w m ≤ ∑ m ∈ Ico 1 N, w m := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        rw [Finset.mem_Ico] at hm ⊢
        omega
      · intro m _ _
        exact hw0 m
    have h2 : ∑ j ∈ Ico 1 J, w (j * a) ≤ U / a := by
      rw [le_div_iff₀' hapos]
      linarith
    linarith [hw1 (J * a)]
  · rw [ite_eq_right haN]
    have hempty : (Ico 1 N).filter (a ∣ ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro q hq hdvd
      rw [Finset.mem_Ico] at hq
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [hempty, Finset.sum_empty, add_zero]
    exact div_nonneg hU0 hapos.le

/-- The sieve bound. -/
theorem sieve_weighted_le {N : ℕ} (w c κ φ : ℕ → ℝ) (U : ℝ)
    (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∀ q, w q ≤ 1)
    (hmono : ∀ q q', 1 ≤ q → q ≤ q' → q' < N → w q ≤ w q')
    (hU : ∑ q ∈ Ico 1 N, w q ≤ U)
    (hφ0 : ∀ a, 0 ≤ φ a) (hφ1 : ∀ a, 1 ≤ a → a < N → 1 ≤ φ a)
    (hφm : ∀ a p, 1 ≤ a → p.Prime → φ (a * p) ≤ φ a * κ p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hc : ∀ p ∈ P, 0 ≤ c p) (hκ : ∀ p ∈ P, 0 ≤ κ p)
    (a : ℕ) (ha : 1 ≤ a) (hcop : ∀ p ∈ P, ¬ p ∣ a) :
    ∑ q ∈ (Ico 1 N).filter (a ∣ ·), w q * ∏ p ∈ P.filter (· ∣ q), (1 + c p)
      ≤ U / a * ∏ p ∈ P, (1 + c p / p) + φ a * ∏ p ∈ P, (1 + c p * κ p) := by
  induction P using Finset.induction_on generalizing a with
  | empty =>
    simp only [Finset.filter_empty, Finset.prod_empty, mul_one]
    have h1 := sum_multiples_le w U hw0 hw1 hmono hU a ha
    have h2 : (if a < N then (1 : ℝ) else 0) ≤ φ a := by
      split_ifs with h
      · exact hφ1 a ha h
      · exact hφ0 a
    linarith
  | insert p P' hpP ih =>
    have hpprime : p.Prime := hP p (Finset.mem_insert_self p P')
    have hcp : 0 ≤ c p := hc p (Finset.mem_insert_self p P')
    have hκp : 0 ≤ κ p := hκ p (Finset.mem_insert_self p P')
    have hpa : ¬ p ∣ a := hcop p (Finset.mem_insert_self p P')
    have hP' : ∀ p' ∈ P', p'.Prime := fun p' h => hP p' (Finset.mem_insert_of_mem h)
    have hc' : ∀ p' ∈ P', 0 ≤ c p' := fun p' h => hc p' (Finset.mem_insert_of_mem h)
    have hκ' : ∀ p' ∈ P', 0 ≤ κ p' := fun p' h => hκ p' (Finset.mem_insert_of_mem h)
    have hcop' : ∀ p' ∈ P', ¬ p' ∣ a := fun p' h => hcop p' (Finset.mem_insert_of_mem h)
    have hap1 : 1 ≤ a * p := Nat.succ_le_of_lt (Nat.mul_pos (by omega) hpprime.pos)
    have hcop_ap : ∀ p' ∈ P', ¬ p' ∣ a * p := by
      intro p' hp' hdvd
      rcases (hP' p' hp').dvd_mul.1 hdvd with h | h
      · exact hcop' p' hp' h
      · have hpp : p' = p := (Nat.prime_dvd_prime_iff_eq (hP' p' hp') hpprime).1 h
        exact hpP (hpp ▸ hp')
    have ih1 := ih hP' hc' hκ' a ha hcop'
    have ih2 := ih hP' hc' hκ' (a * p) hap1 hcop_ap
    -- the multiples of `a` that are divisible by `p` are the multiples of `a * p`
    have hfil : (Ico 1 N).filter (a * p ∣ ·) = ((Ico 1 N).filter (a ∣ ·)).filter (p ∣ ·) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hq, hd⟩
        exact ⟨⟨hq, dvd_of_mul_right_dvd hd⟩, dvd_of_mul_left_dvd hd⟩
      · rintro ⟨⟨hq, h1⟩, h2⟩
        exact ⟨hq, Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((Nat.Prime.coprime_iff_not_dvd hpprime).2 hpa).symm h1 h2⟩
    -- splitting off the factor at `p`
    have hterm : ∀ q, w q * ∏ p' ∈ (insert p P').filter (· ∣ q), (1 + c p')
        = w q * ∏ p' ∈ P'.filter (· ∣ q), (1 + c p')
          + (if p ∣ q then c p * (w q * ∏ p' ∈ P'.filter (· ∣ q), (1 + c p')) else 0) := by
      intro q
      rw [Finset.filter_insert]
      by_cases hpq : p ∣ q
      · rw [ite_eq_left hpq, ite_eq_left hpq,
          Finset.prod_insert (fun h => hpP (Finset.mem_filter.1 h).1)]
        ring
      · rw [ite_eq_right hpq, ite_eq_right hpq, add_zero]
    have hsplit : ∑ q ∈ (Ico 1 N).filter (a ∣ ·),
          w q * ∏ p' ∈ (insert p P').filter (· ∣ q), (1 + c p')
        = ∑ q ∈ (Ico 1 N).filter (a ∣ ·), w q * ∏ p' ∈ P'.filter (· ∣ q), (1 + c p')
          + c p * ∑ q ∈ (Ico 1 N).filter (a * p ∣ ·),
              w q * ∏ p' ∈ P'.filter (· ∣ q), (1 + c p') := by
      rw [Finset.sum_congr rfl (fun q _ => hterm q), Finset.sum_add_distrib, hfil,
        Finset.mul_sum]
      congr 1
      exact (Finset.sum_filter _ _).symm
    have hprodκ : 0 ≤ ∏ p' ∈ P', (1 + c p' * κ p') :=
      Finset.prod_nonneg (fun p' hp' =>
        add_nonneg zero_le_one (mul_nonneg (hc' p' hp') (hκ' p' hp')))
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hφm a p ha hpprime) hprodκ) hcp
    have h4 := mul_le_mul_of_nonneg_left ih2 hcp
    have hkey : c p * (U / ((a * p : ℕ) : ℝ) * ∏ p' ∈ P', (1 + c p' / (p' : ℝ)))
        = U / a * (c p / p * ∏ p' ∈ P', (1 + c p' / (p' : ℝ))) := by
      rw [Nat.cast_mul]; ring
    rw [hsplit, Finset.prod_insert hpP, Finset.prod_insert hpP]
    linarith

end Reduction
