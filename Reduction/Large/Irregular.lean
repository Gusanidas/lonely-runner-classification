module

public import Reduction.Large.Moments

/-! §§5–6, "How many holes can be irregular?": `b_0 < 10^-5 r` in the dense range.

With `X = 264 r` and the weights `u_d = min(1, (X/d)^2)` (`wt`), every irregular
deficit `d ≤ 33 r A(N - d)` has `1 ≤ u_d ((A/8)^160 + (B/(7/5))^160)` (Markov). The
weighted 160th moments (`moment_A`, `moment_B`) then bound the count: through the
`N`-branch when `N < 2^1000` (then `N < 10^5 r`), through the `√N`-branch otherwise
(then `2^390 (1 + log₂ N) ≤ √N`, from `(1 + log₂ N)^12 ≤ N`). -/

@[expose] public section

namespace Reduction

open Finset

/-- The Markov majorant of the indicator of an irregular modulus `q`. -/
private noncomputable def markovTerm (N X q : ℕ) : ℝ :=
  wt N X q * ((ratioA q / 8) ^ 160 + (ratioB q / (7 / 5)) ^ 160)

private lemma markovTerm_nonneg (N X q : ℕ) : 0 ≤ markovTerm N X q := by
  have hA : 0 ≤ ratioA q := div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg _)
  have hB : 0 ≤ ratioB q := le_trans zero_le_one (one_le_ratioB q)
  unfold markovTerm
  exact mul_nonneg (wt_nonneg _ _ _)
    (add_nonneg (pow_nonneg (div_nonneg hA (by norm_num)) _)
      (pow_nonneg (div_nonneg hB (by norm_num)) _))

/-- Markov: an irregular modulus `N - d` with `d ≤ 33 r A(N - d)` has majorant `≥ 1`. -/
private lemma one_le_markov {N r X d : ℕ} (hr : 0 < r) (hX : (X : ℝ) = 264 * r)
    (hd : 0 < d) (hdN : d < N) (hreg : ¬ Regular (N - d))
    (hle : (d : ℝ) ≤ 33 * (r : ℝ) * ratioA (N - d)) :
    1 ≤ markovTerm N X (N - d) := by
  have hq : 0 < N - d := Nat.sub_pos_of_lt hdN
  have hw : wt N X (N - d) = min 1 (((X : ℝ) / (d : ℝ)) ^ 2) := by
    unfold wt; rw [Nat.sub_sub_self hdN.le]
  have hA1 : 1 ≤ ratioA (N - d) := one_le_ratioA hq
  have hB1 : 1 ≤ ratioB (N - d) := one_le_ratioB _
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hXR : (0 : ℝ) < X := by rw [hX]; positivity
  unfold markovTerm
  rw [hw]
  unfold Regular at hreg
  generalize ratioA (N - d) = A at hA1 hle hreg ⊢
  generalize ratioB (N - d) = B at hB1 hreg ⊢
  have hz : (d : ℝ) / X ≤ A / 8 := by
    rw [div_le_div_iff₀ hXR (by norm_num), hX]
    linarith
  have hPA : 0 ≤ (A / 8) ^ 160 := pow_nonneg (by linarith) _
  have hPB : 0 ≤ (B / (7 / 5)) ^ 160 := pow_nonneg (by linarith) _
  have hS1 : 1 ≤ (A / 8) ^ 160 + (B / (7 / 5)) ^ 160 := by
    rcases not_and_or.mp hreg with h | h
    · have h1 : 1 ≤ A / 8 := by rw [le_div_iff₀ (by norm_num)]; linarith [not_le.mp h]
      have := one_le_pow₀ (n := 160) h1
      linarith
    · have h1 : 1 ≤ B / (7 / 5) := by rw [le_div_iff₀ (by norm_num)]; linarith [not_le.mp h]
      have := one_le_pow₀ (n := 160) h1
      linarith
  rw [min_mul_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ (A / 8) ^ 160 + (B / (7 / 5)) ^ 160)]
  refine le_min (by linarith) ?_
  rcases le_or_gt (d : ℝ) X with h | h
  · have h1 : 1 ≤ ((X : ℝ) / d) ^ 2 := one_le_pow₀ ((one_le_div hdR).mpr h)
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ ((X : ℝ) / d) ^ 2 * ((A / 8) ^ 160 + (B / (7 / 5)) ^ 160) :=
        mul_le_mul h1 hS1 zero_le_one (le_trans zero_le_one h1)
  · have hz1 : 1 ≤ (d : ℝ) / X := (one_le_div hXR).mpr h.le
    have h2 : ((d : ℝ) / X) ^ 2 ≤ (A / 8) ^ 160 + (B / (7 / 5)) ^ 160 := by
      calc ((d : ℝ) / X) ^ 2 ≤ ((d : ℝ) / X) ^ 160 := pow_le_pow_right₀ hz1 (by norm_num)
        _ ≤ (A / 8) ^ 160 := pow_le_pow_left₀ (by positivity) hz 160
        _ ≤ (A / 8) ^ 160 + (B / (7 / 5)) ^ 160 := by linarith
    have h3 : ((X : ℝ) / d) ^ 2 * ((d : ℝ) / X) ^ 2 = 1 := by
      field_simp
    calc (1 : ℝ) = ((X : ℝ) / d) ^ 2 * ((d : ℝ) / X) ^ 2 := h3.symm
      _ ≤ ((X : ℝ) / d) ^ 2 * ((A / 8) ^ 160 + (B / (7 / 5)) ^ 160) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Summing the Markov majorants over `q = N - d`. -/
private lemma card_le_sum {N X r : ℕ} (hr : 0 < r) (hX : (X : ℝ) = 264 * r) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ d < N ∧ ¬ Regular (N - d) ∧
      (d : ℝ) ≤ 33 * (r : ℝ) * ratioA (N - d)) :
    (D.card : ℝ) ≤ ∑ q ∈ Ico 1 N, markovTerm N X q := by
  classical
  have hinj : Set.InjOn (fun d => N - d) (D : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨_, haN, _, _⟩ := hD a (Finset.mem_coe.mp ha)
    obtain ⟨_, hbN, _, _⟩ := hD b (Finset.mem_coe.mp hb)
    simp only at hab
    omega
  have hsub : D.image (fun d => N - d) ⊆ Ico 1 N := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨h0, hN, _, _⟩ := hD d hd
    rw [Finset.mem_Ico]
    omega
  calc (D.card : ℝ) = ∑ d ∈ D, (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ D, markovTerm N X (N - d) := by
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hD d hd
      exact one_le_markov hr hX h1 h2 h3 h4
    _ = ∑ q ∈ D.image (fun d => N - d), markovTerm N X q := (Finset.sum_image hinj).symm
    _ ≤ ∑ q ∈ Ico 1 N, markovTerm N X q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => markovTerm_nonneg N X q

private lemma sum_markov_eq (N X : ℕ) :
    ∑ q ∈ Ico 1 N, markovTerm N X q
      = (1 / 8 : ℝ) ^ 160 * ∑ q ∈ Ico 1 N, wt N X q * ratioA q ^ 160
        + (5 / 7 : ℝ) ^ 160 * ∑ q ∈ Ico 1 N, wt N X q * ratioB q ^ 160 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold markovTerm
  have e1 : ratioA q / 8 = (1 / 8) * ratioA q := by ring
  have e2 : ratioB q / (7 / 5) = (5 / 7) * ratioB q := by ring
  rw [e1, e2, mul_pow, mul_pow]
  generalize (1 / 8 : ℝ) ^ 160 = a
  generalize (5 / 7 : ℝ) ^ 160 = b
  ring

/-- The final count when `N ≤ 10^5 r` (the `N`-branch of the moments). -/
private lemma final_small {card SA SB X N r a b MA K1 K2 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : X = 264 * r) (hr : 0 ≤ r) (hN0 : 0 ≤ N)
    (hNr : N ≤ 100000 * r)
    (hc : card ≤ a * SA + b * SB)
    (hA : SA ≤ 2 * X * MA + min (N * MA) K1)
    (hB : SB ≤ 2 * X * 2981 + min (N * 2981) K2)
    (ca : a * MA ≤ 1 / 10 ^ 19) (cb : b * 2981 ≤ 1 / 10 ^ 19) :
    200000 * card ≤ r := by
  have hA' : SA ≤ (2 * X + N) * MA := by
    have := min_le_left (N * MA) K1
    linarith
  have hB' : SB ≤ (2 * X + N) * 2981 := by
    have := min_le_left (N * 2981) K2
    linarith
  have hXN : 0 ≤ 2 * X + N := by rw [hX]; linarith
  have e1 : a * SA ≤ (2 * X + N) * (1 / 10 ^ 19) := by
    calc a * SA ≤ a * ((2 * X + N) * MA) := mul_le_mul_of_nonneg_left hA' ha
      _ = (2 * X + N) * (a * MA) := by ring
      _ ≤ (2 * X + N) * (1 / 10 ^ 19) := mul_le_mul_of_nonneg_left ca hXN
  have e2 : b * SB ≤ (2 * X + N) * (1 / 10 ^ 19) := by
    calc b * SB ≤ b * ((2 * X + N) * 2981) := mul_le_mul_of_nonneg_left hB' hb
      _ = (2 * X + N) * (b * 2981) := by ring
      _ ≤ (2 * X + N) * (1 / 10 ^ 19) := mul_le_mul_of_nonneg_left cb hXN
  linarith

/-- The final count when `2^390 √N ≤ 100 r` (the `√N`-branch of the moments). -/
private lemma final_large {card SA SB X N r a b MA Q P s cR : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : X = 264 * r) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hP : 0 ≤ P)
    (hc : card ≤ a * SA + b * SB)
    (hA : SA ≤ 2 * X * MA + min (N * MA) (s * (Q * P)))
    (hB : SB ≤ 2 * X * 2981 + min (N * 2981) (s * P))
    (ca : a * MA ≤ 1 / 10 ^ 19) (cb : b * 2981 ≤ 1 / 10 ^ 19)
    (cka : a * Q ≤ 2 ^ 16) (cb1 : b ≤ 1)
    (hk : 400000 * (2 ^ 16 + 1) * P * 100 ≤ cR) (hcs : cR * s ≤ 100 * r) :
    200000 * card ≤ r := by
  have hA' : SA ≤ 2 * X * MA + s * (Q * P) := by
    have := min_le_right (N * MA) (s * (Q * P))
    linarith
  have hB' : SB ≤ 2 * X * 2981 + s * P := by
    have := min_le_right (N * 2981) (s * P)
    linarith
  have hX0 : 0 ≤ 2 * X := by rw [hX]; linarith
  have hsP : 0 ≤ s * P := mul_nonneg hs hP
  have e1 : a * SA ≤ 2 * X * (1 / 10 ^ 19) + s * P * 2 ^ 16 := by
    calc a * SA ≤ a * (2 * X * MA + s * (Q * P)) := mul_le_mul_of_nonneg_left hA' ha
      _ = 2 * X * (a * MA) + s * P * (a * Q) := by ring
      _ ≤ 2 * X * (1 / 10 ^ 19) + s * P * 2 ^ 16 :=
        add_le_add (mul_le_mul_of_nonneg_left ca hX0) (mul_le_mul_of_nonneg_left cka hsP)
  have e2 : b * SB ≤ 2 * X * (1 / 10 ^ 19) + s * P * 1 := by
    calc b * SB ≤ b * (2 * X * 2981 + s * P) := mul_le_mul_of_nonneg_left hB' hb
      _ = 2 * X * (b * 2981) + s * P * b := by ring
      _ ≤ 2 * X * (1 / 10 ^ 19) + s * P * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left cb hX0) (mul_le_mul_of_nonneg_left cb1 hsP)
  have e3 : 400000 * (2 ^ 16 + 1) * P * 100 * s ≤ cR * s := mul_le_mul_of_nonneg_right hk hs
  linarith

/-- In the dense range `r > N/(100 (1 + s))`, a set of deficits `d` whose moduli
`N - d` are irregular and satisfy `d ≤ 33 r A(N - d)` has at most `r / 200000`
elements. -/
theorem card_irregular_le {N r : ℕ} (hN : 2 ^ 100 < N) (hr : 0 < r)
    (dense : N < 100 * (Nat.log 2 N + 1) * r)
    (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ d < N ∧ ¬ Regular (N - d) ∧
      (d : ℝ) ≤ 33 * (r : ℝ) * ratioA (N - d)) :
    200000 * (D.card : ℝ) ≤ r := by
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ, X = 264 * r := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by omega
  have hXR : (X : ℝ) = 264 * r := by rw [hXdef]; push_cast; ring
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcard := card_le_sum hr hXR D hD
  rw [sum_markov_eq] at hcard
  have hA := moment_A (N := N) hX1
  have hB := moment_B (N := N) hX1
  have ha : (0 : ℝ) ≤ (1 / 8) ^ 160 := by positivity
  have hb : (0 : ℝ) ≤ (5 / 7) ^ 160 := by positivity
  have ca : (1 / 8 : ℝ) ^ 160 * (7 / 10 ^ 24 * 8 ^ 160 * 2981) ≤ 1 / 10 ^ 19 := by norm_num
  have cb : (5 / 7 : ℝ) ^ 160 * 2981 ≤ 1 / 10 ^ 19 := by norm_num
  have hN0 : N ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hN).ne'
  have hdenseR : (N : ℝ) < 100 * ((Nat.log 2 N : ℝ) + 1) * r := by exact_mod_cast dense
  rcases lt_or_ge (Nat.log 2 N) 1000 with hlog | hlog
  · -- `1 + log₂ N ≤ 1000`, so `N < 10^5 r`
    have hL : (Nat.log 2 N : ℝ) + 1 ≤ 1000 := by
      have : (Nat.log 2 N : ℝ) ≤ 999 := by exact_mod_cast (by omega : Nat.log 2 N ≤ 999)
      linarith
    have hNr : (N : ℝ) ≤ 100000 * r := by
      linarith only [hdenseR, mul_le_mul_of_nonneg_right hL hrR]
    exact final_small ha hb hXR hrR (Nat.cast_nonneg N) hNr hcard hA hB ca cb
  · -- `2^390 (1 + log₂ N) ≤ √N`
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ 347 := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (60 / 7) ^ 160 := ⟨_, rfl⟩
    obtain ⟨cR, hcR⟩ : ∃ c : ℝ, c = 2 ^ 390 := ⟨_, rfl⟩
    rw [← hP, ← hQ] at hA
    rw [← hP] at hB
    have hP0 : 0 ≤ P := by rw [hP]; positivity
    have cka : (1 / 8 : ℝ) ^ 160 * Q ≤ 2 ^ 16 := by rw [hQ]; norm_num
    have cb1 : (5 / 7 : ℝ) ^ 160 ≤ 1 := by norm_num
    have hk : 400000 * (2 ^ 16 + 1) * P * 100 ≤ cR := by
      have e : cR = P * 2 ^ 43 := by rw [hcR, hP]; exact pow_add 2 347 43
      have h43 : (400000 * (2 ^ 16 + 1) * 100 : ℝ) ≤ 2 ^ 43 := by norm_num
      rw [e]
      calc 400000 * (2 ^ 16 + 1) * P * 100 = P * (400000 * (2 ^ 16 + 1) * 100) := by ring
        _ ≤ P * 2 ^ 43 := mul_le_mul_of_nonneg_left h43 hP0
    have hNR : (2 : ℝ) ^ 1000 ≤ N := by
      have h1 := (Nat.cast_le (α := ℝ)).mpr (Nat.pow_log_le_self 2 hN0)
      rw [Nat.cast_pow, Nat.cast_ofNat] at h1
      exact (pow_le_pow_right₀ (by norm_num) hlog).trans h1
    have hc12 : cR ^ 12 ≤ (N : ℝ) ^ 5 := by
      rw [hcR, ← pow_mul]
      calc (2 : ℝ) ^ (390 * 12) ≤ 2 ^ (1000 * 5) := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ 1000) ^ 5 := pow_mul 2 1000 5
        _ ≤ (N : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hNR 5
    have hL12 : ((Nat.log 2 N : ℝ) + 1) ^ 12 ≤ N := by exact_mod_cast log_pow_le hN
    have hL1 : (1 : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
    generalize (Nat.log 2 N : ℝ) + 1 = L at hL12 hL1 hdenseR
    have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
    have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have hcR0 : 0 ≤ cR := by rw [hcR]; positivity
    have h12 : (cR * L) ^ 12 ≤ Real.sqrt N ^ 12 := by
      calc (cR * L) ^ 12 = cR ^ 12 * L ^ 12 := by ring
        _ ≤ (N : ℝ) ^ 5 * N := mul_le_mul hc12 hL12 (by positivity) (by positivity)
        _ = (Real.sqrt N ^ 2) ^ 6 := by rw [hs2]; ring
        _ = Real.sqrt N ^ 12 := by ring
    have hcL : cR * L ≤ Real.sqrt N :=
      (pow_le_pow_iff_left₀ (mul_nonneg hcR0 (by linarith)) hs0 (by norm_num)).mp h12
    have hcs : cR * Real.sqrt N ≤ 100 * r := by
      have h1 : cR * L * Real.sqrt N ≤ Real.sqrt N * Real.sqrt N :=
        mul_le_mul_of_nonneg_right hcL hs0
      have h2 : L * (cR * Real.sqrt N) ≤ L * (100 * r) := by linarith
      exact le_of_mul_le_mul_left h2 (by linarith)
    exact final_large ha hb hXR hrR hs0 hP0 hcard hA hB ca cb cka cb1 hk hcs

end Reduction
