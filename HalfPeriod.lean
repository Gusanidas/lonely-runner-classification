module

public import Reduction.Window

@[expose] public section

/-! The new multiplicity bound in the shifted-window proof. -/

namespace Reduction.LowSpectrum
open Finset

/-- Each hit in column m has w = m F modulo q. -/
theorem hit_modEq {p F w m q : ℕ} (hp : q ∣ p * F + 1) (hm : q ∣ p * w + m) :
    w ≡ F * m [MOD q] := by
  have h₁ := Nat.modEq_zero_iff_dvd.mpr hp
  have h₂ := Nat.modEq_zero_iff_dvd.mpr hm
  have h₃ : w * (p * F + 1) ≡ F * (p * w + m) [MOD q] := by
    simpa only [mul_zero] using (h₁.mul_left w).trans
      (by rw [mul_zero, ← Nat.mul_zero F]; exact (h₂.mul_left F).symm)
  rw [show w * (p * F + 1) = F * (p * w) + w by ring, mul_add F] at h₃
  exact Nat.ModEq.add_left_cancel' _ h₃

/-- In a half-open interval of length q/2 at most ceil(g/2) inverse parameters
can contribute for each m, where g = gcd(q,w). No restriction on w's size. -/
theorem half_period_count {q w m d : ℕ} (hq : 0 < q) (S : Finset ℕ) (p : ℕ → ℕ)
    (hF : ∀ F ∈ S, d ≤ F ∧ 2 * (F-d) < q ∧ q ∣ p F * F + 1) :
    (S.filter (fun F => q ∣ p F * w + m)).card ≤ (Nat.gcd q w + 1) / 2 := by
  let g := Nat.gcd q w
  let L := q / g
  have lg : L * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q w)
  have hL : 0 < L := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q w))
    (Nat.gcd_pos_of_pos_left w hq)
  rw [← card_range ((Nat.gcd q w + 1) / 2)]
  apply card_le_card_of_injOn (fun F => (F-d)/L)
  · intro F h
    obtain ⟨hs, -⟩ := mem_filter.mp h
    have half := (hF F hs).2.1
    rw [Finset.mem_coe, mem_range, Nat.div_lt_iff_lt_mul hL]
    have hceil : g ≤ 2 * ((Nat.gcd q w + 1) / 2) := by unfold g; omega
    have := Nat.mul_le_mul_left L hceil
    nlinarith
  · intro F h G h' heq
    obtain ⟨hs, hm⟩ := mem_filter.mp h
    obtain ⟨hs', hm'⟩ := mem_filter.mp h'
    have hmod : p F * w + m ≡ p G * w + m [MOD q] :=
      (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr hm').symm
    have hp : p F ≡ p G [MOD L] :=
      Nat.ModEq.cancel_right_div_gcd hq (Nat.ModEq.add_right_cancel' m hmod)
    have hdiv : L ∣ q := ⟨g, lg.symm⟩
    have hf := (hF F hs).2.2
    have hg := (hF G hs').2.2
    have hcop : Nat.gcd L (p G) = 1 := by
      have h₁ : Nat.gcd L (p G) ∣ p G * G := (Nat.gcd_dvd_right _ _).mul_right _
      have h₂ := (Nat.gcd_dvd_left L (p G)).trans (hdiv.trans hg)
      exact Nat.dvd_one.mp ((Nat.dvd_add_right h₁).mp h₂)
    have he : p G * F + 1 ≡ p G * G + 1 [MOD L] :=
      ((hp.symm.mul_right F).add_right 1).trans
        ((Nat.modEq_zero_iff_dvd.mpr (hdiv.trans hf)).trans
          (Nat.modEq_zero_iff_dvd.mpr (hdiv.trans hg)).symm)
    have hfg := Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 he)
    have hfg' : F-d ≡ G-d [MOD L] := by
      apply Nat.ModEq.add_right_cancel' d
      rw [Nat.sub_add_cancel (hF F hs).1, Nat.sub_add_cancel (hF G hs').1]
      exact hfg
    have h₁ := Nat.div_add_mod (F-d) L
    have h₂ := Nat.div_add_mod (G-d) L
    have hmEq : (F-d)%L = (G-d)%L := hfg'
    change (F-d)/L = (G-d)/L at heq
    rw [heq, hmEq] at h₁
    have := (hF F hs).1
    have := (hF G hs').1
    omega

end Reduction.LowSpectrum

namespace Reduction.LowSpectrum

/-- The first case of the annular estimate after dividing all lengths by y.
The hypotheses bound the mass of the singly and doubly covered pieces. -/
theorem unit_overlap {b y mass : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hy : 0 < y)
    (first : y ≤ 1 + (1-b) → mass ≤ y/2)
    (second : 1 + (1-b) ≤ y → y ≤ 2 + (1-b) →
      mass ≤ y/2 + min (2*b-1) (y-1-(1-b)))
    (third : 2 + (1-b) ≤ y → y ≤ 3 →
      mass ≤ min (y-2*(1-b)) (y/2 + (2*b-1) + min (2*b-1) (y-2-(1-b))))
    (tail : 3 ≤ y → mass ≤ b*y + (2*b-1)*(2-2*b)) :
    mass ≤ 8/7*b*y := by
  have hby := mul_le_mul_of_nonneg_right hb hy.le
  rcases le_total y (1+(1-b)) with ha | ha
  · linarith [first ha]
  rcases le_total y (2+(1-b)) with hc | hc
  · have h := second ha hc
    have poly : 3*(4*b-3)^2 + 2 ≥ 0 := by positivity
    rcases le_total y (1+b) with hd | hd
    · have hh := mul_nonneg (show 0 ≤ 3/2-8/7*b by linarith) (sub_nonneg.mpr hd)
      nlinarith [min_le_right (2*b-1) (y-1-(1-b))]
    · have hh := mul_nonneg (show 0 ≤ 8/7*b-1/2 by linarith) (sub_nonneg.mpr hd)
      nlinarith [min_le_left (2*b-1) (y-1-(1-b))]
  rcases le_total y 3 with hd | hd
  · obtain ⟨h1,h2⟩ := le_min_iff.mp (third hc hd)
    rcases le_total (7/10) b with he | he
    · by_cases ha' : 8/7*b ≥ 1
      · nlinarith [mul_le_mul_of_nonneg_right ha' hy.le]
      · nlinarith [mul_nonneg (show 0 ≤ 1-8/7*b by linarith) (sub_nonneg.mpr hd)]
    · rcases le_total y (2+b) with hu | hu
      · have hh := mul_nonneg (show 0 ≤ 3/2-8/7*b by linarith) (sub_nonneg.mpr hu)
        nlinarith [min_le_right (2*b-1) (y-2-(1-b)), sq_nonneg (b-7/10)]
      · have hh := mul_nonneg (show 0 ≤ 8/7*b-1/2 by linarith) (sub_nonneg.mpr hu)
        nlinarith [min_le_left (2*b-1) (y-2-(1-b)), sq_nonneg (b-7/10)]
  · nlinarith [tail hd, sq_nonneg (b-39/56), mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ b)]

/-- Odd g >= 3. The five bounds group the possible centers at j = 1,2,3,4
and use a period estimate for y >= 4. -/
theorem odd_overlap {g a y mass : ℝ} (hg : 3 ≤ g) (ha : 0 < a) (ha' : a ≤ 1/3)
    (hb : 1/2 ≤ g*a) (hy : 0 < y)
    (first : y ≤ 2-a → mass ≤ max 0 (min (2*a) (y-1+a)))
    (second : 2-a ≤ y → y ≤ 2+a → mass ≤ y/2-1+2*a)
    (third : 2+a ≤ y → y ≤ 3-a → mass ≤ 5*a/2)
    (fourth : 3-a ≤ y → y ≤ 4-a → mass ≤ 4*a)
    (fifth : 4-a ≤ y → y ≤ 4 → mass ≤ 9*a/2)
    (tail : 4 ≤ y → mass ≤ a*y+2*a) :
    (g+1)/2*mass ≤ 8/7*(g*a)*y := by
  have bound : mass*(1+a) ≤ 2*a*y := by
    rcases le_total y (2-a) with h | h
    · have h1 := first h
      rcases le_total 0 (min (2*a) (y-1+a)) with h2 | h2
      · rw [max_eq_right h2] at h1
        obtain ⟨hm,hm'⟩ := le_min_iff.mp h1
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 1-a by linarith),
          mul_le_mul_of_nonneg_left hm' ha.le]
      · rw [max_eq_left h2] at h1
        nlinarith
    suffices h1 : mass ≤ 3/2*a*y by
      nlinarith [mul_le_mul_of_nonneg_right ha' (mul_pos ha hy).le,
        mul_le_mul_of_nonneg_right h1 ha.le]
    rcases le_total y (2+a) with h2 | h2
    · nlinarith [second h h2, mul_nonneg (show 0 ≤ 1-3*a by linarith) (sub_nonneg.mpr h2)]
    rcases le_total y (3-a) with h3 | h3
    · nlinarith [third h2 h3]
    rcases le_total y (4-a) with h4 | h4
    · nlinarith [fourth h3 h4, mul_le_mul_of_nonneg_left ha' ha.le]
    rcases le_total y 4 with h5 | h5
    · nlinarith [fifth h4 h5, mul_le_mul_of_nonneg_left h4 ha.le]
    · nlinarith [tail h5]
  have hga : g+1 ≤ 8/7*(g*(1+a)) := by linarith
  have hpos : 0 ≤ (g+1)/2 := by linarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1+a)
  nlinarith only [mul_le_mul_of_nonneg_left bound hpos,
    mul_le_mul_of_nonneg_right hga (mul_pos ha hy).le]

end Reduction.LowSpectrum

#print axioms Reduction.LowSpectrum.half_period_count
#print axioms Reduction.LowSpectrum.unit_overlap
#print axioms Reduction.LowSpectrum.odd_overlap
