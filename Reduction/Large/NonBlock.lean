module

public import Reduction.Large.Defs

/-! §6, "Excluding a multiplier from every selected interval". -/

@[expose] public section

namespace Reduction

/-- A small partner `ℓ (N - e)` with `ℓ d < q` is good on the window `0 ≤ x ≤ d/F`
after the center `p/q`, `q = N - d`, `pF ≡ -1 (mod q)`, whenever `F < N/2` is
coprime to `ℓ`. If `e = d` the window must start at or after `x = 1/ℓ`. -/
theorem partner_good {N d e l F p : ℕ} {x : ℝ}
    (hd : 0 < d) (hdN : d < N) (he : 0 < e) (heN : e < N)
    (hl : 0 < l) (hle : 2 * l * e < N) (hld : l * d < N - d)
    (hdF : d ≤ F) (hF : 2 * F < N) (hcop : Nat.Coprime F l)
    (hp : (N - d) ∣ p * F + 1)
    (hx0 : 0 ≤ x) (hxF : x * F ≤ d)
    (hcenter : e = d → 1 ≤ (l : ℝ) * x) :
    1 / (N : ℝ) ≤ distance (l * (N - e)) (time N (N - d) p x) := by
  obtain ⟨q, rfl⟩ : ∃ q, N = q + d := ⟨N - d, by omega⟩
  simp only [Nat.add_sub_cancel] at hp hld ⊢
  obtain ⟨w, hw⟩ : ∃ w, q + d = w + e := ⟨q + d - e, by omega⟩
  have hwe : q + d - e = w := by omega
  rw [hwe]
  have hq0 : 0 < q := by omega
  have hF0 : 0 < F := lt_of_lt_of_le hd hdF
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF0
  have hNR : (0 : ℝ) < (q : ℝ) + d := by linarith
  have hq_ne : (q : ℝ) ≠ 0 := hqR.ne'
  have hN_ne : (q : ℝ) + d ≠ 0 := hNR.ne'
  have hqN : (0 : ℝ) < (q : ℝ) * ((q : ℝ) + d) := mul_pos hqR hNR
  have hlw0 : (0 : ℝ) ≤ (l : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlwx : (0 : ℝ) ≤ (l : ℝ) * w * x := mul_nonneg hlw0 hx0
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      |((l * w : ℕ) : ℝ) * time (q + d) q p x - (m : ℝ)| < 1 / ((q + d : ℕ) : ℝ) :=
    ⟨round (((l * w : ℕ) : ℝ) * time (q + d) q p x), hcon⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = m * q - (l : ℤ) * w * p := ⟨_, rfl⟩
  have hjR : (j : ℝ) = (m : ℝ) * q - (l : ℝ) * w * p := by
    rw [hj]; push_cast; ring
  have key : ((l * w : ℕ) : ℝ) * time (q + d) q p x - (m : ℝ)
      = ((l : ℝ) * w * x - (j : ℝ) * ((q : ℝ) + d)) / ((q : ℝ) * ((q : ℝ) + d)) := by
    rw [hjR]
    unfold time
    push_cast
    field_simp
    ring
  have hNcast : ((q + d : ℕ) : ℝ) = (q : ℝ) + d := by push_cast; ring
  rw [key, hNcast] at hm
  obtain ⟨h1, h2⟩ := abs_lt.mp hm
  have e1 : 1 / ((q : ℝ) + d) * ((q : ℝ) * ((q : ℝ) + d)) = q := by field_simp
  -- (B') and (A')
  have hB : (l : ℝ) * w * x - q < (j : ℝ) * ((q : ℝ) + d) := by
    rw [div_lt_iff₀ hqN, e1] at h2
    linarith
  have hA : (j : ℝ) * ((q : ℝ) + d) < (l : ℝ) * w * x + q := by
    rw [lt_div_iff₀ hqN, neg_mul, e1] at h1
    linarith
  -- j ≥ 0
  have hj1 : (-1 : ℝ) < j := by
    by_contra hc
    rw [not_lt] at hc
    have : (j : ℝ) * ((q : ℝ) + d) ≤ -1 * ((q : ℝ) + d) :=
      mul_le_mul_of_nonneg_right hc hNR.le
    linarith
  have hj0 : 0 ≤ j := by
    have : (-1 : ℤ) < j := by exact_mod_cast hj1
    omega
  -- upper bound, real form
  have hup : (j : ℝ) * F * ((q : ℝ) + d) < (l : ℝ) * w * d + (q : ℝ) * F := by
    have a1 : (j : ℝ) * ((q : ℝ) + d) * F < ((l : ℝ) * w * x + q) * F :=
      mul_lt_mul_of_pos_right hA hFR
    have a2 : (l : ℝ) * w * (x * F) ≤ (l : ℝ) * w * d :=
      mul_le_mul_of_nonneg_left hxF hlw0
    linarith
  have hupZ : j * (F : ℤ) * ((q : ℤ) + d) < (l : ℤ) * w * d + (q : ℤ) * F := by
    exact_mod_cast hup
  -- integer part
  have hq0Z : (0 : ℤ) < q := by exact_mod_cast hq0
  have hd0Z : (0 : ℤ) < d := by exact_mod_cast hd
  have he0Z : (0 : ℤ) < e := by exact_mod_cast he
  have hl0Z : (0 : ℤ) < l := by exact_mod_cast hl
  have hwZ : (q : ℤ) + d = w + e := by exact_mod_cast hw
  have hleZ : 2 * (l : ℤ) * e < q + d := by exact_mod_cast hle
  have hFZ : 2 * (F : ℤ) < q + d := by exact_mod_cast hF
  have hldZ : (l : ℤ) * d < q := by exact_mod_cast hld
  have hjF : 0 ≤ j * (F : ℤ) := mul_nonneg hj0 (Int.natCast_nonneg F)
  have hle0 : 0 ≤ (l : ℤ) * e := mul_nonneg hl0Z.le he0Z.le
  obtain ⟨c, hc⟩ := hp
  have hcZ : (p : ℤ) * F + 1 = q * c := by exact_mod_cast hc
  have hdvd : (q : ℤ) ∣ j * F - l * ((d : ℤ) - e) := by
    refine ⟨m * F - (l : ℤ) * w * c + l, ?_⟩
    linear_combination (F : ℤ) * hj - (l : ℤ) * w * hcZ - (l : ℤ) * hwZ
  have hlt : j * (F : ℤ) - l * ((d : ℤ) - e) < q := by
    by_contra hcc
    rw [not_lt] at hcc
    have hcc' : (q : ℤ) + l * ((d : ℤ) - e) ≤ j * F := by linarith
    have h3 : ((q : ℤ) + l * ((d : ℤ) - e)) * ((q : ℤ) + d) ≤ j * F * ((q : ℤ) + d) :=
      mul_le_mul_of_nonneg_right hcc' (by linarith)
    have h4 : (q : ℤ) * ((l : ℤ) * e + F) < (q : ℤ) * ((q : ℤ) + d) :=
      mul_lt_mul_of_pos_left (by linarith) hq0Z
    have hwZ' : (w : ℤ) = q + d - e := by linarith
    rw [hwZ'] at hupZ
    linarith
  have hgt : -(q : ℤ) < j * (F : ℤ) - l * ((d : ℤ) - e) := by
    have : (l : ℤ) * ((d : ℤ) - e) = l * d - l * e := by ring
    linarith
  have hZ : j * (F : ℤ) - l * ((d : ℤ) - e) = 0 :=
    Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨hgt, hlt⟩)
  -- e ≤ d
  have hedZ : (e : ℤ) ≤ d := by
    by_contra hcc
    rw [not_le] at hcc
    have : (l : ℤ) * ((d : ℤ) - e) < 0 := mul_neg_of_pos_of_neg hl0Z (by linarith)
    linarith
  have hed : e ≤ d := by exact_mod_cast hedZ
  obtain ⟨j', hj'⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain ⟨c', hc'⟩ : ∃ c', d = e + c' := ⟨d - e, by omega⟩
  have hnat : j' * F = l * c' := by
    have hdc : (d : ℤ) - e = c' := by
      have : (d : ℤ) = e + c' := by exact_mod_cast hc'
      linarith
    have h : (j' : ℤ) * F = l * c' := by
      rw [hj', hdc] at hZ
      linarith
    exact_mod_cast h
  have hFc : F ∣ c' := hcop.dvd_of_dvd_mul_left (Dvd.intro_left j' hnat)
  have hc0 : c' = 0 := Nat.eq_zero_of_dvd_of_lt hFc (by omega)
  have hed' : e = d := by omega
  have hj'0 : j' = 0 := by
    rw [hc0, Nat.mul_zero] at hnat
    rcases Nat.mul_eq_zero.mp hnat with h | h
    · exact h
    · omega
  have hjR0 : (j : ℝ) = 0 := by
    rw [hj', hj'0]; simp
  have hwq : (w : ℝ) = q := by
    have : w = q := by omega
    rw [this]
  rw [hjR0, hwq] at hB
  have h5 : 1 * (q : ℝ) ≤ (l : ℝ) * x * q :=
    mul_le_mul_of_nonneg_right (hcenter hed') hqR.le
  linarith

end Reduction
