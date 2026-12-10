module

public import Reduction.Pointwise
public import Reduction.Count
public import Reduction.SumBound

/-! §1, "The cost of one insertion". -/

@[expose] public section

namespace Reduction

open MeasureTheory

/-- Overlap estimate. Windows `X i ⊆ [0, C]` sit after distinct unit centers
`c i / q`. If `q ∣ w`, the windows start at or after `x = q/w`. Then the closed bad
set of the speed `w` has total `x`-length at most `2qC/N` over all windows. -/
theorem blocked_le {ι : Type*} {N q w : ℕ} {C : ℝ}
    (hq : 0 < q) (hqN : q < N) (hw : 0 < w) (hC : 0 ≤ C)
    (S : Finset ι) (c : ι → ℕ) (hc : ∀ i ∈ S, c i < q ∧ (c i).Coprime q)
    (inj : Set.InjOn c S)
    (X : ι → Set ℝ) (hX : ∀ i ∈ S, X i ⊆ Set.Icc 0 C)
    (center : q ∣ w → ∀ i ∈ S, ∀ x ∈ X i, (q : ℝ) ≤ w * x) :
    ∑ i ∈ S, volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)}
      ≤ ENNReal.ofReal (2 * q * C / N) := by
  classical
  have hg0 : 0 < Nat.gcd q w := Nat.gcd_pos_of_pos_left w hq
  generalize hgdef : Nat.gcd q w = g at hg0
  have hN : 0 < N := lt_trans hq hqN
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = g * N / w := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = q / w := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈(C * w + q) / (g * N)⌉₊ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℝ, K = fun (j : ℕ) =>
      max 0 (min (((j : ℝ) + 1) * δ + ρ) C - max (((j : ℝ) + 1) * δ - ρ) 0) := ⟨_, rfl⟩
  have step : ∀ i ∈ S,
      volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)} ≤
        ∑ j ∈ Finset.range n,
          if q ∣ c i * w + g * (j + 1) then ENNReal.ofReal (K j) else 0 := by
    intro i hi
    have sub : {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)} ⊆
        {(q : ℝ) / w} ∪ ⋃ j ∈ (Finset.range n).filter (fun j => q ∣ c i * w + g * (j + 1)),
          Set.Icc (max (((j : ℝ) + 1) * δ - ρ) 0) (min (((j : ℝ) + 1) * δ + ρ) C) := by
      rintro x ⟨hxX, hbad⟩
      have hx := hX i hi hxX
      rcases bad_point hq hqN hw (hc i hi).2 hx.1 (fun h => center h i hi x hxX) hbad with
        h | ⟨j, hdvd, habs⟩
      · left
        rw [Set.mem_singleton_iff, eq_div_iff hwR.ne']
        linarith
      · right
        rw [hgdef] at hdvd habs
        have e : ((g * (j + 1) : ℕ) : ℝ) * N / w = ((j : ℝ) + 1) * δ := by
          rw [hδ]; push_cast; ring
        rw [e, abs_le] at habs
        have h1 : ((j : ℝ) + 1) * δ ≤ C + ρ := by linarith [habs.1, hx.2]
        have e1 : ((j : ℝ) + 1) * δ * w = ((j : ℝ) + 1) * (g * N) := by
          rw [hδ]; field_simp
        have e2 : (C + ρ) * w = C * w + q := by
          rw [hρ]; field_simp
        have h1' := mul_le_mul_of_nonneg_right h1 hwR.le
        rw [e1, e2] at h1'
        have h2 : ((j : ℝ) + 1) ≤ (C * w + q) / (g * N) := by
          rw [le_div_iff₀ (by positivity)]; exact h1'
        have h3 : ((j + 1 : ℕ) : ℝ) ≤ n := by
          push_cast; rw [hn]; exact h2.trans (Nat.le_ceil _)
        have h4 : j + 1 ≤ n := by exact_mod_cast h3
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, Set.mem_Icc,
          exists_prop]
        exact ⟨j, ⟨by omega, hdvd⟩, max_le (by linarith [habs.1]) hx.1,
          le_min (by linarith [habs.2]) hx.2⟩
    calc volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)}
        ≤ volume ({(q : ℝ) / w} ∪
            ⋃ j ∈ (Finset.range n).filter (fun j => q ∣ c i * w + g * (j + 1)),
              Set.Icc (max (((j : ℝ) + 1) * δ - ρ) 0) (min (((j : ℝ) + 1) * δ + ρ) C)) :=
          measure_mono sub
      _ ≤ volume {(q : ℝ) / w} + volume (
            ⋃ j ∈ (Finset.range n).filter (fun j => q ∣ c i * w + g * (j + 1)),
              Set.Icc (max (((j : ℝ) + 1) * δ - ρ) 0) (min (((j : ℝ) + 1) * δ + ρ) C)) :=
          measure_union_le _ _
      _ ≤ 0 + ∑ j ∈ (Finset.range n).filter (fun j => q ∣ c i * w + g * (j + 1)),
            volume (Set.Icc (max (((j : ℝ) + 1) * δ - ρ) 0)
              (min (((j : ℝ) + 1) * δ + ρ) C)) :=
          add_le_add (by rw [Real.volume_singleton]) (measure_biUnion_finset_le _ _)
      _ ≤ ∑ j ∈ (Finset.range n).filter (fun j => q ∣ c i * w + g * (j + 1)),
            ENNReal.ofReal (K j) := by
          rw [zero_add]
          apply Finset.sum_le_sum
          intro j _
          rw [Real.volume_Icc, hK]
          exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      _ = _ := Finset.sum_filter _ _
  have hK0 : ∀ j, 0 ≤ K j := by intro j; rw [hK]; exact le_max_left _ _
  calc ∑ i ∈ S, volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)}
      ≤ ∑ i ∈ S, ∑ j ∈ Finset.range n,
          if q ∣ c i * w + g * (j + 1) then ENNReal.ofReal (K j) else 0 :=
        Finset.sum_le_sum step
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ S,
          if q ∣ c i * w + g * (j + 1) then ENNReal.ofReal (K j) else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range n, (g : ENNReal) * ENNReal.ofReal (K j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard := card_centers_le (m := g * (j + 1)) (w := w) hq S c
          (fun i hi => (hc i hi).1) inj
        rw [hgdef] at hcard
        gcongr
    _ = ENNReal.ofReal (g * ∑ j ∈ Finset.range n, K j) := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hK0 j),
          ENNReal.ofReal_mul hgR.le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * q * C / N) := by
        apply ENNReal.ofReal_le_ofReal
        have hs := sum_window_le hδpos hρ0 hC n
        have hs' : ∑ j ∈ Finset.range n, K j ≤ 2 * ρ * C / δ := by rw [hK]; exact hs
        calc (g : ℝ) * ∑ j ∈ Finset.range n, K j ≤ g * (2 * ρ * C / δ) :=
              mul_le_mul_of_nonneg_left hs' hgR.le
          _ = 2 * q * C / N := by rw [hδ, hρ]; field_simp

end Reduction
