module

public import Spectrum.Contracts

@[expose] public section

/-! Our trial intervals actually occupy less than a third of a period.
For gcd ≥ 2 the third-period proof works without a parity assumption.
For gcd = 1 split each hit by sign. Each sign costs at most C/2. -/
namespace Spectrum.Work3
open Reduction MeasureTheory Finset

-- The private gcd ≥ 2 argument from Reduction.Third.Overlap.
private theorem blocked_many {d : ℕ} {N q w : ℕ} {C : ℝ}
    (hq : 0 < q) (hqN : q < N) (hw : 0 < w) (hC : 0 ≤ C)
    (hg : 2 ≤ Nat.gcd q w) (S : Finset ℕ) (c : ℕ → ℕ) (hc : ∀ i ∈ S, c i < q ∧ (c i).Coprime q)
    (hF : ∀ i ∈ S, d ≤ i ∧ 3*(i-d) < q ∧ q ∣ c i*i+1)
    (X : ℕ → Set ℝ) (hX : ∀ i ∈ S, X i ⊆ Set.Icc 0 C)
    (center : q ∣ w → ∀ i ∈ S, ∀ x ∈ X i, (q : ℝ) ≤ w * x) :
    ∑ i ∈ S, volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)}
      ≤ ENNReal.ofReal (q * C / N) := by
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
    _ ≤ ∑ j ∈ Finset.range n, (↑((g+2)/3 : ℕ) : ENNReal) * ENNReal.ofReal (K j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard := Third.short_period_count (w := w) (m := g*(j+1)) (D := 3) (by norm_num) hq S c hF
        rw [hgdef, show g+3-1 = g+2 by omega] at hcard
        gcongr
    _ = ENNReal.ofReal (↑((g+2)/3 : ℕ) * ∑ j ∈ Finset.range n, K j) := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hK0 j),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (q * C / N) := by
        apply ENNReal.ofReal_le_ofReal
        have hs := sum_window_le hδpos hρ0 hC n
        have hs' : ∑ j ∈ Finset.range n, K j ≤ 2 * ρ * C / δ := by rw [hK]; exact hs
        have hg2 : 2 ≤ g := hgdef ▸ hg
        have hhalf : (↑((g+2)/3 : ℕ) : ℝ) ≤ (g : ℝ)/2 := by
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast (show ((g+2)/3)*2 ≤ g by omega)
        calc (↑((g+2)/3 : ℕ) : ℝ) * ∑ j ∈ Finset.range n, K j ≤
              (g : ℝ)/2 * (2 * ρ * C / δ) :=
                mul_le_mul hhalf hs' (Finset.sum_nonneg (fun j _ => hK0 j)) (by positivity)
          _ = q * C / N := by rw [hδ, hρ]; field_simp


private theorem same_side {q N w p r : ℕ} (hq0 : 0 < q) (hq : q < N)
    (hw : Nat.Coprime q w) (hpq : p < q) (hrq : r < q)
    {x d : ℝ} {u v : ℤ}
    (hu : (w : ℝ) * time N q p x - u ∈ Set.Icc d (d+1/N))
    (hv : (w : ℝ) * time N q r x - v ∈ Set.Icc d (d+1/N)) : p = r := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq0
  have hnR : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hratio : (1:ℝ)/N*q < 1 := by
    rw [one_div_mul_eq_div, div_lt_one hnR]
    exact_mod_cast hq
  let J : ℤ := (w : ℤ)*(p-r) - (u-v)*q
  have hJ : (J : ℝ) = ((w * time N q p x - u) - (w * time N q r x - v))*q := by
    unfold J time
    push_cast
    field_simp
    ring
  have hJ' : |(J : ℝ)| < 1 := by
    rw [hJ, abs_lt]
    have h1 := mul_le_mul_of_nonneg_right hu.1 hqR.le
    have h2 := mul_le_mul_of_nonneg_right hu.2 hqR.le
    have h3 := mul_le_mul_of_nonneg_right hv.1 hqR.le
    have h4 := mul_le_mul_of_nonneg_right hv.2 hqR.le
    constructor <;> linarith
  have hj : |J| < 1 := by exact_mod_cast hJ'
  have heq : (w : ℤ)*(p-r) = (u-v)*q :=
    sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (one_dvd J) hj)
  have hm : w*r ≡ w*p [MOD q] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨u-v, ?_⟩
    push_cast
    linarith
  exact (Nat.ModEq.cancel_left_of_coprime hw hm).symm.eq_of_lt_of_lt hpq hrq

theorem short_cost {d N q w : ℕ} {C : ℝ}
    (hq : 0 < q) (hqN : q < N) (hw : 0 < w) (hC : 0 ≤ C)
    (S : Finset ℕ) (c : ℕ → ℕ) (hc : ∀ i ∈ S, c i < q ∧ (c i).Coprime q)
    (inj : Set.InjOn c S)
    (hF : ∀ i ∈ S, d ≤ i ∧ 3*(i-d) < q ∧ q ∣ c i*i+1)
    (X : ℕ → Set ℝ) (hX : ∀ i ∈ S, X i ⊆ Set.Icc (C/2) C)
    (center : q ∣ w → ∀ i ∈ S, ∀ x ∈ X i, (q : ℝ) ≤ w * x) :
    ∑ i ∈ S, volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)}
      ≤ ENNReal.ofReal C := by
  by_cases h : 2 ≤ Nat.gcd q w
  · refine (blocked_many hq hqN hw hC h S c hc hF X
      (fun i hi x hx => ⟨by linarith [(hX i hi hx).1], (hX i hi hx).2⟩) center).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (by exact_mod_cast hq.trans hqN : (0 : ℝ) < N), mul_comm C]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqN.le) hC
  have cop : Nat.Coprime q w := by
    have := Nat.gcd_pos_of_pos_left w hq
    unfold Nat.Coprime
    omega
  let B := fun (a : ℝ) i => Set.Icc (C/2) C ∩ ⋃ z : ℤ,
      {x | (w : ℝ) * time N q (c i) x - z ∈ Set.Icc a (a+1/N)}
  have side (a : ℝ) : ∑ i ∈ S, volume (B a i) ≤ ENNReal.ofReal (C/2) := by
    have hd : (↑S : Set ℕ).PairwiseDisjoint (B a) := by
      intro i hi j hj hij
      apply Set.disjoint_left.mpr
      intro x h1 h2
      obtain ⟨u,hu⟩ := Set.mem_iUnion.mp h1.2
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp h2.2
      exact hij (inj hi hj (same_side hq hqN cop (hc i hi).1 (hc j hj).1
        (x := x) (u := u) (v := v) (d := a) hu hv))
    have hm : ∀ i ∈ S, MeasurableSet (B a i) := by
      intro i _
      apply measurableSet_Icc.inter
      apply MeasurableSet.iUnion
      intro z
      exact measurableSet_Icc.preimage
        (show Measurable (fun x => (w : ℝ)*time N q (c i) x-z) by unfold time; fun_prop)
    rw [← measure_biUnion_finset hd hm]
    refine (measure_mono (Set.iUnion₂_subset fun i _ => Set.inter_subset_left) :
      volume (⋃ i ∈ S, B a i) ≤ volume (Set.Icc (C/2) C)).trans ?_
    rw [Real.volume_Icc,show C-C/2 = C/2 by ring]
  calc
    _ ≤ ∑ i ∈ S, (volume (B 0 i) + volume (B (-(1/(N : ℝ))) i)) := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (measure_union_le _ _)
      apply measure_mono
      rintro x ⟨hx,hbad⟩
      let z := round ((w : ℝ)*time N q (c i) x)
      have h' := abs_le.mp hbad
      rcases le_total 0 ((w : ℝ)*time N q (c i) x-z) with l | l
      · exact Or.inl ⟨hX i hi hx, Set.mem_iUnion.mpr ⟨z,l,by simpa using h'.2⟩⟩
      · exact Or.inr ⟨hX i hi hx, Set.mem_iUnion.mpr ⟨z,h'.1,by simpa using l⟩⟩
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine (add_le_add (side _) (side _)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end Spectrum.Work3
