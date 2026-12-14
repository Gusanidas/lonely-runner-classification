module

public import Reduction.Overlap
public import Mathlib

@[expose] public section

/-! Upgrade Reduction.blocked_le on a third of a period. For gcd ≥ 2
adapt its measure comparison with a smaller number of lifts. For gcd = 1
use disjointness of the bad subsets of the half-window. -/
namespace Reduction.Third
open MeasureTheory Finset

theorem short_period_count {q w m d D : ℕ} (hD : 0 < D) (hq : 0 < q) (S : Finset ℕ) (p : ℕ → ℕ)
    (hF : ∀ F ∈ S, d ≤ F ∧ D * (F-d) < q ∧ q ∣ p F * F + 1) :
    (S.filter (fun F => q ∣ p F * w + m)).card ≤ (Nat.gcd q w + D - 1) / D := by
  let g := Nat.gcd q w
  let L := q / g
  have lg : L * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q w)
  have hL : 0 < L := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q w))
    (Nat.gcd_pos_of_pos_left w hq)
  rw [← card_range ((Nat.gcd q w + D - 1) / D)]
  apply card_le_card_of_injOn (fun F => (F-d)/L)
  · intro F h
    obtain ⟨hs, -⟩ := mem_filter.mp h
    have half := (hF F hs).2.1
    rw [Finset.mem_coe, mem_range, Nat.div_lt_iff_lt_mul hL]
    have hceil : g ≤ D * ((Nat.gcd q w + D - 1) / D) := by
      unfold g
      have := Nat.div_add_mod (Nat.gcd q w + D - 1) D
      have := Nat.mod_lt (Nat.gcd q w + D - 1) hD
      omega
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le D)
    calc
      D * (F-d) < q := half
      _ = L * g := lg.symm
      _ ≤ L * (D * ((Nat.gcd q w + D - 1) / D)) := Nat.mul_le_mul_left L hceil
      _ = _ := by ring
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
        have hcard := short_period_count (w := w) (m := g*(j+1)) (D := 3) (by norm_num) hq S c hF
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

private theorem disjoint_hits {q N w p r : ℕ} (he : 2 ∣ q)
    (hq : q < N) (hp : Nat.Coprime p q) (hr : Nat.Coprime r q)
    (hw : Nat.Coprime q w) (hpq : p < q) (hrq : r < q)
    {x : ℝ} {u v : ℤ}
    (hu : |(w : ℝ) * time N q p x - u| ≤ 1/(N : ℝ))
    (hv : |(w : ℝ) * time N q r x - v| ≤ 1/(N : ℝ)) : p = r := by
  have hqR : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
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
  rw [abs_le] at hu hv
  have hJ' : |(J : ℝ)| < 2 := by
    rw [hJ, abs_lt]
    have h1 := mul_le_mul_of_nonneg_right hu.1 hqR.le
    have h2 := mul_le_mul_of_nonneg_right hu.2 hqR.le
    have h3 := mul_le_mul_of_nonneg_right hv.1 hqR.le
    have h4 := mul_le_mul_of_nonneg_right hv.2 hqR.le
    constructor <;> linarith
  have hj : |J| < 2 := by exact_mod_cast hJ'
  have op := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hp.coprime_dvd_right he))
  have orr := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hr.coprime_dvd_right he))
  have hd : (2 : ℤ) ∣ J := dvd_sub
    (dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ (p : ℤ) - r) _)
    (dvd_mul_of_dvd_right (by exact_mod_cast he : (2 : ℤ) ∣ q) _)
  have heq : (w : ℤ)*(p-r) = (u-v)*q := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (by simpa using hj))
  have hm : w*r ≡ w*p [MOD q] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨u-v, ?_⟩
    push_cast
    linarith
  have hh := Nat.ModEq.cancel_left_of_coprime hw hm
  exact ((Nat.mod_eq_of_lt hrq).symm.trans (Eq.trans hh (Nat.mod_eq_of_lt hpq))).symm

theorem blocked_third {d N q w : ℕ} {C : ℝ} (he : 2 ∣ q) (hbig : N ≤ 2*q)
    (hq : 0 < q) (hqN : q < N) (hw : 0 < w) (hC : 0 ≤ C)
    (S : Finset ℕ) (c : ℕ → ℕ) (hc : ∀ i ∈ S, c i < q ∧ (c i).Coprime q)
    (inj : Set.InjOn c S)
    (hF : ∀ i ∈ S, d ≤ i ∧ 3*(i-d) < q ∧ q ∣ c i*i+1)
    (X : ℕ → Set ℝ) (hX : ∀ i ∈ S, X i ⊆ Set.Icc (C/2) C)
    (center : q ∣ w → ∀ i ∈ S, ∀ x ∈ X i, (q : ℝ) ≤ w * x) :
    ∑ i ∈ S, volume {x | x ∈ X i ∧ distance w (time N q (c i) x) ≤ 1 / (N : ℝ)}
      ≤ ENNReal.ofReal (q * C / N) := by
  by_cases h : 2 ≤ Nat.gcd q w
  · exact blocked_many hq hqN hw hC h S c hc hF X
      (fun i hi x hx => ⟨by linarith [(hX i hi hx).1], (hX i hi hx).2⟩) center
  have hcop : Nat.Coprime q w := by
    have := Nat.gcd_pos_of_pos_left w hq
    unfold Nat.Coprime
    omega
  let B := fun i => Set.Icc (C/2) C ∩ ⋃ z : ℤ,
      {x | |(w : ℝ) * time N q (c i) x - z| ≤ 1 / (N : ℝ)}
  have hd : (↑S : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x h1 h2
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp h1.2
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp h2.2
    exact hij (inj hi hj (disjoint_hits he hqN (hc i hi).2 (hc j hj).2 hcop
      (hc i hi).1 (hc j hj).1 (x := x) (u := u) (v := v) hu hv))
  have hm : ∀ i ∈ S, MeasurableSet (B i) := by
    intro i _
    apply measurableSet_Icc.inter
    apply MeasurableSet.iUnion
    intro z
    exact (isClosed_le (by unfold time; fun_prop) continuous_const).measurableSet
  calc
    _ ≤ ∑ i ∈ S, volume (B i) := by
      apply sum_le_sum
      intro i hi
      apply measure_mono
      intro x hx
      exact ⟨hX i hi hx.1, Set.mem_iUnion.mpr ⟨round ((w : ℝ)*time N q (c i) x), hx.2⟩⟩
    _ = volume (⋃ i ∈ S, B i) := (measure_biUnion_finset hd hm).symm
    _ ≤ volume (Set.Icc (C/2) C) := measure_mono
      (Set.iUnion₂_subset fun i _ => Set.inter_subset_left)
    _ ≤ _ := by
      rw [Real.volume_Icc]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < N by omega) : (0:ℝ)<N)]
      have : (N : ℝ) ≤ 2*q := by exact_mod_cast hbig
      nlinarith [mul_le_mul_of_nonneg_right this hC]

end Reduction.Third
