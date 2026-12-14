module

public import Reduction.Third.Dense
public import Reduction.Bridge

@[expose] public section

/-! Arbitrary replacements with 128r ≤ N. The original classification
covers the sparse case. The new partner argument applies for N ≤ 2^100,
and the new dense theorem gives strictness above that cutoff. -/

namespace Reduction
namespace Third

private lemma strict_iff {N : ℕ} {V : Finset ℕ} {K : ℕ → ℕ}
    (hV : V = (Finset.Ico 1 N).image (fun d => K d * (N - d))) :
    Strict N V ↔ LonelyRunner.Strict N K := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun e he heN => ?_⟩
    have hmem : K e * (N - e) ∈ V := by
      rw [hV]
      exact Finset.mem_image.mpr ⟨e, Finset.mem_Ico.mpr ⟨he, heN⟩, rfl⟩
    rw [← distance_eq]
    exact ht _ hmem
  · rintro ⟨t, ht⟩
    refine ⟨t, fun v hv => ?_⟩
    rw [hV] at hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨he1, heN⟩ := Finset.mem_Ico.mp he
    rw [distance_eq]
    exact ht e he1 heN


theorem small_partner128 {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 128 * (insertions N V).card ≤ N)
    (ns : ¬ Strict N V) {d : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N-d ∉ V) :
    ∃ k, 2 ≤ k ∧ 2*k*d < N ∧ k*(N-d) ∈ V := by
  rcases le_or_gt (256 * (insertions N V).card) N with h | h
  · exact small_partner V pos card h ns hd hdN hole
  rcases le_or_gt N (2^100) with hN | hN
  · have hqN : N-d < 2^100 := by omega
    exact partner_core V pos few (by omega) ns hd hdN hole
      (lt_eight_mul_totient (by omega) hqN).le (fun _ h86 => boundedPass h86 hqN)
  · exact False.elim (Third.dense_false V pos card few hN ns h)

theorem gCondition128 {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 128 * (insertions N V).card ≤ N)
    (ns : ¬ Strict N V) : GCondition N V := by
  classical
  have hex : ∀ d, ∃ k, 0 < d → d < N → N - d ∉ V →
      (2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V) := by
    intro d
    by_cases h : 0 < d ∧ d < N ∧ N - d ∉ V
    · obtain ⟨k, hk⟩ := small_partner128 V pos card few ns h.1 h.2.1 h.2.2
      exact ⟨k, fun _ _ _ => hk⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose k hk using hex
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ → ℕ, K = fun d => if N - d ∈ V then 1 else k d := ⟨_, rfl⟩
  have hret : ∀ d, 0 < d → d < N → N - d ∈ V → K d = 1 := by
    intro d _ _ h
    simp [hKdef, h]
  have hKhole : ∀ d, N - d ∉ V → K d = k d := by
    intro d h
    simp [hKdef, h]
  have hhole : ∀ d, 0 < d → d < N → N - d ∉ V →
      2 ≤ K d ∧ 2 * K d * d < N ∧ K d * (N - d) ∈ V := by
    intro d hd hdN h
    rw [hKhole d h]
    exact hk d hd hdN h
  obtain ⟨fam, hV⟩ := eq_image_of_family V card K hret hhole
  have ns' : ¬ LonelyRunner.Strict N K := fun s => ns ((strict_iff hV).mpr s)
  have gw := LonelyRunner.gw_of_not_strict fam ns'
  rw [LonelyRunner.gw_iff_gcd] at gw
  intro d hd hdN h
  have hKd : K d = k d := hKhole d h
  obtain ⟨h1, h2, h3⟩ := hk d hd hdN h
  refine ⟨k d, h1, h2, h3, fun F hF1 hF2 => ?_⟩
  exact gw d hd hdN (by rw [hKd]; omega) F hF1 (by rw [hKd]; exact hF2)

end Third

/-- Arbitrary replacements. Every non-strict set is tight and has exactly
the Goddyn–Wong partner description, provided 128r ≤ N. -/
theorem classification128 {N : ℕ} (hN : 1 < N) (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 128 * (insertions N V).card ≤ N) :
    (TightSet N V ↔ GCondition N V) ∧ (¬ GCondition N V → Strict N V) := by
  refine ⟨⟨fun t => Third.gCondition128 V pos card few t.2,
    tightSet_of_gCondition hN V card⟩, fun ng => ?_⟩
  by_contra ns
  exact ng (Third.gCondition128 V pos card few ns)


/-- The separation statement alone, including equality. -/
theorem lonelyRunner128 {N : ℕ} (hN : 1 < N) (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 128 * (insertions N V).card ≤ N) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / (N : ℝ) ≤ distance v t := by
  obtain ⟨eqv, strict⟩ := classification128 hN V pos card few
  by_cases hg : GCondition N V
  · exact (eqv.mpr hg).1
  · obtain ⟨t, ht⟩ := strict hg
    exact ⟨t, fun v hv => (ht v hv).le⟩

end Reduction
