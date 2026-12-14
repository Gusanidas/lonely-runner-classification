module

public import Reduction.SmallPartner
public import LonelyRunner

/-! Theorem 2 of the classification paper, end to end.

`Reduction.small_partner` forces a small partner at every hole of a non-strict
set with `256 r ≤ N`. Choosing one partner per hole gives a multiplier function
`K` with `LonelyRunner.Family N K`; since `V` has `N - 1` elements, `V` is exactly
the set of speeds `K d * (N - d)`, `0 < d < N`. `LonelyRunner.tight_iff_gcd`
(Theorem 1, the `LonelyRunner` library) then gives the gcd test.

`GCondition` and `TightSet` are defined in `Reduction/Statement.lean`. -/

@[expose] public section

namespace Reduction

/-- The two libraries use the same distance. -/
theorem distance_eq (v : ℕ) (t : ℝ) : distance v t = LonelyRunner.distance v t := rfl

/-- A choice of small partners turns `V` into a family of multipliers: if `K d = 1`
exactly at the retained deficits and `K d (N - d) ∈ V` is a small partner at each
hole, then `V` is the set of speeds `K d (N - d)`, `0 < d < N`. -/
theorem eq_image_of_family {N : ℕ} (V : Finset ℕ)
    (card : V.card = N - 1) (K : ℕ → ℕ)
    (hret : ∀ d, 0 < d → d < N → N - d ∈ V → K d = 1)
    (hhole : ∀ d, 0 < d → d < N → N - d ∉ V →
      2 ≤ K d ∧ 2 * K d * d < N ∧ K d * (N - d) ∈ V) :
    LonelyRunner.Family N K ∧
      V = (Finset.Ico 1 N).image (fun d => K d * (N - d)) := by
  classical
  have fam : LonelyRunner.Family N K := by
    intro e he heN
    by_cases h : N - e ∈ V
    · have h1 := hret e he heN h
      exact ⟨he, heN, by omega, Or.inl h1⟩
    · obtain ⟨h2, hs, _⟩ := hhole e he heN h
      exact ⟨he, heN, by omega, Or.inr hs⟩
  refine ⟨fam, ?_⟩
  have hsub : (Finset.Ico 1 N).image (fun d => K d * (N - d)) ⊆ V := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hd1, hdN⟩ := Finset.mem_Ico.mp hd
    by_cases h : N - d ∈ V
    · have h1 := hret d hd1 hdN h
      simp only [h1, one_mul]
      exact h
    · exact (hhole d hd1 hdN h).2.2
  have hinj : Set.InjOn (fun d => K d * (N - d)) (Finset.Ico 1 N : Set ℕ) := by
    intro d hd e he heq
    obtain ⟨hd1, hdN⟩ := Finset.mem_Ico.mp (Finset.mem_coe.mp hd)
    obtain ⟨he1, heN⟩ := Finset.mem_Ico.mp (Finset.mem_coe.mp he)
    exact fam.injective hd1 hdN he1 heN heq
  have hcard : ((Finset.Ico 1 N).image (fun d => K d * (N - d))).card = N - 1 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card])).symm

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

private lemma weak_iff {N : ℕ} {V : Finset ℕ} {K : ℕ → ℕ}
    (hV : V = (Finset.Ico 1 N).image (fun d => K d * (N - d))) :
    (∃ t : ℝ, ∀ v ∈ V, 1 / (N : ℝ) ≤ distance v t) ↔
      ∃ t : ℝ, ∀ e, 0 < e → e < N → 1 / (N : ℝ) ≤ LonelyRunner.distance (K e * (N - e)) t := by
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

/-- Theorem 1 in the language of speed sets: (G) implies `L(V) = 1/N`, for any
number of edits. -/
theorem tightSet_of_gCondition {N : ℕ} (hN : 1 < N) (V : Finset ℕ)
    (card : V.card = N - 1) (g : GCondition N V) : TightSet N V := by
  classical
  have hex : ∀ d, ∃ k, 0 < d → d < N → N - d ∉ V →
      (2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V ∧
        ∀ F, d ≤ F → F < k * d → 1 < Nat.gcd F (N - d)) := by
    intro d
    by_cases h : 0 < d ∧ d < N ∧ N - d ∉ V
    · obtain ⟨k, hk⟩ := g d h.1 h.2.1 h.2.2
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
    obtain ⟨h1, h2, h3, _⟩ := hk d hd hdN h
    exact ⟨h1, h2, h3⟩
  obtain ⟨fam, hV⟩ := eq_image_of_family V card K hret hhole
  have gw : LonelyRunner.GW N K := by
    rw [LonelyRunner.gw_iff_gcd]
    intro d hd hdN hKd F hF1 hF2
    have h : N - d ∉ V := by
      intro h
      rw [hret d hd hdN h] at hKd
      exact lt_irrefl _ hKd
    rw [hKhole d h] at hF2
    exact (hk d hd hdN h).2.2.2 F hF1 hF2
  have T := LonelyRunner.tight_of_gw hN fam gw
  exact ⟨(weak_iff hV).mpr T.1, fun s => T.2 ((strict_iff hV).mp s)⟩

/-- The converse needs `256 r ≤ N`: a non-strict set satisfies (G). -/
theorem gCondition_of_not_strict {N : ℕ} (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 256 * (insertions N V).card ≤ N)
    (ns : ¬ Strict N V) : GCondition N V := by
  classical
  have hex : ∀ d, ∃ k, 0 < d → d < N → N - d ∉ V →
      (2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V) := by
    intro d
    by_cases h : 0 < d ∧ d < N ∧ N - d ∉ V
    · obtain ⟨k, hk⟩ := small_partner V pos card few ns h.1 h.2.1 h.2.2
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

/-- **Theorem 2.** Let `V` be a set of `N - 1` positive integers, `r` of them at
least `N`, with `256 r ≤ N`. Then `V` is tight exactly when (G) holds, and every
other such `V` is strict. -/
theorem classification256 {N : ℕ} (hN : 1 < N) (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 256 * (insertions N V).card ≤ N) :
    (TightSet N V ↔ GCondition N V) ∧ (¬ GCondition N V → Strict N V) := by
  refine ⟨⟨fun t => gCondition_of_not_strict V pos card few t.2,
    tightSet_of_gCondition hN V card⟩, fun ng => ?_⟩
  by_contra ns
  exact ng (gCondition_of_not_strict V pos card few ns)

end Reduction
