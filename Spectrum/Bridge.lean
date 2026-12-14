module

public import Spectrum.Core
public import Top

@[expose] public section

/-! From an inverse description of a low set to the actual classification.
No numerical or analytic hypotheses are needed in this file. -/
namespace Spectrum
open Reduction

variable {M : ℕ} {V : Speeds} {K : ℕ → ℕ}

theorem Paired.mem (p : Paired M V K) {d : ℕ} (hd : 0 < d) (hdM : d ≤ M) :
    K d * (M+1-d) ∈ V := by
  rw [p.image]
  exact Finset.mem_image.mpr ⟨d, Finset.mem_Ico.mpr ⟨hd, by omega⟩, rfl⟩

/-- An arbitrarily large changed top is always strict after restoration. -/
theorem Paired.changed (p : Paired M V K) (size : 2 ≤ M) (top : 2 ≤ K 1) :
    Strict (M+1) V := by
  have rows : ∀ v ∈ V, (0 < v ∧ v < M) ∨ v = K 1*M ∨
      ∃ l e : ℕ, 2 ≤ l ∧ 0 < e ∧ e < M ∧ 2*l*(e+1) < M+1 ∧ v = l*(M-e) := by
    intro v hv
    rw [p.image] at hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hd1, hd2⟩ := Finset.mem_Ico.mp hd
    by_cases one : d = 1
    · subst d
      exact Or.inr (Or.inl (by simp))
    have hp := p.positive d hd1 (by omega)
    by_cases ret : K d = 1
    · left
      rw [ret, one_mul]
      omega
    have hk : 2 ≤ K d := by omega
    refine Or.inr (Or.inr ⟨K d, d-1, hk, by omega, by omega, ?_, ?_⟩)
    · rw [Nat.sub_add_cancel hd1]
      exact p.product d (by omega) (by omega) hk
    · rw [show M - (d-1) = M+1-d by omega]
  obtain ⟨lo, safe⟩ := LowSpectrum.top_witness size top V rows
  refine ⟨_, fun v hv => lt_of_lt_of_le (lt_of_lt_of_le ?_ lo) (safe v hv)⟩
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem Paired.gcd_of_not_strict (p : Paired M V K) (size : 2 ≤ M)
    (ns : ¬ Strict (M+1) V) : GCondition (M+1) V := by
  have top : K 1 = 1 := by
    have hp := p.positive 1 (by decide) (by omega)
    by_contra bad
    exact ns (p.changed size (by omega))
  have prod : ∀ d, 0 < d → d < M+1 → 2 ≤ K d → 2*K d*d < M+1 := by
    intro d hd hdM hk
    have : d ≠ 1 := by rintro rfl; omega
    exact p.product d (by omega) (by omega) hk
  have fam : LonelyRunner.Family (M+1) K := by
    intro d hd hdM
    have hk := p.positive d hd (by omega)
    refine ⟨hd, hdM, hk, ?_⟩
    exact or_iff_not_imp_left.mpr fun h => prod d hd hdM (by omega)
  have ns' : ¬ LonelyRunner.Strict (M+1) K := by
    rintro ⟨t, ht⟩
    apply ns
    refine ⟨t, fun v hv => ?_⟩
    rw [p.image] at hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hd1, hd2⟩ := Finset.mem_Ico.mp hd
    exact ht d hd1 hd2
  have gw := LonelyRunner.gw_iff_gcd.mp (LonelyRunner.gw_of_not_strict fam ns')
  intro d hd hdM hole
  have ne := mt (p.retained d hd (by omega)).mpr hole
  have pos := p.positive d hd (by omega)
  have hk : 2 ≤ K d := by omega
  exact ⟨K d, hk, prod d hd hdM hk, p.mem hd (by omega), gw d hd hdM hk⟩

theorem Peak.unique {x y : ℝ} (h : Peak V x) (g : Peak V y) : x = y := by
  rcases lt_trichotomy x y with lt | hxy | gt
  · obtain ⟨t, ht⟩ := g.1
    exact (h.2 ⟨t, fun v hv => lt.trans_le (ht v hv)⟩).elim
  · exact hxy
  · obtain ⟨t, ht⟩ := h.1
    exact (g.2 ⟨t, fun v hv => gt.trans_le (ht v hv)⟩).elim

theorem baseline (valid : Valid M V) (none : (insertions (M+1) V).card = 0) :
    Paired M V (fun _ => 1) := by
  have sub : V ⊆ Finset.Ico 1 (M+1) := by
    intro v hv
    refine Finset.mem_Ico.mpr ⟨valid.1 v hv, ?_⟩
    by_contra! bad
    have mem : v ∈ insertions (M+1) V := Finset.mem_filter.mpr ⟨hv, bad⟩
    have := Finset.card_pos.mpr ⟨_, mem⟩
    omega
  have eq : V = Finset.Ico 1 (M+1) :=
    Finset.eq_of_subset_of_card_le sub (by rw [Nat.card_Ico, valid.2.1]; omega)
  have ret (d : ℕ) (h : 0 < d) (hm : d ≤ M) : M+1-d ∈ V := by
    rw [eq, Finset.mem_Ico]
    omega
  refine ⟨?_, fun _ _ _ => le_rfl, fun d hd hm => iff_of_true (ret d hd hm) rfl,
    fun _ _ _ h => False.elim (by omega)⟩
  exact (eq_image_of_family V (by rw [valid.2.1]; omega) (fun _ => 1)
    (fun _ _ _ _ => rfl) (fun d hd hdm hole => (hole (ret d hd (by omega))).elim)).2

end Spectrum
