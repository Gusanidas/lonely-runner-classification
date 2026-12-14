module

public import Spectrum.Task29.Contracts
public import Spectrum.Task5.Exact

@[expose] public section

/-! Assembly with explicit hypotheses for the remaining one-in-29 proofs. -/
set_option autoImplicit false

namespace Spectrum.Work29
open Reduction Finset

variable {M : ℕ} {V : Speeds}

theorem Valid29.of_valid (h : Valid M V) : Valid29 M V :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

theorem Input29.edited (h : Input29 M V) : 0 < (insertions (M+1) V).card := by
  have strip := h.strip
  unfold NewStrip at strip
  omega

theorem Input29.size (h : Input29 M V) : 28 ≤ M := by
  have := h.edited
  have := h.valid.2.2
  omega

theorem Input29.notStrict (h : Input29 M V) : ¬ Strict M V := by
  rintro ⟨t, ht⟩
  exact h.low ⟨t, fun v hv => (ht v hv).le⟩

/-- The top has a multiple in any low set. At time 1/M every nonmultiple
is at least 1/M from an integer. -/
theorem top_multiple (hm : 0 < M) (pos : ∀ v ∈ V, 0 < v) (low : Low M V) :
    ∃ κ, 0 < κ ∧ κ*M ∈ V := by
  have hr : (0 : ℝ) < M := by exact_mod_cast hm
  by_contra none
  apply low
  refine ⟨1/M, fun v hv => ?_⟩
  unfold distance
  generalize round ((_ : ℝ)) = z
  have hn : (v : ℤ) ≠ z*M := by
    intro eq
    have hd : M ∣ v := by
      exact_mod_cast (show (M : ℤ) ∣ v from ⟨z, by rw [eq, mul_comm]⟩)
    obtain ⟨k,hk⟩ := hd
    rw [mul_comm] at hk
    have := pos v hv
    exact none ⟨k, Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega), hk ▸ hv⟩
  have hi : (1 : ℤ) ≤ |(v : ℤ) - z*M| := by rw [le_abs]; omega
  have hi' : (1 : ℝ) ≤ |(v : ℝ) - z*M| := by exact_mod_cast hi
  rw [show (v : ℝ)*(1/M)-z = (v-z*M)/M by field_simp, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right hi' hr.le

/-- A full family follows from the restored bounds at the non-top holes
and the low hypothesis. The family includes the possibly changed top. -/
theorem paired_of_partners (hm : 0 < M) (pos : ∀ v ∈ V, 0 < v) (card : V.card = M)
    (low : Low M V)
    (partners : ∀ a, Hole M V a →
      ∃ k, 2 ≤ k ∧ k*(M-a) ∈ V ∧ 2*k*(a+1) ≤ M) :
    ∃ K, Paired M V K := by
  classical
  have ex (a : ℕ) : ∃ k, 0 < k ∧ (a < M → k*(M-a) ∈ V) ∧
      (M-a ∈ V → k = 1) ∧ (0 < a → a < M → 2 ≤ k → 2*k*(a+1) ≤ M) := by
    by_cases hm' : a < M
    · by_cases ret : M-a ∈ V
      · exact ⟨1, by decide, fun _ => by simpa using ret, fun _ => rfl, by omega⟩
      by_cases zero : a = 0
      · subst a
        obtain ⟨k, hk, mem⟩ := top_multiple hm pos low
        exact ⟨k, hk, fun _ => by simpa using mem, fun v => (ret v).elim, by omega⟩
      obtain ⟨k, hk, mem, bound⟩ := partners a ⟨by omega, hm', ret⟩
      exact ⟨k, by omega, fun _ => mem, fun v => (ret v).elim, fun _ _ _ => bound⟩
    exact ⟨1, by decide, by omega, fun _ => rfl, by omega⟩
  choose K kp km kr kb using ex
  have short (a : ℕ) (ha : a < M) : K a*a < M := by
    rcases Nat.eq_zero_or_pos a with rfl | ap
    · simpa using hm
    by_cases hk : 2 ≤ K a
    · have bound := kb a ap ha hk
      rw [mul_add, mul_one, mul_assoc] at bound
      omega
    have eq : K a = 1 := by have := kp a; omega
    simpa [eq] using ha
  let f := fun d => K (d-1) * (M+1-d)
  have inj : Set.InjOn f (Ico 1 (M+1) : Finset ℕ) := by
    intro d hd e he eq
    have hdm := mem_Ico.mp (mem_coe.mp hd)
    have hem := mem_Ico.mp (mem_coe.mp he)
    change K (d-1) * (M+1-d) = K (e-1) * (M+1-e) at eq
    rw [show M+1-d = M-(d-1) by omega, show M+1-e = M-(e-1) by omega] at eq
    have := Work3.row_injective (by omega) (by omega) (kp (d-1)) (kp (e-1))
      (short (d-1) (by omega)) (short (e-1) (by omega)) eq
    omega
  have sub : (Ico 1 (M+1)).image f ⊆ V := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hv
    have hdm := mem_Ico.mp hd
    unfold f
    rw [show M+1-d = M-(d-1) by omega]
    exact km _ (by omega)
  have img : V = (Ico 1 (M+1)).image f := by
    symm
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn inj, Nat.card_Ico, card]
    omega
  refine ⟨fun d => K (d-1), img, fun d _ _ => kp (d-1), ?_, ?_⟩
  · intro d hd hdm
    rw [show M+1-d = M-(d-1) by omega]
    exact ⟨kr _, fun eq => by simpa [eq] using km (d-1) (by omega)⟩
  · intro d hd hdm hk
    have bound := kb (d-1) (by omega) (by omega) hk
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d), ← Nat.lt_succ_iff] at bound

theorem smallPairs (cert : SmallCountGoal29) (h : Input29 M V) (sm : M < 31) :
    ∃ K, Paired M V K := by
  apply paired_of_partners (by have := h.size; omega) h.valid.1 h.valid.2.1 h.low
  intro a ha
  obtain ⟨rfl, rfl, mem⟩ := cert M V h sm a ha
  exact ⟨2, by decide, mem, by decide⟩

theorem inverse (localPartners : LocalGoal29) (restore : RestoreGoal29)
    (smallCounts : SmallCountGoal29)
    (dense : ∀ M V, Input29 M V → cutoff29 ≤ M → False) : InverseGoal29 := by
  intro M V val low
  by_cases few : 32 * (insertions (M+1) V).card ≤ M+1
  · have old : Valid M V := ⟨val.1, val.2.1, few⟩
    rcases Nat.eq_zero_or_pos (insertions (M+1) V).card with none | edit
    · exact ⟨_, baseline old none⟩
    exact Work5.inverse M V ⟨old, edit, low⟩
  have h : Input29 M V := ⟨val, lt_of_not_ge few, low⟩
  rcases lt_or_ge M 31 with sm | m31
  · exact smallPairs smallCounts h sm
  rcases lt_or_ge M cutoff29 with sm | big
  · exact restore M V h m31 sm (fun a ha =>
      localPartners M V h m31 a ha (Or.inl ((Nat.sub_le _ _).trans_lt sm)))
  exact (dense M V h big).elim

theorem low_matching (inv : InverseGoal29) (val : Valid29 M V) (low : Low M V) :
    ∃ K, Paired M V K ∧
      Set.BijOn (fun q => K (M+1-q) * q) (holes (M+1) V) (insertions (M+1) V) := by
  obtain ⟨K, p⟩ := inv M V val low
  have count := card_holes (N := M+1) V val.1 val.2.1
  refine ⟨K, p, (image_eq_iff_bijOn_of_card count.le).mp ?_⟩
  symm
  refine eq_of_subset_of_card_le ?_ (card_image_le.trans count.le)
  intro v hv
  obtain ⟨mem, large⟩ := mem_filter.mp hv
  rw [p.image] at mem
  obtain ⟨d, hd, rfl⟩ := mem_image.mp mem
  obtain ⟨lo, hi⟩ := mem_Ico.mp hd
  have missing : M+1-d ∉ V := by
    intro h
    rw [(p.retained d lo (by omega)).mp h, one_mul] at large
    omega
  refine mem_image.mpr ⟨M+1-d, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, missing⟩, ?_⟩
  rw [show M+1-(M+1-d) = d by omega]

theorem classification (inv : InverseGoal29) : ClassificationGoal29 := by
  intro N hN V pos card few
  by_cases old : 32 * (insertions N V).card ≤ N
  · exact Work5.classification N hN V pos card old
  cases N with
  | zero => omega
  | succ M =>
    have large : 28 ≤ M := by
      have edit : 0 < (insertions (M+1) V).card := by omega
      omega
    have imp : ¬ Strict (M+1) V → GCondition (M+1) V := by
      intro ns
      have low : Low M V := by
        rintro ⟨t, ht⟩
        apply ns
        refine ⟨t, fun v hv => lt_of_lt_of_le ?_ (ht v hv)⟩
        exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
      obtain ⟨K, p⟩ := inv M V ⟨pos, card, few⟩ low
      exact p.gcd_of_not_strict (by omega) ns
    have tight := tightSet_of_gCondition hN V card
    have strict : ¬ GCondition (M+1) V → Strict (M+1) V :=
      fun ng => Classical.byContradiction fun ns => ng (imp ns)
    refine ⟨⟨fun t => imp t.2, tight⟩, strict, ?_⟩
    by_cases hg : GCondition (M+1) V
    · exact (tight hg).1
    obtain ⟨t, ht⟩ := strict hg
    exact ⟨t, fun v hv => (ht v hv).le⟩

theorem rule (new : RuleStripGoal29) : RuleGoal29 := by
  intro M V K hm val pair
  by_cases few : 32 * (insertions (M+1) V).card ≤ M+1
  · exact Work4.result.2.1 M V K hm ⟨val.1, val.2.1, few⟩ pair
  exact new M V K hm val (lt_of_not_ge few) pair

theorem exactSpectrum (inv : InverseGoal29) (pairedRule : RuleGoal29) : SpectrumGoal29 := by
  intro M hm x
  constructor
  · rintro ⟨V, val, low, px⟩
    obtain ⟨K, pair⟩ := inv M V val low
    obtain ⟨y, py, _, ly⟩ := (pairedRule M V K hm val pair).2 low
    rwa [px.unique py]
  · intro lvl
    obtain ⟨V, val, low, px⟩ := (Work5.exactSpectrum M hm x).mpr lvl
    exact ⟨V, Valid29.of_valid val, low, px⟩

theorem realized_iff_at_most_one_edit (inv : InverseGoal29) (pairedRule : RuleGoal29)
    (hm : 31 ≤ M) (x : ℝ) :
    Realized29 M x ↔ ∃ V, Valid29 M V ∧ (insertions (M+1) V).card ≤ 1 ∧ Low M V ∧ Peak V x := by
  constructor
  · intro realized
    obtain ⟨V, val, edit, low, px⟩ := Work4.result.2.2 M hm x
      ((exactSpectrum inv pairedRule M hm x).mp realized)
    exact ⟨V, Valid29.of_valid val, edit, low, px⟩
  · rintro ⟨V, val, _, low, px⟩
    exact ⟨V, val, low, px⟩

end Spectrum.Work29
