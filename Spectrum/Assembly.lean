module

public import Spectrum.Contracts
public import Spectrum.Bridge

@[expose] public section

/-! Connect the four assignments without postulating their conclusions.
Classification uses only the first part of task 3. -/
namespace Spectrum
open Reduction

variable {M : ℕ} {V : Speeds}

theorem insertions_mono (M : ℕ) (V : Speeds) :
    (insertions (M+1) V).card ≤ (insertions M V).card := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨mem,le⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨mem, Nat.le_of_succ_le le⟩

theorem denseImpossible (dense : DenseGoal) (h : Input M V) (big : cutoff ≤ M)
    (many : M < 128 * (insertions M V).card) : False := by
  obtain ⟨β,T,A,hh⟩ := dense M V h big many
  exact eliminate128 (Nat.cast_pos.mpr (by have := h.size; omega)) hh

theorem boundedPairs (one : Task1) (two : Task2) (three : ClassificationStep)
    (h : Input M V) (sm : M < cutoff) : ∃ K, Paired M V K := by
  apply three.2 two.2 M V h sm
  intro a ha
  exact one two.1 M V h a ha (Or.inl (lt_of_le_of_lt (Nat.sub_le _ _) sm))

theorem shifted_sparse (middle : MiddleGoal) (h : Input M V) (big : cutoff ≤ M)
    (few : 128 * (insertions M V).card ≤ M) : Shifted M V := by
  intro a ha
  obtain ⟨ha,ham,hole⟩ := ha
  rcases le_or_gt M (2^100) with hN | hN
  · have hq : M-a < 2^100 := by omega
    exact Third.partner_core V h.valid.1 few (by unfold cutoff at big; omega) h.notStrict
      ha ham hole (lt_eight_mul_totient (by omega) hq).le (fun _ h86 => Third.boundedPass h86 hq)
  by_cases sp : 100 * (Nat.log 2 M + 1) * (insertions M V).card ≤ M
  · exact small_partner_sparse V h.valid.1 hN (h.edited.trans_le (insertions_mono M V))
      sp h.notStrict ha ham hole
  exact (middle M V h hN few (lt_of_not_ge sp)).elim

theorem inverse32 (one : Task1) (two : Task2) (three : Task3) (dy : DyadicGoal) :
    InverseGoal := by
  intro M V h
  rcases lt_or_ge M cutoff with sm | big
  · exact boundedPairs one two three.1 h sm
  rcases le_or_gt (128 * (insertions M V).card) M with few | many
  · exact three.2.2 dy M V h big (shifted_sparse three.2.1 h big few)
  exact (denseImpossible (three.1.1 (one two.1)) h big many).elim

theorem classification32 (one : Task1) (two : Task2) (three : ClassificationStep) :
    ClassificationGoal := by
  intro N hN V pos card few
  cases N with
  | zero => omega
  | succ M =>
    have imp : ¬ Strict (M+1) V → GCondition (M+1) V := by
      intro ns
      rcases le_or_gt (128 * (insertions (M+1) V).card) (M+1) with old | more
      · exact Third.gCondition128 V pos card old ns
      have val : Valid M V := ⟨pos,card,few⟩
      have edited : 0 < (insertions (M+1) V).card := by omega
      have m : 0 < M := by omega
      have low : Low M V := by
        rintro ⟨t, ht⟩
        apply ns
        refine ⟨t,fun v hv => lt_of_lt_of_le ?_ (ht v hv)⟩
        exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
      have h : Input M V := ⟨val,edited,low⟩
      rcases lt_or_ge M cutoff with sm | big
      · obtain ⟨K,p⟩ := boundedPairs one two three h sm
        exact p.gcd_of_not_strict (by have := h.size; omega) ns
      have many : M < 128 * (insertions M V).card := by
        have := insertions_mono M V
        omega
      exact (denseImpossible (three.1 (one two.1)) h big many).elim
    have tight := tightSet_of_gCondition hN V card
    have strict : ¬ GCondition (M+1) V → Strict (M+1) V :=
      fun ng => Classical.byContradiction fun ns => ng (imp ns)
    refine ⟨⟨fun t => imp t.2,tight⟩, strict, ?_⟩
    by_cases hg : GCondition (M+1) V
    · exact (tight hg).1
    obtain ⟨t,ht⟩ := strict hg
    exact ⟨t,fun v hv => (ht v hv).le⟩

theorem density32 (one : Task1) (two : Task2) (three : ClassificationStep) :
    AdmissibleDensity (1/32) ∧ ∀ c, AdmissibleDensity c → c < 1/8 := by
  refine ⟨?_, density_bounds.2⟩
  intro N hN V pos card few
  have lim : (32 : ℝ) * ((insertions N V).card : ℝ) ≤ N := by linarith
  have cls := classification32 one two three N hN V pos card (by exact_mod_cast lim)
  exact ⟨cls.1, cls.2.1⟩

theorem spectrum32 (one : Task1) (two : Task2) (three : Task3) (four : Task4) :
    SpectrumGoal := by
  intro M hM x
  constructor
  · rintro ⟨V,val,lo,px⟩
    have pair : ∃ K, Paired M V K := by
      rcases Nat.eq_zero_or_pos (insertions (M+1) V).card with none | edit
      · exact ⟨_, baseline val none⟩
      exact inverse32 one two three four.1 M V ⟨val,edit,lo⟩
    obtain ⟨K,p⟩ := pair
    obtain ⟨y,py,_,ly⟩ := (four.2.1 M V K hM val p).2 lo
    rw [px.unique py]
    exact ly
  intro lvl
  obtain ⟨V,val,_,lo,px⟩ := four.2.2 M hM x lvl
  exact ⟨V,val,lo,px⟩

end Spectrum
