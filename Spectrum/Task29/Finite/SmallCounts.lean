module

public import Spectrum.Task29.Assembly
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace Spectrum.Work29.Finite
open Reduction Finset

private theorem phase_band {v : ℕ} {t α : ℝ} (n : ℤ)
    (lo : (n : ℝ) + α ≤ v*t) (hi : (v : ℝ)*t ≤ (n : ℝ) + 1 - α) :
    α ≤ distance v t := by
  unfold distance
  set z := round ((v : ℝ)*t)
  rcases le_or_gt z n with h | h
  · have h' : (z : ℝ) ≤ n := by exact_mod_cast h
    exact le_trans (by linarith : α ≤ (v : ℝ)*t - z) (le_abs_self _)
  · have h' : (n : ℝ)+1 ≤ z := by exact_mod_cast (show n+1 ≤ z by omega)
    exact le_trans (by linarith : α ≤ -((v : ℝ)*t - z)) (neg_le_abs _)

private theorem bad_interval {M w : ℕ} {l r : ℝ} (hm : 2 ≤ M) (hw : 0 < w) (lr : l ≤ r)
    (bad : ∀ t ∈ Set.Icc l r, distance w t < 1/(M : ℝ)) :
    ∃ z : ℤ, (w : ℝ)*r - 1/M < z ∧ (z : ℝ) < w*l + 1/M := by
  let z := round ((w : ℝ)*l)
  have hwl : 0 < (w : ℝ) := by exact_mod_cast hw
  have b := bad l ⟨le_rfl, lr⟩
  change |(w : ℝ)*l - z| < 1/(M : ℝ) at b
  obtain ⟨lo, hi⟩ := abs_lt.mp b
  refine ⟨z, ?_, by linarith⟩
  by_contra! h
  let t : ℝ := ((z : ℝ) + 1/M)/w
  have eq : (w : ℝ)*t = z + 1/M := by dsimp [t]; field_simp
  have ht : t ∈ Set.Icc l r := by
    constructor <;> apply le_of_mul_le_mul_left _ hwl <;> rw [eq] <;> linarith
  have one : (1 : ℝ)/M ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hm
  exact (bad t ht).not_ge (phase_band z (by rw [eq]) (by rw [eq]; linarith))

structure Arc where
  l : ℚ
  r : ℚ

def Arc.safe (M q : ℕ) (A : Arc) : Bool :=
  (List.range (M+1)).all fun v => decide (v = 0 ∨ v = q) ||
    let n := ⌊(v : ℚ)*A.l⌋
    decide ((n : ℚ)+1/M ≤ v*A.l ∧ (v : ℚ)*A.r ≤ n+1-1/M)

def Arc.resists (M w : ℕ) (A : Arc) : Bool :=
  decide ((w : ℚ)*A.l + 1/M ≤ ⌊(w : ℚ)*A.r - 1/M⌋ + 1)

structure SmallRow where
  longest : Arc
  other : List Arc

def checkRow (M q : ℕ) (row : SmallRow) : Bool :=
  let A := row.longest
  let arcs := A :: row.other
  decide (A.l < A.r) && arcs.all (fun B => decide (B.l ≤ B.r) && B.safe M q) &&
    (List.range (⌊(2 : ℚ)/(M*(A.r-A.l))⌋₊+1)).all fun w =>
      decide (w ≤ M ∨ (M = 29 ∧ q = 28 ∧ w = 56)) || arcs.any (Arc.resists M w)

private theorem safe_spec {M q v : ℕ} {A : Arc} (safe : A.safe M q = true)
    (hv : 0 < v) (hm : v ≤ M) (ne : v ≠ q) {t : ℝ} (ht : t ∈ Set.Icc (A.l : ℝ) (A.r : ℝ)) :
    1/(M : ℝ) ≤ distance v t := by
  have test := List.all_eq_true.mp safe v (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at test
  obtain ⟨lo,hi⟩ := test.resolve_left (by omega)
  apply phase_band ⌊(v : ℚ)*A.l⌋
  · have castLo := (Rat.cast_le (K := ℝ)).mpr lo
    push_cast at castLo
    exact castLo.trans (mul_le_mul_of_nonneg_left ht.1 (by positivity))
  · have castHi := (Rat.cast_le (K := ℝ)).mpr hi
    push_cast at castHi
    exact (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans castHi

private theorem blocked_arc {M q w : ℕ} {A : Arc} (hm : 2 ≤ M) (hw : M < w)
    (lr : A.l ≤ A.r) (safe : A.safe M q = true)
    (low : Low M (insert w ((Ico 1 (M+1)).erase q))) :
    ∃ z : ℤ, (w : ℚ)*A.r - 1/M < z ∧ (z : ℚ) < w*A.l + 1/M := by
  have blocked (t : ℝ) (ht : t ∈ Set.Icc (A.l : ℝ) (A.r : ℝ)) :
      distance w t < 1/(M : ℝ) := by
    by_contra! good
    apply low
    refine ⟨t, ?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact good
    obtain ⟨ne, hv⟩ := mem_erase.mp hv
    obtain ⟨vlo,vhi⟩ := mem_Ico.mp hv
    exact safe_spec safe (by omega) (by omega) ne ht
  obtain ⟨z,lo,hi⟩ := bad_interval hm (by omega : 0 < w) ((Rat.cast_le (K := ℝ)).mpr lr) blocked
  refine ⟨z,(Rat.cast_lt (K := ℝ)).mp ?_,(Rat.cast_lt (K := ℝ)).mp ?_⟩
  · push_cast; exact lo
  · push_cast; exact hi

theorem row_spec {M q w : ℕ} {row : SmallRow} (hm : 2 ≤ M) (hw : M < w)
    (ok : checkRow M q row = true)
    (low : Low M (insert w ((Ico 1 (M+1)).erase q))) :
    M = 29 ∧ q = 28 ∧ w = 56 := by
  let A := row.longest
  let arcs := A :: row.other
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at ok
  have safe (B : Arc) (hB : B ∈ arcs) : B.l ≤ B.r ∧ B.safe M q = true := by
    have ht := List.all_eq_true.mp ok.1.2 B hB
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using ht
  have apos : 0 < A.r-A.l := sub_pos.mpr ok.1.1
  have hA := safe A List.mem_cons_self
  obtain ⟨z,lo,hi⟩ := blocked_arc hm hw hA.1 hA.2 low
  have thresh : (w : ℚ) ≤ 2/(M*(A.r-A.l)) := by
    rw [le_div_iff₀ (by positivity)]
    have hM : (0 : ℚ) < M := by positivity
    have hh : (w : ℚ)*(A.r-A.l) < 2/M := by
      rw [mul_sub, show (2:ℚ)/M = 1/M + 1/M by ring]
      linarith only [lo,hi]
    have h := (lt_div_iff₀ hM).mp hh
    nlinarith only [h]
  have wf := Nat.le_floor thresh
  have test := List.all_eq_true.mp ok.2 w (List.mem_range.mpr (Nat.lt_succ_of_le wf))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at test
  rcases test with (bad | exc) | someArc
  · omega
  · exact exc
  · obtain ⟨B,hB,good⟩ := List.any_eq_true.mp someArc
    have h := safe B hB
    obtain ⟨n,hl,hr⟩ := blocked_arc hm hw h.1 h.2 low
    have floor : ⌊(w : ℚ)*B.r-1/M⌋ < n := Int.floor_lt.mpr hl
    have comp : (↑⌊(w : ℚ)*B.r-1/M⌋ : ℚ)+1 ≤ n := by
      exact_mod_cast (show ⌊(w : ℚ)*B.r-1/M⌋+1 ≤ n by omega)
    have hg := of_decide_eq_true (p := (w : ℚ)*B.l + 1/M ≤ ⌊(w : ℚ)*B.r - 1/M⌋ + 1) good
    exact False.elim (hr.not_ge (le_trans hg comp))

/-- With one edit a non-top hole determines the retained speeds. -/
theorem one_edit_shape {M a : ℕ} {V : Speeds} (h : Input29 M V) (sm : M < 31)
    (ha : Hole M V a) :
    ∃ w, M < w ∧ w ∈ V ∧ V = insert w ((Ico 1 (M+1)).erase (M-a)) := by
  have card := h.valid.2.2
  have edit := h.edited
  have one : (insertions (M+1) V).card = 1 := by omega
  obtain ⟨w, hw⟩ := card_eq_one.mp one
  have wmem : w ∈ insertions (M+1) V := by simp [hw]
  obtain ⟨vMem,wlarge⟩ := mem_filter.mp wmem
  refine ⟨w, by omega, vMem, eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hv
    by_cases lg : M+1 ≤ v
    · have he : v ∈ insertions (M+1) V := mem_filter.mpr ⟨hv,lg⟩
      rw [hw,mem_singleton] at he
      exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun eq => ha.2.2 (eq ▸ hv),mem_Ico.mpr ⟨h.valid.1 v hv,by omega⟩⟩)
  · have qmem : M-a ∈ Ico 1 (M+1) := mem_Ico.mpr ⟨by have := ha.2.1; omega, by omega⟩
    rw [card_insert_of_notMem (by
      intro hw'
      have := (mem_Ico.mp (mem_erase.mp hw').2).2
      omega),card_erase_of_mem qmem,Nat.card_Ico,h.valid.2.1]
    omega

end Spectrum.Work29.Finite
