module

public import Spectrum.Task2.Data

@[expose] public section
namespace Spectrum.Work2

def basicTest (p : Profile) : Bool :=
  decide (0 ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ 5 ∧ (p.hi ≤ 11/14 ∨ 11/14 ≤ p.lo)) &&
  p.boxes.all (fun b => decide (100000 ≤ b.l ∧ b.l < b.h ∧ b.h ≤ 187000 ∧
    0 < b.c ∧ b.c ≤ b.d ∧ 0 < b.w ∧
    let z := max p.lo (14/61)
    coord b.h * (z + b.width) ≤ (if p.lo < 11/14 then 3 else 2) * z)) &&
  decide (19/100 < p.mass ∧ p.total ≤ 101/100 ∧
    p.cost * (1+p.hi) ≤ 26/5 * p.mass ∧ (p.lo < 3 → p.total ≤ p.cost))

def edgeTest (p : Profile) : Bool :=
  p.boxes.all fun b => decide (80/39 * coord b.l * p.envelope b.l ≤ 1001/1000 ∧
    80/39 * coord b.h * p.envelope b.h ≤ 1001/1000)

/-- The geometric and mass requirements in Checked, including the large-gcd bound. -/
def Geometry (p : Profile) : Prop :=
  0 ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ 5 ∧ (p.hi ≤ 11/14 ∨ 11/14 ≤ p.lo) ∧
  (∀ b ∈ p.boxes, Fits p b) ∧ 19/100 < p.mass ∧ p.total ≤ 101/100 ∧
  p.cost * (1+p.hi) ≤ 26/5 * p.mass ∧
  (p.lo < 3 → p.total ≤ p.cost) ∧
  (∀ s ∈ p.edges, 80/39 * coord s * p.envelope s ≤ 1001/1000)

theorem geometry_of_tests {p : Profile} (h : basicTest p = true) (e : edgeTest p = true) :
    Geometry p := by
  simp only [basicTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  simp only [edgeTest, List.all_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨lo, mid, hi, split⟩, boxes⟩, mass, total, cap, one⟩ := h
  refine ⟨lo, mid, hi, split, boxes, mass, total, cap, one, ?_⟩
  intro s hs
  simp only [Profile.edges, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  obtain ⟨b,hb,rfl|rfl⟩ := hs
  · exact (e b hb).1
  exact (e b hb).2

/-- Every join of the half-open intervals must agree exactly. -/
def partitionTest : ℚ → List Profile → Bool
  | x, [] => decide (x = 5)
  | x, p :: ps => decide (x = p.lo) && partitionTest p.hi ps

theorem partition_spec {x z : ℚ} {ps : List Profile}
    (h : partitionTest x ps = true) (low : x ≤ z) (high : z < 5) :
    ∃ p ∈ ps, p.covers z := by
  induction ps generalizing x with
  | nil =>
    simp only [partitionTest, decide_eq_true_eq] at h
    exact False.elim (high.not_ge (h ▸ low))
  | cons p ps ih =>
    simp only [partitionTest, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases lt : z < p.hi
    · exact ⟨p, List.mem_cons_self, h.1 ▸ low, lt⟩
    obtain ⟨q,hq,c⟩ := ih h.2 (le_of_not_gt lt)
    exact ⟨q,List.mem_cons_of_mem _ hq,c⟩

theorem coverage (z : ℚ) (lo : 0 ≤ z) (hi : z < 5) :
    ∃ p ∈ profiles, p.covers z :=
  partition_spec (by decide +kernel) lo hi

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem geometry : ∀ p ∈ profiles, Geometry p := by
  have h : profiles.all (fun p => basicTest p && edgeTest p) = true := by decide +kernel
  intro p hp
  have tests := List.all_eq_true.mp h p hp
  rw [Bool.and_eq_true] at tests
  exact geometry_of_tests tests.1 tests.2

def FrequencyChecks (p : Profile) : Prop :=
  ∀ g : ℕ, 1 ≤ g → g ≤ 40 → (g ≠ 1 ∨ 3 ≤ p.lo) →
    p.area g ≤ p.cost ∨ ∃ Y, Breakpoints p g Y

theorem checked_of_geometry {p : Profile} (h : Geometry p) (g : FrequencyChecks p) :
    Checked p := by
  obtain ⟨a,b,c,d,e,f,i,j,k,l⟩ := h
  exact ⟨a,b,c,d,e,f,i,j,k,l,g⟩

theorem certificate_of_checks (frequency : ∀ p ∈ profiles, FrequencyChecks p)
    (short : ShortChecks profiles) : CertificateGoal :=
  ⟨profiles, fun p hp => checked_of_geometry (geometry p hp) (frequency p hp), coverage, short⟩

end Spectrum.Work2
