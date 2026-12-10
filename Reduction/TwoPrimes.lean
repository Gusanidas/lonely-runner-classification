module

public import Reduction.Large.Arith

/-! The two-prime criterion (Theorem D in `dense_bounded/two_primes.md`).
On the grid of denominator `q`, multiply the distance inequality by `q`.
The resulting integer has absolute value below one or two, which forces a
missing speed or its reflection to occur. -/

@[expose] public section

namespace Reduction

open Finset

/-- At time `j/q`, failure of strictness gives a speed whose residue has a
representative of absolute value less than `k`, provided `q < k*N`. -/
private theorem small_residue {N q k : ℕ} {V : Finset ℕ} (ns : ¬ Strict N V)
    (hq : 0 < q) (hgrid : q < k * N) (j : ℕ) :
    ∃ v ∈ V, ∃ e : ℤ, |e| < (k : ℤ) ∧ (e : ZMod q) = (v : ZMod q) * j := by
  have hN : 0 < N := by
    by_contra! h
    simp [show N = 0 by omega] at hgrid
  have bad : ¬ ∀ v ∈ V, 1 / (N : ℝ) < distance v ((j : ℝ) / q) :=
    fun good => ns ⟨_, good⟩
  push Not at bad
  obtain ⟨v, hv, hdist⟩ := bad
  let z : ℤ := round ((v : ℝ) * ((j : ℝ) / q))
  let e : ℤ := (v : ℤ) * j - z * q
  refine ⟨v, hv, e, ?_, ?_⟩
  · have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have he : (e : ℝ) = ((v : ℝ) * ((j : ℝ) / q) - z) * q := by
      dsimp [e]; push_cast; field_simp
    have scale : |(e : ℝ)| = distance v ((j : ℝ) / q) * q := by
      rw [he, abs_mul, abs_of_pos hqR]; rfl
    have hlt : (1 / (N : ℝ)) * q < k := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hNR]; exact_mod_cast hgrid
    have : |(e : ℝ)| < (k : ℝ) := by
      rw [scale]; exact (mul_le_mul_of_nonneg_right hdist hqR.le).trans_lt hlt
    exact_mod_cast this
  · simp [e]

private theorem mem_holes_iff {N h : ℕ} {V : Finset ℕ} :
    h ∈ holes N V ↔ (1 ≤ h ∧ h < N) ∧ h ∉ V := by simp [holes]

/-- Part (1), for every hole: some speed is a proper positive multiple of it. -/
theorem twice_hole_le_of_not_strict {N M h : ℕ} {V : Finset ℕ}
    (pos : ∀ v ∈ V, 0 < v) (bound : ∀ v ∈ V, v ≤ M)
    (ns : ¬ Strict N V) (hh : h ∈ holes N V) : 2 * h ≤ M := by
  obtain ⟨⟨hhpos, hhN⟩, missing⟩ := mem_holes_iff.mp hh
  obtain ⟨v, hv, e, he, heq⟩ :=
    small_residue (q := h) (k := 1) ns hhpos (by simpa using hhN) 1
  have he0 : e = 0 := by rw [abs_lt] at he; omega
  have hdvd : h ∣ v := (ZMod.natCast_eq_zero_iff v h).mp (by simpa [he0] using heq.symm)
  obtain ⟨m, hm⟩ := hdvd
  have hm2 : 2 ≤ m := by
    have hvpos := pos v hv
    have hne : v ≠ h := fun eq => missing (eq ▸ hv)
    by_contra! hsmall
    interval_cases m <;> simp_all
  calc 2 * h ≤ m * h := Nat.mul_le_mul_right _ hm2
       _ = v := by rw [hm, Nat.mul_comm]
       _ ≤ M := bound v hv

/-- If all speeds are below the prime `p < 2*N`, a missing `h < p` forces
`p-h` to be a speed. Use the grid time `j/p` with `j*h = 1` modulo `p`. -/
private theorem reflected_mem {N p h : ℕ} {V : Finset ℕ}
    (hp : p.Prime) (hpN : p < 2 * N) (pos : ∀ v ∈ V, 0 < v)
    (below : ∀ v ∈ V, v < p) (ns : ¬ Strict N V)
    (hh : 0 < h) (hhp : h < p) (missing : h ∉ V) : p - h ∈ V := by
  let : Fact p.Prime := ⟨hp⟩
  let j := ((h : ZMod p)⁻¹).val
  have hh0 : (h : ZMod p) ≠ 0 := by
    intro hz
    have := congrArg ZMod.val hz
    simp [ZMod.val_natCast_of_lt hhp, Nat.ne_of_gt hh] at this
  have hinv : (j : ZMod p) * (h : ZMod p) = 1 := by
    rw [show (j : ZMod p) = (h : ZMod p)⁻¹ from ZMod.natCast_zmod_val _]
    exact inv_mul_cancel₀ hh0
  obtain ⟨v, hv, e, he, heq⟩ := small_residue ns hp.pos hpN j
  have hmod : (v : ZMod p) = (e : ZMod p) * h := by
    rw [heq, mul_assoc, hinv, mul_one]
  rw [abs_lt] at he
  have cases : e = 0 ∨ e = 1 ∨ e = -1 := by omega
  have hvp := below v hv
  rcases cases with hz | hz | hz
  · have eq : (v : ZMod p) = 0 := by simpa [hz] using hmod
    have := congrArg ZMod.val eq
    simp [ZMod.val_natCast_of_lt hvp] at this
    exact False.elim ((pos v hv).ne' this)
  · have eq : (v : ZMod p) = (h : ZMod p) := by simpa [hz] using hmod
    have same : v = h := by
      simpa [ZMod.val_natCast_of_lt hvp, ZMod.val_natCast_of_lt hhp] using congrArg ZMod.val eq
    exact False.elim (missing (same ▸ hv))
  · have eq : (v : ZMod p) = ((p - h : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hhp.le]
      simpa [hz] using hmod
    have hlt : p - h < p := by omega
    have same : v = p - h := by
      simpa [ZMod.val_natCast_of_lt hvp, ZMod.val_natCast_of_lt hlt] using congrArg ZMod.val eq
    exact same ▸ hv

/-- Part (3). An eligible prime reflects the entire set of holes onto the
insertions. The two bounds on `p` say it exceeds all speeds and is at least
`N` plus the largest hole. -/
theorem insertions_eq_reflected_holes {N p : ℕ} {V : Finset ℕ}
    (pos : ∀ v ∈ V, 0 < v) (card : V.card = N - 1) (ns : ¬ Strict N V)
    (hp : p.Prime) (hpN : p < 2 * N) (below : ∀ v ∈ V, v < p)
    (large : ∀ h ∈ holes N V, N + h ≤ p) :
    insertions N V = (holes N V).image (fun h => p - h) := by
  symm
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨h, hh, rfl⟩ := mem_image.mp ha
    obtain ⟨⟨hhpos, hhN⟩, missing⟩ := mem_holes_iff.mp hh
    have hlarge := large h hh
    exact mem_filter.mpr ⟨reflected_mem hp hpN pos below ns hhpos (by omega) missing, by omega⟩
  · rw [card_image_of_injOn, ← card_holes V pos card]
    · intro h hh k hk heq
      have := large h hh
      have := large k hk
      change p - h = p - k at heq
      omega

/-- Part (2). The interval of eligible primes contains at most one prime. -/
theorem eligible_prime_unique {N p q : ℕ} {V : Finset ℕ}
    (pos : ∀ v ∈ V, 0 < v) (card : V.card = N - 1)
    (nonbase : V ≠ Ico 1 N) (ns : ¬ Strict N V)
    (hp : p.Prime) (hq : q.Prime) (hpN : p < 2 * N) (hqN : q < 2 * N)
    (belowP : ∀ v ∈ V, v < p) (belowQ : ∀ v ∈ V, v < q)
    (largeP : ∀ h ∈ holes N V, N + h ≤ p) (largeQ : ∀ h ∈ holes N V, N + h ≤ q) :
    p = q := by
  have ne : (holes N V).Nonempty := by
    by_contra! empty
    apply nonbase
    symm
    apply eq_of_subset_of_card_le
    · intro h hh
      by_contra missing
      have : h ∈ holes N V := mem_filter.mpr ⟨hh, missing⟩
      simp [empty] at this
    · simp [card, Nat.card_Ico]
  let m := (holes N V).min' ne
  have hm : m ∈ holes N V := min'_mem _ ne
  have largest {a b : ℕ} (largeA : ∀ h ∈ holes N V, N + h ≤ a)
      (largeB : ∀ h ∈ holes N V, N + h ≤ b)
      (same : (holes N V).image (fun h => a - h) = (holes N V).image (fun h => b - h)) :
      a ≤ b := by
    have member := mem_image_of_mem (fun h => a - h) hm
    rw [same] at member
    obtain ⟨h, hh, he⟩ := mem_image.mp member
    have hmin : m ≤ h := min'_le _ _ hh
    have := largeA m hm
    have := largeB h hh
    omega
  have same := (insertions_eq_reflected_holes pos card ns hp hpN belowP largeP).symm.trans
    (insertions_eq_reflected_holes pos card ns hq hqN belowQ largeQ)
  exact le_antisymm (largest largeP largeQ same) (largest largeQ largeP same.symm)

/-- Theorem D. Any two primes `p < q < 2*N` suffice when the smaller is at
least `N + ⌊M/2⌋`, where `M` bounds all speeds. In particular these may be
the two largest primes below `2*N`. -/
theorem strict_of_two_primes {N M p q : ℕ} {V : Finset ℕ}
    (pos : ∀ v ∈ V, 0 < v) (card : V.card = N - 1)
    (nonbase : V ≠ Ico 1 N) (bound : ∀ v ∈ V, v ≤ M)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqN : q < 2 * N)
    (reach : N + M / 2 ≤ p) : Strict N V := by
  by_contra ns
  have below : ∀ v ∈ V, v < p := by
    intro v hv
    have := bound v hv
    omega
  have large : ∀ h ∈ holes N V, N + h ≤ p := by
    intro h hh
    have := twice_hole_le_of_not_strict pos bound ns hh
    omega
  exact hpq.ne (eligible_prime_unique pos card nonbase ns hp hq (hpq.trans hqN) hqN
    below (fun v hv => (below v hv).trans hpq) large (fun h hh => (large h hh).trans hpq.le))

end Reduction
