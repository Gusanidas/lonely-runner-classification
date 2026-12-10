module

public import Reduction.Bounded
public import Reduction.Large

/-! Target of §§4–6: every hole has a small partner. The range `N ≤ 2^100` is
`small_partner_bounded` (§4); the range above is `small_partner_large` (§§5–6,
`Reduction/Large.lean`). -/

@[expose] public section

namespace Reduction

/-- With `256 r ≤ N`, a non-strict edit of the baseline has a small partner at every
hole. -/
theorem small_partner {N : ℕ} (V : Finset ℕ)
    (pos : ∀ v ∈ V, 0 < v) (card : V.card = N - 1)
    (few : 256 * (insertions N V).card ≤ N)
    (ns : ¬ Strict N V) {d : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V) :
    ∃ k, 2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V := by
  rcases le_or_gt N (2 ^ 100) with h | h
  · exact small_partner_bounded V pos card few h ns hd hdN hole
  · exact small_partner_large V pos card few h ns hd hdN hole

end Reduction
