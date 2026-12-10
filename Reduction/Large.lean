module

public import Reduction.Large.Sparse
public import Reduction.Large.Dense

/-! §§5–6: `small_partner` for `N > 2^100`.

Write `r` for the number of insertions and `s = log₂ N`.

* `r ≤ N / (100 (1 + s))` (`small_partner_sparse`): the test of §4 still works,
  because `A(q) ≤ 1 + s` for every `q < N`.
* `r > N / (100 (1 + s))` (`dense_false`): no non-strict set exists at all.

The files in `Reduction/Large/` follow the paper except that the finite products
in (5) stop at `100` instead of `1024`, and the expansion over squarefree
divisors is replaced by an induction on the set of primes (`Sieve.lean`). -/

@[expose] public section

namespace Reduction

/-- §§5–6: every hole has a small partner when `256 r ≤ N` and `N > 2^100`. -/
theorem small_partner_large {N : ℕ} (V : Finset ℕ)
    (pos : ∀ v ∈ V, 0 < v) (card : V.card = N - 1)
    (few : 256 * (insertions N V).card ≤ N) (hN : 2 ^ 100 < N)
    (ns : ¬ Strict N V) {d : ℕ} (hd : 0 < d) (hdN : d < N) (hole : N - d ∉ V) :
    ∃ k, 2 ≤ k ∧ 2 * k * d < N ∧ k * (N - d) ∈ V := by
  rcases le_or_gt (100 * (Nat.log 2 N + 1) * (insertions N V).card) N with h | h
  · have hr : 0 < (insertions N V).card := by
      rw [← card_holes V pos card]
      refine Finset.card_pos.mpr ⟨N - d, ?_⟩
      unfold holes
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hole⟩
    exact small_partner_sparse V pos hN hr h ns hd hdN hole
  · exact (dense_false V pos card few hN ns h).elim

end Reduction
