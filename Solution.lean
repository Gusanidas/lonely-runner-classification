module

public import Spectrum.Task29.Complete
public import Reduction.TwoPrimes

namespace Reduction

/-- Version 2 of the registered classification, at the one-in-29 edit allowance. -/
public theorem classification {N : ℕ} (hN : 1 < N) (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 29 * (insertions N V).card ≤ N) :
    (TightSet N V ↔ GCondition N V) ∧ (¬ GCondition N V → Strict N V) :=
  ⟨(Spectrum.Work29.classification29 N hN V pos card few).1,
    (Spectrum.Work29.classification29 N hN V pos card few).2.1⟩

end Reduction
