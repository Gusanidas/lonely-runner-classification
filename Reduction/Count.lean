module

public import Reduction.Basic

/-! How many centers `p < q` solve `q ∣ p w + m`. -/

@[expose] public section

namespace Reduction

/-- At most `gcd q w` distinct residues `p < q` satisfy `q ∣ p * w + m`. -/
theorem card_centers_le {ι : Type*} {q w m : ℕ} (hq : 0 < q)
    (S : Finset ι) (c : ι → ℕ) (hc : ∀ i ∈ S, c i < q) (inj : Set.InjOn c S)
    [DecidablePred fun i => q ∣ c i * w + m] :
    (S.filter (fun i => q ∣ c i * w + m)).card ≤ Nat.gcd q w := by
  have hg : 0 < Nat.gcd q w := Nat.gcd_pos_of_pos_left w hq
  have hq' : 0 < q / Nat.gcd q w := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q w)) hg
  have hqq : Nat.gcd q w * (q / Nat.gcd q w) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q w)
  rw [← Finset.card_range (Nat.gcd q w)]
  apply Finset.card_le_card_of_injOn (fun i => c i / (q / Nat.gcd q w))
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).1
    rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul hq', hqq]
    exact hc i hi'
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    have h1 : c i * w + m ≡ c j * w + m [MOD q] :=
      ((Nat.modEq_zero_iff_dvd).mpr hi.2).trans ((Nat.modEq_zero_iff_dvd).mpr hj.2).symm
    have h2 : c i * w ≡ c j * w [MOD q] := Nat.ModEq.add_right_cancel' m h1
    have h3 : c i ≡ c j [MOD q / Nat.gcd q w] := Nat.ModEq.cancel_right_div_gcd hq h2
    have h4 : c i = c j := by
      rw [← Nat.div_add_mod (c i) (q / Nat.gcd q w), ← Nat.div_add_mod (c j) (q / Nat.gcd q w)]
      have h5 : c i / (q / Nat.gcd q w) = c j / (q / Nat.gcd q w) := hij
      rw [h5, h3]
    exact inj hi.1 hj.1 h4

end Reduction
