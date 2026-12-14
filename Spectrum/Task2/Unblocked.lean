module

public import Spectrum.Primes

@[expose] public section

namespace Spectrum.Work2.Small

/-- A prime cannot give an integral phase strictly inside the forbidden arc. -/
theorem integral {a e ℓ p : ℕ} (prime : p.Prime) (ha : a < p) (he : 0 < e)
    (hne : e ≠ a) (hl : 0 < ℓ) (con : ℓ*a ≡ ℓ*e [MOD p]) : p ≤ ℓ*e := by
  by_contra! h
  have le := Nat.le_mul_of_pos_right ℓ he
  have el := Nat.le_mul_of_pos_left e hl
  have cop := prime.coprime_iff_not_dvd.mpr (fun hd => (Nat.le_of_dvd hl hd).not_gt
    (le.trans_lt h))
  exact hne ((con.cancel_left_of_coprime cop).eq_of_lt_of_lt ha (el.trans_lt h)).symm

/-- In the double case the only possible positive multiple is p itself. -/
theorem double {M a e p : ℕ} (he : 100*e < 44*M) (ha : a < p) (ham : a < M)
    (gap : 100*p ≤ 100*a + 12*M) (con : M-a + 2*a ≡ 2*e [MOD p]) :
    2*e + p ≤ M := by
  by_contra! h
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (by omega : 2*e ≤ M-a + 2*a)).mp con.symm
  have : 2 ≤ t := by
    by_contra! h'
    interval_cases t <;> simp at ht <;> omega
  have := Nat.mul_le_mul_left p this
  omega

/-- Earlier rows with ℓ ≥ 3 have at least three units of slack. -/
theorem quick {M a p : ℕ} (prime : p.Prime) (ha : a < p) (ham : a < M)
    (half : 2*p ≤ M+6) (_later : 56*M ≤ 300*a ∨ 100*p ≤ 44*M)
    (gap : 100*p ≤ 100*a + 12*M) : Unblocked M a p 1 := by
  intro e ℓ he _ hne hb before
  have hl : 2 ≤ ℓ := by rcases hb with h | h <;> omega
  refine ⟨integral prime ha he hne (by omega), ?_⟩
  rcases hb with ⟨rfl, hb⟩ | ⟨hl', hb⟩
  · exact double hb ha ham gap
  intro _
  rw [Nat.mul_assoc] at hb
  by_cases h : e < a
  · specialize before h
    rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_one] at before
    omega
  have := Nat.mul_le_mul hl' (le_of_not_gt h)
  omega

/-- For exceptional units use the complete bounded row test. -/
def allPos (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1) && allPos f n

theorem allPos_spec {f : ℕ → Bool} {n i : ℕ} (h : allPos f n = true)
    (lo : 0 < i) (hi : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allPos, Bool.and_eq_true] at h
    rcases hi.eq_or_lt with rfl | lt
    · exact h.1
    exact ih h.2 (by omega)

def direct (M a F first : ℕ) : Bool :=
  allPos (fun e => decide (e < first ∨ e = a) ||
    allPos (fun l => decide (l < 2 ∨ (if l = 2 then 44*M ≤ 100*e else 56*M ≤ 100*l*e) ∨
      (e < a ∧ M < 2*l*(e+1)) ∨
      ((F ≤ l*e ∨ (l*a)%F ≠ (l*e)%F) ∧ (l*e+F ≤ M ∨ (M-a+l*a)%F ≠ (l*e)%F))))
      (M/e)) (44*M/100)

theorem direct_spec {M a F first : ℕ} (pos : 1 ≤ first)
    (h : direct M a F first = true) : Unblocked M a F first := by
  intro e l he _ ne hb early
  have ep : 0 < e := by omega
  have hl : 2 ≤ l := by rcases hb with hb | hb <;> omega
  have ee := Nat.mul_le_mul_right e hl
  have bounds : 100*e ≤ 44*M ∧ l*e ≤ M := by
    rcases hb with ⟨rfl, h⟩ | ⟨_, h⟩
    · omega
    rw [Nat.mul_assoc] at h
    omega
  unfold direct at h
  have row := allPos_spec h ep ((Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr (by omega))
  rw [Bool.or_eq_true, decide_eq_true_eq] at row
  have test := allPos_spec (row.resolve_left (by omega)) (by omega : 0 < l)
    ((Nat.le_div_iff_mul_le ep).mpr bounds.2)
  rw [decide_eq_true_eq] at test
  rcases test with h | h | h | h
  · omega
  · split at h <;> rcases hb with hb | hb <;> omega
  · exact False.elim (h.2.not_ge (early h.1))
  exact ⟨fun con => h.1.resolve_right (not_not.mpr con),
    fun con => h.2.resolve_right (not_not.mpr con)⟩

end Spectrum.Work2.Small
