module

public import Spectrum.Task29.Sieve.Euler

@[expose] public section

namespace Spectrum.Work29.Sieve
open Finset

def update (n m : ℕ) := (n*m+scale-1)/scale

def scaledProduct (k : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map (rounded k)).foldl update scale

def finiteEulerTest (ps : List ℕ) (k cap : ℕ) : Bool :=
  decide ((1024+4*k)*scaledProduct k ps ≤ 1024*cap)

private theorem update_up (n m : ℕ) : n*m ≤ update n m*scale := by
  have h := Nat.div_add_mod (n*m+scale-1) scale
  have lt := Nat.mod_lt (n*m+scale-1) (show 0 < scale by decide)
  rw [mul_comm] at h
  unfold update
  omega

private theorem fold_up (base : ℕ) (step : ℕ → ℕ → ℕ)
    (step_up : ∀ n m, n*m ≤ step n m*base) (l : List ℕ) (n : ℕ) :
    n*l.prod ≤ l.foldl step n * base^l.length := by
  induction l generalizing n with
  | nil => simp
  | cons m t ih =>
    change n*(m*t.prod) ≤ t.foldl step (step n m) * base^(t.length+1)
    calc
      n*(m*t.prod) = n*m*t.prod := (Nat.mul_assoc _ _ _).symm
      _ ≤ (step n m*base)*t.prod := Nat.mul_le_mul_right _ (step_up n m)
      _ = (step n m*t.prod)*base := Nat.mul_right_comm _ _ _
      _ ≤ t.foldl step (step n m)*base^t.length*base :=
        Nat.mul_le_mul_right _ (ih _)
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

/-- Rounding after each multiplication keeps the reflected computation
in fixed-point integers. The verified test bounds the exact product. -/
theorem finite_euler_sound (ps : List ℕ) (nodup : ps.Nodup)
    (eq : (⟨ps,nodup⟩ : Finset ℕ) = shortPrimes) (k cap : ℕ)
    (pass : finiteEulerTest ps k cap = true) : eulerTest k cap = true := by
  simp only [eulerTest,eulerCheckOn,← eq,decide_eq_true_eq]
  change (1024+4*k)*scale*((ps.map (rounded k)).prod) ≤ 1024*cap*scale^ps.length
  have upper := fold_up scale update update_up (ps.map (rounded k)) scale
  rw [List.length_map] at upper
  simp only [finiteEulerTest, decide_eq_true_eq] at pass
  calc
    _ = (1024+4*k)*(scale*(ps.map (rounded k)).prod) := Nat.mul_assoc _ _ _
    _ ≤ (1024+4*k)*(scaledProduct k ps * scale^ps.length) := Nat.mul_le_mul_left _ upper
    _ = ((1024+4*k)*scaledProduct k ps) * scale^ps.length := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ pass

end Spectrum.Work29.Sieve
