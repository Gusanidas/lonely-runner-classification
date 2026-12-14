module

public import Spectrum.Certificate

@[expose] public section

namespace Spectrum.Work2
open Finset

/-- Denominators remaining after the short-window prefilter. -/
def denominators : List ℕ := [
  1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27,
  28, 30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58,
  60, 62, 63, 66, 68, 69, 70, 72, 75, 78, 80, 84, 90, 96, 102, 105, 108, 110, 114, 120,
  126, 130, 132, 138, 140, 150, 154, 156, 165, 168, 170, 174, 180, 182, 186, 190, 195, 198,
  204, 210, 222, 228, 234, 240, 246, 252, 258, 264, 270, 294, 300, 315, 330, 336, 360, 390,
  420, 462, 510, 546, 570, 630, 660, 690, 714, 780, 840, 870, 990, 1050, 1260, 2310, 2730]

def phi (q : ℕ) := (q / ∏ p ∈ q.primeFactors, p) * ∏ p ∈ q.primeFactors, (p - 1)

def passes (q : ℕ) : Bool :=
  decide (32*101*2^q.primeFactors.card + 99*(1+q%2)*(q+1) < 32*(19*phi q)) ||
    decide (q ∈ denominators)

def scanFilter (a n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => passes (a+i) && ih) n

theorem scan_spec {q a n : ℕ} (low : a ≤ q) (high : q < a+n)
    (h : scanFilter a n = true) : passes q = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (passes (a+n) && scanFilter a n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : q = a+n
    · exact he.symm ▸ h.1
    exact ih (by omega) h.2

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem mem_denominators {q : ℕ} (hq : 0 < q) (hu : q < 3800)
    (test : 32*(19*q.totient) ≤ 32*101*2^q.primeFactors.card + 99*(1+q%2)*(q+1)) :
    q ∈ denominators := by
  have h : passes q = true := by
    by_cases h : q < 1000
    · exact scan_spec (a := 1) (n := 999) hq h (by decide +kernel)
    by_cases h' : q < 2000
    · exact scan_spec (a := 1000) (n := 1000) (by omega) h' (by decide +kernel)
    by_cases h'' : q < 3000
    · exact scan_spec (a := 2000) (n := 1000) (by omega) h'' (by decide +kernel)
    exact scan_spec (a := 3000) (n := 800) (by omega) hu (by decide +kernel)
  simp only [passes, phi, ← Nat.totient_eq_div_primeFactors_mul, Bool.or_eq_true,
    decide_eq_true_eq] at h
  exact h.resolve_left test.not_gt

end Spectrum.Work2
