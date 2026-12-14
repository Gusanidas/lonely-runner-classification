module

public import Spectrum.Certificate

@[expose] public section

namespace Spectrum.Work29.Finite
open Finset

/-- Denominators remaining after the short-window prefilter. -/
def denominators : List ℕ := [
  1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
  17, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 35, 36, 38,
  39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 55, 56, 57, 58, 60,
  62, 63, 66, 68, 69, 70, 72, 75, 78, 80, 84, 90, 96, 102, 105, 108,
  110, 114, 120, 126, 130, 132, 138, 140, 150, 154, 156, 165, 168, 170, 174, 180,
  182, 186, 190, 195, 198, 204, 210, 220, 222, 228, 231, 234, 240, 246, 252, 255,
  258, 264, 270, 276, 282, 285, 294, 300, 306, 312, 315, 330, 336, 360, 378, 390,
  420, 450, 462, 480, 510, 546, 570, 630, 660, 690, 714, 780, 798, 840, 870, 924,
  930, 990, 1020, 1050, 1140, 1155, 1170, 1260, 1320, 1470, 1680, 2310, 2730, 3570, 3990, 4620]

def phi (q : ℕ) := (q / ∏ p ∈ q.primeFactors, p) * ∏ p ∈ q.primeFactors, (p - 1)

def passes (q : ℕ) : Bool :=
  decide (29*101*2^q.primeFactors.card + 99*(1+q%2)*(q+1) < 29*(19*phi q)) ||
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

theorem mem_denominators {q : ℕ} (hq : 0 < q) (hu : q < 6200)
    (test : 29*(19*q.totient) ≤ 29*101*2^q.primeFactors.card + 99*(1+q%2)*(q+1)) :
    q ∈ denominators := by
  have h : passes q = true := by
    by_cases block : q < 241
    · exact scan_spec (a := 1) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 481
    · exact scan_spec (a := 241) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 721
    · exact scan_spec (a := 481) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 961
    · exact scan_spec (a := 721) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 1201
    · exact scan_spec (a := 961) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 1441
    · exact scan_spec (a := 1201) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 1681
    · exact scan_spec (a := 1441) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 1921
    · exact scan_spec (a := 1681) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 2161
    · exact scan_spec (a := 1921) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 2401
    · exact scan_spec (a := 2161) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 2641
    · exact scan_spec (a := 2401) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 2881
    · exact scan_spec (a := 2641) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 3121
    · exact scan_spec (a := 2881) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 3361
    · exact scan_spec (a := 3121) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 3601
    · exact scan_spec (a := 3361) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 3841
    · exact scan_spec (a := 3601) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 4081
    · exact scan_spec (a := 3841) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 4321
    · exact scan_spec (a := 4081) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 4561
    · exact scan_spec (a := 4321) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 4801
    · exact scan_spec (a := 4561) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 5041
    · exact scan_spec (a := 4801) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 5281
    · exact scan_spec (a := 5041) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 5521
    · exact scan_spec (a := 5281) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 5761
    · exact scan_spec (a := 5521) (n := 240) (by omega) block (by decide +kernel)
    by_cases block : q < 6001
    · exact scan_spec (a := 5761) (n := 240) (by omega) block (by decide +kernel)
    exact scan_spec (a := 6001) (n := 199) (by omega) hu (by decide +kernel)
  simp only [passes, phi, ← Nat.totient_eq_div_primeFactors_mul, Bool.or_eq_true,
    decide_eq_true_eq] at h
  exact h.resolve_left test.not_gt

end Spectrum.Work29.Finite
