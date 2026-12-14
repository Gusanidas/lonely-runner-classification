module

public import Reduction.Disc.Defs

@[expose] public section

/-! Exact, small interval discrepancies for the third-period proof.
The coefficient h below is in units of 1/10000. The scan checks
q/64 < h φ(q)/10000 - (hi-lo)/(2q). -/
namespace Reduction.Third
open Disc

def test (q h : Nat) : Bool :=
  let phi := unitCount q q
  match discScan q phi q with
  | ⟨_, lo, hi⟩ => Nat.blt (10000 * q * q + 320000 * (hi - lo)) (64 * h * phi * q)

def scan (start step h n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i ih => test (start + step * i) h && ih) n

set_option maxHeartbeats 0 in
theorem data : scan 43 1 1250 33 = true ∧ scan 76 1 970 10 = true ∧
    scan 87 2 643 102 = true := by
  decide +kernel

end Reduction.Third
