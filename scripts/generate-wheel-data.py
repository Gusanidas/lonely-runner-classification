#!/usr/bin/env python3
"""Print the Lean certificate for the modulus-30030 wheel in short blocks."""
from math import gcd

MODULUS = 30030
TOTIENT = 5760
LOWER_ERROR = 106530
UPPER_ERROR = 100770
BLOCK_SIZE = 250

HEADER = '''module

public import Spectrum.Task2.WindowCount

/-! The wheel scan is split into short kernel checks. Each endpoint is proved
from the preceding endpoint and the check on that block. -/
namespace Spectrum.Work29.Sieve
open Work2.Window

private def bounds : Bounds := ⟨30030, 5760, 106530, 100770⟩

private def advance (b : Bounds) (i : ℕ) : ℕ × Bool → ℕ × Bool
  | (c, ok) => (step b.q i c, ok && Nat.ble (i*b.tot) (b.q*c+b.neg) &&
      Nat.ble (b.q*c) (i*b.tot+b.pos))

private def scanBlock (b : Bounds) (start : ℕ) (seed : ℕ × Bool) (length : ℕ) : ℕ × Bool :=
  Nat.rec seed (fun i result => advance b (start+i) result) length

private theorem scanBlock_eq (b : Bounds) (start n : ℕ) :
    scan b (start+n) = scanBlock b start (scan b start) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advance b (start+n) (scan b (start+n)) =
      advance b (start+n) (scanBlock b start (scan b start) n)
    rw [ih]

private theorem link {b : Bounds} {start length stop before after : ℕ}
    (prior : scan b start = (before, true)) (end_eq : start+length = stop)
    (block : scanBlock b start (before, true) length = (after, true)) :
    scan b stop = (after, true) := by
  rw [← end_eq, scanBlock_eq, prior, block]

private theorem valid_of_scan {b : Bounds}
    (h : scan b b.q = (b.tot, true)) : valid b = true := by
  unfold valid
  rw [h]
  simp

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem scan0 : scan bounds 0 = (0, true) := rfl
'''

def main() -> None:
    print(HEADER)
    total = 0
    for start in range(0, MODULUS, BLOCK_SIZE):
        stop = min(start + BLOCK_SIZE, MODULUS)
        for i in range(start, stop):
            discrepancy = MODULUS * total - i * TOTIENT
            if not -LOWER_ERROR <= discrepancy <= UPPER_ERROR:
                raise ValueError(f"prefix at {i} exceeds the bounds: {discrepancy}")
            total += gcd(i, MODULUS) == 1
        print(f"private theorem scan{stop} : scan bounds {stop} = ({total}, true) :=")
        print(f"  link (length := {stop-start}) scan{start} (by decide) (by decide +kernel)\n")
    if total != TOTIENT:
        raise ValueError(f"expected totient {TOTIENT}, counted {total}")
    print('''/-- The modulus-30030 wheel has the stated totient and prefix bounds. -/
public theorem wheelChecked : valid ⟨30030, 5760, 106530, 100770⟩ = true :=
  valid_of_scan (b := ⟨30030, 5760, 106530, 100770⟩) scan30030

end Spectrum.Work29.Sieve''')


if __name__ == "__main__":
    main()
