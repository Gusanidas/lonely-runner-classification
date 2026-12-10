module

/-! Kernel-evaluable discrepancy scan for units modulo `q` (no Mathlib).

`unitCount q n` counts `x < n` with `gcd x q = 1`. With `φ = unitCount q q`,
`discScan q φ q` returns bounds `lo ≤ e x ≤ hi` for every `x < q`, where
`e x = q * unitCount q x + q * q - x * φ`. The offset `q * q` keeps `e x` in `ℕ`.
Then every interval of length `m` contains at least `m φ / q - (hi - lo) / q` units.
`discOK q` tests `q/128 < 0.0643 φ - (hi - lo)/(2q)`, multiplied by `1280000 q`. -/

@[expose] public section

namespace Reduction.Disc

/-- One step of the unit count. -/
def unitStep (q x c : Nat) : Nat := cond (Nat.beq (Nat.gcd x q) 1) (c + 1) c

/-- Number of `x < n` coprime to `q`. Defined by `Nat.rec` so the kernel evaluates it. -/
def unitCount (q n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun x ih => unitStep q x ih) n

/-- Running state of the scan after `x < n`: count, lower and upper bound. -/
structure St where
  c : Nat
  lo : Nat
  hi : Nat

/-- Scan `x < n`, tracking `unitCount q x` and bounds for `e x`. -/
def discScan (q phi n : Nat) : St :=
  Nat.rec (motive := fun _ => St) ⟨0, q * q * q, 0⟩
    (fun x ih =>
      match ih with
      | ⟨c, lo, hi⟩ =>
        let e := q * c + q * q - x * phi
        ⟨unitStep q x c, Nat.min e lo, Nat.max hi e⟩) n

/-- The per-modulus test. -/
def discOK (q : Nat) : Bool :=
  let phi := unitCount q q
  match discScan q phi q with
  | ⟨_, lo, hi⟩ => Nat.blt (10000 * q * q + 640000 * (hi - lo)) (82304 * phi * q)

/-- `discOK` holds for `q0, q0 + 1, …, q0 + n - 1`. -/
def allDiscOK (q0 n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => discOK (q0 + i) && ih) n

end Reduction.Disc
