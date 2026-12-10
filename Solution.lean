module

public import Reduction.Bridge
public import Reduction.TwoPrimes

/-!
# Proved statements

This module adds nothing of its own. It makes the proved declarations that
`Challenge.lean` states available under the same names:

* `Reduction.classification`, proved in `Reduction/Bridge.lean`;
* `Reduction.strict_of_two_primes`, proved in `Reduction/TwoPrimes.lean`.

The five definitions the statements use (`Reduction.distance`, `Strict`,
`insertions`, `GCondition`, `TightSet`) are in `Reduction/Statement.lean`, which
has the same import and the same definitions as `Challenge.lean`.
-/
