# Local verification record

The one-in-29 candidate uses Lean 4.36.0
(611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The local runs on 14 December 2026
use Apple Silicon and the existing pinned Mathlib cache.

## Reproduce

Run in this candidate directory with the pinned dependencies available.
Run `lake exe cache get` first if the Mathlib object cache is missing.

```sh
export LEAN_NUM_THREADS=2
python3 -B scripts/check-sources.py
python3 -B scripts/generate-wheel-data.py | cmp - Spectrum/Task29/Sieve/WheelData.lean
lake build
python3 -B scripts/check-build.py
python3 -B scripts/check-kernel.py
scripts/verify-comparator.sh --no-sandbox --use-existing-cache
```

The source scan permits one placeholder per compared theorem in
`Challenge.lean`. The compiled check compares theorem types and audited
definitions, then runs the transitive axiom audit on the compared proofs.
The separate kernel script includes all 46 packaged Task 29 modules and
`Solution`. The macOS Comparator command loads the bundled Lean kernel,
NanoDa and con-ron in no-sandbox mode. Palomar's hosted Linux verification
is separate from this local run.

## Results

| Check | Result |
|---|---|
| Source scan and metadata | Passed. YAML parsed and the declared results and axiom list match `comparator.json` |
| Standalone Lake build | Passed |
| Compiled Challenge and Solution | All 2 compared types and the audited definitions agree |
| Transitive axioms | Only `propext`, `Classical.choice` and `Quot.sound` |
| Task 29 kernel replay and axiom audit | Passed for 1,493 declarations in 47 modules |
| Full local Comparator | Accepted by Lean, NanoDa and con-ron (50,691 exported declarations) |
| Source manifest and ZIP integrity | Source manifest, extracted contents and ZIP checksum verified |

[Build and statement log](reports/build.txt) · [Kernel and axiom log](reports/kernel.txt) · [Comparator log](reports/comparator.txt) · [Parallel Comparator log](reports/comparator-nanoda-parallel.txt)

Run `shasum -a 256 -c SHA256SUMS` from the source tree or the extracted
archive. In the workspace's `submissions/output` directory, run
`unzip -tq lonely-runner-classification-v2.zip` and `shasum -a 256 -c SHA256SUMS`.

The first Comparator pass exhausted con-ron’s reduction budget in the
fixed-point fold-bound lemma. NanoDa also exhausted its worker stack
on the first full export. The candidate now proves the fold lemma for an
arbitrary scale and rounding function and specializes it at the original
parameters. A focused verified con-ron export of the repaired Euler
soundness theorem passed with 2,029 declarations. A second focused export
checked the moment and window certificates with 4,610 declarations.
NanoDa also accepted that focused export. The full package checks were
restarted with the repaired proof. [Focused check](reports/euler-kernel.txt) · [First Comparator log](reports/comparator-first-pass.txt)

The next full run passed the fold lemma and exhausted con-ron’s reduction
budget in the monolithic wheel scan. The candidate now checks the 30,030
positions in blocks of at most 250. Lean connects the exact endpoint of
each block to the start of the next and derives the same original wheel
certificate. The generator reproduced the installed Lean source byte for
byte. Verified con-ron accepted the focused wheel export with 739
declarations, and NanoDa accepted the same export. A combined con-ron
replay of the wheel, sieve, prime, small-count, finite-window and profile
certificates accepted 12,709 declarations. [Focused wheel and certificate checks](reports/wheel-kernel.txt) · [Fold repair Comparator log](reports/comparator-fold-repair.txt)

The full run performed statement comparison, the axiom audit and
con-ron verification. A parallel Comparator invocation used the same
export files with NanoDa and Lean. It accepted both kernels and records
the export SHA-256 digests. The later duplicate Lean replay in the full
run was stopped to leave the earlier replay on the same export running.

## Compared claims

- `Reduction.classification` assumes `1 < N`, `N-1` distinct positive
  integer speeds, and `29 * (insertions N V).card ≤ N`. It gives tightness
  exactly under the gcd condition and strictness when that condition fails.
  Task 29 also proves the weak separation bound at `1/N`. For
  `2 ≤ N < 29`, the budget forces the baseline.
- `Reduction.strict_of_two_primes` compares the independent strictness
  criterion with two primes below `2N` and the smaller prime at least
  `N + ⌊M/2⌋`. The proof file matched the registered version 1 byte for
  byte at commit 05bdb432f9f07084948ce632e833b5ee309d1049.

The proof reuses the existing one-in-32 theorem on its original range.
The added strip is `29r ≤ N < 32r`. The port copies the dependency
closure of `Spectrum.Task29.Complete` from the development project.
