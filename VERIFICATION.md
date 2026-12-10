# Verification record

What has been checked, on which files, and how to repeat it. Dated
10 December 2026.

## Summary

- The whole project builds from a clean clone.
- Both compared theorems state the same thing through `Challenge` and through
  `Solution`, and depend only on `propext`, `Classical.choice` and
  `Quot.sound`.
- `lake comparator` accepts the solution, with the proof replayed by con-ron,
  NanoDa and Lean's own kernel.
- That Comparator run was made **without the sandbox**. It is the maintainer's
  check. The check a third party should rely on is Palomar's own sandboxed run
  on the submitted commit, which has not happened yet.

## The full run

Run on 10 December 2026 on a rented Linux machine (Ubuntu 22.04 container,
x86_64, 38 usable cores), from a clean clone, with Lean `v4.36.0` installed by
`elan` and Mathlib `v4.36.0` from its cache.

| Step | Result |
|---|---|
| `lake exe cache get`, then `lake build --no-build Mathlib` | 9,117 cache files; Mathlib up to date (18,249 jobs), nothing of Mathlib compiled |
| `lake build` | `Build completed successfully (18359 jobs)`, 4 min 31 s. Warnings: the two expected `declaration uses sorry` in `Challenge.lean`, and one unused variable (`hv`, `Reduction/Window.lean:22`). Peak memory 27.7 GB over all processes, 3.4 GB for the largest |
| `python3 scripts/check-build.py` | `build checks passed`. The five definitions, `Reduction.classification` and `Reduction.strict_of_two_primes` are the same terms through `Challenge` and through `Solution`. Axioms of both theorems: `Classical.choice`, `Quot.sound`, `propext` |
| `scripts/verify-comparator.sh` (sandboxed) | Did not run: `bwrap` cannot create a namespace inside that container |
| `scripts/verify-comparator.sh --no-sandbox` | `Your solution is okay!` con-ron accepted 44,098 declarations; the NanoDa kernel accepts; the Lean default kernel accepts. 52 min 1 s. Peak memory 18.9 GB (con-ron); NanoDa 8.2 GB |

The run was made on an earlier commit of this repository. This commit differs
from it only in `LICENSE`, `README.md`, `formalization.yaml` and this file.
Everything the build and Comparator read is unchanged. The git object names
below are the same in both commits; `git rev-parse HEAD:<path>` prints them.

| Path | Object |
|---|---|
| `Reduction/` | `6636b9a8bbb6` |
| `LonelyRunner/` | `4d6b8ac19f9e` |
| `Challenge.lean` | `1483d1d5d537` |
| `Solution.lean` | `23a2804f88c0` |
| `Reduction.lean` | `1e176f68c0e8` |
| `LonelyRunner.lean` | `61fd9da448b9` |
| `comparator.json` | `31e1ecec089c` |
| `lakefile.toml` | `f7ced1ecd434` |
| `lake-manifest.json` | `04eb63e798f8` |
| `lean-toolchain` | `00f848359b1c` |
| `scripts/` | `eccd926fdc1e` |

The logs of the run are kept by the maintainer and are not part of this
repository.

## Not done

- The sandboxed Comparator run. Palomar performs it.
- Palomar's licence detection on `LICENSE`. The file is the standard MIT text.
- The workflow in `.github/workflows/palomar-preflight.yml` has never run; it
  needs the repository to be on GitHub.

## Other checks on this tree

| Check | Result |
|---|---|
| `python3 scripts/check-sources.py` | passed: 53 Lean files, each starts with `module` and has at most 10,000 lines; `Challenge.lean` 109 lines; one `sorry` per compared theorem in `Challenge.lean` and none elsewhere; no `admit`, `native_decide` or `axiom`; no compiled files; `comparator.json` well formed; `Challenge.lean` and `Reduction/Statement.lean` have the same import and the same five definitions, character for character |
| Palomar's source scanner (`check-lean-sources.py` from the Palomar template) | 53 files, 0 violations |
| Palomar's metadata loader (`load_formalization_metadata`, PalomarSubmission at `e54accd4`) | `formalization.yaml` accepted |
| Comparison of every file with its source | `LonelyRunner`: 9 files byte-identical. `Reduction`: 39 files differ only by `module`, `public import` and `@[expose] public section`; `Basic.lean` and `Bridge.lean` also lost the five definitions, now in the new `Reduction/Statement.lean`; `Reduction.lean` and `Basic.lean` import that file |

One definition differs in spelling from the source: `insertions` is written
`V.filter (fun v => N ≤ v)` where the source has `V.filter (N ≤ ·)`. The two
are the same term up to the name of the bound variable. With the explicit
`fun`, `Challenge.lean` and `Reduction/Statement.lean` produce identical terms,
names included.

## The sources before the conversion

On 9 December 2026 the two source packages were built in full with Lean
`v4.36.0` and Mathlib `v4.36.0`, on macOS and independently on Linux x86_64,
with the same three axioms. A standalone `leanchecker` replay passed for 47 of
49 modules. The two that did not finish ran out of memory at 77 GB:
`Reduction.Large`, which holds one short theorem (`small_partner_large`, a
case split over two proved cases), and `Reduction`, which only collects
imports. The Comparator run above replays every declaration that the two
compared theorems depend on, `small_partner_large` included, in three kernels.

## Repeating it

On Linux x86_64 with at least 32 GB of memory, `elan`, `python3` and `bwrap`
(`apt install bubblewrap`):

```bash
python3 scripts/check-sources.py
```

```bash
lake exe cache get
```

```bash
lake build
```

```bash
python3 scripts/check-build.py
```

```bash
scripts/verify-comparator.sh
```

Expected: `lake build` ends with `Build completed successfully`, with two
`declaration uses sorry` warnings in `Challenge.lean` and one unused-variable
warning in `Reduction/Window.lean`. `check-build.py` ends with
`build checks passed` and lists exactly the three standard axioms for both
theorems. `verify-comparator.sh` runs `lake comparator`, which exports both
modules, compares the two statements and every definition they use, and
replays the proof in con-ron, NanoDa and Lean's kernel. It ends with
`Your solution is okay!`.

Where `bwrap` is missing or cannot run (macOS, some containers), the last
command is

```bash
scripts/verify-comparator.sh --no-sandbox
```

It runs the same comparison and the same three kernels. Without the sandbox
the project's own build code runs unconfined, so it is a check for the
maintainer, not evidence for a third party.

After the repository is pushed to GitHub,
`.github/workflows/palomar-preflight.yml` runs Palomar's own mechanical
verification on a GitHub-hosted runner for the pushed commit. That workflow
states, in its `options`, that the person running it is a responsible author
or maintainer of the formalization.

## Limits Palomar applies

Palomar runs the mechanical check on 16 vCPU and 32 GB with a budget of
19,800 s. The run above used 38 cores, so its build time and its total build
memory do not transfer directly; the Comparator stage peaked at 18.9 GB in one
process and took 52 minutes. `Challenge.lean` must stay under 1,000 lines and
100 KiB. It has two compared theorems and 109 lines, so it opens on its own
rendered page instead of inline (inline needs exactly one compared theorem and
at most 100 lines).
