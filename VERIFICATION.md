# Verification record

What was checked, on which files, and how to repeat it. The runs below were
made by AI agents directed by the author.

## Palomar's mechanical verification

It runs on GitHub for every push to `main`
(`.github/workflows/palomar-preflight.yml`), sandboxed, on a GitHub-hosted
runner. On commit `44092a8` it passed on 10 December 2026: Comparator accepted
both statements, and Lean's kernel, con-ron and nanoda accepted the exported
proof. This is the check a third party should rely on. Results for later
commits are under the repository's Actions tab.

Commits after `44092a8` changed only `README.md`, `formalization.yaml`, this
file and the comment at the top of `Challenge.lean`. The definitions, the
statements and the proofs are unchanged.

## Maintainer's run

10 December 2026, on a rented Linux machine (Ubuntu 22.04 container, x86_64,
38 cores), from a clean clone, with Lean and Mathlib `v4.36.0`, on a commit
with the same Lean sources as `44092a8`.

| Step | Result |
|---|---|
| `lake exe cache get` | Mathlib taken from its cache; nothing of Mathlib compiled |
| `lake build` | 18,359 jobs, 4 min 31 s. Warnings: the two expected `sorry` in `Challenge.lean` and one unused variable (`Reduction/Window.lean:22`). Peak memory 27.7 GB over all processes |
| `python3 scripts/check-build.py` | Passed. The five definitions and both theorems are the same terms through `Challenge` and through `Solution`. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| `scripts/verify-comparator.sh --no-sandbox` | `Your solution is okay!` con-ron accepted 44,098 declarations; NanoDa and Lean's kernel accept. 52 min, peak memory 18.9 GB |

This run had no sandbox, because `bwrap` cannot run in that container. It is
the maintainer's check, not evidence for a third party. Its logs are kept by
the maintainer.

## Source checks

`python3 scripts/check-sources.py` passes: 53 Lean files, each starting with
`module` and at most 10,000 lines; one `sorry` per compared theorem in
`Challenge.lean` and none elsewhere; no `admit`, `native_decide` or `axiom`;
`Challenge.lean` and `Reduction/Statement.lean` have the same import and the
same five definitions, character for character.

## Before the conversion

On 9 December 2026 the two source libraries were built as separate packages,
on macOS and on Linux, with the same three axioms. For this repository they
were merged into one project, `Reduction` was converted to Lean's module
system, and the five definitions were moved to `Reduction/Statement.lean`. One
of them, `insertions`, is now written with an explicit `fun`; it is the same
term.

A standalone `leanchecker` replay passed for 47 of 49 modules. The other two
ran out of memory at 77 GB: `Reduction.Large`, which holds one short theorem
(a case split over two proved cases), and `Reduction`, which only collects
imports. The Comparator runs above replay every declaration the two compared
theorems depend on.

## Repeating it

On Linux x86_64 with at least 32 GB of memory, `elan`, `python3` and `bwrap`:

```bash
python3 scripts/check-sources.py
lake exe cache get
lake build
python3 scripts/check-build.py
scripts/verify-comparator.sh
```

Expected: two `sorry` warnings in `Challenge.lean`, then `build checks passed`,
then `Your solution is okay!`. Where `bwrap` cannot run, use
`scripts/verify-comparator.sh --no-sandbox`; the project's own build code then
runs unconfined.
