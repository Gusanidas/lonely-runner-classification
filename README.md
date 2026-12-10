# Tight lonely runner sets near the consecutive speeds

A Lean 4 proof that classifies the tight instances of the lonely runner
problem among speed sets that differ from `{1, …, N−1}` in at most `N/256`
places.

Author: Alejandro Alvarez. Produced with AI assistance (Claude and Codex): the
mathematics and the Lean proofs were written by AI agents under the author's
direction. Details are in "How it was produced".

- Statement of record: [Challenge.lean](Challenge.lean) (imports only Mathlib).
- Proof: [Solution.lean](Solution.lean) and the libraries `Reduction` and
  `LonelyRunner`.
- Metadata: [formalization.yaml](formalization.yaml),
  [comparator.json](comparator.json).
- Lean `v4.36.0`, Mathlib `v4.36.0`. The only `sorry`s are the two deliberate
  placeholders in `Challenge.lean`. No `native_decide`, no added axioms.

The project builds in full and `lake comparator` accepts it; see
"Verification status" for what that run does and does not cover.

## The statement

`N ≥ 2` runners move on a circular track of length 1. One is at rest; the
other `N − 1` have distinct positive integer speeds, forming the set `V`.
Write `‖x‖` for the distance from `x` to the nearest integer and

    L(V) = max over real t of  min over v in V of ‖v t‖.

The lonely runner conjecture, for the runner at rest, says `L(V) ≥ 1/N`. Call
`V` **tight** if `L(V) = 1/N` and **strict** if `L(V) > 1/N`. The consecutive
speeds `{1, …, N−1}` are tight.

`N` counts all runners, as in Goddyn–Wong and Zhang. Papers that count only the
moving runners (Bohman–Peng, Pomerance, Tao, Silver) use `n = N − 1`.

### Main theorem: `Reduction.classification`

Let `V` be a set of `N − 1` positive integers, `r` of them at least `N`. Then
exactly `r` of the speeds `1, …, N − 1` are missing from `V` (the **holes**):
`V` is the consecutive set with `r` speeds removed and `r` speeds `≥ N`
inserted. Suppose `256 r ≤ N`. Then

- `V` is tight if and only if condition (G) holds, and
- every other such `V` is strict.

**(G)** Every hole `N − d` has a partner `k (N − d)` in `V` with `k ≥ 2` and
`2 k d < N`, and `gcd(F, N − d) > 1` for every integer `d ≤ F < k d`.

So in this range the lonely runner bound holds for the runner at rest, and
equality is decided by a finite gcd test. The inserted speeds may be
arbitrarily large and need not be assumed to be multiples of the removed ones;
`r` may grow with `N`.

```lean
theorem classification {N : ℕ} (hN : 1 < N) (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 256 * (insertions N V).card ≤ N) :
    (TightSet N V ↔ GCondition N V) ∧ (¬ GCondition N V → Strict N V)
```

The five definitions it uses (`distance`, `Strict`, `insertions`, `GCondition`,
`TightSet`) are short and are stated in full in `Challenge.lean`.

Example (Goddyn–Wong): at `N = 74`, replacing `70, 72` by `140, 144` gives a
tight set. The test compares `4, 5, 6, 7` with `70` and `2, 3` with `72`, and
every gcd exceeds one. This example lies below the range of the theorem, which
for two changed speeds starts at `N = 512`.

### Second statement: `Reduction.strict_of_two_primes`

A separate, elementary criterion for speeds below `2N`. Let `V` be a set of
`N − 1` positive integers, not `{1, …, N−1}`, all at most `M`. If there are
primes `p < q < 2N` with `N + ⌊M/2⌋ ≤ p`, then `V` is strict. There is no
restriction on the number of changed speeds. Its proof (180 lines) does not use
the main theorem.

## What is not claimed

- Nothing for `N < 256 r`. In particular the theorem says nothing for
  `N < 256` except that `{1, …, N−1}` is tight, and it does not see the known
  small tight sets such as `{1,3,4,7}`, `{1,3,4,5,9}` or `{1,4,5,6,7,11,13}`.
- Nothing about the lonely runner conjecture in general. The bound `L(V) ≥ 1/N`
  is obtained only for the sets above, and only for the runner at rest.
- The constant 256 is what the proof gives. It is not claimed to be best.
- The unpublished draft this formalizes also treats two or three changed speeds
  at every `N`, with the help of finite computer checks. That part is **not**
  formalized and not part of this entry.

## Prior work, and what is new

Each sentence here was checked against the cited source on 10 December 2026.

**Goddyn and Wong** (*Tight instances of the lonely runner*, Integers 6 (2006),
#A38, [doi:10.5281/zenodo.8275490](https://doi.org/10.5281/zenodo.8275490)).
Their Theorem 3.1 proves that the gcd condition is *sufficient* for tightness
when any number of speeds `q` are replaced by multiples `m·q`. So the
direction "(G) implies tight" is a special case of their theorem, reproved
here. Their Theorem 2.3 is an equivalence for one speed replaced by a multiple.
For several speeds they prove sufficiency only. They observe (p. 9) that a
converse needs an extra hypothesis and name two candidates: coprime entries, or
a bound on the number of accelerated runners in terms of `n`. They describe the
status of both as open. The theorem here is a converse of the second kind, with
the bound `r ≤ N/256`.

**Zhang** (*Tight instances of the Lonely Runner Conjecture: one-entry
modifications and the growth of speeds*,
[arXiv:2608.13599v3](https://arxiv.org/abs/2608.13599v3), 2026). His
Theorem 1.2 classifies the tight sets with one replaced speed for every
`N ≥ 4`, including two sporadic sets. The case `r = 1` of the theorem here is
contained in his result, which also covers `N < 256`. For two replaced speeds
he has partial results (Theorem 6.6, Corollary 6.9, and a census for
`8 ≤ N ≤ 140` in Theorem 6.10). He has no theorem for three or more replaced
speeds, and asks (Questions 8.1–8.3) for the classification with two, for a
polynomial bound on the largest speed of a tight set, and whether tight sets
exist that do not come from Goddyn–Wong's criterion.

**Silver** (*Unconditional computer-assisted proofs and Lean 4 verification of
the lonely runner conjecture up to 18 runners*,
[doi:10.5281/zenodo.24641893](https://doi.org/10.5281/zenodo.24641893),
versions 1.0.0 and 1.0.1, 29 November 2026). For two replaced speeds his paper
states the lonely runner bound for every `N` (Theorem G2) and a classification
of the tight sets (Theorem G3). In his statement the classification is complete
for every `N` when the smaller removed speed is at most `(N−1)/2`. When both
removed speeds are larger, it is complete for `N ≤ 510,510`; beyond that he
states that the inserted speeds are multiples of the removed ones, the gcd
condition for the larger removed speed, and a bound `O(N log N)` on the largest
speed. The paper gives a summary of the proofs, which combine analytic
arguments with finite computer checks. These two theorems are not part of his
Lean development, and we have not verified them. His Lean development is
registered at Palomar as `PALOMAR-2026-12-08-000046` (8 December 2026). It
contains, among other results, a proof of Zhang's Question 8.4 for every `N`,
and nothing on sets with two or more replaced speeds.

**What is new here.**

- The converse, "tight implies (G)", and strictness of every other set, for
  `r ≥ 3` replaced speeds and for `r` growing with `N`, in the range
  `256 r ≤ N`. We found no such statement in the three sources above.
- At `r = 2` the theorem overlaps Silver's Theorem G3. What it adds is the gcd
  condition for the smaller removed speed when `N > 510,510`, and a formal
  proof for `N ≥ 512`.
- At `r = 1` nothing is new, beyond a formal proof for `N ≥ 256`.
- A formal proof. The only other Lean development on tight instances that we
  know of is Silver's. It treats the removal of one speed (an exact formula
  and Question 8.4), not sets with two or more replaced speeds.

**Consequences in the range `256 r ≤ N`** (immediate from the statement, not
formalized separately):

- Every tight set comes from Goddyn–Wong's criterion (compare Zhang's
  Question 8.3), and its largest speed is below `N²/2`, since `2 k d < N`
  (compare Question 8.2; Zhang's Corollary 5.4 then gives `O(N log N)`). For
  two replaced speeds the bound was stated first by Silver, for every `N`.
- Removing one speed `q < N` from `{1, …, N}` gives a strict set for
  `N ≥ 256` (Zhang's Question 8.4). This is **not** new: Silver proved it for
  every `N`, in Lean.

(G) contains the inequality `2 k d < N`, which Goddyn–Wong's criterion does not
assume. The theorem shows it is automatic for tight sets when `256 r ≤ N`. It is
not automatic for small `N`: `{1,2,3,4,5,7,12}` (`N = 8`, hole `6`, `k = 2`,
`d = 2`) is tight by Goddyn–Wong's theorem and has `2 k d = N`.

**The second statement** is close to known results and is included as a
supplement. Bohman and Peng
([arXiv:2109.09860](https://arxiv.org/abs/2109.09860), Theorem 1.3) prove
strictness for all sufficiently large `n` when the largest speed is at most
`2n − exp(C (log log n)²)`, with unspecified constants. Pomerance
([arXiv:2111.07157](https://arxiv.org/abs/2111.07157)) remarks that, by the
same argument, his coprime matching theorem gives the conjecture when all
speeds are at most `2n − c (log n)²`. For large `N` both reach further than the
criterion here, which is limited by gaps between primes. Tao
([arXiv:1701.02048](https://arxiv.org/abs/1701.02048), Proposition 1.5: all
speeds at most `1.2n`) and Silver's prime reflection theorem (Lean, in the
Palomar entry above) are stated for every `n`, and conclude the non-strict
bound `L(V) ≥ 1/N`.
The criterion here uses the same two kinds of time as Bohman and Peng (`1/h`
for a hole `h`, and `j/p` for a prime `p`). What it offers is a strict
conclusion with a hypothesis that is explicit for every `N`. We did not find
that statement in these four sources; the method is theirs.

## How the proof goes

The proof follows an unpublished draft, *Tight Lonely Runner sets near the
consecutive speeds* (10 December 2026), which is not part of this repository.
Its Theorem 2 is `Reduction.classification`.

1. **Paired insertions** (library `LonelyRunner`, 9 files; draft Theorem 1).
   Suppose every hole `N − d` is replaced by a multiple `k (N − d)` with
   `2 k d < N`. Then the set is tight if and only if the gcd test holds:
   `LonelyRunner.tight_iff_gcd`, for any number of holes. Sufficiency uses
   Dirichlet approximation. For the converse, a failing gcd test yields an
   explicit rational time that beats `1/N`. Finding it needs a selection lemma
   on primes, proved here from Chebyshev-type estimates (a prime in
   `(n, 7n/5]` for every `n ≥ 8`), with no input from the literature.
2. **Forcing the pairing** (library `Reduction`; draft §§1, 4–6). If
   `256 r ≤ N` and `V` is not strict, every hole has a partner as in (G):
   `Reduction.small_partner`. Near a rational `p/q` with `q` a hole, the
   retained speeds leave a set of good times of known length, and each
   inserted speed can spoil only a bounded part of it; a missing partner
   leaves a strictly good time. For `N ≤ 2^100` this is a direct estimate plus
   five finite computations run inside Lean's kernel (`Reduction/Disc/`). For
   `N > 2^100` it needs moment bounds for `q/φ(q)` through Euler products, a
   sieve over the primes below 100, and a recursion that counts the holes
   which could still lack a partner (`Reduction/Large/`).
3. **Conclusion** (`Reduction/Bridge.lean`). Steps 1 and 2 give the theorem.

The formal proof differs from the draft in four places. It assumes `1 < N`
where the draft has `N ≥ 3`. It states (G) as "every hole has a partner" where
the draft asks for a bijection between holes and inserted speeds; for a set of
`N − 1` positive integers the two agree, because an inserted speed determines
its multiplier and there are as many holes as inserted speeds. For `N ≤ 2^100`
it replaces the draft's finite list of 81,993 cases by a kernel computation of
interval-count discrepancies. For `N > 2^100` it truncates the Euler products
at 100 instead of 1024 and uses no prime counting.

`Reduction/Statement.lean` holds the five definitions of the statement, with
the same import and the same text as `Challenge.lean`. `Solution.lean` only
imports the two modules that prove the compared theorems.

## How it was produced

This work was done with AI assistance. The mathematics and the Lean proofs
were written by AI agents directed by the author. Two systems worked on the
project: Claude (Anthropic; models `claude-opus-5-5` and `claude-fable-5-2`,
in Claude Code) and Codex (OpenAI; model `gpt-6.2-astra`). The session logs show Claude sessions writing
Lean files of both libraries and Codex sessions editing the draft; how the
mathematical work was divided between the two was not recorded. The proofs
have not been checked line by line by a human. The correspondence between the Lean statement and the
draft was checked by two separate AI sessions. Before the proofs were written,
the statements were tested by exact computation on small cases. What a reader
is asked to trust is the statement in `Challenge.lean`, which is short, and
the kernel check of the proof.

## Verification status

As of 10 December 2026:

- **Full build.** `lake build` succeeds from a clean clone on Linux with Lean
  and Mathlib `v4.36.0` (18,359 jobs). The only warnings are the two expected
  `sorry` in `Challenge.lean` and one unused variable.
- **Statements and axioms.** `scripts/check-build.py` passes: the five
  definitions and both theorems are the same terms through `Challenge` and
  through `Solution`, and both theorems depend only on `propext`,
  `Classical.choice` and `Quot.sound`.
- **Comparator.** `lake comparator` accepts the solution
  ("Your solution is okay!"), with the proof replayed by con-ron (44,098
  declarations), NanoDa and Lean's own kernel.
- **Limit of that run.** It was made without the sandbox, because the rented
  machine's container could not run `bwrap`. It is the maintainer's check.
  Palomar's own sandboxed run on the submitted commit is the one a third party
  should rely on.
- **Which files.** The run was made on an earlier commit with the same Lean
  sources, Lake files, `comparator.json` and scripts; only `LICENSE`,
  `README.md`, `formalization.yaml` and `VERIFICATION.md` changed afterwards.
- **Before the conversion.** The two libraries were built as separate packages
  on 9 December 2026, on macOS and on Linux, with the same three axioms. For
  this repository they were merged into one project, every file of
  `Reduction` was converted to Lean's module system, and the five definitions
  were moved to `Reduction/Statement.lean`. One of them, `insertions`, is now
  written with an explicit `fun`. Nothing else was edited.

[VERIFICATION.md](VERIFICATION.md) has the details and the commands.

## Checking it yourself

Source checks, no build needed:

```bash
python3 scripts/check-sources.py
```

Build (fetches the Mathlib cache first; the project itself then built in under
5 minutes on 38 cores):

```bash
lake exe cache get
```

```bash
lake build
```

After a build, compare the statements seen through `Challenge` and through
`Solution`, and list the axioms:

```bash
python3 scripts/check-build.py
```

The full check, as Palomar runs it (Linux, needs `bwrap`): Comparator, Lean's
kernel, and the independent kernels bundled with the toolchain. It took 52
minutes in the run above. Where `bwrap` cannot run, add `--no-sandbox`.

```bash
scripts/verify-comparator.sh
```

The workflow in `.github/workflows/palomar-preflight.yml` runs Palomar's own
mechanical verification on GitHub for every push to `main`.

Submissions to the registry go through <https://submit.palomar-registry.org/>.

## Licence

MIT, see [LICENSE](LICENSE).
