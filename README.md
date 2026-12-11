# Tight lonely runner sets near the consecutive speeds

**AI-assisted work.** The mathematics, the Lean proofs and this text were
written by AI agents (Anthropic's Claude and OpenAI's Codex). The human
author, Alejandro Alvarez, directed the work and is responsible for the
submission. No human mathematician has refereed the statements or the proofs.
Their correctness rests on Lean's kernel.

A Lean 4 proof for the [Palomar registry](https://palomar-registry.org). It
classifies the tight instances of the lonely runner problem among speed sets
that differ from `{1, …, N−1}` in at most `N/256` places. The statements to
audit are in [Challenge.lean](Challenge.lean), which imports only Mathlib.

## Statements

`N ≥ 2` runners move on a circular track of length 1. One is at rest; the
other `N − 1` have distinct positive integer speeds, forming the set `V`.
Write `‖x‖` for the distance from `x` to the nearest integer and

    L(V) = max over real t of  min over v in V of ‖v t‖.

The lonely runner conjecture, for the runner at rest, says `L(V) ≥ 1/N`. Call
`V` **tight** if `L(V) = 1/N` and **strict** if `L(V) > 1/N`. `N` counts all
runners, as in Goddyn–Wong and Zhang; Bohman–Peng, Pomerance, Tao and Silver
count the moving runners, `n = N − 1`.

**Classification** (`Reduction.classification`). Let `V` be `{1, …, N−1}`
with `r` speeds removed (the **holes**) and `r` integers `≥ N` inserted, and
suppose `256 r ≤ N`. Then `V` is tight if and only if (G) holds, and every
other such `V` is strict.

**(G)** Every hole `N − d` has a partner `k (N − d)` in `V` with `k ≥ 2` and
`2 k d < N`, and `gcd(F, N − d) > 1` for every integer `d ≤ F < k d`.

The inserted speeds are arbitrary: they may be large and are not assumed to be
multiples of the holes. `r` may grow with `N`.

```lean
theorem classification {N : ℕ} (hN : 1 < N) (V : Finset ℕ) (pos : ∀ v ∈ V, 0 < v)
    (card : V.card = N - 1) (few : 256 * (insertions N V).card ≤ N) :
    (TightSet N V ↔ GCondition N V) ∧ (¬ GCondition N V → Strict N V)
```

**Two-prime criterion** (`Reduction.strict_of_two_primes`). Let `V` be a set
of `N − 1` positive integers, not `{1, …, N−1}`, all at most `M`. If there are
primes `p < q < 2N` with `N + ⌊M/2⌋ ≤ p`, then `V` is strict. It is
independent of the classification and has no condition on `r`.

## Not claimed

- The classification requires `256 r ≤ N`. For `N < 256` it only says that
  `{1, …, N−1}` is tight, and it does not see the known small tight sets such
  as `{1,3,4,7}`. The two-prime criterion is separate and can prove strictness
  outside that range: for example `{1,2,3,4,5,7}` with `N = 7`, `p = 11`,
  `q = 13`.
- Nothing about the lonely runner conjecture in general. The bound
  `L(V) ≥ 1/N` is obtained only for the sets above and the runner at rest.
- The constant 256 is not claimed to be best.
- The unpublished draft behind the proof also treats two or three changed
  speeds at every `N`, with finite computer checks. That part is not
  formalized and is not part of this entry.

## Prior work and what is new

Checked against the cited sources on 10 December 2026.

- **Goddyn and Wong** (*Tight instances of the lonely runner*, Integers 6
  (2006), #A38, [doi:10.5281/zenodo.8275490](https://doi.org/10.5281/zenodo.8275490)).
  Theorem 3.1: the gcd condition is sufficient for tightness when any number
  of speeds are replaced by multiples. So "(G) implies tight" is a special
  case of their theorem, reproved here. They describe a converse under a bound
  on the number of accelerated runners as open (p. 9). The classification is
  such a converse, with the bound `r ≤ N/256`.
- **Zhang** ([arXiv:2608.13599v3](https://arxiv.org/abs/2608.13599v3), 2026).
  Theorem 1.2 classifies the tight sets with one replaced speed for every
  `N ≥ 4`, which contains the case `r = 1` here. For two replaced speeds he
  has partial results, and for three or more no theorem.
- **Silver** ([doi:10.5281/zenodo.24641893](https://doi.org/10.5281/zenodo.24641893),
  versions 1.0.0 and 1.0.1, 2026). Theorem G3 states a classification for two
  replaced speeds: complete for every `N` when the smaller removed speed is at
  most `(N−1)/2`, and for `N ≤ 510,510` otherwise. It is not part of his Lean
  development, and we have not verified it. His Lean development
  (`PALOMAR-2026-12-08-000046`) proves Zhang's Question 8.4 for every `N` and
  has nothing on sets with two or more replaced speeds.

What is new:

- For `r ≥ 3`, and for `r` growing with `N`: the converse "tight implies (G)"
  and the strictness of every other set, when `256 r ≤ N`. We found no such
  statement in the sources above.
- For `r = 2`: the gcd condition for the smaller removed speed when
  `N > 510,510`, and a formal proof for `N ≥ 512`. The rest overlaps Silver's
  Theorem G3.
- For `r = 1`: only a formal proof, for `N ≥ 256`.

Consequences when `256 r ≤ N`, not formalized separately:

- Every tight set comes from Goddyn–Wong's criterion, and its largest speed is
  below `N²/2` (compare Zhang's Questions 8.2 and 8.3).
- Removing one speed `q < N` from `{1, …, N}` gives a strict set for `N ≥ 256`
  (Zhang's Question 8.4). This is not new: Silver proved it for every `N`.

(G) includes `2 k d < N`, which Goddyn–Wong's criterion does not assume. For
small `N` a tight set can fail it: `{1,2,3,4,5,7,12}` at `N = 8` has
`2 k d = N`.

The two-prime criterion is close to known results. Bohman and Peng
([arXiv:2109.09860](https://arxiv.org/abs/2109.09860), Theorem 1.3: largest
speed at most `2n − exp(C (log log n)²)`, large `n`) and Pomerance
([arXiv:2111.07157](https://arxiv.org/abs/2111.07157): `2n − c (log n)²`)
reach further for large `N`. Tao
([arXiv:1701.02048](https://arxiv.org/abs/1701.02048), Proposition 1.5) and
Silver's prime reflection theorem hold for every `n` and give the non-strict
bound. The criterion here gives a strict conclusion under a hypothesis that is
explicit for every `N`. The method is Bohman and Peng's.

## Proof outline

The proof follows an unpublished draft (10 December 2026), which is not in
this repository. Its Theorem 2 is the classification.

1. **Paired insertions** (`LonelyRunner/`, 9 files). If every hole `N − d` is
   replaced by a multiple `k (N − d)` with `2 k d < N`, the set is tight if
   and only if the gcd test holds (`LonelyRunner.tight_iff_gcd`, any number of
   holes). Sufficiency uses Dirichlet approximation. For the converse, a
   failing gcd test yields an explicit rational time that beats `1/N`. This
   needs a prime in `(n, 7n/5]` for every `n ≥ 8`
   (`LonelyRunner/PrimeGap.lean`). Chebyshev-type estimates give it for
   `n ≥ 2^24`; a chain of 45 primes from 11 to 18,992,161, each proved prime
   in Lean, covers the smaller `n`.
2. **Forcing the pairing** (`Reduction/`). If `256 r ≤ N` and `V` is not
   strict, every hole has a partner as in (G) (`Reduction.small_partner`).
   Near a rational whose denominator is a hole, the retained speeds leave a
   set of good times of known length, and each inserted speed can spoil only
   a bounded part of it. For `N ≤ 2^100` this is a direct estimate plus five
   finite computations run in Lean's kernel (`Reduction/Disc/`). For
   `N > 2^100` (`Reduction/Large/`), put `s = ⌊log₂ N⌋`. If
   `100 (1 + s) r ≤ N`, the same test works, using `q/φ(q) ≤ 1 + s`.
   Otherwise there is no non-strict `V` at all. Call a hole `q` *regular* if
   `q/φ(q) ≤ 8` and its primes above 100 contribute at most `7/5` to that
   ratio. Moment bounds through Euler products show that at most `r/200000`
   holes are irregular. Every regular hole has a partner; take its least
   multiplier. A recursion, using a sieve over the primes below 100, bounds
   the number of regular holes with least multiplier at least `t` in terms of
   the number with least multiplier below `t′`. Applied along
   `(t, t′) = (2,4), (4,14), (14,69), (69,100), (100,100)`, it gives five
   inequalities which, with the bound on irregular holes, have no solution.
3. **Conclusion** (`Reduction/Bridge.lean`). Steps 1 and 2 give the theorem.

Differences from the draft: `1 < N` instead of `N ≥ 3`; (G) as "every hole
has a partner" instead of a bijection, which is equivalent for a set of
`N − 1` positive integers; for `N ≤ 2^100`, kernel computations instead of a
list of 81,993 cases; for `N > 2^100`, Euler products truncated at 100 instead
of 1024, and no prime counting.

Lean and Mathlib `v4.36.0`. No `native_decide` and no added axioms; the only
`sorry`s are the two placeholders in `Challenge.lean`. The proofs use nothing
from the literature that is not in Mathlib. `Reduction/Statement.lean` repeats
the five definitions of `Challenge.lean` character for character.

## How it was made

AI agents of two systems did the work: Claude (Anthropic; models
`claude-opus-5-5` and `claude-fable-5-2`, in Claude Code) and Codex (OpenAI;
model `gpt-6.2-astra`). The session logs show Claude sessions writing the Lean
files and Codex sessions editing the draft; how the mathematics was divided
between them was not recorded. No human wrote the proofs or checked them line
by line. Two separate AI sessions checked the Lean statement against the
draft, and the statements were tested by exact computation on small cases
before the proofs were written.

## Checks

- **Palomar's mechanical verification** runs on GitHub for every push to
  `main` ([workflow](.github/workflows/palomar-preflight.yml)); the results
  are under the repository's Actions tab. It passed on commit `44092a8`:
  Comparator accepted both statements, with Lean's kernel, con-ron and nanoda.
  Later commits changed only prose, metadata and comments.
- **Maintainer's run**, 10 December 2026: a full build from a clean clone on
  Linux (18,359 jobs), and `lake comparator` accepted both statements without
  its sandbox. [VERIFICATION.md](VERIFICATION.md) has the details.

To repeat (the last step needs Linux with `bwrap`; elsewhere add
`--no-sandbox`):

```bash
python3 scripts/check-sources.py
lake exe cache get
lake build
python3 scripts/check-build.py
scripts/verify-comparator.sh
```

## Licence

MIT, see [LICENSE](LICENSE). Copyright 2026 Alejandro Alvarez.
