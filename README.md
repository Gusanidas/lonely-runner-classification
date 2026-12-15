# Tight Lonely Runner sets near the consecutive speeds

**AI-assisted work.** Claude (Anthropic) and Codex (OpenAI) contributed to the mathematics, Lean proofs, and text under Alejandro Alvarez's direction. The work has received local machine checks. Human peer review is pending.

This is the version 2 candidate for the [registered Palomar classification](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000014&version=1), PALOMAR-2026-12-13-000014. Its base is the registered [version 1 commit](https://github.com/Gusanidas/lonely-runner-classification/tree/05bdb432f9f07084948ce632e833b5ee309d1049). Version 2 extends the registered allowance from $256r\le N$ to $29r\le N$.

## The classification

One of $N\ge2$ runners is at rest. The other $N-1$ speeds form a set $V$ of distinct positive integers, of which $r$ are at least $N$. Equivalently, $r$ speeds were removed from $\{1,\ldots,N-1\}$ and $r$ integers at least $N$ were inserted, with no bound on their size.

Write $L(V)=\max_t\min_{v\in V}\lVert vt\rVert$, with distance to the nearest integer. Under $29r\le N$, one has $L(V)\ge1/N$. Equality holds precisely when every missing speed $q=N-d$ has a partner $kq\in V$, with $k\ge2$, $2kd<N$, and $\gcd(F,q)>1$ for every integer $d\le F<kd$. In this range the partner relation gives a bijection between the holes and the insertions. All other such sets have $L(V)>1/N$. For $2\le N<29$ the edit allowance forces $r=0$. At $N=8$, replacing 6 by 12 gives $L(V)=1/8$ with $2kd=N$, so the strict product criterion cannot hold universally at edit fraction $1/8$.

The two-prime criterion from version 1 is also compared. A set $V\ne\{1,\ldots,N-1\}$ of $N-1$ positive integer speeds, all at most $M$, has $L(V)>1/N$ if there are primes $p<q<2N$ with $N+\lfloor M/2\rfloor\le p$.

The two compared statements are in [Challenge.lean](Challenge.lean), which imports Mathlib alone. [Solution.lean](Solution.lean) exports their proofs. The classification concerns the designated stationary runner.

## What advances the proof

- [Reduction/Third/Classification.lean](Reduction/Third/Classification.lean) supplies the intermediate one-in-128 classification. This handles the sparse branch of the one-in-32 argument.
- [Spectrum/Task1](Spectrum/Task1) controls the cost of a single insertion across several rational boxes using its common frequency. A finite set of checkable profiles forces a preliminary partner for each eligible hole. [Spectrum/Task2](Spectrum/Task2) proves the numerical certificates and the bounded-range prime supply in Lean.
- [Spectrum/Task3/Classification.lean](Spectrum/Task3/Classification.lean) restores the original small product at bounded counts and closes the remaining large-count branch by counting regular holes and their possible multipliers. [Spectrum/Assembly.lean](Spectrum/Assembly.lean) combines the cases.
- In the one-in-32 proof, the paired gcd theorem proves equality, including sufficiency of (G). A changed top speed yields a strict witness. [Spectrum/Task5/Classification.lean](Spectrum/Task5/Classification.lean) records the weak separation bound and the density obstruction as well as the classification.
- [Spectrum/Task29/Complete.lean](Spectrum/Task29/Complete.lean) closes the added strip $29r\le N<32r$. It combines sharpened window certificates, finite and bounded-range restoration, and a large-count obstruction based on regular-hole estimates and adaptive counting inequalities.

The registered, paired sufficiency argument adapts Goddyn and Wong's Theorem 3.1. Zhang's one-entry classification contains the case $r=1$. Silver's two-edit classification and Bonfioli's two-edit results overlap the case $r=2$. Besson proved the converse for doublings and for the multiplier 3, and Peng answered Zhang's questions for a fixed number of edits. Version 1 proved the classification for $256r\le N$; version 2 adds $29r\le N<256r$. The wider allowance applies to arbitrary simultaneous edits. The companion exact low-spectrum result has its own statement and submission package. The two-prime proof continues the methods of Bohman and Peng. [Goddyn and Wong](https://doi.org/10.5281/zenodo.8275490) · [Zhang, v3](https://arxiv.org/abs/2608.13599v3) · [Silver](https://doi.org/10.5281/zenodo.24641893) · [Besson I](https://doi.org/10.5281/zenodo.21339534), [II](https://doi.org/10.5281/zenodo.21393876) · [Peng](https://doi.org/10.5281/zenodo.24363090) · [Bonfioli](https://doi.org/10.5281/zenodo.24531062) · [Bohman and Peng](https://arxiv.org/abs/2109.09860)

## Reproduce

Lean and Mathlib are pinned to v4.36.0. From this directory:

```sh
python3 -B scripts/check-sources.py
lake exe cache get
lake build
python3 -B scripts/check-build.py
python3 -B scripts/check-kernel.py
scripts/verify-comparator.sh --use-existing-cache
```

On macOS add `--no-sandbox` to the last command. It still runs the comparator, Lean's kernel, NanoDa, and con-ron. Linux with `bwrap` can run the sandboxed version. See [VERIFICATION.md](VERIFICATION.md) for local results and [PROVENANCE.md](PROVENANCE.md) for the source record.

MIT, copyright 2026 Alejandro Alvarez. [Licence](LICENSE)
