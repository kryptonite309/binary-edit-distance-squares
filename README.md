# Signed potentials on edit-distance squares

**Jiarui Xu** · Working paper · 21 December 2026 · Unrefereed

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Release v1.0](https://github.com/kryptonite309/binary-edit-distance-squares/releases/tag/v1.0) · [Verification guide](supplement/README.md) · [Lean check record](formal/README.md)

For two independent uniform binary strings of equal length, give each insertion, deletion and substitution unit cost. Let $C_{91}$ be the limit of the expected edit distance divided by length. Theorem 1 gives the strict bound

$$C_{91} > \frac{2821}{10000} = 0.2821.$$

At each cell of the edit-distance matrix, a finite table assigns a signed potential to each of two directions. An individual value may be negative. Positivity of the sum lets the proof control a complete antidiagonal at a time. Section 4 proves the implication from local inequalities to the limiting mean. Section 7 gives the exact numerical checks.

This paper studies [problem 91a](https://teorth.github.io/optimizationproblems/constants/91a.html). The [earlier alignment-frontier paper](https://github.com/kryptonite309/binary-edit-distance-27503791/tree/4a288bcb7281ad07b3d47254b5466a268129476f) uses a different state space. The present calculation works directly with prefix distances and uses no numerical bound or frontier table from that paper.

## Reproduce the bounds

| Certificate | Width | Oriented states | Strict lower bound | Data |
|---|---:|---:|---:|---|
| `cell54` | 5 | 2,129,858 | $7/25$ | Included in the supplement |
| `cell76d` | 7 | 448,333,724 | $2821/10000$ | [Separate data file, 817,594,500 bytes](https://github.com/kryptonite309/binary-edit-distance-squares/releases/download/v1.0/cell76d.dz) |

Use little-endian x86-64 Linux, Python 3.11 or newer, GNU C++20 and standard command-line tools. The verification is CPU-only. Start from the repository root or unpack the [computational supplement](https://github.com/kryptonite309/binary-edit-distance-squares/releases/download/v1.0/Xu-supplement-cell76d.zip) and enter its parent directory.

~~~bash
cd supplement
sha256sum -c SHA256SUMS
python3 -IB verify.py small
~~~

For the main bound, put `cell76d.dz` alongside `verify.py`. Download it separately even if you used GitHub's source archive. Plan for 24 GiB of available memory, 32 GiB of free scratch space and an executable temporary directory. From `supplement/` run

~~~bash
sha256sum -c PRIMARY.sha256
python3 -IB verify.py inspect
python3 -IB verify.py main
~~~

A successful full check reports 448,333,724 rows and minimizing arm codes $(135967,25401)$. Two integer implementations generate the state order independently and check the table. Both were developed within this project. The [release checksums](DISTRIBUTION.sha256) cover the downloadable paper, sources, supplement and data.

## Formal check and disclosure

An internal Lean 4.36.0 check of `Grid91.Cert.cell76d.result` covered 91 blocks and used 92 native decisions. The compiler and runtime are part of the trust assumptions. The [theorem output](formal/result.txt) and [coverage record](formal/coverage.json) document this check. The executable reproduction path in v1.0 is the integer verification above. The full Lean build is outside this release.

The [AI statement and verification scope](paper/main.pdf#page=9) describe how the work was prepared. No independent external replication is claimed.

## Build the paper

From `paper/` run pdfLaTeX, BibTeX and three further pdfLaTeX passes on `main`. The [source archive](https://github.com/kryptonite309/binary-edit-distance-squares/releases/download/v1.0/Xu-source-cell76d.zip) includes the editable manuscript and the formal check record.
