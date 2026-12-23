# Signed potentials and five-column certificates for random binary edit distance

**Jiarui Xu** · Working paper · 23 December 2026 · Version 2.0 · Unrefereed

[Paper (PDF)](width-eight/paper/main.pdf) · [LaTeX and build instructions](width-eight/README.md) · [Release v2.0](https://github.com/kryptonite309/binary-edit-distance-squares/releases/tag/v2.0) · [Lean replay](width-eight/lean/README.md)

For two independent uniform binary strings of equal length, give insertion, deletion and substitution unit cost. Let $C_{91}$ denote the limiting expected edit distance per letter. Theorem 1.1 gives

$$C_{91}>\frac{1317}{4664}\approx 0.2823756432.$$

The width-eight test uses five entries for each of 448,333,724 oriented width-seven states. A grouping calculation and a direct enumeration check the same integer table. The direct check gives a minimum paired potential of 64 and residual at least $131465576788507/2^{48}$.

## Reproduce the result

Download the four named files and [DISTRIBUTION.sha256](https://github.com/kryptonite309/binary-edit-distance-squares/releases/download/v2.0/DISTRIBUTION.sha256) from [v2.0](https://github.com/kryptonite309/binary-edit-distance-squares/releases/tag/v2.0). Compare them with the [committed checksums](DISTRIBUTION.sha256) using SHA-256. The automatic GitHub source archives omit the numerical inputs.

On Linux, extract [Xu-supplement-rad7m.zip](https://github.com/kryptonite309/binary-edit-distance-squares/releases/download/v2.0/Xu-supplement-rad7m.zip) and enter the extracted supplement directory. Follow its README for prerequisites and resource estimates.

~~~sh
sha256sum -c SHA256SUMS
python3 -IB verify.py small
python3 -IB verify.py inspect
~~~

These commands check a smaller example, file integrity, scalar inequalities and agreement of the recorded results. To rebuild and test the full width-eight table use the CPU or GPU procedure in that README. Keep the reconstructed keys and columns for the [Lean replay](width-eight/lean/README.md).

## Formal check and disclosure

Lean 4.36.0 checks the limiting lower bound in [Grid91.R8.lower](width-eight/lean/large/R8Final.lean). Its [dependency record](width-eight/lean/expected/R8Final.log) lists 116 native decisions, one initial check and 115 intervals. These rely on the Lean compiler and runtime.

The [AI statement and verification scope](width-eight/paper/main.pdf#page=9) describe how the work was prepared. No independent external replication is claimed.

## Previous version

[Version 1.0](https://github.com/kryptonite309/binary-edit-distance-squares/tree/v1.0) proves $C_{91}>2821/10000$ using a different table. The original paper, verification programs and [release files](https://github.com/kryptonite309/binary-edit-distance-squares/releases/tag/v1.0) remain available. The top-level directories paper, supplement and formal belong to that version.
