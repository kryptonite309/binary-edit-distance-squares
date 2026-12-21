# Record of the width-seven Lean check

[Theorem output](result.txt) · [Row ranges and dependencies](coverage.json)

Lean 4.36.0 checked `Grid91.Cert.cell76d.result` with conclusion $2821/10000<C_{91}$. The constant uses independent uniform binary inputs of equal length, with cost one for insertion, deletion and substitution. This is the lower bound in Theorem 1. The record makes no claim about formalizing every result of the paper.

The 91 half-open intervals in `verified_ranges` partition the 448,333,724 rows, starting at index zero. The original theorem output lists `propext`, `Classical.choice`, `Quot.sound` and 92 native decisions. One native decision checks the table shape and 91 check sections of the table. This relies on Lean's native compiler and runtime.

External scripts checked the correspondence between the encoded data and the Lean input. The record includes digests of the [prices](../supplement/instances/cell76d/cell76d.json), compressed data, decoded signed potential and ordered keys. These checks and the Lean run were internal.

This directory contains a transcript and a machine-readable summary. The [two integer verification procedures](../supplement/README.md) reproduce the numerical certificate without Lean. Rebuilding the Lean proof requires additional generated modules and data outside this release.
