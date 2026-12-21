# Signed potentials on edit-distance squares

This is the computational supplement for `cell76d`. The main certificate yields $C_{91}>2821/10000=0.2821$. The small example yields $C_{91}>7/25$. Use unit insertions, deletions and substitutions on independent uniform binary strings of equal length. The integer verifier runs without Lean.

## Inputs

Extract the supplement. The small data are included. Obtain the separate **`cell76d.dz`** (817,594,500 bytes) from the same edition and place it in this directory, or pass its exact path with `--data`. Match the detached manifest to the pinned edition. The expected SHA-256 of the distributed file is `f53d6fffae55a488224d8ac92cde4a67165f31a5f889294a841c4faaae99c327`. The decoded vector digest is `b32fcf3fbf9643e051e3d39e976af0ca5379f988a1863c96548984ca957b0f6b`. Use only the named data. Another potential for the same threshold is a different certificate.

Use a little-endian Linux x86-64 host with Python 3.11 or newer, g++ with GNU C++20 and the standard command-line utilities including cmp and sha256sum. The tested versions were Python 3.12.3 and g++ 13.3.0. There is no GPU, solver, network or third-party Python dependency. Use an executable temporary filesystem with ample space. Plan for 24 GiB available memory and 32 GiB spare disk for the main check. These are conservative planning figures. The small check alone can run separately.

~~~bash
sha256sum -c SHA256SUMS
python3 -IB verify.py small
sha256sum -c PRIMARY.sha256
python3 -IB verify.py main
~~~

An optional `python3 -IB verify.py inspect` validates inputs only. The full commands create fresh scratch directories, print a final PASS line on success and otherwise exit with an error. For a persistent checkpoint, add `--work /path/to/new-work` and repeat with the same directory and `--resume` if interrupted. Use only your own trusted work directory. For an existing data location, `python3 -IB verify.py main --data /path/to/cell76d.dz` verifies that file in place before staging. The large graph is always rebuilt for a fresh run. The computation verifies the given integer proof, not the search that discovered it.

## Evidence map

- `instances/cell76d.json` fixes identity and source hashes. The prices are in `instances/cell76d/cell76d.json` with SHA-256 `649ed8a630f4b8dd3066c446b4e4fe651db3aa3095b55c96e8a089caa893f5fa`. Original project-relative paths are provenance only. No original project directories are needed by this verifier.
- `checks/cell76d.json` binds the two state sequences, receipt identities and direct local examples. The first two entries of each maximizing direction are the incoming changes for bits zero and one. Each following triple contains the zero-based successor index, signed potential and change in distance.
- `gridkit/check/press.cpp` builds the complete square graph. `bracket.py` and `bracket.cpp` bound all orbits by signed rounding and resolve the minimum in the remaining band with exact fractions. `rect.cpp` and `rect.py` grow rectangles one edge at a time. The ordered key files are compared in full. `triangles.py` tests actual short words for the main case. `spot.py` recalculates 259 rows per example, including the minimum and a negative entry.
- A delta-coded input uses `codec.cpp` and `codec.py` to restore signed 24-bit entries. Raw examples additionally use `rational.py` to check every swap orbit over a common denominator. The five-bit example uses the full-width signed table in `cell54.i24`.
- `history.json` provides provenance for comparisons in the paper. Historical tables and formalizations are not prerequisites. All inputs required by the verifier are in the distribution described above.

## Statement on the use of AI tools

During the preparation of this work, the author used ChatGPT as an assistive tool to explore proof strategies and intermediate arguments, generate Lean 4 formalization and arithmetic verification scripts, assist with literature comparison, and aid in LaTeX drafting and editing. The author directed the project. For this study, the assistance included developing and running the parameter search and certificate checkers with OpenAI Codex. The computational replays are internal checks. No independent external replication is claimed.
