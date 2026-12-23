# Width-eight Lean replay

This companion to *Signed potentials and five-column certificates for random binary edit distance* checks the lower bound
$C_{91}>1317/4664$ at unit edit costs for two independent, uniformly distributed binary words of equal length. It is a research draft for review. The proof uses **native decisions**. It does not qualify as a proof using only the three standard axioms.

## Scope

- [Problem91](proof/Problem91.lean) fixes edit distance, the ordered-pair sum, the rate and its infimum. [Base91](proof/Base91.lean) proves convergence to this same infimum. [Theory91](proof/Theory91.lean) links a valid book to the strict inequality for the limit.
- [Engine91](proof/Engine91.lean) contains the executable definitions. [Extend91](proof/Extend91.lean), [Scores91](proof/Scores91.lean) and [Margin91](proof/Margin91.lean) handle the oldest letters, all seven admissible increment pairs, and directional minima. [Reflections91](proof/Reflections91.lean), [Cover91](proof/Cover91.lean) and [Packed91](proof/Packed91.lean) cover complement, exact reversed states, interval coverage and the lookup interface. A table hit compares both arms with the decoded row. The C++ page encoder makes no logical assertion.
- The general [conclusion](proof/Finish91.lean) and the fixed [implication](large/R8Data.lean) from a successful test to the bound use only `propext`, `Classical.choice` and `Quot.sound`. [The final theorem](large/R8Final.lean) `Grid91.R8.lower` has no table hypothesis. It also uses **116** Lean native decision axioms. One checks the start, dimension and price symmetry. The other 115 cover every index from $0$ through $448\,333\,723$. This entails trust in the compiler, generated code and execution environment. See the [dependency output](expected/R8Final.log).
- Lean rounds the exact rational multiple of each signed successor value upwards, at scale $2^{48}$. The direct C++ check rounds a coefficient outwards before multiplying. These safe bounds can differ. The gap printed by `Start` is for one example, not a certified global minimum. The Lean theorem does not certify a search heuristic, exact optimizing row, running time, optimality of the table, or correctness of the GPU or C++ generators.
- The smaller [example](small/F4Final.lean) concerns $691/2500$. This script uses two native decisions for it. A separate pure-kernel development proves the same smaller bound using a different packing.

## Reproduction

Use Linux x86-64, Python 3.11 or later, GNU C++20, Lean 4.36.0 including `leanc` and the pinned Mathlib checkout. Unpack the archive to a normal directory. Run commands from that directory. Only the dependency setup needs a network connection on a fresh machine. No model service is needed. Use new, separate, writable work directories outside this source tree.

```sh
sha256sum -c SHA256SUMS
python3 -IB replay.py --check
lake exe cache get
lake env python3 -IB replay.py --width 4 --work /scratch/lean4 --jobs 2
```

The first two checks cover source integrity and interval endpoints only. The small test contains all of its inputs. Expected controls include the 36 extensions of one row and the rejection of a zero potential, an empty table, an empty price table and a wrong address.

For width eight use the **numerical supplement** distributed alongside this archive. In its `supplement/` directory follow its README and run `GPU=1 DENSE_DECODE=1 bash verify-eight.sh rad7m`, or the CPU alternative `GPU=0 bash verify-eight.sh rad7m`. Retain the new work directory printed by that script. The two files needed from that directory are `keys` and `eq7m.cols`. Their lengths are 3,586,669,792 and 8,966,674,480 bytes. The fixed digests are in [large/layout.json](large/layout.json). Set `NUMERIC` to the absolute path of this work directory. Back in the Lean source directory run

```sh
lake env python3 -IB replay.py --width 8 --keys "$NUMERIC/keys" \
  --columns "$NUMERIC/eq7m.cols" --work /scratch/lean8 --jobs 8
```

The script generates 287 data modules and checks their source hashes. It compiles the actual Lean evaluator and imports it as a shared library. The program then checks the individual intervals and the final theorem. Look for `PASS Grid91.R8.lower rows 448333724 native decisions 116` and the file `run.json`. The number of workers is adjustable. No GPU is needed for the Lean stage. Plan for at least 50 GiB of *additional* scratch for that stage, separate from the original reconstruction and dependencies. The test machine had about 93 GiB of Linux memory available. A previous work directory is reusable only with the same inputs and tools. Rerun the same command to resume, or choose an empty work directory for a clean build.

## Provenance

The earlier [width-seven paper and computation](https://github.com/kryptonite309/binary-edit-distance-squares/releases/tag/v1.0) concern a different potential. These checks and the Lean run were internal.
