# Maximum resistance denominators for 19 and 20 unit resistors

The largest possible denominator of a resistance in lowest terms is **22,233** for exactly 19 unit resistors and **39,918** for exactly 20. Each resistor must lie on a simple path between the two terminals. Parallel resistors are allowed. These are the two specific values Hugo Pfoertner conjectured in 2021. The question of when the largest numerator and denominator first differ remains open here. [OEIS A340708](https://oeis.org/A340708) · [Network definition](https://oeis.org/A337517) · [Left to Solve target](https://lefttosolve.com/p/oeis-a340708)

[Read the four-page research note](paper/A340708-resistor-denominators.pdf). It shows the two attaining circuits, explains why every denominator divides a spanning-tree count, and lists all ten graphs that need individual terminal checks. The [witness data](evidence/lower-witnesses.json) and [470 terminal fractions](evidence/pairs.tsv) use integer numerators and denominators.

## Verify the Lean proof

Install Python 3 and [Elan](https://lean-lang.org/install/). Run the following from this directory on a machine with the Lean toolchain on its PATH.

```sh
sh verify.sh --fetch-cache
```

On later runs, `sh verify.sh` reuses the Mathlib build. The scripts still compile all 53 proof and control modules from the supplied Lean source in a fresh directory. The first run also fetches the exact Mathlib dependencies. The proof uses Lean 4.27.0 and Mathlib revision `a3a10db0e9d66acbebf76c5e6a135066525ac900`. On the original Mac the certificate table and graph cases alone took about 45 minutes, with one Lean process at a time. The table check used about 6.4 GB of memory.

The verifier checks the source hashes and matches the circuit definitions to the frozen upstream statement. It then checks the exact conjunction independently of its name and prints the axioms. The expected last lines are:

```text
'OMA.S_oeis_a340708.main' depends on axioms: [propext, Classical.choice, Quot.sound]
Verified both exact maxima against the catalog definitions.
```

The lower bound gives a circuit at the claimed value. The upper bound covers every circuit permitted by the original definition. The Lean proof checks the degree-based reductions, the exhaustive cases and the voltage certificates itself. The provided terminal-fraction table comes from a separate graph enumeration.

## Files and credit

- [Statement.lean](A340708F/Statement.lean) contains the original network definitions. The reference copy in [vendor](vendor/catalog-statement.lean) is separate and is never imported.
- [Bridge.lean](A340708F/Bridge.lean) connects the current equations to an integer determinant. [DPSound.lean](A340708F/DPSound.lean) proves the rules that bound a graph from its degree list. [EnumSem.lean](A340708F/EnumSem.lean) proves that the finite checks cover every relevant graph. [Main.lean](A340708F/Main.lean) joins these results.
- [Controls.lean](A340708F/Controls.lean) checks examples with both correct and deliberately damaged data.
- Rainer Rosenthal created A340708. Hugo Pfoertner stated the two numerical conjectures. The contributor [retiredrats](https://github.com/lefttosolve2/open-math-agents/pull/121225) supplied the formal statement. [Air-crypto](https://github.com/lefttosolve2/open-math-agents/pull/175551) contributed both attaining circuits and their Lean verification. The copied Lean files retain the upstream [notice](vendor/NOTICE) and [license](vendor/LICENSE).
- AJ Ghergich directed the work. Codex with GPT-6.2 Astra developed and checked the computer-assisted upper bounds. Claude Code with Fable 5.2 formalized the upper bounds and combined them with the earlier witnesses. The note was prepared with AI assistance.
- Related prior work includes Zhao Hui Du’s counts of distinct resistances and Carles Marín Muñoz’s extremal spanning-tree results. [Resistance counts](https://oeis.org/A337517) · [Spanning-tree paper and data](https://doi.org/10.5281/zenodo.24561280)
