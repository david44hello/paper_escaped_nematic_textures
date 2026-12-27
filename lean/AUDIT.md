# Axiom dependencies

Lean reports below cover all 3 declarations in [the claim map](CLAIM_MAP.tsv). The comparator roster contains 3 of them. Each line number refers to the map.

Each dependency list must be a subset of `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses remain part of the theorem even when the list is empty. See the scope and notes in the map for the assumptions.

## Reproduce the check

Start with a fresh checkout, Bash, Python 3.9 or later, Git and elan. From `lean/` run `bash scripts/check.sh`. Allow network access for the pinned toolchain, packages and mathlib cache on first use. The final line should be `PASS Build, source checks and mapped axiom reports.`

The command checks the frozen inputs, scans the Lean sources, builds `Nematic` and `RegistrySolution`, runs `lake env lean PrintAxioms.lean` on the compared declarations and probes the remaining declarations through standard input. It compares the reports with this file. The source scan alone (`bash scripts/check.sh --scan`) runs without Lean.

Run `lake comparator` and `lake comparator --paranoid` separately from the same directory to check the solution against `RegistryChallenge.lean`. Only the Challenge contains open proofs. Comparing the Lean statements with the paper requires reading them.

For optional native replay run `bash scripts/kernel_replay.sh`. This repeats the build and audit, then runs `leanchecker` and `leanchecker-paranoid` on the compiled `Nematic` modules with one thread each. This step does not check a separate export or certify coverage of compiler-generated helpers.

## Reports

| Map line | Lean declaration | Scope | Comparator | Axioms |
| ---: | --- | --- | --- | --- |
| 2 | `Nematic.Pair.opposite_charges` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 3 | `Nematic.Pair.recovery_profiles` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 4 | `Nematic.Cylinder.escape_law` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |

Copyright (C) Dave Goel 2026–now. See LICENSE.
