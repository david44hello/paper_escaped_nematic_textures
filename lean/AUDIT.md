# Axiom dependencies

Lean reports below cover all 43 declarations in [the claim map](CLAIM_MAP.tsv). The comparator roster contains 43 of them. Each line number refers to the map.

Each dependency list must be a subset of `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses remain part of the theorem even when the list is empty. See the scope and notes in the map for the assumptions.

## Reproduce the check

Start with a fresh checkout, Bash, Python 3.9 or later, Git and elan. From `lean/` run `bash scripts/check.sh`. Allow network access for the pinned toolchain, packages and mathlib cache on first use. The final line should be `PASS Build, source checks and mapped axiom reports.`

The command checks the frozen inputs, scans the Lean sources, builds `Nematic` and `RegistrySolution`, runs `lake env lean PrintAxioms.lean` on the compared declarations and probes the remaining declarations through standard input. It compares the reports with this file. The source scan alone (`bash scripts/check.sh --scan`) runs without Lean.

Run `lake comparator` and `lake comparator --paranoid` separately from the same directory to check the solution against `RegistryChallenge.lean`. Only the Challenge contains open proofs. Comparing the Lean statements with the paper requires reading them.

For optional native replay run `bash scripts/kernel_replay.sh`. This repeats the build and audit, then runs `leanchecker` and `leanchecker-paranoid` on the compiled `Nematic` modules with one thread each. This step does not check a separate export or certify coverage of compiler-generated helpers.

## Reports

| Map line | Lean declaration | Scope | Comparator | Axioms |
| ---: | --- | --- | --- | --- |
| 2 | `Nematic.Divergence.pointwise_calibration` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 3 | `Nematic.CompactSystem.PhiStar_jacobian` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 4 | `Nematic.Global.point_defects_local` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 5 | `Nematic.Global.bounded_extension` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 6 | `Nematic.Global.finite_system` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 7 | `Nematic.keff_closed` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 8 | `Nematic.Pair.opposite_charges` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 9 | `Nematic.Pair.dependence` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 10 | `Nematic.Pair.recovery_profiles` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 11 | `Nematic.Sphere.fiber_ratio_limit` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 12 | `Nematic.Sphere.square_normalization` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 13 | `Nematic.Cylinder.escape_law` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 14 | `Nematic.SignedTilt.signed_law` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 15 | `Nematic.SignedTilt.uniform_law` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 16 | `Nematic.SurfaceTrace.theorem2b` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 17 | `Nematic.SurfaceTrace.sphere_bounds` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 18 | `Nematic.SurfaceTrace.satellite` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 19 | `Nematic.Spectral.core_volume` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 20 | `Nematic.Infinite.defect_cores` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 21 | `Nematic.Sharpness.direct_minimizers` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 22 | `Nematic.Sharpness.direct_onsets` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 23 | `Nematic.Sharpness.ball_bounds` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 24 | `Nematic.Sharpness.ball_onsets` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 25 | `Nematic.Box.remark_one_M` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 26 | `Nematic.PhysicalScale.soliton_decay` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 27 | `Nematic.PhysicalScale.soliton_compact` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 28 | `Nematic.PhysicalScale.zero_field_nonconstant` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 29 | `Nematic.Stationary.dissipation_modes` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 30 | `Nematic.Stationary.time_ceilings` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 31 | `Nematic.Stationary.sharpness` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 32 | `Nematic.Stationary.baseline_limit` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 33 | `Nematic.Stationary.material_gains` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 34 | `Nematic.Active.decay` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 35 | `Nematic.Active.stationary` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 36 | `Nematic.Active.ceilings` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 37 | `Nematic.schur_criterion` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 38 | `Nematic.Sphere.integral_pairingMin_eq_dual_iff` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 39 | `Nematic.Sphere.Rectangle.integral_eq_iff_ratios` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 40 | `Nematic.Cylinder.automatic_A2` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 41 | `Nematic.Sharpness.Slab.slab_spectrum` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 42 | `Nematic.Stationary.wall_strain` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 43 | `Nematic.Hedgehog.radial_minimum` | PROVED GIVEN (see map) | yes | `Classical.choice`, `Quot.sound`, `propext` |
| 44 | `Nematic.Sharpness.Slab.slab_field_thresholds` | PROVED | yes | `Classical.choice`, `Quot.sound`, `propext` |

Copyright (C) Dave Goel 2026–now. See LICENSE.
