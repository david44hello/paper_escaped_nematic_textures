<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The dipole statements require no external hypotheses. The capillary result uses two classical theorem inputs listed below. They are not proved here.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof terms type-check in Lean. | Passed |
| nanoda | An independent checker accepts the exported proofs. | Passed |
| Comparator | The proved theorems agree with the separate Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_escaped_nematic_textures/
<!-- LIVE-LINKS-END -->

# The nematic dipole infimum and capillary escape using approximation and degree on the sphere

Dave Goel

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_escaped_nematic_textures).

## Scope of the proofs

This comparison covers the dipole infimum, saddle-splay independence and thin-tube approximation from Theorem 1(b), and the strong-anchoring result in Theorem 2(a). The two dipole statements have no outside inputs. The cylinder theorem has two explicit classical hypotheses. These two inputs are not proved here. There are no custom Lean axioms.

| Lean declaration | Result |
| --- | --- |
| `Nematic.Pair.recovery_profiles` | For any two distinct sites, unit far field, positive bulk constants and arbitrary saddle-splay coefficient, there are competitors supported in arbitrarily thin tubes relative to the far field, smooth outside the two sites, with degrees +1 and −1 at the specified sites and arbitrarily small energy error. The energy outside the inner tube is also arbitrarily small in absolute value. |
| `Nematic.Pair.opposite_charges` | Take distinct sites p and n, positive bulk moduli and arbitrary saddle-splay. Directors smooth away from the two sites, with finite Dirichlet integral, degrees +1 at p and −1 at n and the prescribed unit value outside a compact set, have energy independent of saddle-splay. Its infimum is 4π times the effective constant times the distance. No attainment at a positive tube radius is asserted. |
| `Nematic.Cylinder.escape_law` | For the H¹ class and inputs below, the three-dimensional bound holds in both elastic orderings. Outward radial anchoring admits the radial minimizer when splay costs at most twist. Counterclockwise circular anchoring admits the circular minimizer in the reverse ordering. |

For the cylinder the radius, length and three bulk moduli are positive. We allow any real saddle-splay coefficient. H¹ regularity, the prescribed lateral trace, zero charge of the extension across the wall, and either periodic ends or H¹ end-face data with equal calibrated fluxes for both signs define the comparison class. The cylinder proof assumes smooth approximation of H1 sphere maps on the double of a disk and the Brouwer integral formula on that double for maps smooth on each disk. The [reading guide](WHAT_TO_READ.md) explains the inputs and how the proof uses them.

When splay costs at most twist, a Néel field with zero twist in the straight core approaches the infimum. When twist costs at most splay, two Bloch fields with zero splay and opposite twists in the straight core approach the infimum with equal energies. Both constructions apply at equality. The angle satisfies the profile equation on the inner half of the core radius. The closed form, isotropic case, soft-bend limit and automatic absence of charge for continuous fields are outside this selection. This selection leaves the general moment and finite-system estimates, weak anchoring, particles, tensor cores, field and flow results, soliton arguments, the square example and the radial hedgehog outside its comparison. The numerical experiments are also outside its scope. The [full library](https://github.com/david44hello/paper_escaped_nematic_textures/tree/main/lean) has a separate claim map.

## How to verify

Install [Elan](https://github.com/leanprover/elan) and Python 3.10 or later. With Bash on Linux, start in this directory. The project pins Lean and Mathlib. Lake fetches the dependencies and uses the Mathlib cache on the first run.

```bash
bash scripts/check.sh
```

The expected last line is `PASS Build, source checks and mapped axiom reports.` The script checks the file hashes, builds the proof library and runs the declaration checks in `PrintAxioms.lean`. The [claim map](CLAIM_MAP.tsv) has one row per compared statement.

To compare the statements separately, run the following from the same directory on Linux with the [Lean comparator prerequisites](https://github.com/leanprover/lean4) installed.

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

Success ends with `Your solution is okay!` The comparison file `RegistryChallenge.lean` deliberately has one open proof per target. The solution imports the completed library independently. These are the only open proof bodies in this folder. See [the guide](WHAT_TO_READ.md) for additional checks.

Copyright (C) Dave Goel 2026–now. The material in this copy is licensed under [CC BY-NC-SA 4.0](../LICENSE).
