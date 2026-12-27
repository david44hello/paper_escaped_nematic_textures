<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All four main theorems of the paper are proved, given the cited results and energy laws listed below. Those inputs are not proved here. There are zero custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof terms type-check in Lean. | Passed |
| nanoda | An independent checker accepts the exported proofs. | Passed |
| Comparator | The proved theorems agree with the separate Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_escaped_nematic_textures/
<!-- LIVE-LINKS-END -->

# No Defect-Free Periodic Texture Beats Escape into the Third Dimension in Nematic Capillaries with Suitable Elastic Constants

Dave Goel

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_escaped_nematic_textures).

## Scope of the proofs

The comparison covers **43 statements**. Of these, 25 use only the mathematical hypotheses on their data and 18 also take external results or analytical laws as explicit hypotheses. Lean does not prove the cited external inputs or the assumed solution laws in this package. There are no custom Lean axioms. The declaration names, exact scope and inputs are in the [claim map](CLAIM_MAP.tsv). The hypotheses and proof routes are explained in the [reading guide](WHAT_TO_READ.md).

| Paper result | What is proved | Additional inputs |
| --- | --- | --- |
| Theorem 1(a–c) | The moment bound, exact infimum for a pair with shrinking recovery, optimal pointwise ratio and finite-system bound. The pair uses maps smooth away from its two defects. The finite-system bound uses the dual connection length, equal to optimal matching length for finite lists of opposite unit charges. | None. The prescribed charges in the general Sobolev case are part of the problem. |
| Theorem 2(a) | For H¹ fields with outward radial or counterclockwise circular wall values, no charge after extension and periodic ends or matched fluxes on H¹ ends, the bound and the escaped minimizer in the stated ordering. Weak anchoring uses a constant meridional tilt, no charge after extension and periodic ends. | The cylinder proof assumes smooth approximation of H1 sphere maps on the double of a disk and the Brouwer integral formula on that double for maps smooth on each disk. |
| Theorem 2(b) | The charge sum and exterior bounds for a smooth bounded inclusion with connected boundary. The director is smooth off finitely many exterior defects, continuous up to the boundary away from them, anchored to the outward normal and constant off a compact set. All six adapted gradient entries are in L². The general and clear-annulus cases use nonzero local degrees. The single satellite has degree −1 by the proof. | Scalar exterior Green and zero-trace density, an integer degree with the usual boundary laws and its integral formula. The general particle formula also uses Gauss–Bonnet. |
| Theorem 2(c) | The leading projection estimate and the low-gap volume penalty, allowing infinite bulk energy. On a set of infinite volume the global L² condition forces both infinite core volume and infinite bulk energy. | The scalar Lipschitz chain rule. On a finite-volume open set take L₁ > 0 and 0 < η < 1. For L₂ ≥ 0 and L₃ = 0 the boundary is unrestricted. The other case requires L₂ + L₃ ≥ 0 with constant trace, periodicity, zero flux for H² data or the weak identity. The first three alternatives use scalar density or Green’s formula. |
| Theorem 3(a) | Strong and weak field bounds, exact onset levels when all four elastic constants coincide, and comparison with the equal-volume ball. | All four results on bounded Lipschitz domains take the C¹ Gauss divergence formula for the outward unit normal and finite boundary area as an input, including on the comparison ball. Equal-constant sharpness uses the trigonometric chain rule with trace. The ball comparison also uses the Dirichlet Rayleigh bound and Bossel–Daners for Robin data. The Dirichlet isoperimetric proof is included. |
| Remark 1 and Theorem 3(b) | The anisotropic box counterexample, the dilation and energy criteria, the cubic endpoint and zero-field instability. | For the decay alternative we assume integrable chiral and aligning densities and zero integrated null term. The proof derives these properties for compact perturbations. The virial and stability laws assume positive susceptibility, positive quadratic energy and radial stationarity. The zero-field instability uses positive bulk moduli, positive susceptibility, an integrable chiral density, zero integrated null term and a nonconstant director. |
| Theorem 4(a–b) | The six-viscosity decomposition, two long-time ceilings and separate algebraic sharpness. At nonzero activity the reference enstrophy ceiling ζ²/(3η_min²) divided by the new one gives factors 4.36 for MBBA and 4.90 for 5CB, rounded from the printed viscosities. | For stationary flow the energy change over [0,T] is o(T) and the indicated rates are integrable on each finite window. The time-average bounds use the energy equality or the two tested momentum and elastic transport identities with the same additional stress tensor in both. The algebraic results require no external inputs. |
| Theorem 4(c) | For s = t = k = q > 0, positive density and admissible viscosities, energy is nonincreasing up to critical activity and decays exponentially with a positive margin. At interior times assume spatially C² incompressible no-slip flow, strong upward anchoring, a positive cone bound, compatible strain and corotation, and the variational director equation. The energy is continuous with finite integrals through both endpoints. | Mechanical energy balance under forcing, scalar Green and Dirichlet Poincaré. |

The radial hedgehog minimizes the energy for outward radial data on a ball when splay costs at most twist, given the C¹ Gauss divergence formula on that ball. Other comparisons cover the continuous-field criterion for absence of charge, the transverse slab spectrum and thresholds for smooth transverse directors, and vanishing axial strain at a regular no-slip wall point with horizontal normal. The cited linear threshold for purely radial escape is outside the comparison. The pointwise calibration uses the actual divergence for a C² sphere map. The weak proofs use integral identities. The strong cylinder result requires positive dimensions and bulk moduli. The weak law also requires saddle-splay between zero and twice the smaller of the splay and twist constants. At the outward radial wall the radial texture minimizes when splay costs at most twist. At the circular wall the circular texture minimizes when twist costs at most splay. For signed meridional wall data the comparison uses the absolute axial tilt. The library also proves equality of the two polar uniform energies in `SignedTilt.south_value`, outside the comparison.

**Limits of the conclusions.** The alternating-square calculation compares two ways of combining matching and integration. The limiting ratio is 2 − √2. For finite lists, the two orders agree when a common optimal matching exists almost everywhere. The many-defect infimum remains open. When the four elastic constants do not all coincide, the ball comparison concerns sufficient bounds. Constant matrices give sharpness for the dissipation and strain calculations separately. Attainment by smooth no-slip flows is not asserted. The proofs use the energy laws for solutions and do not establish existence of flows. Experimental measurements, numerical simulations, plots, Tables 2 and 4, the other columns of Table 3 and the open questions are outside the Lean proofs.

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

Copyright (C) Dave Goel 2026–now. All rights reserved for the new proofs and documentation. The earlier material in `Nematic/FK/` and the corresponding HubbardCoexistence definitions retain their Apache-2.0 grant. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
