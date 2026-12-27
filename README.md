# No Defect-Free Periodic Texture Beats Escape into the Third Dimension in Nematic Capillaries with Suitable Elastic Constants

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/XLZKR.GQNHG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25697381  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25667732

## Abstract

The elastic energy of a nematic liquid crystal has different constants for splay, twist and bend, and many sharp results on its defects are known only when the constants are equal. We construct an explicit calibration for unequal constants: after a divergence is added, the energy density is bounded from below, point by point, by a topological flux. This has three main consequences. First, it gives a short proof, without Cartesian currents, of the least energy of a pair of opposite point defects, which Giaquinta, Modica and Souček found in 1990, and it gives an explicit lower bound for every finite system of point defects. Second, in a cylindrical capillary the textures that escape into the third dimension, a mechanism found by Cladis and Kléman and by Meyer, minimize the energy among all three-dimensional textures that are periodic along the axis and free of defects, and not only among the axisymmetric ones. This holds for strong perpendicular anchoring if the splay constant is at most the twist constant, and for strong circular anchoring if it is at least the twist constant. Third, shifting the saddle-splay term gives sufficient conditions, on domains of any shape, for the stability of the uniform state in a magnetic field. We also treat colloidal particles of any genus, defect cores of finite size and chiral solitons. For flowing nematics with all six Leslie viscosities we split the viscous dissipation into independent modes and bound the dissipation and the enstrophy that a stationary active flow between no-slip walls can sustain. For two standard nematics the bound on the enstrophy is more than four times smaller than the one that uses only the smallest viscosity.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_escaped_nematic_textures/tree/main/lean (checked with `lake comparator` and `nanoda 0.4.32`). All 4 main theorems (Theorems 1–4, all 11 lettered parts, and Remark 1) are covered across 43 compared statements in `lean/RegistryChallenge.lean`: 25 proved directly and 18 proved given explicit typed inputs passed as theorem inputs that are not formalized in Lean (classical smooth density and degree theorems of Schoen–Uhlenbeck, Brezis–Nirenberg, Brezis–Coron–Lieb, and Brewster–Mitrea–Mitrea–Mitrea; classical exterior Green, Gauss divergence, Gauss–Bonnet, Lipschitz Sobolev chain rule, and Dirichlet Poincaré identities; Daners' Robin eigenvalue bound; and standard Ericksen–Leslie constitutive energy, momentum, and transport balances). No declared axioms beyond Lean's standard foundations and no own-paper steps are assumed. Experimental measurements, numerical simulations, plots, and unformalized tables are outside the Lean comparison; see [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact theorem table, hypotheses, and reproduction instructions.

## Contents

- `paper/escaped_nematic_textures_and_calibrations_v2.pdf`: the paper (v2, 23 pages).
- `paper/escaped_nematic_textures_and_calibrations_v2.tex`: its LaTeX source.
- `paper/fig1_dipole_calibration.pdf, paper/fig4_computations.pdf, paper/fig2_capillaries_and_cores.pdf, paper/fig3_solitons_and_active_flow.pdf`: the figures.
- `lean/`: Lean 4 formalization of the paper's results (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`, `third_party/Apache-2.0.txt`: licensing terms and notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `third_party/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_escaped_nematic_textures/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_escaped_nematic_textures/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (276 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 20:17:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981886** (`2026-12-27 20:39:06 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_escaped_nematic_textures/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_escaped_nematic_textures/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 21:30:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981746** (`2026-12-26 22:34:42 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_escaped_nematic_textures/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_escaped_nematic_textures/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (276 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 21:25:58 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981890** (`2026-12-27 21:45:01 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_escaped_nematic_textures/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_escaped_nematic_textures/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 20:45:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981890** (`2026-12-27 21:45:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
