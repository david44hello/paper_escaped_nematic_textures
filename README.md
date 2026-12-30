# No Periodic Texture Beats Escape into the Third Dimension in Nematic Capillaries with Suitable Elastic Constants

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/XLZKR.GQNHG  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25790823  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25667732  
**Hexagon Math:** https://hexagonmath.org/2612.09962

## Abstract

In a thin capillary a nematic liquid crystal can avoid a line defect on the axis: its molecules turn toward the axis and escape into the third dimension. This has been known for more than fifty years, but only for equal elastic constants was it proved that no other three-dimensional texture has less energy. We prove it for unequal constants, among all textures that are periodic along the axis, with or without defects. We assume that the wall fixes the molecules, and that the splay constant is at most the twist constant if they stand perpendicular to the wall, and at least the twist constant if they lie along circles. The bend constant is arbitrary. For a perpendicular wall and softer twist we prove a lower bound, and we compute where the escaped texture becomes unstable against twist. The proof is a calibration: up to a divergence, the energy density is bounded from below at every point by a topological flux. It also gives bounds for finite systems of point defects, among them the least energy of a pair, which Giaquinta, Modica and Souček found in 1990. We add results on colloidal particles, magnetic fields, chiral solitons and active flows.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_escaped_nematic_textures/tree/main/lean (checked with lake comparator and nanoda 0.4.32). The comparator checked 43 Lean statements, which cover all parts of Theorems 1 to 4 and Remark 1. Of these, 25 are proved outright, and 18 are proved with cited theorems or physical balance laws as explicit hypotheses, which Lean does not prove. No step of this paper is assumed, and there are no custom axioms. The hypotheses are listed in lean/README.md. Not formalized: Theorem A and Propositions 1 to 4, which are new in version 3, the stability integral and the free ends in Sections 4.3 and 4.4, the conjecture, the measured constants, the tables and the numerical computations.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_escaped_nematic_textures/

## Contents

- `paper/escaped_nematic_textures_and_calibrations_v3.pdf`: the paper (v3, 37 pages).
- `paper/escaped_nematic_textures_and_calibrations_v3.tex`: its LaTeX source.
- `paper/fig_front_capillaries.pdf, paper/fig_front_defects.pdf, paper/fig_constants.pdf, paper/fig_saddle_splay.pdf, paper/fig_cores.pdf, paper/fig_solitons_flow.pdf, paper/fig_computations.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `third_party/`: required license texts for earlier or third-party material.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_escaped_nematic_textures/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_escaped_nematic_textures/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 12:35:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982308** (`2026-12-30 12:43:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
