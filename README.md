# Slow Particles Scatter Like Hard Disks in the Mean at Every Positive Coupling in Symmetric Above-Critical 3D φ⁴ Theory

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/QSVBT.LVNBQ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25680190  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25629356

## Abstract

We study how two of the lightest particles of the φ⁴ quantum field theory in three space-time dimensions act on each other, for every positive coupling and every mass above the critical one, without a linear term. We prove that they scatter, also into other directions. Slow ones scatter like hard disks in quantum mechanics: for pairs without angular momentum, a logarithmically weighted mean of the scattering strength 1 - Re s₀(k) at small momenta has the same limit as for hard disks of any fixed positive radius, for every positive coupling, however small. The same law holds for the scaling limit of the Ising model in three dimensions above its critical temperature, where nothing is small. In two dimensions, for every coupling λ > 0, if the vacuum is unique and there is a mass gap, two of the lightest particles scatter too, and the phase of two slow particles tends to -1 in the mean. For weak coupling it was known that the scattering matrix is not the identity, and there Bros and Iagolnitzer found the law for slow particles, for the amplitude itself. Our law is one for mean values, but it holds for every positive coupling. We use that all states of these theories consist of particles, and that the lightest particle is unique, which was proved in earlier papers. The proof has two parts. An inequality of Huang for random currents gives a strict bound for the four-point function that does not depend on the lattice spacing. Near the threshold, below the physical cut, the derivative of the amplitude with respect to the energy is asymptotic to the squared norm of a state. Computing this norm gives a differential equation for the negative reciprocal of the amplitude. This state consists almost completely of two distant particles, so its norm can be computed.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/tree/main/lean

## Contents

- `paper/3d_phi4_hard_disk_slow_scattering_v3.pdf`: the paper (v3, 34 pages).
- `paper/3d_phi4_hard_disk_slow_scattering_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 13:10:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981555** (`2026-12-25 13:26:39 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:00:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981756** (`2026-12-26 23:49:34 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:05:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
