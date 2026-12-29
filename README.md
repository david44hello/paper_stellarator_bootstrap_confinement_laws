# Collisional Losses Cap Stellarator Bootstrap Current at Zero Radial Electric Field; Only Quasisymmetry Reaches the Cap

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/HDLDG.RMTCS  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25737281  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25737280

## Abstract

Particle collisions in a toroidal fusion plasma cause radial losses, and they also drive a current along the magnetic field, the bootstrap current. Without a radial electric field, the usual entropy argument does not connect the two, because their coupling cancels from the entropy production. We prove five exact laws for the local linearized drift-kinetic equation on a smooth toroidal flux surface with irrational rotational transform (Diophantine in laws 1 to 3). The inequalities need no expansion in aspect ratio, ripple, or distance from symmetry. Laws 1 to 4 assume that the radial electric field is zero. (1) For pitch-angle scattering at one particle speed, $`(D_{11}-D_{11}^{(1/\nu)}-D_{11}^{\mathrm{PS}})(D_{33}^{\mathrm{Sp}}-D_{33})\ge D_{31}^2`$ at every collisionality $`\nu`$. Here $`D_{11}`$ measures radial transport, $`D_{11}^{(1/\nu)}`$ and $`D_{11}^{\mathrm{PS}}`$ are its ripple and Pfirsch–Schlüter parts, $`D_{31}`$ measures the bootstrap current, and $`D_{33}^{\mathrm{Sp}}-D_{33}`$ is the loss of parallel conductivity. If the field strength is not constant on the surface, equality at a single $`\nu`$ holds if and only if the surface is quasisymmetric, and then it holds at every $`\nu`$. (2) A matrix form of this inequality holds for several particle species with the linearized Landau collision operator, at common temperature and under explicit solvability hypotheses. (3) The effective helical ripple is bounded above by a weighted mean square of the deviation from quasisymmetry, and the constant is asymptotically sharp for smooth scalar Boozer data. (4) If the field strength is not constant, the ratio $`D_{33}/D_{33}^{\mathrm{Sp}}`$ increases strictly with $`\nu`$ from the circulating fraction to one, between explicit bounds. (5) For any radial electric field, in the model with incompressible drift and under regularity assumptions on the solutions, a similar inequality separates the parts of $`D_{31}`$ that are even and odd in the electric field. Numerical solutions agree with laws 1, 3, and 4 on ten flux surfaces, among them surfaces of W7-X, HSX, and NCSX, with law 5 on six of them, and with a weaker form of law 2, without the ripple term, on five.

## Contents

- `paper/stellarator_bootstrap_confinement_laws_v1.pdf`: the paper (v1, 40 pages).
- `paper/stellarator_bootstrap_confinement_laws_v1.tex`: its LaTeX source.
- `paper/fig1_law1_orthogonal_budget.pdf, paper/fig2_law3_law4_enclosures.pdf, paper/fig3_law5_finite_Er.pdf, paper/fig4_law2_multispecies_loewner.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 03:51:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982103** (`2026-12-29 04:13:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
