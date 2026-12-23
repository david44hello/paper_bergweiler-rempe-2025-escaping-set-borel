# Bergweiler and Rempe's (2025) Borel Complexity Problem for Escaping Sets Has a Negative Answer

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/PQDEN.ENJSK  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550559  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24920877  
**Preprint (Hexagon):** https://hexagonmath.org/2612.00665

## Abstract

We answer negatively the Borel complexity problem of Bergweiler and Rempe (2025) for escaping sets of transcendental entire functions, obtaining exact Borel complexity across escaping, bungee, fast-escaping, and bounded-orbit sets and generalizing Lipham's topological classification of zero-dimensional J(f) \ I(f) to arbitrary transcendental entire functions. The proof of the main theorems is self-contained and driven by an explicit hyperbolic-metric dip lemma on the twice-punctured plane.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bergweiler-rempe-2025-escaping-set-borel/tree/v2.02/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000012&version=1 ). All 8 checked statements (Theorems 1.1 and 1.4, Theorem 1.5 without the last column of Table 1, Corollaries 1.2 and A.3, Lemma 3.1, and Proposition A.2) are proved unconditionally using only Lean's three standard axioms. Corollary 1.3, Theorem 1.6, and the last column of Table 1 are not formalized as stated.

## Contents

- `paper/Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3.pdf` — preprint PDF (`v3`, 27 pages, US Letter).
- `paper/Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3.tex` — complete standalone LaTeX source.
- The Lean 4 formalization stands unchanged at tag [`v2.02`](https://github.com/david44hello/paper_bergweiler-rempe-2025-escaping-set-borel/tree/v2.02).

## Rights

All rights reserved for the preprint PDF and LaTeX source. The Lean 4 formalization at tag `v2.02` carries its own open-source license.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (114 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 12:49:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:22:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
