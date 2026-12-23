# Cryptographic Timestamp Proof — paper_bergweiler-rempe-2025-escaping-set-borel (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bergweiler-rempe-2025-escaping-set-borel (v3)`
- **Proof Package Generated:** `2026-12-23 03:22:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5594fcc6523729974ea8f9bd401b01061195c9340b6fd3c0c921a3e096b60b95`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:22:10 UTC** (signed by DigiCert, serial `0xEC54A0D6B48516FA256A135789E2DCCE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:22 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3_frozen.pdf` | 859,887 | `89aa36048ff5db73a8c8d7347877e787cd669e5e6f49d4be0afad12a65de7684` |
| `Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3.tex` | 139,559 | `397c0a985404c23b053258af73d1f246834fcc7b07da4a95ea1544a9900c9c90` |
| `Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3_source.zip` | 39,478 | `3c08b698e0f5c91e5f615cb61f88584143958c48a3bb08050ec72ccbe0607ca1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5594fcc6523729974ea8f9bd401b01061195c9340b6fd3c0c921a3e096b60b95`) at **`2026-12-23 03:22:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3_frozen.pdf.tsr` certifies `Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3_frozen.pdf` (SHA-256 `89aa36048ff5db73a8c8d7347877e787cd669e5e6f49d4be0afad12a65de7684`) at **`2026-12-23 03:22:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5594fcc6523729974ea8f9bd401b01061195c9340b6fd3c0c921a3e096b60b95`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:22 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3_frozen.pdf.ots` certifies `Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3_frozen.pdf` (SHA-256 `89aa36048ff5db73a8c8d7347877e787cd669e5e6f49d4be0afad12a65de7684`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:22 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550559
- **GitHub:** https://github.com/david44hello/paper_bergweiler-rempe-2025-escaping-set-borel/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550559`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bergweiler-rempe-2025-escaping-set-borel/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bergweiler-rempe-2025-escaping-set-borel`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3_frozen.pdf` and `Goel_Bergweiler_Rempe_Escaping_Set_Borel_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
