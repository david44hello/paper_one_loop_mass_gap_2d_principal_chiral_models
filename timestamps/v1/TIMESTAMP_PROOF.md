# Cryptographic Timestamp Proof — paper_one_loop_mass_gap_2d_principal_chiral_models (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_one_loop_mass_gap_2d_principal_chiral_models (v1)`
- **Proof Package Generated:** `2026-12-20 18:33:08 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f06ffb1559f2ee968c5c58154eb84472c2d797c4512b00ac56b07adbf03af95b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 18:33:06 UTC** (signed by DigiCert, serial `0xB147C5B032A1C364EE103B1609D239F8`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 18:33 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `one_loop_mass_gap_2d_principal_chiral_models_v1.pdf` | 524,502 | `9ac425f5409c6a371fc1c716dd5ca379f6f8ba3d445ee0a64f83e7ea29bc1954` |
| `one_loop_mass_gap_2d_principal_chiral_models_v1.tex` | 93,577 | `0a990e773aa432eff919f234678b5cfe7976426569f58da6021ca26f4f7a832c` |
| `one_loop_mass_gap_2d_principal_chiral_models_v1_source.zip` | 35,503 | `572965a7aff99c6d7af5d6fd2db68522be53005503cea7cee4578a9ad69ee822` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f06ffb1559f2ee968c5c58154eb84472c2d797c4512b00ac56b07adbf03af95b`) at **`2026-12-20 18:33:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `one_loop_mass_gap_2d_principal_chiral_models_v1.pdf.tsr` certifies `one_loop_mass_gap_2d_principal_chiral_models_v1.pdf` (SHA-256 `9ac425f5409c6a371fc1c716dd5ca379f6f8ba3d445ee0a64f83e7ea29bc1954`) at **`2026-12-20 18:33:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f06ffb1559f2ee968c5c58154eb84472c2d797c4512b00ac56b07adbf03af95b`) — **Pending Bitcoin confirmation — submitted 2026-12-20 18:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `one_loop_mass_gap_2d_principal_chiral_models_v1.pdf.ots` certifies `one_loop_mass_gap_2d_principal_chiral_models_v1.pdf` (SHA-256 `9ac425f5409c6a371fc1c716dd5ca379f6f8ba3d445ee0a64f83e7ea29bc1954`) — **Pending Bitcoin confirmation — submitted 2026-12-20 18:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25459698
- **GitHub:** https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25459698`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_one_loop_mass_gap_2d_principal_chiral_models (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `one_loop_mass_gap_2d_principal_chiral_models_v1.pdf` and `one_loop_mass_gap_2d_principal_chiral_models_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
