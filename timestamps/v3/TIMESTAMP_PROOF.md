# Cryptographic Timestamp Proof — paper_one_loop_mass_gap_2d_principal_chiral_models (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_one_loop_mass_gap_2d_principal_chiral_models (v3)`
- **Proof Package Generated:** `2026-12-23 05:50:05 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b7a29d30235129dad2d8677f6589b07ecf7d9eb16665ecba93807682911b31ac`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 05:50:03 UTC** (signed by DigiCert, serial `0xDF0F68D7A52AA417323FEDDFDABA22C4`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 05:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `one_loop_mass_gap_2d_principal_chiral_models_v3.pdf` | 692,753 | `5ea409b4152d5ae3b21f143980c4c5021bc39b33cd91b4588c377da4b52d82ce` |
| `one_loop_mass_gap_2d_principal_chiral_models_v3.tex` | 153,642 | `9dea1c5541e017f47a06770d40411989e7fabe6531ef1115ca64549bb8998783` |
| `one_loop_mass_gap_2d_principal_chiral_models_v3_source.zip` | 53,900 | `ef67a2d133566a321cc6431687439ae0ab0651170567e191a01767def3a27494` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b7a29d30235129dad2d8677f6589b07ecf7d9eb16665ecba93807682911b31ac`) at **`2026-12-23 05:50:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `one_loop_mass_gap_2d_principal_chiral_models_v3.pdf.tsr` certifies `one_loop_mass_gap_2d_principal_chiral_models_v3.pdf` (SHA-256 `5ea409b4152d5ae3b21f143980c4c5021bc39b33cd91b4588c377da4b52d82ce`) at **`2026-12-23 05:50:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b7a29d30235129dad2d8677f6589b07ecf7d9eb16665ecba93807682911b31ac`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `one_loop_mass_gap_2d_principal_chiral_models_v3.pdf.ots` certifies `one_loop_mass_gap_2d_principal_chiral_models_v3.pdf` (SHA-256 `5ea409b4152d5ae3b21f143980c4c5021bc39b33cd91b4588c377da4b52d82ce`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25553611
- **GitHub:** https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25553611`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_one_loop_mass_gap_2d_principal_chiral_models (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `one_loop_mass_gap_2d_principal_chiral_models_v3.pdf` and `one_loop_mass_gap_2d_principal_chiral_models_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
