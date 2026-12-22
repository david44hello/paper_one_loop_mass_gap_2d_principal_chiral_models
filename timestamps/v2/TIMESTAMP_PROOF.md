# Cryptographic Timestamp Proof — paper_one_loop_mass_gap_2d_principal_chiral_models (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_one_loop_mass_gap_2d_principal_chiral_models (v2)`
- **Proof Package Generated:** `2026-12-22 15:51:40 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1bd708b8edd1f89ca7c75e99a5bec4e789e3d485eaee607d2f7f891bb20a4026`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:51:34 UTC** (signed by DigiCert, serial `0xDC7704BA7E47518FB1828A3B7387E569`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:51 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `one_loop_mass_gap_2d_principal_chiral_models_v2.pdf` | 530,102 | `35775a1cf75411268142c099fbc0660647adc231d873d27bd8a27f70e54ceac9` |
| `one_loop_mass_gap_2d_principal_chiral_models_v2.tex` | 95,588 | `24aa687475c7633783a39152b6109e7295bd529ac110696daae463b4d151c547` |
| `one_loop_mass_gap_2d_principal_chiral_models_v2_source.zip` | 36,269 | `04a91320fd6d7a749f334a610719ca623c82edcf45133af074f13d04cb01535e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1bd708b8edd1f89ca7c75e99a5bec4e789e3d485eaee607d2f7f891bb20a4026`) at **`2026-12-22 15:51:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `one_loop_mass_gap_2d_principal_chiral_models_v2.pdf.tsr` certifies `one_loop_mass_gap_2d_principal_chiral_models_v2.pdf` (SHA-256 `35775a1cf75411268142c099fbc0660647adc231d873d27bd8a27f70e54ceac9`) at **`2026-12-22 15:51:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1bd708b8edd1f89ca7c75e99a5bec4e789e3d485eaee607d2f7f891bb20a4026`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `one_loop_mass_gap_2d_principal_chiral_models_v2.pdf.ots` certifies `one_loop_mass_gap_2d_principal_chiral_models_v2.pdf` (SHA-256 `35775a1cf75411268142c099fbc0660647adc231d873d27bd8a27f70e54ceac9`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25532519
- **GitHub:** https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25532519`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `one_loop_mass_gap_2d_principal_chiral_models_v2.pdf` and `one_loop_mass_gap_2d_principal_chiral_models_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
