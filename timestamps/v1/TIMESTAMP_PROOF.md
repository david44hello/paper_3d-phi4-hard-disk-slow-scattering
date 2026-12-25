# Cryptographic Timestamp Proof — paper_3d-phi4-hard-disk-slow-scattering (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-phi4-hard-disk-slow-scattering (v1)`
- **Proof Package Generated:** `2026-12-25 13:10:26 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7d2642f81f07278dc872d8ea7224973d19e363a7d9ddca1ca7d03dc603428d3a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 13:10:20 UTC** (signed by DigiCert, serial `0x8D6095D6B2897A6EB8EAD23D15A78139`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 13:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_phi4_hard_disk_slow_scattering_v1.pdf` | 738,919 | `e6e8c3719f6ca84252ec10ae50333ee90e75e7bcf04f7087b0c29d2fb40a8ac6` |
| `3d_phi4_hard_disk_slow_scattering_v1.tex` | 178,146 | `0ceb899bccf07cd702a9b5b07524b3949dd8cc1445787286095b521eb05e4c2a` |
| `3d_phi4_hard_disk_slow_scattering_v1_source.zip` | 51,893 | `f7a70862892b917ffd5adfe0b114c2d1cc77827c54375997c31fbaf44381fe38` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7d2642f81f07278dc872d8ea7224973d19e363a7d9ddca1ca7d03dc603428d3a`) at **`2026-12-25 13:10:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_phi4_hard_disk_slow_scattering_v1.pdf.tsr` certifies `3d_phi4_hard_disk_slow_scattering_v1.pdf` (SHA-256 `e6e8c3719f6ca84252ec10ae50333ee90e75e7bcf04f7087b0c29d2fb40a8ac6`) at **`2026-12-25 13:10:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7d2642f81f07278dc872d8ea7224973d19e363a7d9ddca1ca7d03dc603428d3a`) — **Pending Bitcoin confirmation — submitted 2026-12-25 13:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_phi4_hard_disk_slow_scattering_v1.pdf.ots` certifies `3d_phi4_hard_disk_slow_scattering_v1.pdf` (SHA-256 `e6e8c3719f6ca84252ec10ae50333ee90e75e7bcf04f7087b0c29d2fb40a8ac6`) — **Pending Bitcoin confirmation — submitted 2026-12-25 13:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25629357
- **GitHub:** https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25629357`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-phi4-hard-disk-slow-scattering (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_phi4_hard_disk_slow_scattering_v1.pdf` and `3d_phi4_hard_disk_slow_scattering_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
