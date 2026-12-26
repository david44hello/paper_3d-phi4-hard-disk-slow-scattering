# Cryptographic Timestamp Proof — paper_3d-phi4-hard-disk-slow-scattering (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-phi4-hard-disk-slow-scattering (v2)`
- **Proof Package Generated:** `2026-12-26 23:20:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `49bf7480add7a1c15c49b4d0f136dfa0a00a1fca752a2ed3011a83076f2bc033`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 23:20:25 UTC** (signed by DigiCert, serial `0x511F2B9A517BD78BD86EF14DB31079BF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 23:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_phi4_hard_disk_slow_scattering_v2.pdf` | 741,087 | `10ab93f4d6816c5908c181b8a91bb700a6b625efb174b674af7d1e693d9d0ccf` |
| `3d_phi4_hard_disk_slow_scattering_v2.tex` | 180,391 | `e065a1809feac82f385a3b2a304ec027b5bbb977dbc52e4918c44e0f1986a6f1` |
| `3d_phi4_hard_disk_slow_scattering_v2_source.zip` | 52,558 | `6fe62a0b81c1fdae25db5d9d49c8ff84c536de0bbc7f03425b80236443998ec2` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `49bf7480add7a1c15c49b4d0f136dfa0a00a1fca752a2ed3011a83076f2bc033`) at **`2026-12-26 23:20:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_phi4_hard_disk_slow_scattering_v2.pdf.tsr` certifies `3d_phi4_hard_disk_slow_scattering_v2.pdf` (SHA-256 `10ab93f4d6816c5908c181b8a91bb700a6b625efb174b674af7d1e693d9d0ccf`) at **`2026-12-26 23:20:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `49bf7480add7a1c15c49b4d0f136dfa0a00a1fca752a2ed3011a83076f2bc033`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_phi4_hard_disk_slow_scattering_v2.pdf.ots` certifies `3d_phi4_hard_disk_slow_scattering_v2.pdf` (SHA-256 `10ab93f4d6816c5908c181b8a91bb700a6b625efb174b674af7d1e693d9d0ccf`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25670282
- **GitHub:** https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25670282`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-phi4-hard-disk-slow-scattering`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-phi4-hard-disk-slow-scattering (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_phi4_hard_disk_slow_scattering_v2.pdf` and `3d_phi4_hard_disk_slow_scattering_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
