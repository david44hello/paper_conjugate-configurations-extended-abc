# Cryptographic Timestamp Proof — paper_conjugate-configurations-extended-abc (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_conjugate-configurations-extended-abc (v2)`
- **Proof Package Generated:** `2026-12-23 14:19:01 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0f5123b3972469e2da84c3037d56bc34cf1cb77527facd57d770c506d69bb3cd`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:18:59 UTC** (signed by DigiCert, serial `0x7B601797E4CB194E1103C57609796B23`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:19 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `conjugate_configurations_extended_abc_v2_frozen.pdf` | 957,146 | `bc7d9cf132dade8f14c09a18bda2651548c1b6dd5588ea82fd19bfd5c6bfd28c` |
| `conjugate_configurations_extended_abc_v2_source.zip` | 71,431 | `e16efac0327b8e9a79e26720421f7a31822122187585f1f3e9eced53b5764da0` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0f5123b3972469e2da84c3037d56bc34cf1cb77527facd57d770c506d69bb3cd`) at **`2026-12-23 14:18:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `conjugate_configurations_extended_abc_v2_frozen.pdf.tsr` certifies `conjugate_configurations_extended_abc_v2_frozen.pdf` (SHA-256 `bc7d9cf132dade8f14c09a18bda2651548c1b6dd5588ea82fd19bfd5c6bfd28c`) at **`2026-12-23 14:18:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0f5123b3972469e2da84c3037d56bc34cf1cb77527facd57d770c506d69bb3cd`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `conjugate_configurations_extended_abc_v2_frozen.pdf.ots` certifies `conjugate_configurations_extended_abc_v2_frozen.pdf` (SHA-256 `bc7d9cf132dade8f14c09a18bda2651548c1b6dd5588ea82fd19bfd5c6bfd28c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25568179
- **GitHub:** https://github.com/david44hello/paper_conjugate-configurations-extended-abc/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25568179`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_conjugate-configurations-extended-abc/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_conjugate-configurations-extended-abc`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_conjugate-configurations-extended-abc (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `conjugate_configurations_extended_abc_v2_frozen.pdf` and `conjugate_configurations_extended_abc_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
