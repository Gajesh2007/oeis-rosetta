# OEIS Bulk Source Links

The two large upstream OEIS bulk catalog snapshots are omitted from this repository to keep the git history lightweight.

## Upstream Bulk Downloads

| Expected local path | Live OEIS source | Snapshot used in paper (Dec 6, 2026) |
| --- | --- | --- |
| `data/cycle2/stripped.gz` | https://oeis.org/stripped.gz | 33,972,843 bytes (`402,424` sequences) |
| `data/cycle2/names.gz` | https://oeis.org/names.gz | 7,860,759 bytes (`403,014` names) |

To re-run the whole-catalog discovery scans under `data/original_scripts/` against the live OEIS catalog:

```bash
curl -L https://oeis.org/stripped.gz -o data/cycle2/stripped.gz
curl -L https://oeis.org/names.gz -o data/cycle2/names.gz
```

> **Note on snapshot drift:** Upstream OEIS snapshots update daily, so live downloads may differ from the December 6, 2026 snapshot reported in the manuscript. All downstream verification scripts (`verification/verify_all_theorems.py`, `verification/check_hayes_a005756.py`), figures (`verification/generate_figures.py`), and Lean 4 proofs (`lean/`) run completely offline from the archived JSON provenance files in `data/cycle2/`, `data/cycle3/`, and `data/cycle4/` without downloading `stripped.gz` or `names.gz`.

## Included Provenance Artifacts

- `data/cycle2/`: Stage I J-fraction scan aggregates (`jacobi_scan_results.json`), verified candidate excerpts (`verified_full_candidates.json`), and pilot OEIS audit cache/summary.
- `data/cycle3/`: Stage II cross-domain harvest results (`oeis_harvest_results.json`) and 72-entry audit cache.
- `data/cycle4/`: Stage III proof ledger (`proved_identities.json`), Wave 2 harvest (`wave2_harvest.csv`, `wave2_harvest.json`), non-affine transform scan (`new_transform_twins.json`), and 204-entry monotonic OEIS JSON audit cache (`oeis_c4_cache.json`).
- `data/original_scripts/`: Portable copies of the Stage I–III discovery and harvesting scripts referenced in the manuscript (hardcoded local paths replaced with repository-relative paths).
