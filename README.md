# OEIS Rosetta

**An Algebraic Rosetta Stone for the OEIS: Canonical Orbit-Invariant Hashing, Machine-Verified Cross-Domain Bridges, and Finite-Prefix Impostors**

[![Verify Proofs & Formalization](https://github.com/Gajesh2007/oeis-rosetta/actions/workflows/verify.yml/badge.svg)](https://github.com/Gajesh2007/oeis-rosetta/actions/workflows/verify.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.28.0_(135_theorems%2C_0_sorry)-blue.svg)](lean/OEISRosetta.lean)
[![Paper PDF](https://img.shields.io/badge/Paper-PDF_(52_pp.)-b31b1b.svg)](paper.pdf)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0_%2F_CC--BY--SA--4.0-green.svg)](LICENSE)

**Author:** Gajesh Naik (`gajesh@eigenlabs.org`), Eigen Labs

This repository contains the complete mathematics manuscript, publication-grade vector figures, offline OEIS provenance snapshots, portable SymPy/exact-rational verification suite, **135-theorem Lean 4 formalization**, independent formal referee audit, and curated OEIS submission notes for a two-track whole-catalog discovery and verification study across all **402,424** sequences in the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org).

### Quick Links
- **Typeset Manuscript (PDF):** [`paper.pdf`](paper.pdf) (52 pages, `amsart`, compiled via Tectonic)
- **Read in Browser (Markdown):** [`paper.md`](paper.md) (all 9 sections, proofs, tables, embedded PNG figures, and 49 references)
- **LaTeX Source:** [`paper.tex`](paper.tex) + [`sections/`](sections/) + [`references.bib`](references.bib)
- **Lean 4 Formalization (135 public theorems, 0 `sorry`, standard axioms only):** [`lean/OEISRosetta/`](lean/OEISRosetta/)
- **SymPy & Exact-Rational Verifier:** [`verification/verify_all_theorems.py`](verification/verify_all_theorems.py) & [`verification/check_hayes_a005756.py`](verification/check_hayes_a005756.py)
- **Independent Formal Referee Audit:** [`verification/astra_verification_report.md`](verification/astra_verification_report.md)
- **Curated OEIS Submission Notes:** [`verification/oeis_submission_notes.md`](verification/oeis_submission_notes.md)

<p align="center">
  <img src="figures/fig1_pipeline_funnel.png" alt="Two-Track OEIS Rosetta Discovery and Verification Pipeline" width="92%">
</p>

---

## Headline Verified Results

| Metric | Verified Result |
| --- | --- |
| Historical OEIS catalog scanned (`stripped.gz`, Dec 6, 2026) | **402,424** sequences (`344,065` with $\ge 16$ remaining terms after leading-zero strip) |
| Track A: Jacobi continued fraction invariants ($P = 2^{61}-1$, $m=8$) | **229,865** survivors in **68.40 s** (`1,089` non-trivial primary groups + `835` scale groups; `1,955` primary + `199/216` descriptive scale pairs verified over `stripped.gz` capped at 120 terms) |
| Track B: 5 vectorized non-affine families / 7 sub-families ($P = 7\cdot 2^{26}+1$) | **842** directed family-verified descriptive hits in **30.13 s** local compute (capped at 40/60 terms of `stripped.gz`); **840 / 842 (99.76%)** missed by Track A's operational depth-8 J-fraction scale key |
| Polite live OEIS JSON cross-reference audits (4 waves, 204 cached entries) | **81 / 101 (80.2%)** without a direct OEIS link (**56** completely unlinked in scanned outgoing fields, **25** directly unlinked, **20** linked positive controls) |
| Curated all-$n$ cross-domain bridge records checked in Python | **51** bridge records (`10` Stage I + `17/18` Stage II + `14` Wave 2 + `10` Non-Affine; checked via symbolic generating-function or recurrence identities where applicable, exact cached-prefix checks, and cited external theorems) |
| Kernel-checked Lean 4 formalization (`v4.28.0` / Mathlib `v4.28.0`) | **135** public theorems across 4 modules (`Impostors` 40, `TransformInvariance` 37, `Conjectures` 29, `AlgebraicBridges` 29); **0** `sorry`, **0** custom axioms, **0** `native_decide` (`4` `[propext]`, `131` `[propext, Classical.choice, Quot.sound]`) |
| Dated OEIS conjecture targets proved non-circularly for all $n$ | **6** targets: Peter Bala (Feb 2025, `A007549`), Peter Bala (Mar 2012, `A207864`), Benjamin Phillabaum (Feb 2011, `A005558`), R. J. Mathar (Jun 2016, `A151483`; Oct 2025, `A302188`), Wolfdieter Lang (Jan 2013, `A130187`) |
| Hayes (1976) fanout-free Boolean functions (`A005756` $\leftrightarrow$ `A090347`) | **Closed all-$n$ theorem**: unshifted E.g.f. $W(2t)^2/2$, shifted Lambert-$W$ E.g.f. $2W(2t)/(2-e^{W(2t)})$, exact two-sided reversion $F(t) = -2E^{-1}(-2t)$ with $y(x) = -x - x^2 - \frac{1}{2}x^3 - \cdots$ |
| Negative controls & filtered modular collisions | **7,093** modular exclusions (`120` primary Track A mismatches + `17` Track A scale exclusions + `6,956` Track B directed mismatches on exact checking) + **2** deep negative controls matching 100% of common published OEIS terms: finite-domain control `A004729` $\leftrightarrow$ `A117998` terminating at $n=31$ (`fini`, 32 divisors of $2^{32}-1$; $F_5 = 641 \times 6{,}700{,}417$) and infinite-domain **54-term numerical impostor** `A137489` $\leftrightarrow$ `A379542` breaking at $k=54$ ($3^{12}\cdot 2 < 2^{12}\cdot 263$, exact discrepancy $-7{,}183/6{,}144$) |

---

## Quick Start & Reproduction

### 1. Python Symbolic Proofs & Figures (Offline, ~25 seconds)
```bash
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt

make verify    # Runs verify_all_theorems.py & check_hayes_a005756.py
make figures   # Regenerates figures/fig1..fig4.{pdf,png} from data/
```

### 2. Lean 4 Kernel Build (135 Public Theorems)
Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.28.0` from `lean/lean-toolchain`):
```bash
cd lean
lake exe cache get   # Downloads prebuilt Mathlib v4.28.0 oleans
lake build           # Compiles OEISRosetta with 0 warnings / 0 sorry
```

### 3. Build `paper.pdf`
Uses only standard LaTeX packages (`amsart`, `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `graphicx`, `enumitem`, `microtype`, `xcolor`, `hyperref`, and `amsplain`):
```bash
make pdf       # Uses tectonic if available, otherwise pdflatex + bibtex
```

---

## Repository Structure

```text
oeis-rosetta/
├── paper.tex                          # Master amsart LaTeX manuscript
├── paper.pdf                          # Compiled 52-page typeset PDF
├── paper.md                           # Complete standalone Markdown edition (GitHub/KaTeX)
├── references.bib                     # 49 verified BibTeX references (100% cited)
├── Makefile                           # make lean | verify | figures | pdf | clean
├── requirements.txt                   # Minimal Python dependencies (sympy, numpy, matplotlib, requests)
├── LICENSE                            # MIT (code & Lean), CC BY 4.0 (paper), CC BY-SA 4.0 (OEIS data)
├── .github/workflows/verify.yml       # CI running Python verification + Lean 4 kernel build
├── sections/
│   ├── 01_introduction.tex            # Dialect barrier, prior-art comparison, 6 contributions
│   ├── 02_methods_jcf.tex             # Track A: Chebyshev O(m^2) JCF over F_{2^61-1}, invariance
│   ├── 03_methods_nonaffine.tex       # Track B: int64-safe 5-family non-affine hashing over F_{7*2^26+1}
│   ├── 04_verification_impostors.tex  # Rational reconstruction, live OEIS audit, 5 negative controls
│   ├── 05_proved_theorems.tex         # Stage I & II proof ledgers + 6 flagship theorems
│   ├── 06_conjectures_and_hayes.tex   # Conjectures (Bala 2025/2012, Phillabaum 2011, Mathar 2016) + Hayes 1976
│   ├── 07_cross_domain_atlas.tex      # Wave 2 & non-affine atlases, tangent-number zeta proof, Mathar 2025
│   ├── 07b_lean_formalization.tex     # Section 8: Kernel-checked Lean 4 formalization (135 theorems) & scope
│   └── 08_discussion.tex              # Section 9: Automated discovery, empirical warning, future work
├── lean/
│   ├── lean-toolchain                 # leanprover/lean4:v4.28.0
│   ├── lakefile.toml                  # Lake configuration (Mathlib v4.28.0)
│   ├── OEISRosetta.lean               # Root import module
│   └── OEISRosetta/
│       ├── Impostors.lean             # 40 theorems: A004729Option finite domain + 26-divisor 54-term break
│       ├── TransformInvariance.lean   # 37 theorems: Lucas primality, int64 bound, JCF action, conv powers
│       ├── Conjectures.lean           # 29 theorems: Bala 2025/2012, Phillabaum 2011, Hermite/Lang 2-adic
│       └── AlgebraicBridges.lean      # 29 theorems: Quartic, QED Riccati, Hayes reversion, d_3, cubes, Mathar 2016
├── figures/
│   ├── fig1_pipeline_funnel.{pdf,png}         # Figure 1: Two-track 402,424-sequence discovery funnel
│   ├── fig2_transform_families.{pdf,png}      # Figure 2: Non-affine sub-family yields, mismatches, audits
│   ├── fig4_impostor_divergence.{pdf,png}     # Figure 3: Fermat F_5 finite-domain & 54-term impostor
│   └── fig3_cross_domain_network.{pdf,png}    # Figure 4: 14 curated proved bridges across 8 domains
├── verification/
│   ├── verify_all_theorems.py         # Offline SymPy + exact Fraction suite (51 records, 6 conjectures, 2 controls)
│   ├── check_hayes_a005756.py         # Standalone closure verifier for Hayes (1976) A005756 <-> A090347
│   ├── generate_figures.py            # Reproducible Matplotlib generator for all 4 figures
│   ├── verification_summary.json      # Machine-generated structured verification ledger
│   ├── astra_verification_report.md   # Independent 3-round formal referee audit & 135-theorem Lean fidelity matrix
│   └── oeis_submission_notes.md       # Clean FORMULA & CROSSREFS notes ready for OEIS curation
└── data/
    ├── SOURCE_LINKS.md                # Upstream OEIS bulk download instructions (stripped.gz, names.gz)
    ├── cycle2/                        # Stage I JCF scan aggregates, candidates, pilot audit cache
    ├── cycle3/                        # Stage II cross-domain harvest & 72-entry cache
    ├── cycle4/                        # Stage III ledger, Wave 2 CSV/JSON, non-affine JSON, 204-entry cache
    └── original_scripts/              # Portable copies of Stage I–III whole-catalog discovery scripts
```

---

## Reproducibility Boundary

1. **100% offline reproducible inside this repository** (zero network calls once Python, Lean 4/Mathlib, and LaTeX dependencies are installed):
   - All **135** Lean 4 kernel theorems (`make lean`).
   - The full SymPy & exact-rational verification suite (`make verify`; note `check_hayes_a005756.py` verifies `A005756` and `A090347` from `data/cycle4/oeis_c4_cache.json` alongside an embedded 45-entry historical fixture for rows 1–9 of `A225171`).
   - All 4 vector PDF + 300 DPI PNG figures (`make figures`) and the compiled 52-page manuscript (`make pdf`).
2. **Historical whole-catalog scan inputs (`data/SOURCE_LINKS.md`):**
   - The December 6, 2026 bulk OEIS catalog files (`stripped.gz`, 33.97 MB; `names.gz`, 7.86 MB) are excluded from git due to bulk size. See [`data/SOURCE_LINKS.md`](data/SOURCE_LINKS.md) for live download commands to run `data/original_scripts/` against current OEIS snapshots; all historical scan aggregates, selected candidate records, and the 204-entry monotonic JSON audit cache are permanently archived under `data/`.

---

## Citation

```bibtex
@misc{Naik2026OEISRosetta,
  author       = {Gajesh Naik},
  title        = {An Algebraic Rosetta Stone for the OEIS: Canonical Orbit-Invariant Hashing, Machine-Verified Cross-Domain Bridges, and Finite-Prefix Impostors},
  year         = {2026},
  month        = {December},
  howpublished = {\url{https://github.com/Gajesh2007/oeis-rosetta}},
  note         = {Eigen Labs; companion Lean 4 formalization and SymPy verification suite}
}
```

## License

- **Code & Lean 4 formalization** (`verification/`, `lean/`, `data/original_scripts/`, `Makefile`): [MIT License](LICENSE).
- **Manuscript & figures** (`paper.tex`, `paper.pdf`, `paper.md`, `sections/`, `figures/`): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- **Cached OEIS JSON excerpts** (`data/`): Derived from [The On-Line Encyclopedia of Integer Sequences](https://oeis.org) (OEIS Foundation Inc.), redistributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
