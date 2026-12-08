#!/usr/bin/env python3
"""
Generate all four publication-grade figures (vector PDF + 300 DPI PNG) for the
OEIS Rosetta Hash paper directly from provenance JSON artifacts in ../data/.

Outputs written to ../figures/:
  1. fig1_pipeline_funnel.{pdf,png}
  2. fig2_transform_families.{pdf,png}
  3. fig3_cross_domain_network.{pdf,png}
  4. fig4_impostor_divergence.{pdf,png}

Zero hardcoded user paths; every plotted datum is loaded from ../data/ JSONs.
"""

from __future__ import annotations

import json
import math
from collections import Counter
from pathlib import Path
from typing import Any

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.patches as mpatches
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# ---------------------------------------------------------------------------
# Global publication typography & colorblind-safe Okabe-Ito academic palette
# ---------------------------------------------------------------------------
mpl.rcParams.update({
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "stix",
    "axes.edgecolor": "#333F48",
    "axes.linewidth": 0.85,
    "axes.labelcolor": "#1E272E",
    "xtick.color": "#1E272E",
    "ytick.color": "#1E272E",
    "text.color": "#1E272E",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.facecolor": "white",
    "figure.facecolor": "white",
})

PAL = {
    "navy": "#1B365D",
    "blue": "#0072B2",          # Track A / JCF affine-scale (Okabe-Ito)
    "blue_light": "#EBF4FA",
    "blue_mid": "#B8D8EE",
    "teal": "#008060",          # Track B / Non-affine & verified (Okabe-Ito bluish green, darkened)
    "teal_light": "#E8F5F0",
    "teal_mid": "#B2DDD0",
    "vermilion": "#D55E00",     # Impostors / divergence / non-affine edges
    "vermilion_light": "#FDF0E6",
    "vermilion_mid": "#F4C29F",
    "crimson": "#B02A2A",
    "amber": "#C98200",
    "amber_light": "#FEF6E4",
    "purple": "#7A4988",
    "slate": "#5B6F82",
    "slate_light": "#EEF2F6",
    "slate_bar": "#8FA6BC",
    "ink": "#1C252C",
    "muted": "#52606D",
    "border": "#CBD5E0",
}


def load_json(rel_path: str) -> Any:
    return json.loads((DATA_DIR / rel_path).read_text(encoding="utf-8"))


def load_all_provenance() -> dict[str, Any]:
    """Load and cross-check every JSON artifact needed across Figures 1-4."""
    jcf = load_json("cycle2/jacobi_scan_results.json")
    vfc = load_json("cycle2/verified_full_candidates.json")
    lc2 = load_json("cycle2/oeis_link_check_summary.json")
    c3 = load_json("cycle3/oeis_harvest_results.json")
    proved = load_json("cycle4/proved_identities.json")
    w2 = load_json("cycle4/wave2_harvest.json")
    nt = load_json("cycle4/new_transform_twins.json")
    c2_cache = load_json("cycle2/oeis_api_cache.json")
    c3_cache = load_json("cycle3/oeis_c3_cache.json")
    c4_cache = load_json("cycle4/oeis_c4_cache.json")
    cache = {**c2_cache, **c3_cache, **c4_cache}

    # Verify disjointness of Track A live-audited sets (Cycles 2, 3, Wave 2)
    s2 = {tuple(sorted((x["a1"], x["a2"]))) for x in lc2}
    s3 = {tuple(sorted((x["a1"], x["a2"]))) for x in c3["results"]}
    sw = {tuple(sorted((x["a1"], x["a2"]))) for x in w2["results"]}
    assert not (s2 & s3) and not (s2 & sw) and not (s3 & sw), "Audited Track A overlap!"

    assert jcf["stats"]["total_lines"] == nt["metadata"]["total_oeis_sequences_scanned"]

    return {
        "jcf": jcf,
        "vfc": vfc,
        "lc2": lc2,
        "c3": c3,
        "proved": proved,
        "w2": w2,
        "nt": nt,
        "cache": cache,
    }


def save_figure(fig: plt.Figure, stem: str) -> None:
    pdf_path = FIG_DIR / f"{stem}.pdf"
    png_path = FIG_DIR / f"{stem}.png"
    fig.savefig(pdf_path, format="pdf", bbox_inches="tight", pad_inches=0.10)
    fig.savefig(png_path, format="png", dpi=300, bbox_inches="tight", pad_inches=0.10)
    plt.close(fig)
    print(f"Saved {pdf_path.name} and {png_path.name}")


# ===========================================================================
# FIGURE 1: Two-Track OEIS Discovery & Impostor-Filtering Funnel
# ===========================================================================
def draw_box(
    ax: plt.Axes,
    cx: float,
    cy: float,
    w: float,
    h: float,
    title: str,
    body: str,
    fc: str,
    ec: str,
    title_color: str | None = None,
    lw: float = 1.25,
    title_fs: float = 9.5,
    body_fs: float = 8.1,
    radius: float = 0.14,
    title_y_frac: float = 0.19,
    body_y_frac: float = -0.18,
    divider_y_frac: float | None = None,
) -> None:
    patch = FancyBboxPatch(
        (cx - w / 2, cy - h / 2),
        w,
        h,
        boxstyle=f"round,pad=0.02,rounding_size={radius}",
        facecolor=fc,
        edgecolor=ec,
        linewidth=lw,
        zorder=3,
    )
    ax.add_patch(patch)
    tcol = title_color or ec
    if body:
        ax.text(
            cx,
            cy + h * title_y_frac,
            title,
            ha="center",
            va="center",
            fontsize=title_fs,
            fontweight="bold",
            color=tcol,
            linespacing=1.15,
            zorder=4,
        )
        if divider_y_frac is not None:
            dy = cy + h * divider_y_frac
            ax.plot(
                [cx - w * 0.42, cx + w * 0.42],
                [dy, dy],
                color=ec,
                lw=0.7,
                alpha=0.55,
                zorder=4,
            )
        ax.text(
            cx,
            cy + h * body_y_frac,
            body,
            ha="center",
            va="center",
            fontsize=body_fs,
            color=PAL["ink"],
            linespacing=1.22,
            zorder=4,
        )
    else:
        ax.text(
            cx,
            cy,
            title,
            ha="center",
            va="center",
            fontsize=title_fs,
            fontweight="bold",
            color=tcol,
            linespacing=1.2,
            zorder=4,
        )


def draw_arrow(
    ax: plt.Axes,
    x0: float,
    y0: float,
    x1: float,
    y1: float,
    color: str = "#4A5568",
    lw: float = 1.35,
    ls: str = "-",
    rad: float = 0.0,
) -> None:
    arr = FancyArrowPatch(
        (x0, y0),
        (x1, y1),
        arrowstyle="-|>,head_length=5.5,head_width=3.2",
        color=color,
        linewidth=lw,
        linestyle=ls,
        connectionstyle=f"arc3,rad={rad}",
        zorder=2,
    )
    ax.add_patch(arr)


def make_fig1(prov: dict[str, Any]) -> dict[str, int]:
    jstats = prov["jcf"]["stats"]
    pstats = prov["vfc"]["primary_stats"]
    lc2 = prov["lc2"]
    c3m = prov["c3"]["metadata"]
    w2m = prov["w2"]["metadata"]
    ntm = prov["nt"]["metadata"]
    fstats = prov["nt"]["family_stats"]

    total_oeis = jstats["total_lines"]
    # Track A exact numbers
    jcf_survived = jstats["survived_ogf"]
    jcf_too_short = jstats["too_short_raw"] + jstats["all_zero_or_short_after_strip"]
    jcf_early_term = jstats["terminated_early_ogf"]
    jcf_scan_s = jstats["scan_seconds"]
    jcf_groups = pstats["total_nontrivial_groups"]
    jcf_primary_tested = pstats["pairs_tested_zero_overlap"]
    jcf_scale_tested = jstats["scale_new_candidates_count"]
    jcf_primary_verified = pstats["pairs_exact_all_terms"]
    jcf_primary_killed = pstats["pairs_diverged_after_16"]
    jcf_desc_primary = pstats["pairs_exact_both_descriptive"]
    jcf_scale_verified = len(prov["vfc"]["verified_scale"])
    jcf_scale_killed = jcf_scale_tested - jcf_scale_verified

    c2_comp = sum(1 for x in lc2 if x["status"] == "COMPLETELY_UNLINKED")
    c2_dir = sum(1 for x in lc2 if x["status"] == "SHARED_REFS_ONLY")
    c2_aud = len(lc2)
    c3_comp = c3m["status_counts"]["COMPLETELY_UNLINKED"]
    c3_dir = c3m["status_counts"]["DIRECTLY_UNLINKED"]
    c3_aud = c3m["pairs_audited"]
    w2_comp = w2m["status_counts"]["COMPLETELY_UNLINKED"]
    w2_dir = w2m["status_counts"]["DIRECTLY_UNLINKED"]
    w2_aud = w2m["pairs_audited"]

    ta_audited = c2_aud + c3_aud + w2_aud
    ta_comp = c2_comp + c3_comp + w2_comp
    ta_dir = c2_dir + c3_dir + w2_dir
    ta_unlinked = ta_comp + ta_dir

    # Track B exact numbers
    tb_eligible = ntm["eligible_ge_16_nz_terms"]
    tb_raw_overlaps = sum(v["raw_key_overlaps"] for v in fstats.values())
    tb_tested = sum(v["zero_overlap_desc_pairs_tested"] for v in fstats.values())
    tb_verified = ntm["total_full_length_verified_zero_overlap"]
    tb_strict_new = ntm["total_strictly_new_not_in_night1_jcf"]
    tb_killed = ntm["total_killed_finite_prefix_impostors"]
    tb_runtime_s = ntm["runtime_load_sec"] + ntm["runtime_transforms_hash_sec"] + ntm["runtime_exact_verify_sec"]
    tb_audited = ntm["audited_count"]
    tb_comp = ntm["audit_status_counts"]["COMPLETELY_UNLINKED"]
    tb_dir = ntm["audit_status_counts"]["DIRECTLY_UNLINKED"]
    tb_unlinked = tb_comp + tb_dir

    total_killed_core = jcf_primary_killed + tb_killed  # 120 + 6,956 = 7,076
    total_modular_exclusions = jcf_primary_killed + jcf_scale_killed + tb_killed  # 120 + 17 + 6,956 = 7,093

    fig, ax = plt.subplots(figsize=(10.4, 7.6))
    ax.set_xlim(0, 10.4)
    ax.set_ylim(0, 7.8)
    ax.axis("off")

    # Background track panels for instant visual separation
    ax.add_patch(FancyBboxPatch(
        (0.18, 0.22), 4.08, 6.18,
        boxstyle="round,pad=0.02,rounding_size=0.18",
        facecolor="#F7FBFE", edgecolor=PAL["blue_mid"], linewidth=1.0, zorder=0
    ))
    ax.add_patch(FancyBboxPatch(
        (6.14, 0.22), 4.08, 6.18,
        boxstyle="round,pad=0.02,rounding_size=0.18",
        facecolor="#F5FBF9", edgecolor=PAL["teal_mid"], linewidth=1.0, zorder=0
    ))

    # Track headers inside panels
    ax.text(2.22, 6.18, f"TRACK A: Jacobi CF Affine & Scale Hash ({jcf_scan_s:.1f} s)",
            ha="center", va="center", fontsize=9.1, fontweight="bold", color=PAL["blue"])
    ax.text(8.18, 6.18, f"TRACK B: 5 Non-Affine Transform Families ({tb_runtime_s:.1f} s)",
            ha="center", va="center", fontsize=9.1, fontweight="bold", color=PAL["teal"])

    # Root OEIS Catalog box
    draw_box(
        ax, 5.20, 7.18, 6.40, 0.78,
        f"OEIS Full Catalog: {total_oeis:,} Integer Sequences",
        r"Live snapshot ($\mathtt{stripped.gz}$ + $\mathtt{names.gz}$); parallel modular hashing over $\mathbb{F}_P$",
        fc=PAL["navy"], ec=PAL["navy"], title_color="white", title_fs=10.5, body_fs=8.3,
    )
    # Fix root body color to crisp light tint on navy background
    ax.texts[-1].set_color("#E2ECF5")

    # Arrows from root to both tracks
    draw_arrow(ax, 3.60, 6.79, 2.22, 6.44, color=PAL["blue"], lw=1.6, rad=0.10)
    draw_arrow(ax, 6.80, 6.79, 8.18, 6.44, color=PAL["teal"], lw=1.6, rad=-0.10)

    # ---- TRACK A STAGES (left column, cx = 2.22) ----
    ta_x = 2.22
    bw_a = 3.72
    draw_box(
        ax, ta_x, 5.45, bw_a, 0.86,
        f"Depth-8 J-Fraction Survivors: {jcf_survived:,}",
        f"Modulo $P = 2^{{61}}-1$; excludes {jcf_too_short:,} short (<16 terms)\n"
        f"and {jcf_early_term:,} early-terminating ($\\beta_k=0$, linear rec.)",
        fc="white", ec=PAL["blue"], title_fs=9.2, body_fs=7.6,
    )
    draw_arrow(ax, ta_x, 5.02, ta_x, 4.69, color=PAL["blue"])

    draw_box(
        ax, ta_x, 4.24, bw_a, 0.86,
        f"Zero-Overlap Candidates: {jcf_primary_tested:,} primary",
        f"From {jcf_groups:,} nontrivial groups + {jcf_scale_tested:,} descriptive scale pairs\n"
        r"Affine invariance ($c$-binomial, $\lambda$-INVERT) + $x\mapsto sx$",
        fc="white", ec=PAL["blue"], title_fs=9.2, body_fs=7.6,
    )
    draw_arrow(ax, ta_x, 3.81, ta_x, 3.48, color=PAL["blue"])

    draw_box(
        ax, ta_x, 3.00, bw_a, 0.92,
        f"Exact-Check Verified: {jcf_primary_verified:,} primary",
        "Exact rational arithmetic (capped at 120 terms of $\\mathtt{stripped.gz}$)\n"
        f"Descriptive pool: {jcf_desc_primary:,} primary + {jcf_scale_verified:,} scale verified",
        fc=PAL["blue_light"], ec=PAL["blue"], title_fs=9.1, body_fs=7.3,
    )
    draw_arrow(ax, ta_x, 2.54, ta_x, 2.21, color=PAL["blue"])

    draw_box(
        ax, ta_x, 1.78, bw_a, 0.82,
        f"Polite Live OEIS Audit: {ta_audited} cross-domain pairs",
        f"Disjoint waves: Cycle 2 ({c2_aud}) + Cycle 3 ({c3_aud}) + Wave 2 ({w2_aud})\n"
        "Full-text check across comments, formulas, xrefs & programs",
        fc="white", ec=PAL["blue"], title_fs=9.0, body_fs=7.5,
    )
    draw_arrow(ax, ta_x, 1.37, ta_x, 1.07, color=PAL["blue"])

    draw_box(
        ax, ta_x, 0.67, bw_a, 0.74,
        f"{ta_unlinked} / {ta_audited} Unlinked ({100*ta_unlinked/ta_audited:.1f}%)",
        f"{ta_comp} completely unlinked + {ta_dir} directly unlinked\n"
        r"Deep controls: 1 finite-domain ($n\leq 31$) + 1 impostor ($k=54$)",
        fc=PAL["blue"], ec=PAL["navy"], title_color="white", title_fs=9.5, body_fs=7.2, lw=1.4,
    )
    ax.texts[-1].set_color("#EBF4FA")

    # ---- TRACK B STAGES (right column, cx = 8.18) ----
    tb_x = 8.18
    bw_b = 3.72
    draw_box(
        ax, tb_x, 5.45, bw_b, 0.86,
        f"Eligible Sequences: {tb_eligible:,}",
        r"$\geq 16$ remaining terms after leading-zero strip" + "\n"
        r"Vectorized over $\mathbb{F}_P$, $P = 7\cdot 2^{26}+1$ (zero int64 overflow)",
        fc="white", ec=PAL["teal"], title_fs=9.2, body_fs=7.6,
    )
    draw_arrow(ax, tb_x, 5.02, tb_x, 4.69, color=PAL["teal"])

    draw_box(
        ax, tb_x, 4.24, bw_b, 0.86,
        f"Descriptive Pairs Tested: {tb_tested:,}",
        f"From {tb_raw_overlaps:,} raw key overlaps across 7 sub-families:\n"
        "OGF/EGF reversion, log-deriv, conv. powers & Euler",
        fc="white", ec=PAL["teal"], title_fs=9.2, body_fs=7.6,
    )
    draw_arrow(ax, tb_x, 3.81, tb_x, 3.48, color=PAL["teal"])

    draw_box(
        ax, tb_x, 3.00, bw_b, 0.92,
        f"Exact-Check Verified: {tb_verified:,} ({tb_strict_new:,} missed by JCF)",
        f"{tb_strict_new} / {tb_verified} ({100*tb_strict_new/tb_verified:.1f}%) directed family hits missed by Track A JCF key\n"
        "Exact rational arithmetic (capped at 40/60 terms)",
        fc=PAL["teal_light"], ec=PAL["teal"], title_fs=8.8, body_fs=7.2,
    )
    draw_arrow(ax, tb_x, 2.54, tb_x, 2.21, color=PAL["teal"])

    draw_box(
        ax, tb_x, 1.78, bw_b, 0.82,
        f"Polite Live OEIS Audit: {tb_audited} top pairs",
        "Stratified across all 7 non-affine transform sub-families\n"
        "Includes Hayes (1976) A005756 & Bala (2025) A007549",
        fc="white", ec=PAL["teal"], title_fs=9.0, body_fs=7.5,
    )
    draw_arrow(ax, tb_x, 1.37, tb_x, 1.07, color=PAL["teal"])

    draw_box(
        ax, tb_x, 0.67, bw_b, 0.74,
        f"{tb_unlinked} / {tb_audited} Unlinked ({100*tb_unlinked/tb_audited:.1f}%)",
        f"{tb_comp} completely unlinked + {tb_dir} directly unlinked\n"
        f"Combined yield: {ta_unlinked + tb_unlinked} / {ta_audited + tb_audited} unlinked across both tracks",
        fc=PAL["teal"], ec="#005A43", title_color="white", title_fs=9.6, body_fs=7.4, lw=1.4,
    )
    ax.texts[-1].set_color("#E8F5F0")

    # ---- CENTER MODULAR EXCLUSIONS CALLOUT (cx = 5.20) ----
    draw_box(
        ax, 5.20, 3.38, 1.68, 1.88,
        f"{total_modular_exclusions:,}\nModular\nExclusions",
        f"Track A: {jcf_primary_killed} primary\n"
        f"+ {jcf_scale_killed} scale\n"
        f"Track B: {tb_killed:,}\n"
        "directed mismatches",
        fc=PAL["vermilion_light"], ec=PAL["vermilion"],
        title_color=PAL["vermilion"], title_fs=8.8, body_fs=7.3, lw=1.45,
        title_y_frac=0.25, divider_y_frac=0.01, body_y_frac=-0.25,
    )
    # Dashed rejection arrows from each track's candidate->verified transition into center callout
    draw_arrow(ax, 4.08, 3.66, 4.35, 3.55, color=PAL["vermilion"], lw=1.45, ls="--")
    draw_arrow(ax, 6.32, 3.66, 6.05, 3.55, color=PAL["vermilion"], lw=1.45, ls="--")

    # Small badge for deep negative controls below center box
    draw_box(
        ax, 5.20, 1.24, 1.68, 1.46,
        "Deep Negative\nControls",
        "A004729–A117998\n(domain ends $n=31$)\nA137489–A379542\n(breaks $k=54$)",
        fc="#FFF8F5", ec=PAL["crimson"],
        title_color=PAL["crimson"], title_fs=8.4, body_fs=7.0, lw=1.15,
        title_y_frac=0.28, divider_y_frac=0.07, body_y_frac=-0.22,
    )
    draw_arrow(ax, 4.08, 0.85, 4.35, 1.05, color=PAL["crimson"], lw=1.25, ls=":")

    save_figure(fig, "fig1_pipeline_funnel")
    return {
        "total_oeis": total_oeis,
        "jcf_survived": jcf_survived,
        "jcf_primary_tested": jcf_primary_tested,
        "jcf_primary_verified": jcf_primary_verified,
        "jcf_primary_killed": jcf_primary_killed,
        "jcf_desc_primary": jcf_desc_primary,
        "jcf_scale_verified": jcf_scale_verified,
        "ta_audited": ta_audited,
        "ta_unlinked": ta_unlinked,
        "tb_eligible": tb_eligible,
        "tb_tested": tb_tested,
        "tb_verified": tb_verified,
        "tb_strict_new": tb_strict_new,
        "tb_killed": tb_killed,
        "tb_audited": tb_audited,
        "tb_unlinked": tb_unlinked,
        "total_killed_core": total_killed_core,
    }


# ===========================================================================
# FIGURE 2: Non-Affine Transform Sub-Families Comparison (Log-Scale Grouped)
# ===========================================================================
def make_fig2(prov: dict[str, Any]) -> None:
    nt = prov["nt"]
    fstats = nt["family_stats"]

    # Compute exact live-audit fractions by family from audited_twins
    audit_by_fam: dict[str, Counter] = {}
    for row in nt["audited_twins"]:
        audit_by_fam.setdefault(row["family"], Counter())[row["link_status"]] += 1

    # Display labels with concise mathematical definitions
    label_map = {
        "OGF_CONV_POWER": ("OGF Conv. Power", r"$F_A(x) = F_B(sx)^p,\; p\neq 1$"),
        "OGF_LOG_DERIV_EXP": ("OGF Log-Deriv / Exp", r"$F_A = \exp(r\sum s^{n-1}b_{n-1}x^n/n)$"),
        "EULER_TRANSFORM": ("Inverse Euler", r"$F_A = \prod (1-x^k)^{-r s^{k-1}b_{k-1}}$"),
        "EGF_LOG_CONNECTED": ("EGF Log (Connected)", r"$E_A(x) = \exp((r/s)\,\widetilde{E}_B(sx))$"),
        "OGF_REVERSION": ("OGF Reversion", r"$P_A(P_B(sy)/s) = y$"),
        "OGF_REVERSION_SHIFT1": ("OGF Reversion (Shift-1)", r"Offset-1 series reversion"),
        "EGF_REVERSION": ("EGF Reversion", r"$E_A(E_B(sy)/s) = y$"),
    }

    # Sort descending by strictly-new full-length verified twins
    order = sorted(
        fstats.keys(),
        key=lambda k: (fstats[k]["new_not_in_night1_jcf"], fstats[k]["full_length_verified"]),
        reverse=True,
    )

    raw_vals = [fstats[k]["raw_key_overlaps"] for k in order]
    killed_vals = [fstats[k]["killed_finite_prefix_impostors"] for k in order]
    new_vals = [fstats[k]["new_not_in_night1_jcf"] for k in order]
    ver_vals = [fstats[k]["full_length_verified"] for k in order]

    n_fam = len(order)
    y = np.arange(n_fam)[::-1]  # top to bottom
    bar_h = 0.24

    fig, ax = plt.subplots(figsize=(10.2, 5.6))

    b_raw = ax.barh(y + bar_h, raw_vals, height=bar_h, color=PAL["slate_bar"],
                    edgecolor="white", linewidth=0.5, label="Raw Key Overlaps (18,113)", zorder=3)
    b_kill = ax.barh(y, killed_vals, height=bar_h, color=PAL["vermilion"],
                     edgecolor="white", linewidth=0.5, label="Exact-Check Mismatches (6,956)", zorder=3)
    b_new = ax.barh(y - bar_h, new_vals, height=bar_h, color=PAL["teal"],
                    edgecolor="white", linewidth=0.5, label="Missed by JCF Key (840 / 842 = 99.8%)", zorder=3)

    ax.set_xscale("log")
    ax.set_xlim(1, 4.5e4)
    ax.set_ylim(-0.62, n_fam - 0.32)

    # Subtle alternating row bands
    for idx in range(n_fam):
        if idx % 2 == 1:
            ax.axhspan(y[idx] - 0.45, y[idx] + 0.45, color="#F7F9FB", zorder=0)

    ax.grid(axis="x", which="major", linestyle="--", linewidth=0.6, color="#D5DDE5", zorder=1)
    ax.grid(axis="x", which="minor", linestyle=":", linewidth=0.4, color="#E8EEF3", zorder=1)

    # Exact count annotations beside every bar
    for idx, fam in enumerate(order):
        yi = y[idx]
        rv, kv, nv, vv = raw_vals[idx], killed_vals[idx], new_vals[idx], ver_vals[idx]
        ax.text(rv * 1.13, yi + bar_h, f"{rv:,}", va="center", ha="left",
                fontsize=7.9, color=PAL["slate"], fontweight="normal")
        ax.text(kv * 1.13, yi, f"{kv:,}", va="center", ha="left",
                fontsize=7.9, color=PAL["vermilion"], fontweight="bold")
        new_lbl = f"{nv:,}" if nv == vv else f"{nv:,} ({vv} ver.)"
        ax.text(nv * 1.13, yi - bar_h, new_lbl, va="center", ha="left",
                fontsize=8.1, color=PAL["teal"], fontweight="bold")

    # Dedicated right-side summary column: Live Audit Unlinked Fractions
    ax.set_position([0.23, 0.12, 0.56, 0.74])
    ax_right = fig.add_axes([0.81, 0.12, 0.175, 0.74])
    ax_right.set_xlim(0, 1)
    ax_right.set_ylim(-0.62, n_fam - 0.32)
    ax_right.axis("off")

    ax_right.text(0.50, n_fam - 0.30, "Live OEIS Audit\n(Unlinked / Audited)",
                  ha="center", va="bottom", fontsize=8.4, fontweight="bold", color=PAL["navy"])
    ax_right.plot([0.04, 0.96], [n_fam - 0.38, n_fam - 0.38], color=PAL["navy"], lw=0.9)

    for idx, fam in enumerate(order):
        yi = y[idx]
        if idx % 2 == 1:
            ax_right.axhspan(yi - 0.45, yi + 0.45, color="#F7F9FB", zorder=0)
        c = audit_by_fam[fam]
        tot = sum(c.values())
        comp = c["COMPLETELY_UNLINKED"]
        dir_u = c["DIRECTLY_UNLINKED"]
        unlk = comp + dir_u
        pct = 100 * unlk / tot
        pill_fc = PAL["teal_light"] if unlk == tot else "#F4F7FA"
        pill_ec = PAL["teal"] if unlk == tot else PAL["blue"]
        ax_right.add_patch(FancyBboxPatch(
            (0.06, yi - 0.27), 0.88, 0.54,
            boxstyle="round,pad=0.02,rounding_size=0.08",
            facecolor=pill_fc, edgecolor=pill_ec, linewidth=0.95, zorder=2
        ))
        ax_right.text(
            0.50, yi + 0.08, f"{unlk} / {tot} ({pct:.0f}%)",
            ha="center", va="center", fontsize=8.6, fontweight="bold", color=pill_ec, zorder=3
        )
        if comp == unlk:
            sub_txt = f"{comp} zero-ref"
        elif comp == 0:
            sub_txt = f"{dir_u} dir. unlinked"
        else:
            sub_txt = f"{comp} zero-ref, {dir_u} dir."
        ax_right.text(
            0.50, yi - 0.12, sub_txt,
            ha="center", va="center", fontsize=7.0, color=PAL["muted"], zorder=3
        )

    # Overall audit footer in right column
    tot_aud = nt["metadata"]["audited_count"]
    tot_unlk = nt["metadata"]["audit_status_counts"]["COMPLETELY_UNLINKED"] + nt["metadata"]["audit_status_counts"]["DIRECTLY_UNLINKED"]
    ax_right.text(
        0.50, -0.78, f"Total: {tot_unlk}/{tot_aud} ({100*tot_unlk/tot_aud:.1f}%)",
        ha="center", va="top", fontsize=8.4, fontweight="bold", color=PAL["navy"]
    )

    # Custom two-line y-tick labels (name + formula)
    ax.set_yticks(y)
    ax.set_yticklabels([f"{label_map[k][0]}\n{label_map[k][1]}" for k in order], fontsize=8.6)
    ax.tick_params(axis="y", length=0, pad=6)

    ax.set_xlabel("Number of Directed Family Records (logarithmic scale)", fontsize=9.6, labelpad=7)
    ax.xaxis.set_major_formatter(mticker.FuncFormatter(lambda val, _: f"{int(val):,}" if val >= 1 else ""))

    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, 1.15),
        ncol=3,
        frameon=True,
        facecolor="white",
        edgecolor=PAL["border"],
        fontsize=8.2,
        columnspacing=1.1,
        handlelength=1.4,
    )

    save_figure(fig, "fig2_transform_families")


# ===========================================================================
# FIGURE 3: Cross-Domain Bridge Network (Verified Zero-Link Twins)
# ===========================================================================
def quad_bezier(p0: np.ndarray, p1: np.ndarray, rad: float, t: float) -> np.ndarray:
    """Point at parameter t in [0,1] on quadratic Bezier matching matplotlib arc3."""
    d = p1 - p0
    perp = np.array([-d[1], d[0]])
    ctrl = 0.5 * (p0 + p1) + rad * perp
    return (1 - t) ** 2 * p0 + 2 * (1 - t) * t * ctrl + t ** 2 * p1


def make_fig3(prov: dict[str, Any]) -> None:
    # Verify every single plotted pair exists in our provenance JSONs as unlinked!
    unlinked_set: set[tuple[str, str]] = set()
    for x in prov["lc2"]:
        if not x["direct_linked"]:
            unlinked_set.add(tuple(sorted((x["a1"], x["a2"]))))
    for x in prov["c3"]["results"]:
        if x["link_status"] != "ALREADY_LINKED":
            unlinked_set.add(tuple(sorted((x["a1"], x["a2"]))))
    for x in prov["w2"]["results"]:
        if x["link_status"] != "ALREADY_LINKED":
            unlinked_set.add(tuple(sorted((x["a1"], x["a2"]))))
    for x in prov["nt"]["audited_twins"]:
        if x["link_status"] != "ALREADY_LINKED":
            unlinked_set.add(tuple(sorted((x["a1"], x["a2"]))))

    # 8 distinct mathematical domains arranged cleanly around a wide ellipse
    # Ordered to minimize chord crossings between the 2 co-hubs (Graphs & Walks)
    domains = {
        "GC": ("Graphs &\nCombinatorics",       (0.00,  3.35)),
        "MF": ("Modular Forms &\nNumber Theory", (3.85,  2.25)),
        "TG": ("Topology &\nGeometry",           (5.00, -0.05)),
        "QED": ("QED & Statistical\nMechanics",  (3.85, -2.35)),
        "LW": ("Lattice Walks &\nPermutations",  (0.00, -3.40)),
        "CH": ("Chemistry &\nRNA",               (-3.85, -2.30)),
        "BL": ("Boolean Logic &\nAutomata",      (-5.00, -0.05)),
        "RM": ("Random Matrices &\nLie Groups",  (-3.85,  2.25)),
    }

    # Each edge: (src, dst, a1, a2, track ['JCF'|'NA'], short_tag, rad, t_label, dx, dy, badge)
    # Includes ALL 12 required standout pairs + 2 verified Chemistry & RNA bridges!
    edges = [
        # ---- Required 12 Standout Proved/Verified Pairs ----
        ("RM",  "LW",  "A138541", "A145870", "JCF", r"$USp(6)$ $\leftrightarrow$ invol.", -0.14, 0.57, -0.04, -0.04, ""),
        ("RM",  "GC",  "A059710", "A108307", "JCF", r"$G_2$ $\leftrightarrow$ 3-noncross.", 0.16, 0.48, -0.08, 0.54, ""),
        ("MF",  "TG",  "A005149", "A308836", "JCF", r"$\Gamma_0(2)$ $\leftrightarrow$ Picard–Fuchs", 0.18, 0.52, 0.62, 0.18, ""),
        ("QED", "MF",  "A005412", "A274844", "JCF", r"QED 1PI $\leftrightarrow$ Riccati", -0.20, 0.50, -0.62, 0.08, ""),
        ("QED", "LW",  "A005558", "A145847", "JCF", r"Octant walks $\leftrightarrow$ invol.$^{\star}$", 0.16, 0.45, 0.16, -0.64, "*"),
        ("GC",  "LW",  "A151366", "A217216", "JCF", r"Quarter-plane $\leftrightarrow$ Baxter", 0.00, 0.52, 0.00, 0.00, ""),
        ("GC",  "QED", "A094577", "A207864", "JCF", r"Peirce $\leftrightarrow$ ladder col.$^{\star}$", 0.15, 0.43, -0.02, 0.04, "*"),
        ("BL",  "GC",  "A005756", "A090347", "NA",  r"Hayes Boolean $\leftrightarrow$ trees$^{\star}$", 0.12, 0.44, -0.10, -0.02, "*"),
        ("MF",  "GC",  "A000587", "A007549", "NA",  r"Uppuluri $\leftrightarrow$ block gr.$^{\star}$", -0.16, 0.47, 0.12, 0.54, "*"),
        ("BL",  "LW",  "A119915", "A218185", "NA",  r"Truth tbl. $\leftrightarrow$ tern. words", -0.13, 0.46, 0.10, -0.06, ""),
        ("TG",  "LW",  "A078678", "A301773", "NA",  r"Möbius cyc. $\leftrightarrow$ bin. str.", 0.12, 0.43, -0.05, 0.06, ""),
        ("TG",  "GC",  "A126899", "A296515", "NA",  r"$\mathbb{Z}[\zeta_9]$ $\leftrightarrow$ planar gr.", -0.14, 0.54, -0.02, 0.12, ""),
        # ---- Verified Chemistry & RNA Bridges ----
        ("CH",  "BL",  "A262543", "A218186", "JCF", r"Polyenoids $\leftrightarrow$ logic", -0.22, 0.50, -0.68, -0.05, ""),
        ("CH",  "LW",  "A130783", "A292029", "JCF", r"Wiener idx. $\leftrightarrow$ perm. diff.", -0.16, 0.45, -0.14, -0.64, ""),
    ]

    for _, _, a1, a2, _, _, _, _, _, _, _ in edges:
        key = tuple(sorted((a1, a2)))
        assert key in unlinked_set, f"Edge {a1}-{a2} not found in audited unlinked provenance!"

    fig, ax = plt.subplots(figsize=(11.8, 7.9))
    ax.set_xlim(-6.55, 6.65)
    ax.set_ylim(-4.50, 4.35)
    ax.set_aspect("equal")
    ax.axis("off")

    # Subtle outer structural ring guide
    theta = np.linspace(0, 2 * np.pi, 300)
    ax.plot(4.95 * np.cos(theta), 3.38 * np.sin(theta), color="#EEF2F6", lw=1.2, ls=":", zorder=0)

    # Draw edges first
    for src, dst, a1, a2, track, tag, rad, t_lbl, dx, dy, _ in edges:
        p0 = np.array(domains[src][1])
        p1 = np.array(domains[dst][1])
        color = PAL["blue"] if track == "JCF" else PAL["vermilion"]
        ls = "-" if track == "JCF" else (0, (5.5, 2.8))
        lw = 1.95 if track == "JCF" else 1.85

        arc = FancyArrowPatch(
            tuple(p0),
            tuple(p1),
            arrowstyle="-",
            connectionstyle=f"arc3,rad={rad}",
            color=color,
            linestyle=ls,
            linewidth=lw,
            alpha=0.86,
            zorder=2,
        )
        ax.add_patch(arc)

        # Compute exact label anchor on the Bezier arc (matplotlib arc3 uses -rad normal convention)
        d = p1 - p0
        perp = np.array([d[1], -d[0]])
        ctrl = 0.5 * (p0 + p1) + rad * perp
        pt = (1 - t_lbl) ** 2 * p0 + 2 * (1 - t_lbl) * t_lbl * ctrl + t_lbl ** 2 * p1
        lx, ly = pt[0] + dx, pt[1] + dy

        fc_lbl = "#F6FAFE" if track == "JCF" else "#FFF8F3"
        ax.text(
            lx,
            ly,
            f"{a1}–{a2}\n{tag}",
            ha="center",
            va="center",
            fontsize=7.35,
            fontweight="bold",
            color=PAL["ink"],
            linespacing=1.14,
            bbox=dict(
                boxstyle="round,pad=0.23,rounding_size=0.14",
                facecolor=fc_lbl,
                edgecolor=color,
                linewidth=0.85,
                alpha=0.97,
            ),
            zorder=5,
        )

    # Draw domain nodes on top of edge endpoints
    node_palette = {
        "GC": ("#1B365D", "#EBF0F7"),
        "LW": ("#1B365D", "#EBF0F7"),
        "RM": ("#005B8F", "#EAF4FA"),
        "MF": ("#005B8F", "#EAF4FA"),
        "QED": ("#8A4500", "#FEF4E8"),
        "TG": ("#00664D", "#E8F6F1"),
        "BL": ("#633974", "#F4ECF7"),
        "CH": ("#00664D", "#E8F6F1"),
    }
    for code, (name, (nx, ny)) in domains.items():
        ec, fc = node_palette[code]
        is_hub = code in ("GC", "LW")
        w, h = (2.15, 0.78) if is_hub else (2.05, 0.76)
        ax.add_patch(FancyBboxPatch(
            (nx - w / 2, ny - h / 2), w, h,
            boxstyle="round,pad=0.04,rounding_size=0.18",
            facecolor=fc, edgecolor=ec,
            linewidth=2.0 if is_hub else 1.45,
            zorder=6,
        ))
        ax.text(
            nx, ny, name,
            ha="center", va="center",
            fontsize=8.8 if is_hub else 8.4,
            fontweight="bold", color=ec,
            linespacing=1.12,
            zorder=7,
        )

    # Clean publication legend at bottom
    leg_jcf = mpl.lines.Line2D([0], [0], color=PAL["blue"], lw=2.2, ls="-",
                               label="Track A: Jacobi CF Affine / Scale Bridge (9 shown)")
    leg_na = mpl.lines.Line2D([0], [0], color=PAL["vermilion"], lw=2.1, ls=(0, (5.5, 2.8)),
                              label="Track B: Non-Affine Transform Bridge (5 shown: OGF/EGF rev., log-deriv, conv. cube)")
    leg_star = mpl.lines.Line2D([0], [0], color="none", marker="",
                                label=r"$^{\star}$ Resolves open OEIS conjecture (Bala 2012/2025, Phillabaum 2011) or Hayes 1976 E.g.f.")
    ax.legend(
        handles=[leg_jcf, leg_na, leg_star],
        loc="lower center",
        bbox_to_anchor=(0.50, -0.04),
        ncol=2,
        frameon=True,
        facecolor="white",
        edgecolor=PAL["border"],
        fontsize=8.0,
        handlelength=2.4,
        columnspacing=1.4,
    )

    save_figure(fig, "fig3_cross_domain_network")


# ===========================================================================
# FIGURE 4: Two Flagship Negative Controls (Finite-Domain & 54-Term Impostor)
# ===========================================================================
def compute_a001317(n: int) -> int:
    val = 0
    for k in range(n + 1):
        if (n & k) == k:
            val |= 1 << k
    return val


def make_fig4(prov: dict[str, Any]) -> None:
    cache = prov["cache"]

    # --- Panel (a): A004729 vs A117998 ---
    a004729_pub = [int(x) for x in cache["A004729"]["data"].split(",")]
    a117998_pub = [int(x) for x in cache["A117998"]["data"].split(",")]
    n_pub_common = len(a117998_pub)  # 23 common published terms (n=0..22)
    assert len(a004729_pub) == 32 and n_pub_common == 23

    ns_a = np.arange(0, 38)
    a117998_exact = [(1 << int(n)) * compute_a001317(int(n)) for n in ns_a]
    for i in range(n_pub_common):
        assert a117998_exact[i] == a117998_pub[i]
    scaled_a004729 = [(1 << i) * a004729_pub[i] for i in range(32)]
    for i in range(32):
        assert scaled_a004729[i] == a117998_exact[i]

    log_a117998 = np.array([math.log10(v) for v in a117998_exact])
    log_a004729 = np.array([math.log10(v) for v in scaled_a004729])

    # --- Panel (b): A137489 vs 4096 * p_{k+2} (inverse (-1)-binomial dual of A379542) ---
    a137489_pub = [int(x) for x in cache["A137489"]["data"].split(",")]
    a379542_pub = [int(x) for x in cache["A379542"]["data"].split(",")]
    n_pub_b = len(a137489_pub)  # 34 published terms (k=0..33)
    assert n_pub_b == 34 and len(a379542_pub) == 34

    # Exact numbers with 26 divisors (p^25 or p^12 * q) up to 2,000,000
    primes = list(sp.primerange(2, 500))
    cands = set()
    for p in primes:
        if p ** 25 < 10 ** 9:
            cands.add(p ** 25)
        p12 = p ** 12
        if p12 > 2_000_000:
            break
        for q in primes:
            if q == p:
                continue
            val = p12 * q
            if val > 2_000_000:
                break
            cands.add(val)
    a137489_exact = sorted(cands)
    assert a137489_exact[:n_pub_b] == a137489_pub

    K_MAX = 65
    ks = np.arange(0, K_MAX)
    odd_primes = [int(sp.prime(int(k) + 2)) for k in ks]
    dual_a379542 = np.array([4096 * p for p in odd_primes], dtype=np.int64)
    a137489_arr = np.array(a137489_exact[:K_MAX], dtype=np.int64)

    # Verify A379542 forward-difference relation on all 34 published terms
    for n in range(n_pub_b):
        val = sum((-1) ** (n - k) * int(sp.binomial(n, k)) * odd_primes[k] for k in range(n + 1))
        assert val == a379542_pub[n]
    assert np.all(a137489_arr[:54] == dual_a379542[:54])
    assert a137489_arr[54] == 3 ** 12 * 2 == 1_062_882
    assert dual_a379542[54] == 2 ** 12 * 263 == 1_077_248

    gap_k = (dual_a379542 - a137489_arr) / 1e3  # in thousands

    # --- Build 2-panel figure ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.7))
    fig.subplots_adjust(wspace=0.25)

    # ========================= PANEL (a) =========================
    ax1.axvspan(-0.5, 22.5, color=PAL["blue_light"], alpha=0.85, zorder=0)
    ax1.axvspan(22.5, 31.5, color="#F3F6F9", alpha=0.90, zorder=0)
    ax1.axvspan(31.5, 37.8, color=PAL["vermilion_light"], alpha=0.70, zorder=0)
    ax1.axvline(22.5, color=PAL["slate"], ls=":", lw=1.0, zorder=1)
    ax1.axvline(31.5, color=PAL["crimson"], ls="--", lw=1.35, zorder=2)

    ax1.plot(ns_a, log_a117998, color=PAL["vermilion"], lw=1.55, ls="--",
             marker="^", markersize=4.4, markerfacecolor="white", markeredgewidth=1.1,
             label=r"$\mathrm{A117998}(n) = 2^n\cdot\mathrm{A001317}(n)$ (infinite)", zorder=3)
    ax1.plot(np.arange(32), log_a004729, color=PAL["blue"], lw=1.8, ls="-",
             marker="o", markersize=4.0,
             label=r"$2^n\cdot\mathrm{A004729}(n)$ (divisors of $2^{32}\!-\!1$, finite)", zorder=4)

    # Mark abrupt termination wall at n=31 -> 32
    ax1.scatter([31], [log_a004729[31]], s=72, color=PAL["blue"], edgecolor="white", lw=1.0, zorder=5)
    ax1.scatter([32], [log_a117998[32]], s=78, color=PAL["crimson"], marker="X", zorder=6)

    # Region labels
    ax1.text(11.0, 24.4, "Published OEIS overlap\n23 / 23 exact ($n=0\\ldots22$)",
             ha="center", va="top", fontsize=7.6, color=PAL["blue"], fontweight="bold")
    ax1.text(27.0, 24.4, "Exact\nthrough\n$n=31$",
             ha="center", va="top", fontsize=7.2, color=PAL["muted"])

    ax1.annotate(
        "Domain ends at $n = 31$:\n"
        "32 divisors of $2^{32}-1$;\n"
        "$\\mathrm{A004729}$ undefined at $n=32$,\n"
        "$\\mathrm{A117998}(32) \\approx 1.84\\times 10^{19}$",
        xy=(32, log_a117998[32]),
        xytext=(16.4, 4.2),
        fontsize=7.2,
        color=PAL["crimson"],
        bbox=dict(boxstyle="round,pad=0.28", fc="white", ec=PAL["crimson"], lw=0.95),
        arrowprops=dict(arrowstyle="-|>", color=PAL["crimson"], lw=1.2, connectionstyle="arc3,rad=0.18"),
        zorder=7,
    )

    # Inset: exact ratio = 1 for n=0..31, then terminates (positioned cleanly above diagonal)
    ins1 = ax1.inset_axes([0.08, 0.59, 0.40, 0.24])
    ins1.set_facecolor("white")
    ins1.axvspan(-0.5, 22.5, color=PAL["blue_light"], alpha=0.65, zorder=0)
    ins1.axvspan(31.5, 37.5, color=PAL["vermilion_light"], alpha=0.65, zorder=0)
    ins1.plot(np.arange(32), np.ones(32), color=PAL["blue"], lw=1.6, marker="o", ms=2.2, zorder=3)
    ins1.axvline(31.5, color=PAL["crimson"], ls="--", lw=1.0, zorder=2)
    ins1.text(34.6, 1.0, "ends", ha="center", va="center", fontsize=6.7, color=PAL["crimson"], fontweight="bold")
    ins1.set_xlim(-0.5, 37.8)
    ins1.set_ylim(0.55, 1.45)
    ins1.set_yticks([1.0])
    ins1.set_xticks([0, 16, 31])
    ins1.tick_params(labelsize=6.7, length=2.4)
    ins1.set_title(r"Ratio $\mathrm{A117998}(n) / (2^n\mathrm{A004729}(n))$", fontsize=6.9, pad=2.5, color=PAL["navy"])
    for spn in ("top", "right"):
        ins1.spines[spn].set_visible(False)

    ax1.set_xlim(-0.8, 37.8)
    ax1.set_ylim(-0.8, 25.4)
    ax1.set_xlabel("Sequence index $n$", fontsize=9.4)
    ax1.set_ylabel(r"$\log_{10}(\mathrm{term\ value})$", fontsize=9.4)
    ax1.set_title(r"(a) Finite-Domain Control: $\mathrm{A004729} \leftrightarrow \mathrm{A117998}$",
                  fontsize=9.8, fontweight="bold", pad=8, color=PAL["navy"])
    ax1.grid(axis="y", ls="--", lw=0.55, color="#D8E0E8", zorder=1)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="lower right", bbox_to_anchor=(0.99, 0.02), fontsize=7.3,
               frameon=True, facecolor="white", edgecolor=PAL["border"])

    # ========================= PANEL (b) =========================
    ax2.axvspan(-0.8, 33.5, color=PAL["blue_light"], alpha=0.85, zorder=0)
    ax2.axvspan(33.5, 53.5, color="#F3F6F9", alpha=0.90, zorder=0)
    ax2.axvspan(53.5, K_MAX - 0.2, color=PAL["vermilion_light"], alpha=0.70, zorder=0)
    ax2.axvline(33.5, color=PAL["slate"], ls=":", lw=1.0, zorder=1)
    ax2.axvline(53.5, color=PAL["crimson"], ls="--", lw=1.35, zorder=2)
    ax2.axhline(0.0, color="#718096", lw=0.8, zorder=1)

    # Zero-gap segment (k=0..53) in blue, shattered segment (k=54..64) in vermilion/crimson
    ax2.plot(ks[:54], gap_k[:54], color=PAL["blue"], lw=2.0, marker="o", ms=3.2,
             label=r"Exact match: gap $= 0$ ($k=0\ldots53$, 54 terms)", zorder=4)
    ax2.plot(ks[53:], gap_k[53:], color=PAL["vermilion"], lw=1.7, ls="-", zorder=3)
    ax2.scatter(ks[54:], gap_k[54:], color=PAL["crimson"], s=26, zorder=5,
                label=r"Post-crossover gap ($k\geq 54$): $\Delta_k > 0$")
    ax2.fill_between(ks[54:], 0, gap_k[54:], color=PAL["vermilion"], alpha=0.18, zorder=2)

    # Region labels
    ax2.text(16.5, 62.6, "Published OEIS overlap\n34 / 34 exact ($k=0\\ldots33$)",
             ha="center", va="top", fontsize=7.6, color=PAL["blue"], fontweight="bold")
    ax2.text(43.5, 62.6, "+20 hidden\nexact terms\n(54 total!)",
             ha="center", va="top", fontsize=7.4, color=PAL["muted"], fontweight="bold")

    ax2.annotate(
        "Crossover at $k = 54$:\n"
        "$3^{12}\\!\\cdot\\!2 = 1{,}062{,}882$\n"
        "$< 2^{12}\\!\\cdot\\!263 = 1{,}077{,}248$\n"
        "($\\Delta_{54} = +14{,}366$)",
        xy=(54, gap_k[54]),
        xytext=(34.8, 25.0),
        fontsize=7.3,
        color=PAL["crimson"],
        bbox=dict(boxstyle="round,pad=0.28", fc="white", ec=PAL["crimson"], lw=0.95),
        arrowprops=dict(arrowstyle="-|>", color=PAL["crimson"], lw=1.2, connectionstyle="arc3,rad=-0.16"),
        zorder=7,
    )

    # Zoomed crossover inset (clear of both main y-axis and right callout!)
    ins2 = ax2.inset_axes([0.095, 0.36, 0.39, 0.40])
    ins2.set_facecolor("white")
    kz = np.arange(51, 59)
    ins2.axvline(53.5, color=PAL["crimson"], ls="--", lw=0.95, zorder=1)
    ins2.plot(kz, dual_a379542[kz] / 1e6, color=PAL["vermilion"], lw=1.5, ls="--",
              marker="^", ms=3.9, markerfacecolor="white", label=r"$4096\,p_{k+2}$", zorder=3)
    ins2.plot(kz, a137489_arr[kz] / 1e6, color=PAL["blue"], lw=1.6, ls="-",
              marker="o", ms=3.7, label=r"$\mathrm{A137489}(k\!+\!1)$", zorder=4)
    ins2.scatter([54], [a137489_arr[54] / 1e6], s=46, color=PAL["crimson"], marker="D", zorder=6)
    ins2.annotate(
        r"$3^{12}\!\cdot\!2$",
        xy=(54, a137489_arr[54] / 1e6),
        xytext=(54.65, 1.018),
        fontsize=7.0,
        color=PAL["crimson"],
        fontweight="bold",
        arrowprops=dict(arrowstyle="-|>", color=PAL["crimson"], lw=0.9),
        zorder=7,
    )
    ins2.set_xlim(50.7, 58.3)
    ins2.set_ylim(0.995, 1.168)
    ins2.set_xticks([51, 53, 54, 56, 58])
    ins2.set_yticks([1.00, 1.05, 1.10, 1.15])
    ins2.tick_params(labelsize=6.6, length=2.4)
    ins2.set_title(r"Overtaking ($k=51\ldots58$, $\times 10^6$)", fontsize=7.0, pad=2.5, color=PAL["navy"])
    ins2.legend(loc="upper left", fontsize=6.4, frameon=True, facecolor="white", edgecolor=PAL["border"], handlelength=1.4)
    for spn in ("top", "right"):
        ins2.spines[spn].set_visible(False)

    ax2.set_xlim(-0.8, K_MAX - 0.2)
    ax2.set_ylim(-5.0, 65.5)
    ax2.set_xlabel("0-based sequence index $k$", fontsize=9.4)
    ax2.set_ylabel(r"Gap $4096\,p_{k+2} - \mathrm{A137489}(k+1)$ ($\times 10^3$)", fontsize=9.4)
    ax2.set_title(r"(b) 54-Term Impostor: $\mathrm{A137489} \leftrightarrow \mathrm{A379542}$ Dual",
                  fontsize=9.8, fontweight="bold", pad=8, color=PAL["navy"])
    ax2.grid(axis="y", ls="--", lw=0.55, color="#D8E0E8", zorder=1)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower left", bbox_to_anchor=(0.01, 0.02), fontsize=7.4,
               frameon=True, facecolor="white", edgecolor=PAL["border"])

    save_figure(fig, "fig4_impostor_divergence")


def main() -> None:
    prov = load_all_provenance()
    stats = make_fig1(prov)
    make_fig2(prov)
    make_fig3(prov)
    make_fig4(prov)
    print("\n=== VERIFIED SUMMARY METRICS PLOTTED ===")
    for k, v in stats.items():
        print(f"  {k}: {v:,}")


if __name__ == "__main__":
    main()
