#!/usr/bin/env python3
"""
OEIS Jacobi-Rosetta Cross-Field Harvest (Cycle 3).

1. Inspects Cycle 2's verified_full_candidates.json and reconstructs the complete
   582 descriptive zero-word-overlap primary pairs + 199 scale pairs from
   stripped.gz and names.gz on disk (no re-download).
2. Excludes the 12 pairs already audited in Cycle 2 (and their collision buckets).
3. Ranks untouched descriptive pairs by cross-domain conceptual distance and
   selects 24 diverse, high-wonder distant-world candidate pairs.
4. Politely queries https://oeis.org/search?q=id:Axxxxxx&fmt=json (sleep >= 1.05s
   between live requests, reusing Cycle 2's oeis_api_cache.json) and saves the
   updated cache to oeis_c3_cache.json.
5. Audits 0-hop and 1-hop cross-references across all OEIS JSON text fields,
   classifying each pair as COMPLETELY_UNLINKED, DIRECTLY_UNLINKED, or ALREADY_LINKED.
6. Verifies the exact algebraic transform across ALL published terms in
   stripped.gz using exact fractions.Fraction / int arithmetic.
7. Saves structured results to oeis_harvest_results.json.
"""

import gzip
import json
import os
import re
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction

import requests

_DATA_ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
CYCLE2_DATA_DIR = os.path.join(_DATA_ROOT, "cycle2")
CYCLE2_SCRIPTS_DIR = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "cycle2"))
CYCLE3_DATA_DIR = os.path.join(_DATA_ROOT, "cycle3")

VERIFIED_CANDIDATES_PATH = os.path.join(CYCLE2_DATA_DIR, "verified_full_candidates.json")
CYCLE2_SUMMARY_PATH = os.path.join(CYCLE2_DATA_DIR, "oeis_link_check_summary.json")
CYCLE2_CACHE_PATH = os.path.join(CYCLE2_DATA_DIR, "oeis_api_cache.json")
STRIPPED_PATH = os.path.join(CYCLE2_DATA_DIR, "stripped.gz")
NAMES_PATH = os.path.join(CYCLE2_DATA_DIR, "names.gz")

CYCLE3_CACHE_PATH = os.path.join(CYCLE3_DATA_DIR, "oeis_c3_cache.json")
HARVEST_OUT_PATH = os.path.join(CYCLE3_DATA_DIR, "oeis_harvest_results.json")

sys.path.insert(0, CYCLE2_SCRIPTS_DIR)
from oeis_jacobi_scan import (  # noqa: E402
    P,
    extract_a_refs,
    extract_content_words,
    is_pure_formula_title,
    jacobi_cf_mod_p,
    load_names,
    make_primary_key,
    make_scale_invariant_key,
)
from verify_full_sequences import (  # noqa: E402
    apply_binomial_exact,
    apply_lambda_invert_exact,
    apply_scale_exact,
    rational_reconstruct,
)

# Famous OEIS hubs whose shared citation does not imply awareness of a specific twin
FAMOUS_HUBS = {
    "A000012", "A000027", "A000045", "A000079", "A000108", "A000110",
    "A000124", "A000142", "A000166", "A000201", "A000217", "A000290",
    "A000302", "A000670", "A000798", "A000984", "A001003", "A001006",
    "A001147", "A001405", "A001764", "A001950", "A002426", "A006318",
    "A007318", "A011782",
}

DOMAIN_PATTERNS = {
    "physics_statmech": [
        r"\bising\b", r"\bfeynman\b", r"\bquantum electrodynamics\b", r"\bqed\b",
        r"\bpropagators?\b", r"\bvacuum polarization\b", r"\bnome\b",
        r"\bdirected animals?\b", r"\bcrystal ball\b", r"\bwiener index\b",
    ],
    "lie_random_matrix": [
        r"\busp\(", r"\bu\(1\)", r"\bb_2\b", r"\bb_n\b", r"\bc_n\b", r"\bd_n\b",
        r"\bcoxeter\b", r"\broot system\b", r"\brandom matrix\b", r"\btensor power\b",
        r"\birreducible representation\b", r"\breflectable\b",
    ],
    "algebra_operad": [
        r"\boperad\b", r"\bbaxter\b", r"\bpoincar[eé] series\b",
        r"\bnoncommuting\b", r"\bnoncommutative\b", r"\bhurwitz\b",
        r"\bmatrix logarithm\b",
    ],
    "logic_languages": [
        r"\btruth tables?\b", r"\bbracketed formulas?\b", r"\bboolean functions?\b",
        r"\bfanout-free\b", r"\bcontext-free grammar\b", r"\bvenn diagram\b",
    ],
    "automata_games": [
        r"\bcellular automaton\b", r"\brule 102\b", r"\bmousetrap\b",
        r"\bstockhausen\b", r"\bcoalitions?\b", r"\bn-person game\b",
        r"\bpreperiodic bits\b", r"\bperiodic bits\b", r"\bternary strings?\b",
        r"\b10-ary words?\b",
    ],
    "chemistry_bio": [
        r"\bcatafusenes?\b", r"\bpolyenoids?\b", r"\bphylogenetic\b",
    ],
    "topology_polyhedra": [
        r"\bt_4-topologies\b", r"\boctahedra\b", r"\bgluings\b",
        r"\bplanar maps?\b", r"\bunicursal\b", r"\bpolyominoes?\b", r"\bl1 norm\b",
    ],
    "number_theory_analysis": [
        r"\bpi\b", r"\beuler totient\b", r"\bregular polygons\b",
        r"\bdivisors of 2\^32\b", r"\bchebyshev\b", r"\bhermite\b",
        r"\blambertw\b", r"\bbernoulli\b", r"\bgenocchi\b", r"\barccot\b",
        r"\bpolylogarithm\b", r"\blehmer-comtet\b", r"\bx\^x\b", r"\bgcd\(",
        r"\bself-convolutive\b", r"\bmultinomial\b", r"\bdouble factorials\b",
        r"\bcatalan-larcombe-french\b", r"\bp-adic\b",
    ],
    "graphs_posets_matrices": [
        r"\bspanning trees?\b", r"\bchordal graphs?\b", r"\brook graph\b",
        r"\bmatchings\b", r"\btur[aá]n\b", r"\b\(0,1\)-matrices\b",
        r"\bset-systems?\b", r"\bposets?\b", r"\bantichains?\b", r"\bst-graphs?\b",
        r"\bdirected acyclic graphs?\b",
    ],
    "permutations_tableaux": [
        r"\binvolutions?\b", r"\breverse-complement\b", r"\bderangements?\b",
        r"\bmultiset permutations?\b", r"\bweak order\b", r"\bskew-merged\b",
        r"\bweighted permutations?\b", r"\byoung tableaux\b",
    ],
    "walks_trees_polygons": [
        r"\bsquare lattice\b", r"\b3d walks\b", r"\bwalks within n\^[23]\b",
        r"\bordered trees?\b", r"\brooted trees?\b", r"\bternary trees?\b",
        r"\bmotzkin\b", r"\bchessboard\b", r"\bking\b", r"\bnoncrossing bushes\b",
        r"\bschroeder's fourth\b", r"\bdissections of a polygon\b",
    ],
}

DOMAIN_TIER = {
    "physics_statmech": 3,
    "lie_random_matrix": 3,
    "algebra_operad": 3,
    "logic_languages": 3,
    "automata_games": 3,
    "chemistry_bio": 3,
    "topology_polyhedra": 2,
    "number_theory_analysis": 2,
    "graphs_posets_matrices": 1,
    "permutations_tableaux": 1,
    "walks_trees_polygons": 1,
}

NOISE_PATTERNS = [
    r"\bduplicate of\b",
    r"\ba0\d{5}/",
    r"^related to\b",
    r"\bsecond right hand column\b",
    r"\bautosequence\b",
    r"\bpartial sums of\b",
    r"\bfirst difference\b",
    r"\bevaluation of the\b",
]


def classify_title(title):
    tl = title.lower()
    if any(re.search(p, tl) for p in NOISE_PATTERNS):
        return set(), True
    tags = set()
    for dom, pats in DOMAIN_PATTERNS.items():
        if any(re.search(p, tl) for p in pats):
            tags.add(dom)
    return tags, False


def subtheme_signature(title):
    tl = title.lower()
    for key in ["usp(", "reverse-complement", "truth table", "2-polytridendriform", "sheffer", "feynman"]:
        if key in tl:
            return key
    return None


def verify_full_transform_exact(raw1, raw2, s_rat, c_rat, lam_rat):
    """
    Verify exact transform over ALL min(len(s1), len(s2)) nonzero-stripped terms
    using exact arbitrary-precision Fraction arithmetic (NO artificial length cap).
    """
    lz1 = 0
    while lz1 < len(raw1) and raw1[lz1] == 0:
        lz1 += 1
    lz2 = 0
    while lz2 < len(raw2) and raw2[lz2] == 0:
        lz2 += 1
    s1 = raw1[lz1:]
    s2 = raw2[lz2:]
    n = min(len(s1), len(s2))
    a0_1 = s1[0]
    a0_2 = s2[0]
    n1 = [Fraction(x, a0_1) for x in s1[:n]]
    n2 = [Fraction(x, a0_2) for x in s2[:n]]

    t1 = apply_scale_exact(n1, s_rat)
    t1 = apply_binomial_exact(t1, c_rat)
    t1 = apply_lambda_invert_exact(t1, lam_rat)

    matched = 0
    first_mismatch = None
    for idx in range(n):
        if t1[idx] != n2[idx]:
            first_mismatch = idx
            break
        matched += 1
    return {
        "n_common": n,
        "n_matched": matched,
        "exact_all_common": (first_mismatch is None),
        "first_mismatch_idx": first_mismatch,
        "len1_nz": len(s1),
        "len2_nz": len(s2),
        "lz1": lz1,
        "lz2": lz2,
        "a0_1": a0_1,
        "a0_2": a0_2,
    }


def fetch_oeis_entry(aid, session):
    url = f"https://oeis.org/search?q=id:{aid}&fmt=json"
    resp = session.get(url, timeout=25)
    resp.raise_for_status()
    data = resp.json()
    if isinstance(data, list):
        results = data
    elif isinstance(data, dict):
        results = data.get("results") or []
    else:
        results = []
    num = int(aid[1:])
    for r in results:
        if r.get("number") == num:
            return r, url
    return (results[0] if results else None), url


def extract_all_text_and_refs(entry):
    if not entry:
        return "", set(), {}
    fields = [
        "name", "comment", "formula", "xref", "link",
        "references", "reference", "maple", "mathematica",
        "program", "example", "ext",
    ]
    per_field = {}
    all_chunks = []
    for k in fields:
        v = entry.get(k, "")
        if v is None:
            txt = ""
        elif isinstance(v, list):
            txt = "\n".join(str(x) for x in v)
        else:
            txt = str(v)
        per_field[k] = txt
        all_chunks.append(txt)
    full_text = "\n".join(all_chunks)
    refs = set(re.findall(r"A\d{6}", full_text))
    return full_text, refs, per_field


def main():
    t0 = time.time()
    os.makedirs(CYCLE3_DATA_DIR, exist_ok=True)

    with open(VERIFIED_CANDIDATES_PATH) as f:
        vfc = json.load(f)
    with open(CYCLE2_SUMMARY_PATH) as f:
        c2_summary = json.load(f)

    audited_pairs = {tuple(sorted((x["a1"], x["a2"]))) for x in c2_summary}
    audited_aids = {x["a1"] for x in c2_summary} | {x["a2"] for x in c2_summary}
    in_vfc_pairs = {
        tuple(sorted((x["a1"], x["a2"])))
        for src in ("top_diverse_verified_primary", "all_verified_primary_top200", "verified_scale")
        for x in vfc[src]
    }

    print(f"Loaded Cycle 2 verified_full_candidates.json: {len(in_vfc_pairs)} unique pairs; {len(audited_pairs)} already audited.")

    names = load_names(NAMES_PATH)
    m, n_req = 8, 16
    primary_buckets = defaultdict(list)
    seq_info = {}
    raw_seqs = {}

    print("Scanning stripped.gz on disk for complete 582 descriptive primary pool & full sequences...")
    with gzip.open(STRIPPED_PATH, "rt", encoding="utf-8", errors="replace") as f:
        for line in f:
            if not line or line[0] == "#":
                continue
            sp = line.find(" ")
            if sp == -1:
                continue
            aid = line[:sp]
            rest = line[sp + 1 :].strip().strip(",")
            if not rest:
                continue
            parts = rest.split(",")
            if len(parts) < n_req:
                continue
            lz = 0
            while lz < len(parts) and parts[lz] == "0":
                lz += 1
            if len(parts) - lz < n_req:
                continue
            try:
                slice16 = [int(parts[lz + i]) for i in range(n_req)]
            except ValueError:
                continue
            a0 = slice16[0] % P
            if a0 == 0:
                continue
            inv_a0 = 1 if a0 == 1 else pow(a0, P - 2, P)
            norm16 = [x % P for x in slice16] if a0 == 1 else [(x % P) * inv_a0 % P for x in slice16]
            res = jacobi_cf_mod_p(norm16, m=m)
            if res is None:
                continue
            alpha, beta = res
            pkey = make_primary_key(alpha, beta)
            skey = make_scale_invariant_key(alpha, beta)
            primary_buckets[pkey].append(aid)
            seq_info[aid] = (alpha, beta, tuple(norm16), lz, parts, pkey, skey)

    def get_raw(aid):
        if aid not in raw_seqs:
            raw_seqs[aid] = [int(x) for x in seq_info[aid][4]]
        return raw_seqs[aid]

    audited_skeys = {seq_info[a][6] for a in audited_aids if a in seq_info}

    candidates = {}
    total_desc_primary = 0
    for pkey, aids in primary_buckets.items():
        by_norm = defaultdict(list)
        for a in aids:
            by_norm[seq_info[a][2]].append(a)
        if len(by_norm) < 2:
            continue
        ng = list(by_norm.values())
        for i in range(len(ng)):
            for j in range(i + 1, len(ng)):
                for a1 in ng[i]:
                    t1 = names.get(a1, "")
                    w1, r1 = extract_content_words(t1), extract_a_refs(t1)
                    if not w1 or is_pure_formula_title(t1):
                        continue
                    for a2 in ng[j]:
                        t2 = names.get(a2, "")
                        w2, r2 = extract_content_words(t2), extract_a_refs(t2)
                        if not w2 or is_pure_formula_title(t2):
                            continue
                        if a2 in r1 or a1 in r2 or (r1 & r2) or (w1 & w2):
                            continue
                        al1, al2 = seq_info[a1][0], seq_info[a2][0]
                        c_rat = rational_reconstruct((al2[1] - al1[1]) % P, bound=1000)
                        lam_rat = rational_reconstruct((al2[0] - al1[0] - (al2[1] - al1[1])) % P, bound=1000)
                        if c_rat is None or lam_rat is None:
                            continue
                        ver = verify_full_transform_exact(get_raw(a1), get_raw(a2), Fraction(1), c_rat, lam_rat)
                        if ver["exact_all_common"]:
                            total_desc_primary += 1
                            pk = tuple(sorted((a1, a2)))
                            if pk in audited_pairs:
                                continue
                            s1_nz = get_raw(a1)[seq_info[a1][3] :]
                            s2_nz = get_raw(a2)[seq_info[a2][3] :]
                            is_sh = (
                                s1_nz[1 : min(10, len(s1_nz))] == s2_nz[: min(9, len(s2_nz))]
                                or s2_nz[1 : min(10, len(s2_nz))] == s1_nz[: min(9, len(s1_nz))]
                            )
                            candidates[pk] = {
                                "kind": "primary",
                                "in_vfc_json": pk in in_vfc_pairs,
                                "a1": a1,
                                "a2": a2,
                                "t1": t1,
                                "t2": t2,
                                "s": "1",
                                "c": str(c_rat),
                                "lam": str(lam_rat),
                                "group_size": len(aids),
                                "is_simple_shift": is_sh,
                                "skey": str(seq_info[a1][6]),
                                "skey_raw": seq_info[a1][6],
                                "verification": ver,
                            }

    scale_added = 0
    for x in vfc["verified_scale"]:
        pk = tuple(sorted((x["a1"], x["a2"])))
        if pk in audited_pairs or pk in candidates:
            continue
        a1, a2 = x["a1"], x["a2"]
        s_rat = Fraction(x["s"])
        c_rat = Fraction(x["c"])
        lam_rat = Fraction(x["lam"])
        ver = verify_full_transform_exact(get_raw(a1), get_raw(a2), s_rat, c_rat, lam_rat)
        if not ver["exact_all_common"]:
            continue
        skey_raw = seq_info[a1][6] if a1 in seq_info else (a1, a2)
        scale_added += 1
        candidates[pk] = {
            "kind": "scale",
            "in_vfc_json": True,
            "a1": a1,
            "a2": a2,
            "t1": x["t1"],
            "t2": x["t2"],
            "s": x["s"],
            "c": x["c"],
            "lam": x["lam"],
            "group_size": x["group_size"],
            "is_simple_shift": False,
            "skey": str(skey_raw),
            "skey_raw": skey_raw,
            "verification": ver,
        }

    print(
        f"Reconstructed {total_desc_primary} descriptive primary pairs + {scale_added} untouched scale pairs "
        f"({len(candidates)} total untouched candidates) in {time.time() - t0:.1f}s."
    )

    scored = []
    for pk, item in candidates.items():
        if item["is_simple_shift"]:
            continue
        if item["a1"] in audited_aids or item["a2"] in audited_aids:
            continue
        if item["skey_raw"] in audited_skeys:
            continue
        d1, n1 = classify_title(item["t1"])
        d2, n2 = classify_title(item["t2"])
        if n1 or n2 or not d1 or not d2:
            continue
        if d1 & d2:
            continue
        t1_max = max(DOMAIN_TIER[d] for d in d1)
        t2_max = max(DOMAIN_TIER[d] for d in d2)
        sc = 30 * (t1_max + t2_max)
        if t1_max >= 2 and t2_max >= 2:
            sc += 40
        elif t1_max >= 2 and t2_max >= 1:
            sc += 15
        if item["verification"]["n_common"] >= 20:
            sc += 15
        if item["group_size"] <= 5:
            sc += 20
        elif item["group_size"] <= 10:
            sc += 10
        if item["kind"] == "primary":
            sc += 5
        scored.append((sc, sorted(d1), sorted(d2), item))

    scored.sort(
        key=lambda r: (
            -r[0],
            r[3]["group_size"],
            -r[3]["verification"]["n_common"],
            r[3]["a1"],
            r[3]["a2"],
        )
    )

    selected = []
    used_skeys = set()
    subtheme_counts = Counter()
    for sc, d1, d2, item in scored:
        if item["skey"] in used_skeys:
            continue
        st1 = subtheme_signature(item["t1"])
        st2 = subtheme_signature(item["t2"])
        if st1 and subtheme_counts[st1] >= 2:
            continue
        if st2 and subtheme_counts[st2] >= 2:
            continue
        used_skeys.add(item["skey"])
        if st1:
            subtheme_counts[st1] += 1
        if st2:
            subtheme_counts[st2] += 1
        item["distance_score"] = sc
        item["domains_1"] = d1
        item["domains_2"] = d2
        selected.append(item)
        if len(selected) >= 24:
            break

    print(f"\nSelected {len(selected)} highest-wonder cross-domain candidate pairs:")
    for idx, it in enumerate(selected, 1):
        ver = it["verification"]
        print(
            f"  [{idx:2d}] sc={it['distance_score']:3d} [{it['kind']:7s}] "
            f"{it['a1']} <-> {it['a2']} | s={it['s']}, c={it['c']}, lam={it['lam']} | "
            f"{ver['n_matched']}/{ver['n_common']} terms | {it['domains_1']} <-> {it['domains_2']}"
        )

    cache = {}
    if os.path.exists(CYCLE2_CACHE_PATH):
        with open(CYCLE2_CACHE_PATH) as f:
            cache.update(json.load(f))
    if os.path.exists(CYCLE3_CACHE_PATH):
        with open(CYCLE3_CACHE_PATH) as f:
            cache.update(json.load(f))

    needed_ids = []
    for it in selected:
        for aid in (it["a1"], it["a2"]):
            if aid not in needed_ids:
                needed_ids.append(aid)

    session = requests.Session()
    session.headers.update({"User-Agent": "OEIS-Jacobi-Rosetta-Harvest/3.0 (polite-research-client)"})

    live_calls = 0
    for aid in needed_ids:
        if aid in cache and cache[aid] is not None:
            continue
        try:
            entry, url = fetch_oeis_entry(aid, session)
            cache[aid] = entry
            live_calls += 1
            print(f"  [OEIS HTTP {live_calls:2d}] {url} -> {'OK' if entry else 'EMPTY'}")
        except Exception as exc:
            print(f"  [OEIS ERR] {aid}: {exc}")
            cache[aid] = None
        time.sleep(1.05)

    with open(CYCLE3_CACHE_PATH, "w") as f:
        json.dump(cache, f, indent=2)
    print(f"\nCompleted {live_calls} live OEIS HTTP calls (rate-limited >= 1.05s). Saved cache to {CYCLE3_CACHE_PATH}.")

    audited_results = []
    status_counts = Counter()
    for idx, it in enumerate(selected, 1):
        a1, a2 = it["a1"], it["a2"]
        e1, e2 = cache.get(a1), cache.get(a2)
        if not e1 or not e2:
            print(f"[MISSING] {a1} or {a2} missing from OEIS JSON response!")
            continue

        _, refs1, pf1 = extract_all_text_and_refs(e1)
        _, refs2, pf2 = extract_all_text_and_refs(e2)
        refs1.discard(a1)
        refs2.discard(a2)

        a1_mentions_a2 = sorted(k for k, v in pf1.items() if a2 in v)
        a2_mentions_a1 = sorted(k for k, v in pf2.items() if a1 in v)
        shared_refs = sorted(refs1 & refs2)
        shared_non_hubs = [r for r in shared_refs if r not in FAMOUS_HUBS]
        shared_hubs_only = [r for r in shared_refs if r in FAMOUS_HUBS]

        if a1_mentions_a2 or a2_mentions_a1:
            link_status = "ALREADY_LINKED"
        elif not shared_refs:
            link_status = "COMPLETELY_UNLINKED"
        else:
            link_status = "DIRECTLY_UNLINKED"
        status_counts[link_status] += 1

        rec = {
            "rank": idx,
            "kind": it["kind"],
            "in_vfc_json": it["in_vfc_json"],
            "distance_score": it["distance_score"],
            "domains_1": it["domains_1"],
            "domains_2": it["domains_2"],
            "a1": a1,
            "a2": a2,
            "s": it["s"],
            "c": it["c"],
            "lam": it["lam"],
            "group_size": it["group_size"],
            "verification": it["verification"],
            "link_status": link_status,
            "a1_mentions_a2_fields": a1_mentions_a2,
            "a2_mentions_a1_fields": a2_mentions_a1,
            "shared_refs": shared_refs,
            "shared_hubs": shared_hubs_only,
            "shared_non_hubs": shared_non_hubs,
            "only_shares_famous_hubs": (link_status == "DIRECTLY_UNLINKED" and len(shared_non_hubs) == 0),
            "name1": e1.get("name", it["t1"]),
            "name2": e2.get("name", it["t2"]),
            "offset1": e1.get("offset", ""),
            "offset2": e2.get("offset", ""),
            "author1": e1.get("author", ""),
            "author2": e2.get("author", ""),
            "formula1": e1.get("formula", []) or [],
            "formula2": e2.get("formula", []) or [],
            "comment1": e1.get("comment", []) or [],
            "comment2": e2.get("comment", []) or [],
            "xref1": e1.get("xref", []) or [],
            "xref2": e2.get("xref", []) or [],
        }
        audited_results.append(rec)

        ver = it["verification"]
        print("=" * 92)
        print(
            f"[{idx:2d}] {link_status:20s} | {a1} <-> {a2} | "
            f"s={it['s']}, c={it['c']}, lam={it['lam']} | "
            f"{ver['n_matched']}/{ver['n_common']} terms (a0={ver['a0_1']}/{ver['a0_2']}, lz={ver['lz1']}/{ver['lz2']})"
        )
        print(f"     {a1} ({rec['offset1']}): {rec['name1']}")
        print(f"     {a2} ({rec['offset2']}): {rec['name2']}")
        print(f"     0-hop: {a1}->({a1_mentions_a2}), {a2}->({a2_mentions_a1}) | 1-hop shared ({len(shared_refs)}): {shared_refs}")

    print("\n" + "=" * 92)
    print("AUDIT SUMMARY:")
    for k, v in status_counts.items():
        print(f"  {k:22s}: {v}")

    payload = {
        "metadata": {
            "total_desc_primary_verified": total_desc_primary,
            "total_untouched_pool": len(candidates),
            "total_scored_cross_domain": len(scored),
            "pairs_audited": len(audited_results),
            "live_oeis_http_calls": live_calls,
            "status_counts": dict(status_counts),
        },
        "results": audited_results,
    }
    with open(HARVEST_OUT_PATH, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved structured harvest results to {HARVEST_OUT_PATH}")


if __name__ == "__main__":
    main()
