#!/usr/bin/env python3
"""
Night 2 / Cycle 4 — Wave 2 Harvest of Untouched Zero-Word-Overlap OEIS Twins.

From the remaining untouched full-length-verified zero-word-overlap primary + scale
candidates already on disk (excluding all Cycle 2 and Cycle 3 audited pairs, sequences,
and scale-invariant J-fraction equivalence buckets):
  1. Scores candidates by cross-domain conceptual distance across 13 rich scientific
     and mathematical fields, filtering out pure-formula / triangle-row / autosequence
     noise so BOTH sides describe concrete mathematical/scientific objects.
  2. Selects the top 42 diverse (1 per skey bucket) highest-wonder candidate pairs.
  3. Politely audits all 42 pairs against live OEIS JSON (>= 0.65s delay between live
     HTTP calls, seeding read-only from Cycle 2 & Cycle 3 caches, saving new cache to
     data/oeis_cycle4/oeis_c4_cache.json).
  4. Classifies 0-hop & 1-hop cross-references AND automatically flags any 'fini'
     (finite sequence) impostor warnings from OEIS keywords!
  5. Writes wave2_harvest.csv and wave2_harvest.json under data/oeis_cycle4/.
"""

import csv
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
CYCLE2_DATA = os.path.join(_DATA_ROOT, "cycle2")
CYCLE2_SCRIPTS = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "cycle2"))
CYCLE3_DATA = os.path.join(_DATA_ROOT, "cycle3")
OUT_DIR = os.path.join(_DATA_ROOT, "cycle4")

sys.path.insert(0, CYCLE2_SCRIPTS)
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

FAMOUS_HUBS = {
    "A000012", "A000027", "A000045", "A000079", "A000108", "A000110",
    "A000124", "A000142", "A000166", "A000201", "A000217", "A000290",
    "A000302", "A000670", "A000798", "A000984", "A001003", "A001006",
    "A001147", "A001405", "A001764", "A001950", "A002426", "A006318",
    "A007318", "A011782",
}

DOMAIN_PATTERNS = {
    "physics_statmech": [
        r"\bising\b", r"\bfeynman\b", r"\bquantum\b", r"\bspin\b", r"\bfermion",
        r"\bboson", r"\bpolymer", r"\bpercolation\b", r"\blattice\b", r"\bentropy\b",
        r"\bdimer", r"\bmonomer", r"\bmeander", r"\bcircuit", r"\bresistor",
        r"\bnetworks?\b", r"\bseries-parallel\b", r"\byoke-chains?\b",
    ],
    "bio_chem": [
        r"\bhairpin\b", r"\brna\b", r"\bdna\b", r"\bprotein", r"\bsecondary structure",
        r"\bphylogenetic\b", r"\balkane", r"\bmolecule", r"\bhydrocarbon", r"\bbenzenoid",
        r"\bfusene", r"\bpolyenoid", r"\bisomer", r"\bchemical\b", r"\bcladogram",
    ],
    "lie_random_matrix": [
        r"\busp\(", r"\bsu\(", r"\bso\(", r"\bu\(", r"\bb_2\b", r"\bb_n\b", r"\bc_n\b",
        r"\bd_n\b", r"\bcoxeter\b", r"\broot system\b", r"\brandom matrix\b",
        r"\btensor power\b", r"\birreducible representation\b", r"\bweyl\b",
        r"\bchar(acteristic)? poly", r"\binvariants?\b", r"\bsymplectic\b",
    ],
    "algebra_operad": [
        r"\boperad\b", r"\bpoincar[eé]\b", r"\bhomolog", r"\bcohomolog", r"\balgebra\b",
        r"\bnoncommut", r"\bgroup\b", r"\bsemigroup\b", r"\bmonoid\b", r"\bideal\b",
        r"\bquiver\b", r"\bhecke\b", r"\blie\b", r"\bidempotent\b", r"\brelation",
        r"\bclosure\b", r"\bmatroid\b", r"\bhilbert\b",
    ],
    "logic_cs_games": [
        r"\btruth table", r"\bboolean\b", r"\bgrammar\b", r"\bvenn\b", r"\bautomaton\b",
        r"\bgame\b", r"\bchess\b", r"\brook\b", r"\bking\b", r"\bqueen\b", r"\bknight\b",
        r"\btournament\b", r"\bvoting\b", r"\bballot\b", r"\bstack-sortable\b",
        r"\bparenthes", r"\bbracket", r"\bcode\b", r"\bword", r"\bstring", r"\balphabet\b",
        r"\bsubstitution", r"\bqueue\b", r"\bparking\b", r"\bcoalition\b",
    ],
    "number_theory_analysis": [
        r"\bfactorization", r"\bdivisor", r"\bprime\b", r"\bbernoulli\b", r"\beuler\b",
        r"\bstirling\b", r"\bn[oø]rlund\b", r"\blambertw\b", r"\blogarithm",
        r"\bchebyshev\b", r"\bhermite\b", r"\bjacobi\b", r"\bbessel\b", r"\bzeta\b",
        r"\bmodular\b", r"\belliptic\b", r"\bdowling\b", r"\bcontinued fraction\b",
        r"\bhypergeometric\b", r"\bderivative\b", r"\bintegral\b", r"\bpi\b",
        r"\bfibonacci\b", r"\blucas\b", r"\bcentral\b.*\bnomial\b", r"\bmultinomial\b",
    ],
    "geometry_topology": [
        r"\bpolygon", r"\bdissection", r"\btriangulation", r"\bpolyomino", r"\bpolytope",
        r"\bpolyhedr", r"\bplanar map", r"\btiling", r"\bknot", r"\bbraid", r"\blink",
        r"\bsurface", r"\bmanifold", r"\bgenus\b", r"\bconvex\b", r"\bhyperplane",
        r"\bchamber", r"\barches\b", r"\bchord diagram", r"\bsphere\b", r"\btorus\b",
        r"\b3d\b", r"\b2d\b", r"\bdimension", r"\bsimplex\b", r"\bsimplicial\b",
    ],
    "graphs_posets_matrices": [
        r"\bgraph", r"\bposet", r"\bpartially ordered\b", r"\bantichain", r"\bchain",
        r"\bmatching", r"\bspanning\b", r"\bchordal\b", r"\bbipartite\b", r"\bplanar\b",
        r"\bclique", r"\bcoloring", r"\bcolouring", r"\bcover", r"\bbicovering",
        r"\bmatrices\b", r"\bmatrix\b", r"\b0-1\b", r"\b\(0,1\)\b", r"\bcomplete graph\b",
        r"\bacyclic\b", r"\bdigraph", r"\bdirected\b", r"\btournament\b",
    ],
    "permutations_tableaux": [
        r"\bpermutation", r"\binvolution", r"\btableaux\b", r"\btableau\b", r"\byoung\b",
        r"\bderangement", r"\bpattern", r"\bdescent", r"\bexcedance", r"\binversion",
        r"\bcycle\b", r"\bcycles\b", r"\bpartition", r"\bcomposition", r"\bset partition",
        r"\bpreferential arrangement", r"\bordered bell\b", r"\bfixed point",
    ],
    "walks_trees_paths": [
        r"\bwalk", r"\bpath", r"\bdyck\b", r"\bmotzkin\b", r"\bschr[oö]der\b",
        r"\btree", r"\bforest", r"\bbranch", r"\bleaf\b", r"\bleaves\b", r"\broot",
        r"\bjump", r"\brandom walk", r"\bquadrant\b", r"\boctant\b", r"\bexcursion",
        r"\bmeander", r"\bdelannoy\b", r"\bnarayana\b", r"\bcatalan\b",
    ],
}

DOMAIN_TIER = {
    "physics_statmech": 3,
    "bio_chem": 3,
    "lie_random_matrix": 3,
    "algebra_operad": 3,
    "logic_cs_games": 3,
    "geometry_topology": 2,
    "number_theory_analysis": 2,
    "graphs_posets_matrices": 1,
    "permutations_tableaux": 1,
    "walks_trees_paths": 1,
}

NOISE_PATTERNS = [
    r"\bduplicate of\b",
    r"\bautosequence\b",
    r"\bpartial sum",
    r"\bfirst difference",
    r"\bantidiagonal sum",
    r"\brow sum",
    r"\bcolumn \d+ of\b",
    r"\bmain diagonal of\b",
    r"\beigensequence\b",
    r"\bconvolution of\b",
    r"\bstirling\"? transform\b",
    r"\bcatalan transform\b",
    r"\breversion of\b",
    r"\bseries reversion of\b",
    r"\bshifts one place\b",
    r"\bderivative of log of\b",
    r"^g\.f\.\s",
    r"^a\(\d\)\s*=",
    r"^a\(n\)\s*=",
    r"\bpreceding\b",
    r"\bsecond column of\b",
    r"\bthird column of\b",
    r"\bdiagonal of triangle\b",
    r"\binverse of the triangle\b",
    r"\bexpansion of the e\.g\.f\.",
    r"\bseries expansion of\b",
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


def subtheme_key(title):
    tl = title.lower()
    for k in [
        "usp(", "young tableaux", "reverse-complement", "dowling",
        "central ", "random walk with jumps", "unlabeled (non-isolated) nodes",
        "dissections of a convex", "truth table", "b_2", "schroeder",
    ]:
        if k in tl:
            return k
    return None


def verify_full_exact(raw1, raw2, s_rat, c_rat, lam_rat):
    lz1 = next((i for i, v in enumerate(raw1) if v != 0), len(raw1))
    lz2 = next((i for i, v in enumerate(raw2) if v != 0), len(raw2))
    s1, s2 = raw1[lz1:], raw2[lz2:]
    n = min(len(s1), len(s2))
    n1 = [Fraction(x, s1[0]) for x in s1[:n]]
    n2 = [Fraction(x, s2[0]) for x in s2[:n]]
    t1 = apply_lambda_invert_exact(apply_binomial_exact(apply_scale_exact(n1, s_rat), c_rat), lam_rat)
    matched = 0
    mm = None
    for i in range(n):
        if t1[i] != n2[i]:
            mm = i
            break
        matched += 1
    return {
        "n_common": n, "n_matched": matched, "exact": mm is None,
        "len1_nz": len(s1), "len2_nz": len(s2),
        "lz1": lz1, "lz2": lz2, "a0_1": s1[0], "a0_2": s2[0],
    }


def fetch_oeis_entry(aid, session):
    url = f"https://oeis.org/search?q=id:{aid}&fmt=json"
    resp = session.get(url, timeout=25)
    resp.raise_for_status()
    data = resp.json()
    results = data if isinstance(data, list) else (data.get("results") or [] if isinstance(data, dict) else [])
    num = int(aid[1:])
    for r in results:
        if r.get("number") == num:
            return r, url
    return (results[0] if results else None), url


def extract_all_refs(entry):
    if not entry:
        return set(), {}
    fields = [
        "name", "comment", "formula", "xref", "link",
        "references", "reference", "maple", "mathematica",
        "program", "example", "ext",
    ]
    per_field = {}
    chunks = []
    for k in fields:
        v = entry.get(k, "")
        txt = "" if v is None else ("\n".join(str(x) for x in v) if isinstance(v, list) else str(v))
        per_field[k] = txt
        chunks.append(txt)
    refs = set(re.findall(r"A\d{6}", "\n".join(chunks)))
    return refs, per_field


def main():
    t0 = time.time()
    os.makedirs(OUT_DIR, exist_ok=True)

    with open(os.path.join(CYCLE2_DATA, "verified_full_candidates.json")) as f:
        vfc = json.load(f)
    with open(os.path.join(CYCLE2_DATA, "oeis_link_check_summary.json")) as f:
        c2 = json.load(f)
    with open(os.path.join(CYCLE3_DATA, "oeis_harvest_results.json")) as f:
        c3 = json.load(f)["results"]

    audited_pairs = {tuple(sorted((x["a1"], x["a2"]))) for x in c2} | {tuple(sorted((x["a1"], x["a2"]))) for x in c3}
    audited_aids = {x["a1"] for x in c2} | {x["a2"] for x in c2} | {x["a1"] for x in c3} | {x["a2"] for x in c3}

    names = load_names(os.path.join(CYCLE2_DATA, "names.gz"))
    m, n_req = 8, 16
    primary_buckets = defaultdict(list)
    seq_info = {}

    with gzip.open(os.path.join(CYCLE2_DATA, "stripped.gz"), "rt", encoding="utf-8", errors="replace") as f:
        for line in f:
            if not line or line[0] == "#":
                continue
            sp = line.find(" ")
            if sp == -1:
                continue
            aid = line[:sp]
            rest = line[sp + 1:].strip().strip(",")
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

    audited_skeys = {seq_info[a][6] for a in audited_aids if a in seq_info}
    raw_cache = {}
    def get_raw(aid):
        if aid not in raw_cache:
            raw_cache[aid] = [int(x) for x in seq_info[aid][4]]
        return raw_cache[aid]

    candidates = {}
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
                        pk = tuple(sorted((a1, a2)))
                        if pk in audited_pairs or a1 in audited_aids or a2 in audited_aids:
                            continue
                        if seq_info[a1][6] in audited_skeys:
                            continue
                        al1, al2 = seq_info[a1][0], seq_info[a2][0]
                        c_r = rational_reconstruct((al2[1] - al1[1]) % P, bound=1000)
                        l_r = rational_reconstruct((al2[0] - al1[0] - (al2[1] - al1[1])) % P, bound=1000)
                        if c_r is None or l_r is None:
                            continue
                        ver = verify_full_exact(get_raw(a1), get_raw(a2), Fraction(1), c_r, l_r)
                        if not ver["exact"]:
                            continue
                        s1_nz = get_raw(a1)[seq_info[a1][3]:]
                        s2_nz = get_raw(a2)[seq_info[a2][3]:]
                        is_sh = (
                            s1_nz[1:min(10, len(s1_nz))] == s2_nz[:min(9, len(s2_nz))]
                            or s2_nz[1:min(10, len(s2_nz))] == s1_nz[:min(9, len(s1_nz))]
                        )
                        if is_sh:
                            continue
                        candidates[pk] = {
                            "kind": "primary", "a1": a1, "a2": a2, "t1": t1, "t2": t2,
                            "s": "1", "c": str(c_r), "lam": str(l_r),
                            "group_size": len(aids), "skey": str(seq_info[a1][6]),
                            "verification": ver,
                        }

    for x in vfc["verified_scale"]:
        pk = tuple(sorted((x["a1"], x["a2"])))
        if pk in audited_pairs or pk in candidates or x["a1"] in audited_aids or x["a2"] in audited_aids:
            continue
        a1, a2 = x["a1"], x["a2"]
        if a1 in seq_info and seq_info[a1][6] in audited_skeys:
            continue
        ver = verify_full_exact(get_raw(a1), get_raw(a2), Fraction(x["s"]), Fraction(x["c"]), Fraction(x["lam"]))
        if not ver["exact"]:
            continue
        candidates[pk] = {
            "kind": "scale", "a1": a1, "a2": a2, "t1": x["t1"], "t2": x["t2"],
            "s": x["s"], "c": x["c"], "lam": x["lam"],
            "group_size": x["group_size"],
            "skey": str(seq_info[a1][6]) if a1 in seq_info else str(pk),
            "verification": ver,
        }

    # Score by cross-domain distance (BOTH sides clean descriptive & distinct domains!)
    scored = []
    for pk, it in candidates.items():
        d1, n1 = classify_title(it["t1"])
        d2, n2 = classify_title(it["t2"])
        if n1 or n2:
            continue
        # Require at least one tagged domain on each side (or if one side untagged but rich words, lower score)
        if not d1 or not d2:
            continue
        disjoint = not bool(d1 & d2)
        t1_max = max(DOMAIN_TIER[d] for d in d1)
        t2_max = max(DOMAIN_TIER[d] for d in d2)
        sc = 25 * (t1_max + t2_max)
        if disjoint:
            sc += 50
        if t1_max >= 2 and t2_max >= 2 and disjoint:
            sc += 35
        if it["verification"]["n_common"] >= 20:
            sc += 15
        if it["group_size"] <= 4:
            sc += 20
        elif it["group_size"] <= 10:
            sc += 10
        # Slight bonus for recent A-numbers (often unlinked!)
        if max(int(it["a1"][1:]), int(it["a2"][1:])) >= 200000:
            sc += 12
        scored.append((sc, disjoint, sorted(d1), sorted(d2), it))

    scored.sort(key=lambda r: (-r[0], r[4]["group_size"], -r[4]["verification"]["n_common"], r[4]["a1"], r[4]["a2"]))

    selected = []
    used_skeys = set()
    used_aids = set()
    st_counts = Counter()
    for sc, disj, d1, d2, it in scored:
        if it["skey"] in used_skeys:
            continue
        if it["a1"] in used_aids or it["a2"] in used_aids:
            continue
        st1, st2 = subtheme_key(it["t1"]), subtheme_key(it["t2"])
        if st1 and st_counts[st1] >= 2:
            continue
        if st2 and st_counts[st2] >= 2:
            continue
        used_skeys.add(it["skey"])
        used_aids.add(it["a1"])
        used_aids.add(it["a2"])
        if st1:
            st_counts[st1] += 1
        if st2:
            st_counts[st2] += 1
        it["distance_score"] = sc
        it["domains_disjoint"] = disj
        it["domains_1"] = d1
        it["domains_2"] = d2
        selected.append(it)
        if len(selected) >= 40:
            break

    print(f"Pool: {len(candidates)} untouched non-shift pairs -> {len(scored)} clean scored -> selected {len(selected)} diverse pairs ({time.time()-t0:.1f}s).")

    # Seed cache read-only from Night 1 caches + own Cycle 4 cache if present
    c4_cache_path = os.path.join(OUT_DIR, "oeis_c4_cache.json")
    cache = {}
    for cp in (
        os.path.join(CYCLE2_DATA, "oeis_api_cache.json"),
        os.path.join(CYCLE3_DATA, "oeis_c3_cache.json"),
        c4_cache_path,
    ):
        if os.path.exists(cp):
            with open(cp) as f:
                cache.update(json.load(f))

    needed = []
    for it in selected:
        for aid in (it["a1"], it["a2"]):
            if aid not in needed:
                needed.append(aid)

    session = requests.Session()
    session.headers.update({"User-Agent": "OEIS-Rosetta-Wave2/4.0 (polite-math-research)"})
    live_calls = 0
    for aid in needed:
        if aid in cache and cache[aid] is not None:
            continue
        try:
            entry, url = fetch_oeis_entry(aid, session)
            cache[aid] = entry
            live_calls += 1
            if live_calls % 10 == 0 or live_calls <= 5:
                print(f"  [HTTP {live_calls:2d}] {aid} -> {'OK' if entry else 'EMPTY'}")
        except Exception as exc:
            print(f"  [ERR] {aid}: {exc}")
            cache[aid] = None
        time.sleep(0.65)

    with open(c4_cache_path, "w") as f:
        json.dump(cache, f, indent=2)
    print(f"Completed {live_calls} live OEIS HTTP calls (>=0.65s spacing). Saved cache to {c4_cache_path}.")

    rows = []
    full_records = []
    status_counts = Counter()
    fini_flags = 0

    for rank, it in enumerate(selected, 1):
        a1, a2 = it["a1"], it["a2"]
        e1, e2 = cache.get(a1), cache.get(a2)
        if not e1 or not e2:
            continue
        refs1, pf1 = extract_all_refs(e1)
        refs2, pf2 = extract_all_refs(e2)
        refs1.discard(a1)
        refs2.discard(a2)

        m12 = sorted(k for k, v in pf1.items() if a2 in v)
        m21 = sorted(k for k, v in pf2.items() if a1 in v)
        shared = sorted(refs1 & refs2)
        shared_non_hub = [x for x in shared if x not in FAMOUS_HUBS]

        if m12 or m21:
            status = "ALREADY_LINKED"
        elif not shared:
            status = "COMPLETELY_UNLINKED"
        else:
            status = "DIRECTLY_UNLINKED"
        status_counts[status] += 1

        kw1 = e1.get("keyword", "")
        kw2 = e2.get("keyword", "")
        is_fini = ("fini" in kw1.split(",")) or ("fini" in kw2.split(","))
        if is_fini:
            fini_flags += 1

        ver = it["verification"]
        row = {
            "rank": rank,
            "link_status": status,
            "fini_warning": is_fini,
            "kind": it["kind"],
            "distance_score": it["distance_score"],
            "a1": a1, "a2": a2,
            "s": it["s"], "c": it["c"], "lam": it["lam"],
            "terms_matched": f"{ver['n_matched']}/{ver['n_common']}",
            "a0_1": ver["a0_1"], "a0_2": ver["a0_2"],
            "lz1": ver["lz1"], "lz2": ver["lz2"],
            "group_size": it["group_size"],
            "shared_refs_count": len(shared),
            "shared_non_hub_count": len(shared_non_hub),
            "shared_refs": ";".join(shared[:10]),
            "domains_1": ";".join(it["domains_1"]),
            "domains_2": ";".join(it["domains_2"]),
            "name1": e1.get("name", it["t1"]),
            "name2": e2.get("name", it["t2"]),
            "kw1": kw1, "kw2": kw2,
        }
        rows.append(row)
        full_rec = dict(row)
        full_rec["formula1"] = e1.get("formula") or []
        full_rec["formula2"] = e2.get("formula") or []
        full_rec["comment1"] = e1.get("comment") or []
        full_rec["comment2"] = e2.get("comment") or []
        full_rec["offset1"] = e1.get("offset", "")
        full_rec["offset2"] = e2.get("offset", "")
        full_records.append(full_rec)

        if status != "ALREADY_LINKED":
            ff = " [FINI_WARNING!]" if is_fini else ""
            print(
                f"[{rank:2d}] {status:19s}{ff} | {a1} <-> {a2} | s={it['s']}, c={it['c']}, lam={it['lam']} "
                f"| {ver['n_matched']}/{ver['n_common']} | shared={shared[:5]}"
            )
            print(f"      {a1}: {row['name1'][:105]}")
            print(f"      {a2}: {row['name2'][:105]}")

    csv_path = os.path.join(OUT_DIR, "wave2_harvest.csv")
    with open(csv_path, "w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)

    json_path = os.path.join(OUT_DIR, "wave2_harvest.json")
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump({
            "metadata": {
                "untouched_pool_nonshift": len(candidates),
                "clean_scored_cross_domain": len(scored),
                "pairs_audited": len(rows),
                "live_http_calls": live_calls,
                "status_counts": dict(status_counts),
                "fini_warnings": fini_flags,
            },
            "results": full_records,
        }, f, indent=2)

    print("\n" + "=" * 92)
    print("WAVE 2 HARVEST SUMMARY:", dict(status_counts), f"| fini_warnings={fini_flags}")
    print(f"Saved CSV to {csv_path} and JSON to {json_path}")


if __name__ == "__main__":
    main()
