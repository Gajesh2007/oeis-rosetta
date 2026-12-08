#!/usr/bin/env python3
"""
Exact full-sequence verification of all Jacobi continued fraction collisions
across ALL published terms in stripped.gz (using exact Rational / integer arithmetic).
"""

import gzip
import json
import math
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from oeis_jacobi_scan import (
    P, STRIPPED_PATH, NAMES_PATH, DATA_DIR,
    jacobi_cf_mod_p, make_primary_key, make_scale_invariant_key,
    load_names, extract_content_words, extract_a_refs, is_pure_formula_title,
    signed_mod,
)


def rational_reconstruct(a, m=P, bound=10**6):
    """
    Recover exact rational p/q == a (mod m) with |p|, q <= bound, if unique/small.
    Uses standard extended Euclidean algorithm stopping at sqrt(m/2).
    """
    a %= m
    if a == 0:
        return Fraction(0, 1)
    r0, r1 = m, a
    t0, t1 = 0, 1
    limit = math.isqrt(m // 2)
    while r1 > limit:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    if abs(r1) <= bound and t1 <= bound and math.gcd(abs(r1), t1) == 1:
        if (r1 - a * t1) % m == 0:
            return Fraction(r1, t1)
    return None


def apply_binomial_exact(seq, c):
    """Exact c-binomial transform over Fraction/int: b_n = sum_{k=0}^n C(n,k) c^{n-k} a_k."""
    n = len(seq)
    if c == 0:
        return list(seq)
    out = [Fraction(0)] * n
    binom = [1]
    c_pows = [Fraction(1)]
    for _ in range(n):
        c_pows.append(c_pows[-1] * c)
    for i in range(n):
        s = Fraction(0)
        for k in range(i + 1):
            s += binom[k] * c_pows[i - k] * seq[k]
        out[i] = s
        nxt = [1] * (i + 2)
        for j in range(1, i + 1):
            nxt[j] = binom[j - 1] + binom[j]
        binom = nxt
    return out


def apply_lambda_invert_exact(seq, lam):
    """Exact G(x) = F(x) / (1 - lam * x * F(x)) over Fraction, seq[0] == 1."""
    n = len(seq)
    if lam == 0:
        return list(seq)
    b = [Fraction(0)] * n
    b[0] = seq[0]
    for i in range(1, n):
        conv = Fraction(0)
        for k in range(i):
            conv += seq[k] * b[i - 1 - k]
        b[i] = seq[i] + lam * conv
    return b


def apply_scale_exact(seq, s):
    """Exact a_n -> s^n a_n."""
    if s == 1:
        return list(seq)
    out = []
    sp = Fraction(1)
    for x in seq:
        out.append(x * sp)
        sp *= s
    return out


def transform_and_compare_full(raw1, raw2, c_rat, lam_rat, s_rat=Fraction(1)):
    """
    Strip leading zeros from raw1 and raw2, scale each by its first nonzero term,
    apply x -> s*x, then c-binomial, then lam-INVERT to norm1, and compare against norm2
    across min(len(s1), len(s2)) terms!
    Returns (n_common, n_matched, first_mismatch_idx).
    """
    # Strip leading zeros
    i1 = 0
    while i1 < len(raw1) and raw1[i1] == 0:
        i1 += 1
    i2 = 0
    while i2 < len(raw2) and raw2[i2] == 0:
        i2 += 1
    s1 = raw1[i1:]
    s2 = raw2[i2:]
    n = min(len(s1), len(s2))
    # Cap at 120 terms to keep Fraction arithmetic super snappy (usually OEIS has 20-80 terms)
    n_test = min(n, 120)
    a0_1 = s1[0]
    a0_2 = s2[0]
    n1 = [Fraction(x, a0_1) for x in s1[:n_test]]
    n2 = [Fraction(x, a0_2) for x in s2[:n_test]]

    t1 = apply_scale_exact(n1, s_rat)
    t1 = apply_binomial_exact(t1, c_rat)
    t1 = apply_lambda_invert_exact(t1, lam_rat)

    for idx in range(n_test):
        if t1[idx] != n2[idx]:
            return n_test, idx, idx
    return n_test, n_test, None


def main():
    t0 = time.time()
    names = load_names(NAMES_PATH)

    # First pass: load all full sequences for those that survive m=8 J-fraction
    m = 8
    n_req = 16
    primary_buckets = defaultdict(list)
    scale_buckets = defaultdict(list)
    seq_info = {}  # aid -> (alpha, beta, norm16, lead_zeros, raw_terms)

    print("Scanning stripped.gz and caching surviving sequences...")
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
            if a0 == 1:
                norm16 = [x % P for x in slice16]
            else:
                inv_a0 = pow(a0, P - 2, P)
                norm16 = [(x % P) * inv_a0 % P for x in slice16]

            res = jacobi_cf_mod_p(norm16, m=m)
            if res is None:
                continue
            alpha, beta = res
            pkey = make_primary_key(alpha, beta)
            skey = make_scale_invariant_key(alpha, beta)
            primary_buckets[pkey].append(aid)
            scale_buckets[skey].append(aid)
            # Only store raw line string for now (parse full ints only for colliding sequences!)
            seq_info[aid] = (alpha, beta, tuple(norm16), lz, parts)

    print(f"Pass 1 done in {time.time() - t0:.1f}s. Surviving sequences: {len(seq_info):,}")

    # Helper to parse full int list lazily
    raw_cache = {}
    def get_raw(aid):
        if aid not in raw_cache:
            raw_cache[aid] = [int(x) for x in seq_info[aid][4]]
        return raw_cache[aid]

    # Verify ALL non-trivial primary collision groups (ALL sizes!)
    print("\n=== Verifying ALL Primary OGF Zero-Word-Overlap Pairs Across ALL Published Terms ===")
    primary_stats = {
        "total_nontrivial_groups": 0,
        "pairs_tested_zero_overlap": 0,
        "pairs_failed_rational_recon": 0,
        "pairs_diverged_after_16": 0,
        "pairs_exact_all_terms": 0,
        "pairs_exact_ge_20_terms": 0,
        "pairs_exact_both_descriptive": 0,
    }
    verified_primary = []
    diverged_examples = []

    for pkey, aids in primary_buckets.items():
        by_norm = defaultdict(list)
        for a in aids:
            by_norm[seq_info[a][2]].append(a)
        if len(by_norm) < 2:
            continue
        primary_stats["total_nontrivial_groups"] += 1

        norm_groups = list(by_norm.values())
        # For very large groups (e.g. Catalan size=36), still test all pairs! 36*35/2 = 630 is tiny!
        for i in range(len(norm_groups)):
            for j in range(i + 1, len(norm_groups)):
                for a1 in norm_groups[i]:
                    t1 = names.get(a1, "")
                    w1 = extract_content_words(t1)
                    r1 = extract_a_refs(t1)
                    if not w1:
                        continue
                    for a2 in norm_groups[j]:
                        t2 = names.get(a2, "")
                        w2 = extract_content_words(t2)
                        r2 = extract_a_refs(t2)
                        if not w2 or a2 in r1 or a1 in r2 or (r1 & r2) or (w1 & w2):
                            continue

                        primary_stats["pairs_tested_zero_overlap"] += 1
                        al1, be1 = seq_info[a1][0], seq_info[a1][1]
                        al2, be2 = seq_info[a2][0], seq_info[a2][1]

                        c_mod = (al2[1] - al1[1]) % P
                        lam_mod = (al2[0] - al1[0] - c_mod) % P
                        c_rat = rational_reconstruct(c_mod, bound=1000)
                        lam_rat = rational_reconstruct(lam_mod, bound=1000)

                        if c_rat is None or lam_rat is None:
                            primary_stats["pairs_failed_rational_recon"] += 1
                            continue

                        raw1 = get_raw(a1)
                        raw2 = get_raw(a2)
                        n_test, n_match, mm = transform_and_compare_full(raw1, raw2, c_rat, lam_rat)

                        if mm is not None:
                            primary_stats["pairs_diverged_after_16"] += 1
                            if len(diverged_examples) < 10:
                                diverged_examples.append({
                                    "a1": a1, "a2": a2, "t1": t1, "t2": t2,
                                    "c": str(c_rat), "lam": str(lam_rat),
                                    "matched": n_match, "tested": n_test,
                                })
                        else:
                            primary_stats["pairs_exact_all_terms"] += 1
                            if n_test >= 20:
                                primary_stats["pairs_exact_ge_20_terms"] += 1
                            f1 = is_pure_formula_title(t1)
                            f2 = is_pure_formula_title(t2)
                            both_desc = (not f1 and not f2)
                            if both_desc:
                                primary_stats["pairs_exact_both_descriptive"] += 1

                            # Reconstruct beta as rationals for display
                            beta_rats = [str(rational_reconstruct(b, bound=10**5) or signed_mod(b)) for b in be1[:6]]
                            dalpha_rats = [str(rational_reconstruct((al1[k] - al1[k-1]) % P, bound=10**5) or signed_mod(al1[k] - al1[k-1])) for k in range(2, m)]

                            # Check if one is simply a shifted version? (i.e. a2[k] == a1[k+1]?)
                            lz1, lz2 = seq_info[a1][3], seq_info[a2][3]
                            s1_nz = raw1[lz1:]
                            s2_nz = raw2[lz2:]
                            is_simple_shift = (
                                s1_nz[1:min(10, len(s1_nz))] == s2_nz[:min(9, len(s2_nz))]
                                or s2_nz[1:min(10, len(s2_nz))] == s1_nz[:min(9, len(s1_nz))]
                            )

                            # Interestingness score for ranking candidates to check against OEIS API
                            score = 0
                            if both_desc:
                                score += 60
                            if n_test >= 25:
                                score += 30
                            elif n_test >= 20:
                                score += 20
                            else:
                                score += 5
                            if not is_simple_shift:
                                score += 25
                            if c_rat.denominator == 1 and lam_rat.denominator == 1:
                                score += 15
                            if c_rat != 0 and lam_rat != 0:
                                score += 15  # Combined binomial + invert!
                            if len(aids) <= 4:
                                score += 25
                            elif len(aids) <= 10:
                                score += 10
                            if len(w1) >= 3 and len(w2) >= 3:
                                score += 20
                            # Prefer non-constant beta (not plain Catalan)
                            if len(set(be1)) >= 3:
                                score += 15
                            # Bonus if either sequence has high A-number (more recent, often less cross-linked!)
                            max_num = max(int(a1[1:]), int(a2[1:]))
                            if max_num >= 200000:
                                score += 15
                            elif max_num >= 100000:
                                score += 8

                            verified_primary.append({
                                "score": score,
                                "group_size": len(aids),
                                "a1": a1, "a2": a2,
                                "t1": t1, "t2": t2,
                                "c": str(c_rat), "lam": str(lam_rat),
                                "a0_1": s1_nz[0], "a0_2": s2_nz[0],
                                "lz1": lz1, "lz2": lz2,
                                "n_verified": n_test,
                                "len1": len(s1_nz), "len2": len(s2_nz),
                                "both_desc": both_desc,
                                "is_simple_shift": is_simple_shift,
                                "beta": beta_rats,
                                "d_alpha": dalpha_rats,
                                "pkey_str": str(beta_rats[:5]) + "|" + str(dalpha_rats[:4]),
                            })

    print("\nPrimary OGF Full-Length Verification Stats:")
    for k, v in primary_stats.items():
        print(f"  {k:34s}: {v:,}")

    print("\n--- Examples of Spurious 16-Term Coincidences (Diverged at Term >= 17) ---")
    for ex in diverged_examples[:8]:
        print(f"  {ex['a1']} vs {ex['a2']} (c={ex['c']}, lam={ex['lam']}): matched {ex['matched']}/{ex['tested']} terms then DIVERGED!")
        print(f"    {ex['a1']}: {ex['t1'][:95]}")
        print(f"    {ex['a2']}: {ex['t2'][:95]}")

    verified_primary.sort(key=lambda d: (-d["score"], d["group_size"], -d["n_verified"], d["a1"], d["a2"]))

    # Diverse top 50 (at most 1 pair per collision group)
    seen_pk = set()
    top_diverse_verified = []
    for v in verified_primary:
        if v["pkey_str"] in seen_pk:
            continue
        seen_pk.add(v["pkey_str"])
        top_diverse_verified.append(v)
        if len(top_diverse_verified) >= 50:
            break

    print(f"\n--- Top 50 Diverse 100%-ALL-TERM-VERIFIED Primary Pairs (from {len(verified_primary):,} total verified) ---")
    for idx, v in enumerate(top_diverse_verified, 1):
        sh = " [SHIFT]" if v["is_simple_shift"] else ""
        print(
            f"[{idx:2d}] sc={v['score']:3d} gsz={v['group_size']:2d} VERIFIED={v['n_verified']:3d} terms "
            f"(c={v['c']}, lam={v['lam']}, a0={v['a0_1']}/{v['a0_2']}){sh} beta={v['beta'][:5]}"
        )
        print(f"     {v['a1']}: {v['t1'][:105]}")
        print(f"     {v['a2']}: {v['t2'][:105]}")

    # Also verify Scale-Invariant (x -> s x) NEW pairs across ALL published terms!
    print("\n=== Verifying Scale-Invariant (x -> s x) New Pairs Across ALL Published Terms ===")
    verified_scale = []
    scale_tested = 0
    scale_diverged = 0
    for skey, aids in scale_buckets.items():
        if len(aids) < 2 or len(aids) > 40:
            continue
        by_pkey = defaultdict(list)
        for a in aids:
            pk = make_primary_key(seq_info[a][0], seq_info[a][1])
            by_pkey[pk].append(a)
        if len(by_pkey) < 2:
            continue
        pkeys = list(by_pkey.keys())
        for i in range(len(pkeys)):
            for j in range(i + 1, len(pkeys)):
                for a1 in by_pkey[pkeys[i]]:
                    t1 = names.get(a1, "")
                    w1 = extract_content_words(t1)
                    r1 = extract_a_refs(t1)
                    if len(w1) < 2 or is_pure_formula_title(t1):
                        continue
                    for a2 in by_pkey[pkeys[j]]:
                        t2 = names.get(a2, "")
                        w2 = extract_content_words(t2)
                        r2 = extract_a_refs(t2)
                        if len(w2) < 2 or is_pure_formula_title(t2) or a2 in r1 or a1 in r2 or (r1 & r2) or (w1 & w2):
                            continue
                        scale_tested += 1
                        al1, be1 = seq_info[a1][0], seq_info[a1][1]
                        al2, be2 = seq_info[a2][0], seq_info[a2][1]
                        # Recover s:
                        s2_mod = (be2[0] * pow(be1[0], P - 2, P)) % P
                        s2_rat = rational_reconstruct(s2_mod, bound=1000)
                        if s2_rat is None or s2_rat <= 0:
                            continue
                        # Check if s2_rat is a rational square
                        sn = math.isqrt(s2_rat.numerator)
                        sd = math.isqrt(s2_rat.denominator)
                        if sn * sn != s2_rat.numerator or sd * sd != s2_rat.denominator:
                            continue
                        s_cand_list = [Fraction(sn, sd), Fraction(-sn, sd)]
                        matched_ok = False
                        for s_rat in s_cand_list:
                            s_mod = (s_rat.numerator * pow(s_rat.denominator, P - 2, P)) % P
                            # Check d_alpha compatibility: al2[k]-al2[k-1] == s*(al1[k]-al1[k-1])
                            ok_d = True
                            for k in range(2, m):
                                if ((al2[k] - al2[k-1]) - s_mod * (al1[k] - al1[k-1])) % P != 0:
                                    ok_d = False
                                    break
                            if not ok_d:
                                continue
                            c_mod = (al2[1] - s_mod * al1[1]) % P
                            lam_mod = (al2[0] - s_mod * al1[0] - c_mod) % P
                            c_rat = rational_reconstruct(c_mod, bound=1000)
                            lam_rat = rational_reconstruct(lam_mod, bound=1000)
                            if c_rat is None or lam_rat is None:
                                continue
                            raw1 = get_raw(a1)
                            raw2 = get_raw(a2)
                            n_test, n_match, mm = transform_and_compare_full(raw1, raw2, c_rat, lam_rat, s_rat=s_rat)
                            if mm is None:
                                matched_ok = True
                                verified_scale.append({
                                    "group_size": len(aids),
                                    "a1": a1, "a2": a2,
                                    "t1": t1, "t2": t2,
                                    "s": str(s_rat), "c": str(c_rat), "lam": str(lam_rat),
                                    "n_verified": n_test,
                                    "beta1": [str(rational_reconstruct(b, bound=10**5) or signed_mod(b)) for b in be1[:5]],
                                })
                                break
                        if not matched_ok:
                            scale_diverged += 1

    verified_scale.sort(key=lambda d: (d["group_size"], -d["n_verified"], d["a1"]))
    print(f"Scale-invariant pairs tested: {scale_tested}, diverged/unmatched: {scale_diverged}, 100% ALL-TERM VERIFIED: {len(verified_scale)}")
    for idx, sv in enumerate(verified_scale[:25], 1):
        print(
            f"  [S{idx:2d}] gsz={sv['group_size']:2d} VERIFIED={sv['n_verified']:3d} terms "
            f"(s={sv['s']}, c={sv['c']}, lam={sv['lam']}) beta1={sv['beta1'][:4]}"
        )
        print(f"        {sv['a1']}: {sv['t1'][:100]}")
        print(f"        {sv['a2']}: {sv['t2'][:100]}")

    out_path = os.path.join(DATA_DIR, "verified_full_candidates.json")
    with open(out_path, "w") as fp:
        json.dump({
            "primary_stats": primary_stats,
            "diverged_examples": diverged_examples,
            "top_diverse_verified_primary": top_diverse_verified,
            "all_verified_primary_top200": verified_primary[:200],
            "verified_scale": verified_scale,
        }, fp, indent=2)
    print(f"\nSaved verified full-sequence candidates to {out_path}")


if __name__ == "__main__":
    main()
