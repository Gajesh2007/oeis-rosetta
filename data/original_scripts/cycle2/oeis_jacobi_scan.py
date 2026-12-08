#!/usr/bin/env python3
"""
OEIS Jacobi Continued Fraction (J-fraction) Invariant Scanner.

Computes exact J-fraction parameters (alpha_k, beta_k) mod P = 2^61 - 1
via the Chebyshev mixed-moments algorithm for all OEIS sequences with >= 16
terms after stripping leading zeros.

Invariances of the primary key:
    (alpha_2 - alpha_1, ..., alpha_{m-1} - alpha_{m-2}, beta_1, ..., beta_{m-1}) mod P
- Stripping leading zeros and dividing by the first nonzero term a_0
- c-binomial transform:  G(x) = (1 / (1 - c x)) * F(x / (1 - c x))
                         shifts all alpha_k -> alpha_k + c, leaves beta_k unchanged
- lambda-INVERT transform: G(x) = F(x) / (1 - lambda x F(x))
                         shifts ONLY alpha_0 -> alpha_0 + lambda, leaves alpha_{k>=1}, beta_k unchanged

Also computes scale-normalized (x -> s x), exponential-log (EGF log),
and inverse-Euler variants.
"""

import gzip
import json
import os
import re
import sys
import time
from collections import defaultdict

P = (1 << 61) - 1  # Mersenne prime 2305843009213693951

DATA_DIR = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "cycle2"))
STRIPPED_PATH = os.path.join(DATA_DIR, "stripped.gz")
NAMES_PATH = os.path.join(DATA_DIR, "names.gz")


def jacobi_cf_mod_p(terms_mod_p, m=8):
    """
    Given normalized sequence a_0, a_1, ..., a_{2m-1} mod P with a_0 == 1,
    compute J-fraction parameters:
        alpha = [alpha_0, ..., alpha_{m-1}]
        beta  = [beta_1,  ..., beta_{m-1}]
    such that:
        sum_{n>=0} a_n x^n = 1 / (1 - alpha_0 x - beta_1 x^2 / (1 - alpha_1 x - ...))
    Returns (alpha, beta) if all beta_1, ..., beta_{m-1} are nonzero mod P,
    otherwise returns None.
    """
    n_req = 2 * m
    if len(terms_mod_p) < n_req:
        return None

    prev2 = None
    prev1 = list(terms_mod_p[:n_req])
    if prev1[0] != 1:
        return None

    alpha = [0] * m
    beta = [0] * (m - 1)

    alpha0 = prev1[1]
    alpha[0] = alpha0
    ratio_prev = alpha0
    inv_h_prev = 1

    for k in range(1, m):
        lo = k
        hi = n_req - k
        a_km1 = alpha[k - 1]
        b_km1 = beta[k - 2] if k >= 2 else 0

        curr = [0] * hi
        if k == 1:
            for l in range(lo, hi):
                curr[l] = (prev1[l + 1] - a_km1 * prev1[l]) % P
        else:
            for l in range(lo, hi):
                curr[l] = (prev1[l + 1] - a_km1 * prev1[l] - b_km1 * prev2[l]) % P

        h_k = curr[k]
        if h_k == 0:
            return None

        beta_k = (h_k * inv_h_prev) % P
        beta[k - 1] = beta_k

        inv_h_k = pow(h_k, P - 2, P)
        ratio_k = (curr[k + 1] * inv_h_k) % P
        alpha[k] = (ratio_k - ratio_prev) % P

        ratio_prev = ratio_k
        inv_h_prev = inv_h_k
        prev2 = prev1
        prev1 = curr

    return alpha, beta


def expand_j_fraction_mod_p(alpha, beta, n_terms):
    """Reconstruct first n_terms of the OGF from J-fraction (alpha, beta) mod P."""
    m = len(alpha)

    def poly_inv(f, N):
        g = [0] * N
        g[0] = 1
        for i in range(1, N):
            s = 0
            for j in range(1, min(i + 1, len(f))):
                s = (s + f[j] * g[i - j]) % P
            g[i] = (-s) % P
        return g

    denom = [0] * n_terms
    denom[0] = 1
    if n_terms > 1:
        denom[1] = (-alpha[m - 1]) % P
    F = poly_inv(denom, n_terms)

    for k in range(m - 2, -1, -1):
        denom = [0] * n_terms
        denom[0] = 1
        if n_terms > 1:
            denom[1] = (-alpha[k]) % P
        bk1 = beta[k]
        for i in range(2, n_terms):
            denom[i] = (-bk1 * F[i - 2]) % P
        F = poly_inv(denom, n_terms)
    return F


def c_binomial_transform_mod_p(a, c):
    """b_n = sum_{k=0}^n C(n, k) c^{n-k} a_k mod P."""
    n = len(a)
    c_mod = c % P
    out = [0] * n
    binom = [1]
    for i in range(n):
        s = 0
        c_pow = 1
        for k in range(i, -1, -1):
            s = (s + binom[k] * c_pow % P * a[k]) % P
            c_pow = (c_pow * c_mod) % P
        out[i] = s
        nxt = [1] * (i + 2)
        for j in range(1, i + 1):
            nxt[j] = (binom[j - 1] + binom[j]) % P
        binom = nxt
    return out


def lambda_invert_transform_mod_p(a, lam):
    """G(x) = F(x) / (1 - lam * x * F(x)), where a[0] == 1."""
    n = len(a)
    lam_mod = lam % P
    b = [0] * n
    b[0] = a[0]
    for i in range(1, n):
        conv = 0
        for k in range(i):
            conv = (conv + a[k] * b[i - 1 - k]) % P
        b[i] = (a[i] + lam_mod * conv) % P
    return b


def run_unit_tests():
    print("=== Running Jacobi Continued Fraction Unit Tests ===")

    # Test 1: Catalan numbers A000108
    catalan = [1]
    for n in range(1, 20):
        c = 0
        for i in range(n):
            c += catalan[i] * catalan[n - 1 - i]
        catalan.append(c)

    res = jacobi_cf_mod_p([x % P for x in catalan[:16]], m=8)
    assert res is not None, "Catalan J-fraction failed!"
    alpha_c, beta_c = res
    assert alpha_c == [1, 2, 2, 2, 2, 2, 2, 2], f"Unexpected Catalan alpha: {alpha_c}"
    assert beta_c == [1, 1, 1, 1, 1, 1, 1], f"Unexpected Catalan beta: {beta_c}"
    recon = expand_j_fraction_mod_p(alpha_c, beta_c, 16)
    assert recon == [x % P for x in catalan[:16]], "Catalan round-trip mismatch!"
    print(f"  [PASS] Catalan A000108: alpha={alpha_c}, beta={beta_c}")

    # Test 2: Bell numbers A000110 (alpha_k = k + 1, beta_k = k)
    bell = [1]
    tri = [1]
    for _ in range(1, 18):
        nxt = [tri[-1]]
        for v in tri:
            nxt.append(nxt[-1] + v)
        bell.append(nxt[0])
        tri = nxt
    alpha_b, beta_b = jacobi_cf_mod_p([x % P for x in bell[:16]], m=8)
    assert alpha_b == [1, 2, 3, 4, 5, 6, 7, 8], f"Unexpected Bell alpha: {alpha_b}"
    assert beta_b == [1, 2, 3, 4, 5, 6, 7], f"Unexpected Bell beta: {beta_b}"
    recon_b = expand_j_fraction_mod_p(alpha_b, beta_b, 16)
    assert recon_b == [x % P for x in bell[:16]], "Bell round-trip mismatch!"
    print(f"  [PASS] Bell A000110: alpha={alpha_b}, beta={beta_b}")

    # Test 3: Factorials n! (alpha_k = 2k + 1, beta_k = k^2)
    fact = [1]
    for n in range(1, 18):
        fact.append(fact[-1] * n)
    alpha_f, beta_f = jacobi_cf_mod_p([x % P for x in fact[:16]], m=8)
    assert alpha_f == [2 * k + 1 for k in range(8)], f"Unexpected n! alpha: {alpha_f}"
    assert beta_f == [k * k for k in range(1, 8)], f"Unexpected n! beta: {beta_f}"
    print(f"  [PASS] Factorials A000142: alpha={alpha_f}, beta={beta_f}")

    # Test 4: c-binomial transform shifts ALL alpha_k by +c, leaves beta_k untouched
    for c in [3, -5, 17]:
        bell_c = c_binomial_transform_mod_p([x % P for x in bell[:16]], c)
        a2, b2 = jacobi_cf_mod_p(bell_c, m=8)
        assert a2 == [(x + c) % P for x in alpha_b], f"c-binomial alpha failed for c={c}"
        assert b2 == beta_b, f"c-binomial beta changed for c={c}"
    print("  [PASS] c-binomial transform (c=3, -5, 17): all alpha_k shift by +c, all beta_k unchanged")

    # Test 5: lambda-INVERT transform changes ONLY alpha_0 by +lambda
    for lam in [1, -4, 13]:
        bell_l = lambda_invert_transform_mod_p([x % P for x in bell[:16]], lam)
        a2, b2 = jacobi_cf_mod_p(bell_l, m=8)
        assert a2[0] == (alpha_b[0] + lam) % P, f"lambda-INVERT alpha_0 failed for lam={lam}"
        assert a2[1:] == alpha_b[1:], f"lambda-INVERT altered alpha_{{k>=1}} for lam={lam}"
        assert b2 == beta_b, f"lambda-INVERT altered beta_k for lam={lam}"
    print("  [PASS] lambda-INVERT transform (lam=1, -4, 13): ONLY alpha_0 shifts by +lam")

    # Test 6: Combined c-binomial + lambda-INVERT preserves invariant key
    comb = lambda_invert_transform_mod_p(
        c_binomial_transform_mod_p([x % P for x in fact[:16]], -7), 11
    )
    a2, b2 = jacobi_cf_mod_p(comb, m=8)
    key1 = tuple((alpha_f[k] - alpha_f[k - 1]) % P for k in range(2, 8)) + tuple(beta_f)
    key2 = tuple((a2[k] - a2[k - 1]) % P for k in range(2, 8)) + tuple(b2)
    assert key1 == key2, "Combined transform did not preserve invariant key!"
    c_rec = (a2[1] - alpha_f[1]) % P
    lam_rec = (a2[0] - alpha_f[0] - c_rec) % P
    assert c_rec == (-7) % P and lam_rec == 11 % P
    print("  [PASS] Combined (c=-7, lam=11) transform preserves invariant key & recovers exact (c, lam)")

    # Test 7: Early-terminating linear recurrence (Fibonacci, degree-5) rejected
    fib = [1, 1]
    for _ in range(16):
        fib.append(fib[-1] + fib[-2])
    assert jacobi_cf_mod_p([x % P for x in fib[:16]], m=8) is None
    lin5 = [1, 2, 3, 5, 8]
    for _ in range(14):
        lin5.append(lin5[-1] + 2 * lin5[-2] - lin5[-3] + lin5[-4] + 3 * lin5[-5])
    assert jacobi_cf_mod_p([x % P for x in lin5[:16]], m=8) is None
    print("  [PASS] Linear recurrences (Fibonacci, degree-5) cleanly rejected (beta_k == 0)")

    # Test 8: Random sequence round-trip check
    import random
    rng = random.Random(42)
    rand_seq = [1] + [rng.randrange(1, 1000) for _ in range(15)]
    a_r, b_r = jacobi_cf_mod_p(rand_seq, m=8)
    recon_r = expand_j_fraction_mod_p(a_r, b_r, 16)
    assert recon_r == rand_seq
    print("  [PASS] Random 16-term sequence round-trip reconstruction exact")
    print("=== All Unit Tests PASSED ===\n")


def load_names(path=NAMES_PATH):
    names = {}
    with gzip.open(path, "rt", encoding="utf-8", errors="replace") as f:
        for line in f:
            if not line or line[0] == "#":
                continue
            sp = line.find(" ")
            if sp != -1:
                names[line[:sp]] = line[sp + 1 :].strip()
    return names


def make_primary_key(alpha, beta):
    m = len(alpha)
    return tuple((alpha[k] - alpha[k - 1]) % P for k in range(2, m)) + tuple(beta)


def make_scale_invariant_key(alpha, beta):
    """
    Invariant under leading-zero strip, overall scale, c-binomial, lambda-INVERT,
    AND x -> s x scaling (a_n -> s^n a_n, including sign flips s = -1).
    """
    m = len(alpha)
    inv_b1 = pow(beta[0], P - 2, P)
    b_ratios = tuple((b * inv_b1) % P for b in beta[1:])
    deltas = [(alpha[k] - alpha[1]) % P for k in range(2, m)]
    r = -1
    for idx, d in enumerate(deltas):
        if d != 0:
            r = idx
            break
    if r == -1:
        return (0, b_ratios)
    dr = deltas[r]
    inv_dr = pow(dr, P - 2, P)
    d_ratios = tuple((deltas[j] * inv_dr) % P for j in range(r + 1, len(deltas)))
    dr2_over_b1 = (dr * dr % P * inv_b1) % P
    return (1, r, dr2_over_b1, d_ratios, b_ratios)


def precompute_binom(n_max):
    binom = [[0] * (n_max + 1) for _ in range(n_max + 1)]
    for i in range(n_max + 1):
        binom[i][0] = 1
        for j in range(1, i + 1):
            binom[i][j] = (binom[i - 1][j - 1] + binom[i - 1][j]) % P
    return binom


def egf_log_mod_p(a_terms, n_out, binom):
    """
    Given a_0=1, a_1, ..., a_{n_out}, compute b_1, ..., b_{n_out} mod P where
        sum_{n>=0} a_n x^n / n! = exp(sum_{n>=1} b_n x^n / n!)
    """
    b = [0] * (n_out + 1)
    for n in range(1, n_out + 1):
        s = 0
        row = binom[n - 1]
        for k in range(1, n):
            s = (s + row[k - 1] * b[k] % P * a_terms[n - k]) % P
        b[n] = (a_terms[n] - s) % P
    return b[1:]


def inv_euler_mod_p(a_terms, n_out, inv_int):
    """
    Given a_0=1, a_1, ..., a_{n_out}, compute b_1, ..., b_{n_out} mod P where
        sum_{n>=0} a_n x^n = prod_{k>=1} (1 - x^k)^{-b_k}
    """
    c = [0] * (n_out + 1)
    b = [0] * (n_out + 1)
    for n in range(1, n_out + 1):
        s = 0
        for k in range(1, n):
            s = (s + c[k] * a_terms[n - k]) % P
        c[n] = (n * a_terms[n] - s) % P
    for n in range(1, n_out + 1):
        s = 0
        for d in range(1, n):
            if n % d == 0:
                s = (s + d * b[d]) % P
        b[n] = ((c[n] - s) * inv_int[n]) % P
    return b[1:]


def signed_mod(v):
    v %= P
    if v > P // 2:
        return v - P
    return v


STOPWORDS = {
    "a", "an", "and", "are", "as", "at", "be", "by", "for", "from", "in", "is",
    "it", "of", "on", "or", "that", "the", "to", "with", "number", "numbers",
    "sequence", "sequences", "expansion", "generating", "function", "g.f", "gf",
    "a(n)", "n", "k", "m", "x", "terms", "first", "sum", "sums", "order",
    "length", "size", "set", "sets", "ways", "count", "counts", "counting",
    "total", "such", "whose", "where", "into", "over", "each", "all", "having",
    "given", "defined", "using", "non", "not", "no", "one", "two", "three",
    "four", "five", "zero", "positive", "negative", "integer", "integers",
    "nonnegative", "natural", "row", "column", "diagonal", "triangle", "array",
    "matrix", "table", "coefficients", "coefficient", "polynomial", "polynomials",
    "series", "power", "transform", "binomial", "invert", "shifted", "also",
    "related", "associated", "generalized", "labeled", "unlabeled", "labelled",
    "unlabelled", "elements", "element", "points", "objects", "structures",
    "equal", "equals", "less", "greater", "than", "least", "most", "without",
    "containing", "avoiding", "between", "through", "up", "down",
    "left", "right", "form", "forms", "case", "type", "class", "value", "values",
    "index", "indices", "step", "steps", "part", "parts", "pair", "pairs",
    "see", "cf", "e.g", "i.e", "etc",
}


def extract_content_words(title):
    t = title.lower()
    tokens = re.findall(r"[a-z]{3,}", t)
    words = set()
    for w in tokens:
        if w.endswith("ies") and len(w) > 4:
            w_stem = w[:-3] + "y"
        elif w.endswith("es") and len(w) > 4 and not w.endswith(("ees", "oes")):
            w_stem = w[:-1] if w.endswith(("ces", "ges", "les", "nes", "res", "ses", "tes", "ves", "zes")) else w[:-2]
        elif w.endswith("s") and len(w) > 3 and not w.endswith("ss"):
            w_stem = w[:-1]
        else:
            w_stem = w
        if w not in STOPWORDS and w_stem not in STOPWORDS:
            words.add(w_stem)
    return words


def extract_a_refs(title):
    return set(re.findall(r"A\d{6}", title))


def is_pure_formula_title(t):
    tl = t.lower()
    return (
        tl.startswith("expansion of ")
        or tl.startswith("g.f.:")
        or tl.startswith("a(n) =")
        or tl.startswith("a(n)=")
        or tl.startswith("binomial transform")
        or tl.startswith("invert transform")
        or "binomial transform of" in tl
        or "invert transform of" in tl
        or "hankel transform" in tl
        or "continued fraction" in tl
        or "riordan array" in tl
        or tl.startswith("e.g.f.")
        or tl.startswith("o.g.f.")
    )


def main():
    run_unit_tests()
    if "--test-only" in sys.argv:
        return

    t0 = time.time()
    print("Loading names.gz...")
    names = load_names(NAMES_PATH)
    print(f"Loaded {len(names):,} sequence names in {time.time() - t0:.2f}s.")

    m = 8
    n_req = 2 * m  # 16 terms
    binom = precompute_binom(n_req)
    inv_int = [0] + [pow(i, P - 2, P) for i in range(1, n_req + 5)]

    total_lines = 0
    too_short_raw = 0
    all_zero_or_short_after_strip = 0
    divisible_by_p = 0
    terminated_early_ogf = 0
    survived_ogf = 0
    survived_log = 0
    survived_euler = 0

    primary_buckets = defaultdict(list)
    scale_buckets = defaultdict(list)
    log_buckets = defaultdict(list)
    euler_buckets = defaultdict(list)

    seq_meta = {}

    t1 = time.time()
    print(f"Scanning {STRIPPED_PATH} (m={m}, min {n_req} nonzero-stripped terms)...")
    with gzip.open(STRIPPED_PATH, "rt", encoding="utf-8", errors="replace") as f:
        for line in f:
            if not line or line[0] == "#":
                continue
            total_lines += 1
            sp = line.find(" ")
            if sp == -1:
                continue
            aid = line[:sp]
            rest = line[sp + 1 :].strip()
            if rest.startswith(","):
                rest = rest[1:]
            if rest.endswith(","):
                rest = rest[:-1]
            if not rest:
                too_short_raw += 1
                continue

            parts = rest.split(",")
            n_raw = len(parts)
            if n_raw < n_req:
                too_short_raw += 1
                continue

            lead_zeros = 0
            while lead_zeros < n_raw and parts[lead_zeros] == "0":
                lead_zeros += 1

            rem = n_raw - lead_zeros
            if rem < n_req:
                all_zero_or_short_after_strip += 1
                continue

            take = min(rem, n_req + 1)
            try:
                raw_slice = [int(parts[lead_zeros + i]) for i in range(take)]
            except ValueError:
                continue

            a0_raw = raw_slice[0]
            a0_mod = a0_raw % P
            if a0_mod == 0:
                divisible_by_p += 1
                continue

            if a0_mod == 1:
                norm = [x % P for x in raw_slice]
            else:
                inv_a0 = pow(a0_mod, P - 2, P)
                norm = [(x % P) * inv_a0 % P for x in raw_slice]

            # 1. Primary OGF Jacobi CF
            res = jacobi_cf_mod_p(norm, m=m)
            if res is None:
                terminated_early_ogf += 1
            else:
                survived_ogf += 1
                alpha, beta = res
                pkey = make_primary_key(alpha, beta)
                primary_buckets[pkey].append(aid)

                skey = make_scale_invariant_key(alpha, beta)
                scale_buckets[skey].append(aid)

                seq_meta[aid] = (
                    alpha,
                    beta,
                    tuple(norm[:n_req]),
                    a0_raw,
                    lead_zeros,
                    n_raw,
                )

            # 2. Bonus variants: LOG (connected labeled) & inv_EULER (unlabeled components)
            if len(norm) >= n_req + 1 and norm[1] != 0:
                log_b = egf_log_mod_p(norm, n_req, binom)
                if log_b[0] != 0:
                    inv_b1 = pow(log_b[0], P - 2, P)
                    log_norm = [(x * inv_b1) % P for x in log_b]
                    res_log = jacobi_cf_mod_p(log_norm, m=m)
                    if res_log is not None:
                        survived_log += 1
                        lkey = make_primary_key(res_log[0], res_log[1])
                        log_buckets[lkey].append((aid, res_log[0][0], res_log[0][1]))

                eul_b = inv_euler_mod_p(norm, n_req, inv_int)
                if eul_b[0] != 0:
                    inv_e1 = pow(eul_b[0], P - 2, P)
                    eul_norm = [(x * inv_e1) % P for x in eul_b]
                    res_eul = jacobi_cf_mod_p(eul_norm, m=m)
                    if res_eul is not None:
                        survived_euler += 1
                        ekey = make_primary_key(res_eul[0], res_eul[1])
                        euler_buckets[ekey].append((aid, res_eul[0][0], res_eul[0][1]))

            if total_lines % 100000 == 0:
                print(f"  ... processed {total_lines:,} sequences ({time.time() - t1:.1f}s)")

    elapsed = time.time() - t1
    print(f"\nScan complete in {elapsed:.2f}s!")
    print(f"  Total sequences in stripped.gz:               {total_lines:,}")
    print(f"  Too short (<16 raw terms):                    {too_short_raw:,}")
    print(f"  All-zero or <16 terms after stripping 0s:     {all_zero_or_short_after_strip:,}")
    print(f"  First nonzero term == 0 mod P:                {divisible_by_p:,}")
    print(f"  Terminated early (beta_k == 0 for k<8):       {terminated_early_ogf:,}")
    print(f"  SURVIVED non-trivial OGF J-fraction (m=8):    {survived_ogf:,}")
    print(f"  Unique primary OGF invariant keys:            {len(primary_buckets):,}")
    print(f"  Unique scale-invariant OGF keys:              {len(scale_buckets):,}")
    print(f"  Survived EGF-LOG J-fraction (m=8):            {survived_log:,}")
    print(f"  Survived inv-EULER J-fraction (m=8):          {survived_euler:,}")

    coll_groups = [aids for aids in primary_buckets.values() if len(aids) >= 2]
    coll_groups.sort(key=len, reverse=True)
    total_in_coll = sum(len(g) for g in coll_groups)

    nontrivial_groups = []
    exact_dup_only_groups = 0
    for g in coll_groups:
        distinct_norms = set(seq_meta[a][2] for a in g)
        if len(distinct_norms) >= 2:
            nontrivial_groups.append(g)
        else:
            exact_dup_only_groups += 1

    print(f"\n=== Primary OGF Collision Summary ===")
    print(f"  Total collision groups (size >= 2):           {len(coll_groups):,} ({total_in_coll:,} sequences)")
    print(f"  Groups of ONLY identical normalized prefixes: {exact_dup_only_groups:,}")
    print(f"  Groups with >=2 DISTINCT transformed seqs:    {len(nontrivial_groups):,} ({sum(len(g) for g in nontrivial_groups):,} sequences)")

    print("\n--- Top 15 Largest Non-Trivial Primary Collision Groups ---")
    for idx, g in enumerate(nontrivial_groups[:15]):
        rep = g[0]
        al, be = seq_meta[rep][0], seq_meta[rep][1]
        diffs = [signed_mod(al[k] - al[k - 1]) for k in range(2, m)]
        bs = [signed_mod(b) for b in be]
        distinct_n = len(set(seq_meta[a][2] for a in g))
        sample_names = [f"{a}: {names.get(a, '?')[:55]}" for a in g[:3]]
        print(f"  #{idx+1:2d}: size={len(g):4d} (distinct={distinct_n:3d}) | d_alpha={diffs[:4]}.. | beta={bs[:5]}..")
        for sn in sample_names:
            print(f"        {sn}")

    size_hist = defaultdict(int)
    for g in nontrivial_groups:
        sz = len(g)
        if sz == 2:
            size_hist["size=2"] += 1
        elif sz <= 5:
            size_hist["size=3..5"] += 1
        elif sz <= 20:
            size_hist["size=6..20"] += 1
        else:
            size_hist["size>20"] += 1
    print("\n--- Non-Trivial Group Size Distribution ---")
    for k in ["size=2", "size=3..5", "size=6..20", "size>20"]:
        print(f"  {k:12s}: {size_hist[k]:,}")

    print("\n=== Searching for Surprising Zero-Word-Overlap Cross-Field Pairs ===")
    candidates = []
    for g in nontrivial_groups:
        if len(g) > 40:
            continue
        by_norm = defaultdict(list)
        for aid in g:
            by_norm[seq_meta[aid][2]].append(aid)
        norm_reps = list(by_norm.values())
        if len(norm_reps) < 2:
            continue

        for i in range(len(norm_reps)):
            for j in range(i + 1, len(norm_reps)):
                for a1 in norm_reps[i]:
                    t1_str = names.get(a1, "")
                    w1 = extract_content_words(t1_str)
                    r1 = extract_a_refs(t1_str)
                    if not w1:
                        continue
                    for a2 in norm_reps[j]:
                        t2_str = names.get(a2, "")
                        w2 = extract_content_words(t2_str)
                        r2 = extract_a_refs(t2_str)
                        if not w2:
                            continue
                        if a2 in r1 or a1 in r2 or (r1 & r2):
                            continue
                        if w1 & w2:
                            continue

                        al1, be1 = seq_meta[a1][0], seq_meta[a1][1]
                        al2, be2 = seq_meta[a2][0], seq_meta[a2][1]
                        c_val = signed_mod(al2[1] - al1[1])
                        lam_val = signed_mod(al2[0] - al1[0] - (al2[1] - al1[1]))

                        b_signed = [signed_mod(b) for b in be1]
                        da_signed = [signed_mod(al1[k] - al1[k - 1]) for k in range(2, m)]

                        clean_cl = (abs(c_val) <= 20 and abs(lam_val) <= 20)
                        clean_beta = all(abs(b) <= 10**6 for b in b_signed)
                        nonconst_beta = len(set(b_signed)) >= 3
                        min_terms = min(seq_meta[a1][5], seq_meta[a2][5])

                        f1 = is_pure_formula_title(t1_str)
                        f2 = is_pure_formula_title(t2_str)

                        score = 0
                        if not f1 and not f2:
                            score += 50
                        elif not f1 or not f2:
                            score += 15
                        if clean_cl:
                            score += 30
                        if clean_beta:
                            score += 20
                        if nonconst_beta:
                            score += 15
                        score += min(min_terms, 60) // 3
                        score -= len(g) * 2
                        if len(w1) >= 3 and len(w2) >= 3:
                            score += 25
                        elif len(w1) >= 2 and len(w2) >= 2:
                            score += 10
                        if c_val != 0 and lam_val != 0:
                            score += 10

                        candidates.append({
                            "score": score,
                            "group_size": len(g),
                            "a1": a1,
                            "a2": a2,
                            "t1": t1_str,
                            "t2": t2_str,
                            "c": c_val,
                            "lam": lam_val,
                            "beta": b_signed,
                            "d_alpha": da_signed,
                            "min_terms": min_terms,
                            "clean_cl": clean_cl,
                            "clean_beta": clean_beta,
                            "both_descriptive": (not f1 and not f2),
                        })

    candidates.sort(key=lambda d: (-d["score"], d["group_size"], d["a1"], d["a2"]))
    print(f"Total zero-word-overlap cross-field candidate pairs (group size <= 40): {len(candidates):,}")
    both_desc = [c for c in candidates if c["both_descriptive"]]
    print(f"  Of which BOTH titles are descriptive (not pure formula/transform titles): {len(both_desc):,}")

    seen_groups = set()
    top_diverse = []
    for cand in candidates:
        gkey = (tuple(cand["d_alpha"]), tuple(cand["beta"]))
        if gkey in seen_groups:
            continue
        seen_groups.add(gkey)
        top_diverse.append(cand)
        if len(top_diverse) >= 40:
            break

    print("\n--- Top 40 Diverse Zero-Word-Overlap Primary Candidate Pairs ---")
    for i, c in enumerate(top_diverse, 1):
        print(
            f"[{i:2d}] score={c['score']:3d} gsz={c['group_size']:2d} minT={c['min_terms']:3d} "
            f"(c={c['c']}, lam={c['lam']}) beta={c['beta'][:5]}"
        )
        print(f"     {c['a1']}: {c['t1'][:105]}")
        print(f"     {c['a2']}: {c['t2'][:105]}")

    # Scale-Invariant NEW collisions
    scale_new_groups = 0
    scale_new_candidates = []
    for skey, aids in scale_buckets.items():
        if len(aids) < 2 or len(aids) > 40:
            continue
        by_pkey = defaultdict(list)
        for a in aids:
            pk = make_primary_key(seq_meta[a][0], seq_meta[a][1])
            by_pkey[pk].append(a)
        if len(by_pkey) < 2:
            continue
        scale_new_groups += 1
        pkeys = list(by_pkey.keys())
        for i in range(len(pkeys)):
            for j in range(i + 1, len(pkeys)):
                for a1 in by_pkey[pkeys[i]]:
                    t1_str = names.get(a1, "")
                    w1 = extract_content_words(t1_str)
                    r1 = extract_a_refs(t1_str)
                    if len(w1) < 2 or is_pure_formula_title(t1_str):
                        continue
                    for a2 in by_pkey[pkeys[j]]:
                        t2_str = names.get(a2, "")
                        w2 = extract_content_words(t2_str)
                        r2 = extract_a_refs(t2_str)
                        if len(w2) < 2 or is_pure_formula_title(t2_str) or a2 in r1 or a1 in r2 or (r1 & r2) or (w1 & w2):
                            continue
                        b1_1 = seq_meta[a1][1][0]
                        b1_2 = seq_meta[a2][1][0]
                        s2 = (b1_2 * pow(b1_1, P - 2, P)) % P
                        s2_s = signed_mod(s2)
                        scale_new_candidates.append({
                            "group_size": len(aids),
                            "a1": a1, "a2": a2,
                            "t1": t1_str, "t2": t2_str,
                            "s2": s2_s,
                            "beta1": [signed_mod(b) for b in seq_meta[a1][1][:4]],
                            "beta2": [signed_mod(b) for b in seq_meta[a2][1][:4]],
                            "min_terms": min(seq_meta[a1][5], seq_meta[a2][5]),
                        })

    scale_new_candidates.sort(key=lambda d: (d["group_size"], abs(d["s2"]) if abs(d["s2"]) < 100 else 10**9, -d["min_terms"]))
    print(f"\n=== Scale-Invariant (x -> s x) Bonus Collisions (not in primary) ===")
    print(f"  New multi-primary-key scale groups (size <= 40): {scale_new_groups:,}")
    print(f"  Zero-word-overlap descriptive scale pairs:       {len(scale_new_candidates):,}")
    for i, sc in enumerate(scale_new_candidates[:15], 1):
        print(f"  [S{i:2d}] gsz={sc['group_size']:2d} s^2={sc['s2']} minT={sc['min_terms']} b1={sc['beta1']} b2={sc['beta2']}")
        print(f"        {sc['a1']}: {sc['t1'][:100]}")
        print(f"        {sc['a2']}: {sc['t2'][:100]}")

    # Cross-Transform hits: LOG(A) ~ OGF(B) and inv_EULER(A) ~ OGF(B)
    log_cross_hits = []
    for lkey, items in log_buckets.items():
        if lkey in primary_buckets and len(primary_buckets[lkey]) <= 20 and len(items) <= 20:
            for (a_log, al0, al1) in items:
                t1_str = names.get(a_log, "")
                w1 = extract_content_words(t1_str)
                r1 = extract_a_refs(t1_str)
                if len(w1) < 2 or is_pure_formula_title(t1_str):
                    continue
                for a_ogf in primary_buckets[lkey]:
                    if a_ogf == a_log:
                        continue
                    t2_str = names.get(a_ogf, "")
                    w2 = extract_content_words(t2_str)
                    r2 = extract_a_refs(t2_str)
                    if len(w2) < 2 or is_pure_formula_title(t2_str) or a_ogf in r1 or a_log in r2 or (r1 & r2) or (w1 & w2):
                        continue
                    log_cross_hits.append((a_log, a_ogf, t1_str, t2_str, len(primary_buckets[lkey])))

    euler_cross_hits = []
    for ekey, items in euler_buckets.items():
        if ekey in primary_buckets and len(primary_buckets[ekey]) <= 20 and len(items) <= 20:
            for (a_eul, al0, al1) in items:
                t1_str = names.get(a_eul, "")
                w1 = extract_content_words(t1_str)
                r1 = extract_a_refs(t1_str)
                if len(w1) < 2 or is_pure_formula_title(t1_str):
                    continue
                for a_ogf in primary_buckets[ekey]:
                    if a_ogf == a_eul:
                        continue
                    t2_str = names.get(a_ogf, "")
                    w2 = extract_content_words(t2_str)
                    r2 = extract_a_refs(t2_str)
                    if len(w2) < 2 or is_pure_formula_title(t2_str) or a_ogf in r1 or a_eul in r2 or (r1 & r2) or (w1 & w2):
                        continue
                    euler_cross_hits.append((a_eul, a_ogf, t1_str, t2_str, len(primary_buckets[ekey])))

    print(f"\n=== Bonus Cross-Transform Hits (LOG/inv-EULER -> OGF J-fraction) ===")
    print(f"  Zero-word-overlap descriptive LOG(A) ~ OGF(B) pairs (bucket<=20):       {len(log_cross_hits):,}")
    for i, (a1, a2, t1s, t2s, bsz) in enumerate(log_cross_hits[:10], 1):
        print(f"  [L{i:2d}] bsz={bsz:2d} LOG({a1}) ~ OGF({a2})")
        print(f"        {a1}: {t1s[:100]}")
        print(f"        {a2}: {t2s[:100]}")

    print(f"  Zero-word-overlap descriptive inv_EULER(A) ~ OGF(B) pairs (bucket<=20): {len(euler_cross_hits):,}")
    for i, (a1, a2, t1s, t2s, bsz) in enumerate(euler_cross_hits[:10], 1):
        print(f"  [E{i:2d}] bsz={bsz:2d} invEULER({a1}) ~ OGF({a2})")
        print(f"        {a1}: {t1s[:100]}")
        print(f"        {a2}: {t2s[:100]}")

    out_json = os.path.join(DATA_DIR, "jacobi_scan_results.json")
    payload = {
        "stats": {
            "total_lines": total_lines,
            "too_short_raw": too_short_raw,
            "all_zero_or_short_after_strip": all_zero_or_short_after_strip,
            "divisible_by_p": divisible_by_p,
            "terminated_early_ogf": terminated_early_ogf,
            "survived_ogf": survived_ogf,
            "unique_primary_keys": len(primary_buckets),
            "unique_scale_keys": len(scale_buckets),
            "survived_log": survived_log,
            "survived_euler": survived_euler,
            "total_collision_groups": len(coll_groups),
            "total_in_collision_groups": total_in_coll,
            "exact_dup_only_groups": exact_dup_only_groups,
            "nontrivial_groups": len(nontrivial_groups),
            "nontrivial_sequences": sum(len(g) for g in nontrivial_groups),
            "size_hist": dict(size_hist),
            "zero_overlap_candidates_count": len(candidates),
            "both_descriptive_count": len(both_desc),
            "scale_new_groups": scale_new_groups,
            "scale_new_candidates_count": len(scale_new_candidates),
            "log_cross_hits_count": len(log_cross_hits),
            "euler_cross_hits_count": len(euler_cross_hits),
            "scan_seconds": round(elapsed, 2),
        },
        "top_diverse_primary": top_diverse,
        "top_200_primary": candidates[:200],
        "top_50_scale": scale_new_candidates[:50],
        "top_30_log_cross": [
            {"a_log": x[0], "a_ogf": x[1], "t_log": x[2], "t_ogf": x[3], "bsz": x[4]}
            for x in log_cross_hits[:30]
        ],
        "top_30_euler_cross": [
            {"a_eul": x[0], "a_ogf": x[1], "t_eul": x[2], "t_ogf": x[3], "bsz": x[4]}
            for x in euler_cross_hits[:30]
        ],
    }
    with open(out_json, "w") as fp:
        json.dump(payload, fp, indent=2)
    print(f"\nSaved detailed scan results to {out_json}")


if __name__ == "__main__":
    main()
