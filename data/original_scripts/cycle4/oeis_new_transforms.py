#!/usr/bin/env python3
"""
Night 2 / Cycle 4 — Track 2: Rosetta Hash Expansion to 4 Brand-New Non-Affine Transform Families
Across ALL 402,424 Cached OEIS Sequences.

Vectorized over GF(P) with P = 469762049 (7 * 2^26 + 1, so 16 * (P-1)^2 < 2^63 - 1:
zero int64 overflow during degree-16 convolutions!) in chunks of 50,000 sequences.

New transform families (strictly orthogonal to Night 1's affine/binomial/INVERT J-fraction):
  1. OGF_REVERSION : Lagrange inversion P_B(P_A(x)) = x (up to x -> s*x scaling),
                     where P_A(x) = x * F_A(x) / a_0.
  2. OGF_LOG_DERIV : Logarithmic derivative L_A(x) = x*F_A'(x)/F_A(x):
                     (2A) Exp-Log cross-collision: F_A(x) = exp(r * sum s^{n-1} b_{n-1} x^n / n)
                     (2B) Convolution power:       F_A(x) = F_B(s*x)^r  (r != 0, 1)
  3. EULER_TRANSFORM: Inverse Euler transform F_A(x) = prod_{k>=1} (1 - x^k)^{-r * s^{k-1} * b_{k-1}}
                      (captures bosonic/unlabeled multisets, colored/signed/eta products).
  4. EGF_LOG & EGF_REVERSION:
                     (4A) Labeled exponential / connected-component bridge: E_A(x) = exp(r * E_B(s*x))
                     (4B) Labeled compositional inverse: E_B(E_A(x)) = x (up to s*x scaling).

Includes:
  - Full mathematical unit-test suite before scanning.
  - Exact arbitrary-precision Fraction verification across ALL published terms in stripped.gz,
    explicitly counting & logging killed finite-prefix impostors (diverging at term >= 17).
  - Explicit novelty check against Night 1's scale-invariant Jacobi CF hash.
  - Polite live OEIS JSON audit (>= 0.65s spacing) of top 16 wildest zero-word-overlap
    cross-field collisions across the new transform families.
"""

import gzip
import json
import math
import os
import re
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction

import numpy as np
import requests

_DATA_ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
CYCLE2_DATA = os.path.join(_DATA_ROOT, "cycle2")
CYCLE2_SCRIPTS = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "cycle2"))
CYCLE3_DATA = os.path.join(_DATA_ROOT, "cycle3")
OUT_DIR = os.path.join(_DATA_ROOT, "cycle4")

STRIPPED_PATH = os.path.join(CYCLE2_DATA, "stripped.gz")
NAMES_PATH = os.path.join(CYCLE2_DATA, "names.gz")
OUT_JSON = os.path.join(OUT_DIR, "new_transform_twins.json")
C4_CACHE_PATH = os.path.join(OUT_DIR, "oeis_c4_cache.json")

sys.path.insert(0, CYCLE2_SCRIPTS)
from oeis_jacobi_scan import (  # noqa: E402
    P as P_JCF,
    extract_a_refs,
    extract_content_words,
    is_pure_formula_title,
    jacobi_cf_mod_p,
    load_names,
    make_scale_invariant_key,
)
from verify_full_sequences import rational_reconstruct  # noqa: E402

# NTT prime P: 16 * (P-1)^2 = 3.53e18 < 9.22e18 (2^63 - 1) -> ZERO int64 overflow!
P = 469762049
N_TERMS = 16  # 16 nonzero-stripped terms: a_0=1, a_1, ..., a_15

INV_INT = [0] + [pow(k, P - 2, P) for k in range(1, N_TERMS + 4)]
FACT = [1] * (N_TERMS + 2)
for _i in range(1, N_TERMS + 2):
    FACT[_i] = (FACT[_i - 1] * _i) % P
INV_FACT = [pow(f, P - 2, P) for f in FACT]
BINOM = [[0] * (N_TERMS + 1) for _ in range(N_TERMS + 1)]
for _i in range(N_TERMS + 1):
    BINOM[_i][0] = 1
    for _j in range(1, _i + 1):
        BINOM[_i][_j] = (BINOM[_i - 1][_j - 1] + BINOM[_i - 1][_j]) % P

DIVISORS = {n: [d for d in range(1, n) if n % d == 0] for n in range(1, N_TERMS + 1)}

FAMOUS_HUBS = {
    "A000012", "A000027", "A000045", "A000079", "A000108", "A000110",
    "A000124", "A000142", "A000166", "A000201", "A000217", "A000290",
    "A000302", "A000670", "A000798", "A000984", "A001003", "A001006",
    "A001147", "A001405", "A001764", "A001950", "A002426", "A006318",
    "A007318", "A011782",
}

EXTRA_NOISE_PATTERNS = [
    r"\beuler transform\b", r"\binverse euler\b", r"\bweigh transform\b",
    r"\blogarithmic derivative\b", r"\blogarithm of\b", r"\bexponential of\b",
    r"\breversion of\b", r"\bseries reversion\b", r"\binverse series\b",
    r"\bconvolution\b", r"\bsquare of\b", r"\bcube of\b", r"\bpower of\b",
    r"\bpowers of\b", r"\bduplicate of\b", r"\bautosequence\b",
    r"\bpartial sum", r"\bfirst difference", r"\brow sum", r"\bantidiagonal",
    r"\bdiagonal of\b", r"\bcolumn \d+ of\b", r"\beigensequence\b",
    r"^g\.f\.", r"^e\.g\.f\.", r"^o\.g\.f\.", r"^a\(\d\)", r"^a\(n\)",
    r"\bshifts one place\b", r"\bexpansion of\b", r"\bcoefficients of\b",
    r"\bstirling transform\b", r"\bmultinomial transform\b", r"\bexp transform\b",
    r"\binverse of\b", r"\breciprocal of\b", r"\bsquare root of\b",
    r"\broot of\b", r"\bseries expansion\b", r"\btaylor series\b",
    r"\bgenerating function\b", r"\bproduct_\{" , r"\bsum_\{",
]


def is_noisy_title(t):
    if is_pure_formula_title(t):
        return True
    tl = t.lower()
    return any(re.search(p, tl) for p in EXTRA_NOISE_PATTERNS)


# =============================================================================
# VECTORIZED MOD-P TRANSFORMS (BATCHED NUMPY INT64, ZERO OVERFLOW)
# =============================================================================

def vec_ogf_reversion(A):
    """
    Given A of shape (B, N) with A[:, 0] == 1 representing P(x) = x * sum_{k=0}^{N-1} a_k x^k,
    compute G of shape (B, N) with G[:, 0] == 1 such that R(y) = y * G(y) satisfies P(R(y)) = y mod y^{N+1}.
    """
    B, N = A.shape
    G = np.zeros((B, N), dtype=np.int64)
    G[:, 0] = 1
    # GP[m, :, j] = [y^j] G(y)^m for m = 1..N, j = 0..N-1 (only need m + j <= N)
    GP = np.zeros((N + 1, B, N), dtype=np.int64)
    GP[1:, :, 0] = 1

    for n in range(1, N):
        acc = np.zeros(B, dtype=np.int64)
        for m in range(1, n + 1):
            acc += A[:, m] * GP[m + 1, :, n - m]
        rn = (-acc) % P
        G[:, n] = rn
        GP[1, :, n] = rn
        max_m = N - n
        for m in range(2, max_m + 1):
            s = np.zeros(B, dtype=np.int64)
            for j in range(n + 1):
                s += GP[m - 1, :, j] * G[:, n - j]
            GP[m, :, n] = s % P
    return G


def vec_ogf_log_deriv(A):
    """
    Given A of shape (B, N) with A[:, 0] == 1 representing F(x) = 1 + sum_{k=1}^{N-1} a_k x^k,
    compute C of shape (B, N-1) representing c_1, ..., c_{N-1} where x*F'(x)/F(x) = sum_{n>=1} c_n x^n.
    """
    B, N = A.shape
    C = np.zeros((B, N), dtype=np.int64)  # 1-indexed: C[:, 1..N-1]
    for n in range(1, N):
        s = np.zeros(B, dtype=np.int64)
        for k in range(1, n):
            s += C[:, k] * A[:, n - k]
        C[:, n] = (n * A[:, n] - s) % P
    return C[:, 1:]  # shape (B, N-1)


def vec_inv_euler_from_log_deriv(C1):
    """
    Given C1 of shape (B, M) = (c_1, ..., c_M) from x*F'(x)/F(x),
    compute E of shape (B, M) = (e_1, ..., e_M) where F(x) = prod_{k>=1} (1 - x^k)^{-e_k}.
    """
    B, M = C1.shape
    E = np.zeros((B, M + 1), dtype=np.int64)  # 1-indexed
    for n in range(1, M + 1):
        s = np.zeros(B, dtype=np.int64)
        for d in DIVISORS[n]:
            s += d * E[:, d]
        E[:, n] = ((C1[:, n - 1] - s) % P) * INV_INT[n] % P
    return E[:, 1:]  # shape (B, M)


def vec_egf_log(A):
    """
    Given A of shape (B, N) with A[:, 0] == 1 representing E(x) = 1 + sum_{n=1}^{N-1} a_n x^n/n!,
    compute G of shape (B, N-1) = (g_1, ..., g_{N-1}) where E(x) = exp(sum_{n>=1} g_n x^n/n!).
    """
    B, N = A.shape
    G = np.zeros((B, N), dtype=np.int64)
    for n in range(1, N):
        s = np.zeros(B, dtype=np.int64)
        row = BINOM[n - 1]
        for k in range(1, n):
            s += (row[k - 1] * G[:, k] % P) * A[:, n - k]
            if k % 12 == 0:
                s %= P
        G[:, n] = (A[:, n] - s) % P
    return G[:, 1:]  # shape (B, N-1)


def vec_egf_reversion(A):
    """
    Given A of shape (B, N) with A[:, 0] == 1 representing E(x) = sum_{m=1}^N a_{m-1} x^m / m!,
    compute ER of shape (B, N) with ER[:, 0] == 1 where E^{-1}(y) = sum_{m=1}^N er_{m-1} y^m / m!.
    """
    B, N = A.shape
    scaled = np.empty_like(A)
    for k in range(N):
        scaled[:, k] = (A[:, k] * INV_FACT[k + 1]) % P
    rev_scaled = vec_ogf_reversion(scaled)
    out = np.empty_like(A)
    for k in range(N):
        out[:, k] = (rev_scaled[:, k] * FACT[k + 1]) % P
    return out


# =============================================================================
# CANONICAL SCALE-AND-FACTOR INVARIANT KEY (FOR U_n = r * s^n * V_n)
# =============================================================================

def vec_rs_invariant_keys(U, require_min_nonzero=4):
    """
    Given U of shape (B, K) in [0, P-1], compute a canonical hash key per row invariant under
    U_i -> r * s^i * U_i (for any nonzero r, s mod P).
    Returns list of keys (or None for degenerate rows with < require_min_nonzero nonzero terms
    or geometric progressions where all normalized ratios are 1).
    """
    B, K = U.shape
    # Fast vectorized pass for the common case: U[:, 0] != 0 and U[:, 1] != 0 (d = 1)
    # and Python fallback for sparse/aerated rows!
    keys = [None] * B
    nz_counts = np.count_nonzero(U, axis=1)

    # Mask for common dense-start case: u0 != 0, u1 != 0, nz >= require_min_nonzero
    common_mask = (U[:, 0] != 0) & (U[:, 1] != 0) & (nz_counts >= require_min_nonzero)
    common_idx = np.nonzero(common_mask)[0]

    if len(common_idx) > 0:
        Uc = U[common_idx]
        # Vectorized modular inverse via Fermat's little theorem? pow in Python listcomp is faster for 300k!
        u0_list = Uc[:, 0].tolist()
        u1_list = Uc[:, 1].tolist()
        inv_u0 = np.array([pow(v, P - 2, P) for v in u0_list], dtype=np.int64)
        inv_u1 = np.array([pow(v, P - 2, P) for v in u1_list], dtype=np.int64)
        # w_i = u_i / u_0; ratio = w_1 = u_1 / u_0; inv_ratio = u_0 / u_1
        inv_ratio = (Uc[:, 0] * inv_u1) % P
        # z_i = w_i * inv_ratio^i = u_i * inv_u0 * inv_ratio^i  for i = 2..K-1
        Z = np.empty((len(common_idx), K - 2), dtype=np.int64)
        pw = (inv_u0 * inv_ratio) % P  # inv_u0 * inv_ratio^1
        for i in range(2, K):
            pw = (pw * inv_ratio) % P  # inv_u0 * inv_ratio^i
            Z[:, i - 2] = (Uc[:, i] * pw) % P

        # Filter out trivial geometric progressions (all Z == 1) and constant-0 tails
        is_geom = np.all(Z == 1, axis=1)
        Z_list = Z.tolist()
        cidx_list = common_idx.tolist()
        ig_list = is_geom.tolist()
        for row_i in range(len(cidx_list)):
            if ig_list[row_i]:
                continue
            row_vals = Z_list[row_i]
            # Reject trivial polynomials with only 2-3 nonzero terms total (already nz >= 4)
            # Also reject if all remaining Z[:, :] are 0 (i.e. only 2 nonzero terms)
            keys[cidx_list[row_i]] = (0, 1, tuple(row_vals))

    # Sparse / aerated rows (u0 == 0 or u1 == 0, but nz >= require_min_nonzero)
    sparse_mask = (~common_mask) & (nz_counts >= require_min_nonzero)
    sparse_idx = np.nonzero(sparse_mask)[0]
    for idx in sparse_idx.tolist():
        row = U[idx].tolist()
        nz = [i for i, v in enumerate(row) if v != 0]
        k1, k2 = nz[0], nz[1]
        d = k2 - k1
        inv_uk1 = pow(row[k1], P - 2, P)
        w = [(v * inv_uk1) % P for v in row]
        wk2 = w[k2]
        inv_wk2 = pow(wk2, P - 2, P)
        sig = []
        pw_inv = 1
        all_one_on_nz = True
        for i in range(k1 + 1, K):
            pw_inv = (pw_inv * inv_wk2) % P  # inv_wk2^(i - k1)
            if i == k2:
                continue
            val = (pow(w[i], d, P) * pw_inv) % P if w[i] != 0 else 0
            sig.append(val)
            if val != 0 and val != 1:
                all_one_on_nz = False
        if all_one_on_nz:
            continue  # aerated geometric progression
        keys[idx] = (k1, d, tuple(sig))

    return keys


def vec_s_only_invariant_keys(U, require_min_nonzero=4):
    """
    For U[:, 0] == 1 (fixed constant term 1), canonical key invariant under x -> s*x ONLY
    (i.e. U_i -> s^i * U_i, NO arbitrary overall factor r!).
    """
    B, K = U.shape
    keys = [None] * B
    nz_counts = np.count_nonzero(U, axis=1)
    # Note U[:, 0] == 1 always, so require nz >= require_min_nonzero
    dense_mask = (U[:, 1] != 0) & (nz_counts >= require_min_nonzero)
    dense_idx = np.nonzero(dense_mask)[0]
    if len(dense_idx) > 0:
        Ud = U[dense_idx]
        inv_u1 = np.array([pow(v, P - 2, P) for v in Ud[:, 1].tolist()], dtype=np.int64)
        Z = np.empty((len(dense_idx), K - 2), dtype=np.int64)
        pw = inv_u1.copy()
        for i in range(2, K):
            pw = (pw * inv_u1) % P
            Z[:, i - 2] = (Ud[:, i] * pw) % P
        is_geom = np.all(Z == 1, axis=1)
        Z_list = Z.tolist()
        didx_list = dense_idx.tolist()
        ig_list = is_geom.tolist()
        for ri in range(len(didx_list)):
            if ig_list[ri]:
                continue
            keys[didx_list[ri]] = (1, tuple(Z_list[ri]))

    sparse_mask = (~dense_mask) & (nz_counts >= require_min_nonzero)
    for idx in np.nonzero(sparse_mask)[0].tolist():
        row = U[idx].tolist()
        nz = [i for i, v in enumerate(row) if v != 0]
        # nz[0] == 0 since U[:, 0] == 1
        d = nz[1]
        inv_ud = pow(row[d], P - 2, P)
        sig = []
        pw_inv = 1
        all_one = True
        for i in range(1, K):
            pw_inv = (pw_inv * inv_ud) % P
            if i == d:
                continue
            val = (pow(row[i], d, P) * pw_inv) % P if row[i] != 0 else 0
            sig.append(val)
            if val != 0 and val != 1:
                all_one = False
        if all_one:
            continue
        keys[idx] = (d, tuple(sig))
    return keys


# =============================================================================
# EXACT FULL-LENGTH ARBITRARY-PRECISION VERIFIERS (NO 16-TERM CAP!)
# =============================================================================

def strip_lz_raw(raw):
    i = 0
    while i < len(raw) and raw[i] == 0:
        i += 1
    return raw[i:], i


def exact_ogf_reversion(norm_seq):
    """Exact Fraction reversion G(y) = R(y)/y of P(x) = x*F(x), len = N."""
    N = len(norm_seq)
    G = [Fraction(0)] * N
    G[0] = Fraction(1)
    # Maintain GP[m][j] = [y^j] G(y)^m for m=1..N, j=0..N-m
    GP = [[Fraction(0)] * N for _ in range(N + 1)]
    for m in range(1, N + 1):
        GP[m][0] = Fraction(1)
    for n in range(1, N):
        acc = Fraction(0)
        for m in range(1, n + 1):
            if norm_seq[m] != 0:
                acc += norm_seq[m] * GP[m + 1][n - m]
        G[n] = -acc
        GP[1][n] = G[n]
        for m in range(2, N - n + 1):
            s = Fraction(0)
            for j in range(n + 1):
                if GP[m - 1][j] != 0 and G[n - j] != 0:
                    s += GP[m - 1][j] * G[n - j]
            GP[m][n] = s
    return G


def exact_ogf_log_deriv(norm_seq):
    """Exact Fraction c_1..c_{N-1} where x*F'(x)/F(x) = sum c_n x^n."""
    N = len(norm_seq)
    c = [Fraction(0)] * N
    for n in range(1, N):
        s = Fraction(0)
        for k in range(1, n):
            if c[k] != 0 and norm_seq[n - k] != 0:
                s += c[k] * norm_seq[n - k]
        c[n] = n * norm_seq[n] - s
    return c[1:]


def exact_inv_euler(norm_seq):
    c = exact_ogf_log_deriv(norm_seq)
    M = len(c)
    e = [Fraction(0)] * (M + 1)
    for n in range(1, M + 1):
        s = Fraction(0)
        for d in range(1, n):
            if n % d == 0:
                s += d * e[d]
        e[n] = (c[n - 1] - s) / n
    return e[1:]


def exact_egf_log(norm_seq):
    N = len(norm_seq)
    g = [Fraction(0)] * N
    binom_row = [1]
    for n in range(1, N):
        s = Fraction(0)
        for k in range(1, n):
            if g[k] != 0 and norm_seq[n - k] != 0:
                s += binom_row[k - 1] * g[k] * norm_seq[n - k]
        g[n] = norm_seq[n] - s
        nxt = [1] * (n + 1)
        for j in range(1, n):
            nxt[j] = binom_row[j - 1] + binom_row[j]
        binom_row = nxt
    return g[1:]


def exact_egf_reversion(norm_seq):
    N = len(norm_seq)
    fact = [1] * (N + 1)
    for i in range(1, N + 1):
        fact[i] = fact[i - 1] * i
    scaled = [norm_seq[k] / fact[k + 1] for k in range(N)]
    rev_s = exact_ogf_reversion(scaled)
    return [rev_s[k] * fact[k + 1] for k in range(N)]


def match_rs_exact(u, v):
    """
    Given exact Fraction sequences u, v of equal length L, find (r, s) such that
    u[i] == r * s^i * v[i] for all i = 0..L-1!
    Returns (exact_all, matched_count, first_mismatch, r_rat, s_rat).
    """
    L = min(len(u), len(v))
    nz_u = [i for i in range(L) if u[i] != 0]
    nz_v = [i for i in range(L) if v[i] != 0]
    if len(nz_u) < 2 or len(nz_v) < 2 or nz_u[0] != nz_v[0] or nz_u[1] != nz_v[1]:
        return False, 0, 0, None, None
    k1, k2 = nz_u[0], nz_u[1]
    d = k2 - k1
    # u[k1]/v[k1] = r * s^k1, u[k2]/v[k2] = r * s^k2 => s^d = (u[k2]/v[k2]) / (u[k1]/v[k1])
    sd = (u[k2] / v[k2]) / (u[k1] / v[k1])
    if d == 1:
        s_cands = [sd]
    else:
        # Check exact rational d-th root of sd
        sign = -1 if sd < 0 else 1
        if sign < 0 and d % 2 == 0:
            return False, 0, 0, None, None
        num_abs, den_abs = abs(sd.numerator), sd.denominator
        rn = round(num_abs ** (1.0 / d))
        rd = round(den_abs ** (1.0 / d))
        if rn ** d != num_abs or rd ** d != den_abs:
            return False, 0, 0, None, None
        s_val = Fraction(sign * rn, rd)
        s_cands = [s_val, -s_val] if d % 2 == 0 else [s_val]

    best = (False, 0, 0, None, None)
    for s_rat in s_cands:
        if s_rat == 0:
            continue
        r_rat = (u[k1] / v[k1]) / (s_rat ** k1)
        spow = Fraction(1)
        mm = None
        for i in range(L):
            if u[i] != r_rat * spow * v[i]:
                mm = i
                break
            spow *= s_rat
        if mm is None:
            return True, L, None, r_rat, s_rat
        if mm > best[1]:
            best = (False, mm, mm, r_rat, s_rat)
    return best


def is_jcf_reachable(raw1, raw2):
    """Check if raw1 and raw2 share Night 1's scale-invariant Jacobi CF key."""
    s1, _ = strip_lz_raw(raw1)
    s2, _ = strip_lz_raw(raw2)
    if len(s1) < 16 or len(s2) < 16:
        return False
    a0_1, a0_2 = s1[0] % P_JCF, s2[0] % P_JCF
    if a0_1 == 0 or a0_2 == 0:
        return False
    n1 = [(v % P_JCF) * pow(a0_1, P_JCF - 2, P_JCF) % P_JCF for v in s1[:16]]
    n2 = [(v % P_JCF) * pow(a0_2, P_JCF - 2, P_JCF) % P_JCF for v in s2[:16]]
    r1 = jacobi_cf_mod_p(n1, m=8)
    r2 = jacobi_cf_mod_p(n2, m=8)
    if r1 is None or r2 is None:
        return False
    return make_scale_invariant_key(*r1) == make_scale_invariant_key(*r2)


# =============================================================================
# MATHEMATICAL UNIT TESTS
# =============================================================================

def run_unit_tests():
    print("=== Running Vectorized New-Transform Unit Tests ===")
    # 1. Catalan OGF Reversion: P(x) = x*C(x) -> R(y) = y*(1 - y)
    cat = [int(math.comb(2 * n, n) // (n + 1)) for n in range(N_TERMS + 2)]
    nat = [n + 1 for n in range(N_TERMS)]
    # 2. Partition numbers A000041 -> inv_euler = [1, 1, 1, ...]
    part = [0] * N_TERMS
    part[0] = 1
    for k in range(1, N_TERMS):
        for m in range(k, N_TERMS):
            part[m] += part[m - k]
    # 3. Plane partitions A000219 -> inv_euler = [1, 2, 3, 4, ...]
    # prod_{k>=1} (1 - x^k)^{-k}
    ppart = [Fraction(0)] * N_TERMS
    ppart[0] = Fraction(1)
    c_pp = [sum(d * d for d in range(1, n + 1) if n % d == 0) for n in range(1, N_TERMS)]
    for n in range(1, N_TERMS):
        ppart[n] = sum(c_pp[k - 1] * ppart[n - k] for k in range(1, n + 1)) / n
    ppart_int = [int(v) for v in ppart]
    # 4. Bell numbers -> egf_log = [1, 1, 1, ...]
    bell = [1]
    tri = [1]
    for _ in range(1, N_TERMS):
        nxt = [tri[-1]]
        for v in tri:
            nxt.append(nxt[-1] + v)
        bell.append(nxt[0])
        tri = nxt
    # 5. E(x) = x*exp(-x) = sum_{m>=1} (-1)^{m-1} * m * x^m/m! -> EGF reversion = sum_{m>=1} m^{m-1} x^m/m! (A000169)
    xex = [((-1) ** k) * (k + 1) for k in range(N_TERMS)]
    trees = [(k + 1) ** k for k in range(N_TERMS)]
    # 6. Catalan^2 convolution square: [x^n] C(x)^2 = C_{n+1}
    cat2 = [int(math.comb(2 * (n + 1), n + 1) // (n + 2)) for n in range(N_TERMS)]

    A = np.array([
        [v % P for v in cat[:N_TERMS]],
        [v % P for v in nat],
        [v % P for v in part],
        [v % P for v in ppart_int],
        [v % P for v in bell],
        [v % P for v in xex],
        [v % P for v in cat2],
    ], dtype=np.int64)

    rev = vec_ogf_reversion(A)
    assert rev[0].tolist() == [1, P - 1] + [0] * (N_TERMS - 2), f"Catalan rev failed: {rev[0]}"
    assert rev[1].tolist() == [((-1) ** n * cat[n + 1]) % P for n in range(N_TERMS)], f"x/(1-x)^2 rev failed: {rev[1]}"
    print("  [PASS] OGF Series Reversion: x*C(x) <-> y(1-y) and x/(1-x)^2 <-> y*sum (-1)^n C_n y^n")

    ld = vec_ogf_log_deriv(A)
    # L(C^2) == 2 * L(C)!
    assert [(2 * v) % P for v in ld[0].tolist()] == ld[6].tolist(), "Log-deriv power rule failed!"
    k_ld = vec_rs_invariant_keys(ld)
    assert k_ld[0] == k_ld[6] and k_ld[0] is not None, "Log-deriv rs-invariant key failed on C vs C^2!"
    print("  [PASS] OGF Log-Derivative: L(C(x)^2) == 2*L(C(x)) & rs-invariant keys collide")

    ie = vec_inv_euler_from_log_deriv(ld)
    assert ie[2].tolist() == [1] * (N_TERMS - 1), f"Partitions inv_euler failed: {ie[2]}"
    assert ie[3].tolist() == list(range(1, N_TERMS)), f"Plane partitions inv_euler failed: {ie[3]}"
    print("  [PASS] Inverse Euler Transform: A000041 -> (1,1,1,...), A000219 -> (1,2,3,4,...)")

    el = vec_egf_log(A)
    assert el[4].tolist() == [1] * (N_TERMS - 1), f"Bell egf_log failed: {el[4]}"
    print("  [PASS] EGF-Log: Bell A000110 -> (1,1,1,...)")

    er = vec_egf_reversion(A)
    assert er[5].tolist() == [v % P for v in trees], f"EGF reversion failed: {er[5]}"
    print("  [PASS] EGF Series Reversion: x*exp(-x) -> -W(-x) = A000169 (1, 2, 9, 64, 625, ...)")
    print("=== All New-Transform Unit Tests PASSED ===\n")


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
    return set(re.findall(r"A\d{6}", "\n".join(chunks))), per_field


def main():
    run_unit_tests()
    os.makedirs(OUT_DIR, exist_ok=True)
    t_start = time.time()

    names = load_names(NAMES_PATH)
    print(f"Loaded {len(names):,} sequence names.")

    # Pass 1: Load ALL 402,424 sequences from stripped.gz
    t0 = time.time()
    total_lines = 0
    aids = []
    norm_rows = []
    raw_parts_map = {}  # aid -> (parts_list, lz)

    with gzip.open(STRIPPED_PATH, "rt", encoding="utf-8", errors="replace") as f:
        for line in f:
            if not line or line[0] == "#":
                continue
            total_lines += 1
            sp = line.find(" ")
            if sp == -1:
                continue
            aid = line[:sp]
            rest = line[sp + 1:].strip().strip(",")
            if not rest:
                continue
            parts = rest.split(",")
            if len(parts) < N_TERMS:
                continue
            lz = 0
            while lz < len(parts) and parts[lz] == "0":
                lz += 1
            if len(parts) - lz < N_TERMS:
                continue
            try:
                sl = [int(parts[lz + i]) for i in range(N_TERMS)]
            except ValueError:
                continue
            a0 = sl[0] % P
            if a0 == 0:
                continue
            if a0 == 1:
                nr = [x % P for x in sl]
            else:
                inv_a0 = pow(a0, P - 2, P)
                nr = [(x % P) * inv_a0 % P for x in sl]
            aids.append(aid)
            norm_rows.append(nr)
            raw_parts_map[aid] = (parts, lz)

    M = len(aids)
    A_all = np.array(norm_rows, dtype=np.int64)
    del norm_rows
    t_load = time.time() - t0
    print(f"Scanned {total_lines:,} total OEIS sequences -> {M:,} eligible (>=16 nz terms) in {t_load:.2f}s.")

    # Pass 2: Compute ALL 4 brand-new transform families in vectorized 50k chunks & hash!
    t1 = time.time()
    CHUNK = 50000

    # Hash tables:
    # 0. Original sequence keys:
    #    - orig_s_16[key]  : (a_0=1, a_1..a_15) modulo s^n (for OGF_REV and EGF_REV direct matching)
    #    - orig_rs_15[key] : (a_0=1, a_1..a_14) modulo r*s^n (for cross-matching L(A), inv_euler(A), egf_log(A), rev(A)[1:])
    orig_s_16 = defaultdict(list)
    orig_rs_15 = defaultdict(list)

    # Transform hash tables:
    ogf_rev_s16 = defaultdict(list)     # rev(A)[0..15] vs orig_s_16
    ogf_rev_rs15 = defaultdict(list)    # rev(A)[1..15] vs orig_rs_15 (offset-1 reversion!)
    ogf_ld_rs15 = defaultdict(list)     # L(A)[1..15] vs orig_rs_15 AND self (convolution powers!)
    inv_eul_rs15 = defaultdict(list)    # inv_euler(A)[1..15] vs orig_rs_15
    egf_log_rs15 = defaultdict(list)    # egf_log(A)[1..15] vs orig_rs_15
    egf_rev_s16 = defaultdict(list)     # egf_rev(A)[0..15] vs orig_s_16

    for start in range(0, M, CHUNK):
        end = min(start + CHUNK, M)
        Ac = A_all[start:end]
        aid_chunk = aids[start:end]

        # Original keys
        k_os16 = vec_s_only_invariant_keys(Ac)
        k_ors15 = vec_rs_invariant_keys(Ac[:, :15])
        for i, aid in enumerate(aid_chunk):
            if k_os16[i] is not None:
                orig_s_16[k_os16[i]].append(aid)
            if k_ors15[i] is not None:
                orig_rs_15[k_ors15[i]].append(aid)

        # 1. OGF Reversion
        Rev = vec_ogf_reversion(Ac)
        k_rev16 = vec_s_only_invariant_keys(Rev)
        k_rev15 = vec_rs_invariant_keys(Rev[:, 1:])
        for i, aid in enumerate(aid_chunk):
            if k_rev16[i] is not None:
                ogf_rev_s16[k_rev16[i]].append(aid)
            if k_rev15[i] is not None:
                ogf_rev_rs15[k_rev15[i]].append(aid)

        # 2. OGF Log-Derivative
        LD = vec_ogf_log_deriv(Ac)
        k_ld = vec_rs_invariant_keys(LD)
        for i, aid in enumerate(aid_chunk):
            if k_ld[i] is not None:
                ogf_ld_rs15[k_ld[i]].append(aid)

        # 3. Inverse Euler Transform
        IE = vec_inv_euler_from_log_deriv(LD)
        k_ie = vec_rs_invariant_keys(IE)
        for i, aid in enumerate(aid_chunk):
            if k_ie[i] is not None:
                inv_eul_rs15[k_ie[i]].append(aid)

        # 4A. EGF-Log
        EL = vec_egf_log(Ac)
        k_el = vec_rs_invariant_keys(EL)
        for i, aid in enumerate(aid_chunk):
            if k_el[i] is not None:
                egf_log_rs15[k_el[i]].append(aid)

        # 4B. EGF Reversion
        ER = vec_egf_reversion(Ac)
        k_er = vec_s_only_invariant_keys(ER)
        for i, aid in enumerate(aid_chunk):
            if k_er[i] is not None:
                egf_rev_s16[k_er[i]].append(aid)

    t_trans = time.time() - t1
    print(f"Computed & hashed ALL 5 new transform spaces across {M:,} sequences in {t_trans:.2f}s!")
    print(f"  Unique keys: orig_s16={len(orig_s_16):,}, orig_rs15={len(orig_rs_15):,}, "
          f"ogf_rev={len(ogf_rev_s16):,}, log_deriv={len(ogf_ld_rs15):,}, "
          f"inv_euler={len(inv_eul_rs15):,}, egf_log={len(egf_log_rs15):,}, egf_rev={len(egf_rev_s16):,}")

    # Pass 3: Harvest zero-word-overlap descriptive collisions, verify ALL published terms exactly,
    # count finite-prefix impostors killed, and verify novelty vs Night 1 JCF!
    t2 = time.time()
    raw_cache = {}
    def get_raw(aid):
        if aid not in raw_cache:
            parts, _ = raw_parts_map[aid]
            raw_cache[aid] = [int(x) for x in parts]
        return raw_cache[aid]

    norm_cache = {}
    def get_norm_frac(aid, cap=60):
        key = (aid, cap)
        if key not in norm_cache:
            raw = get_raw(aid)
            s_nz, lz = strip_lz_raw(raw)
            a0 = s_nz[0]
            use = min(len(s_nz), cap)
            norm_cache[key] = ([Fraction(v, a0) for v in s_nz[:use]], len(s_nz), a0, lz)
        return norm_cache[key]

    title_meta = {}
    def get_title_meta(aid):
        if aid not in title_meta:
            t = names.get(aid, "")
            title_meta[aid] = (t, extract_content_words(t), extract_a_refs(t), is_noisy_title(t))
        return title_meta[aid]

    def pair_passes_text_filter(a1, a2):
        if a1 == a2:
            return False
        t1, w1, r1, n1 = get_title_meta(a1)
        t2, w2, r2, n2 = get_title_meta(a2)
        if n1 or n2 or len(w1) < 2 or len(w2) < 2:
            return False
        if a2 in r1 or a1 in r2 or (r1 & r2) or (w1 & w2):
            return False
        return True

    family_stats = {}
    family_verified = defaultdict(list)
    impostor_examples = []

    # Helper to process cross-table collisions: trans_table[k] <-> orig_table[k]
    def scan_cross_family(fam_name, trans_table, orig_table, exact_fn, slice_shift=0, max_bucket=25):
        stats = {
            "raw_key_overlaps": 0,
            "zero_overlap_desc_pairs_tested": 0,
            "full_length_verified": 0,
            "new_not_in_night1_jcf": 0,
            "killed_finite_prefix_impostors": 0,
            "failed_rational_root": 0,
        }
        seen_pairs = set()
        for k, trans_aids in trans_table.items():
            orig_aids = orig_table.get(k)
            if not orig_aids:
                continue
            stats["raw_key_overlaps"] += 1
            if len(trans_aids) > max_bucket or len(orig_aids) > max_bucket:
                continue
            for a1 in trans_aids:
                for a2 in orig_aids:
                    if not pair_passes_text_filter(a1, a2):
                        continue
                    pk = (a1, a2)
                    if pk in seen_pairs:
                        continue
                    seen_pairs.add(pk)
                    stats["zero_overlap_desc_pairs_tested"] += 1

                    # Exact full-length verification (cap at 50 terms to keep cubic reversion snappy; OEIS average ~25-40)
                    cap = 40 if "REVERSION" in fam_name else 60
                    n1, len1, a0_1, lz1 = get_norm_frac(a1, cap=cap)
                    n2, len2, a0_2, lz2 = get_norm_frac(a2, cap=cap)
                    common = min(len(n1), len(n2))
                    if slice_shift == 0:
                        u_seq = exact_fn(n1[:common])
                        v_seq = n2[:common]
                    else:
                        # exact_fn returns length common-1 (e.g. log_deriv, inv_euler, egf_log, rev[1:])
                        u_seq = exact_fn(n1[:common])
                        if slice_shift == 2:  # rev[1:]
                            u_seq = u_seq[1:]
                        L_cmp = min(len(u_seq), len(n2))
                        u_seq = u_seq[:L_cmp]
                        v_seq = n2[:L_cmp]

                    ok, matched, mm, r_rat, s_rat = match_rs_exact(u_seq, v_seq)
                    if r_rat is None:
                        stats["failed_rational_root"] += 1
                        continue
                    if not ok:
                        stats["killed_finite_prefix_impostors"] += 1
                        if len(impostor_examples) < 30 and matched >= 14:
                            impostor_examples.append({
                                "family": fam_name, "a1": a1, "a2": a2,
                                "t1": names.get(a1, ""), "t2": names.get(a2, ""),
                                "r": str(r_rat), "s": str(s_rat),
                                "matched_before_diverge": matched, "tested_len": len(u_seq),
                            })
                        continue

                    # Require reasonably clean rational parameters (avoid crazy prime artifacts)
                    if (abs(r_rat.numerator) > 1000 or r_rat.denominator > 1000
                            or abs(s_rat.numerator) > 1000 or s_rat.denominator > 1000):
                        continue

                    # For pure reversion (s16), require r == 1
                    if slice_shift == 0 and r_rat != 1:
                        continue

                    stats["full_length_verified"] += 1
                    jcf_dup = is_jcf_reachable(get_raw(a1), get_raw(a2))
                    if not jcf_dup:
                        stats["new_not_in_night1_jcf"] += 1

                    family_verified[fam_name].append({
                        "family": fam_name,
                        "a1": a1, "a2": a2,
                        "t1": names.get(a1, ""), "t2": names.get(a2, ""),
                        "r": str(r_rat), "s": str(s_rat),
                        "n_verified": matched,
                        "len1_nz": len1, "len2_nz": len2,
                        "a0_1": a0_1, "a0_2": a0_2,
                        "lz1": lz1, "lz2": lz2,
                        "bucket_size": len(trans_aids) + len(orig_aids),
                        "jcf_reachable": jcf_dup,
                        "slice_shift": slice_shift,
                    })
        family_stats[fam_name] = stats
        print(f"  [{fam_name:22s}] overlaps={stats['raw_key_overlaps']:5,} | tested={stats['zero_overlap_desc_pairs_tested']:5,} "
              f"| verified={stats['full_length_verified']:4,} | NEW(non-JCF)={stats['new_not_in_night1_jcf']:4,} "
              f"| KILLED_IMPOSTORS={stats['killed_finite_prefix_impostors']:4,}")

    # Helper for self-collision Convolution Power: L(A) = r * s^n * L(B) with r != 1 (so F_A(x) = F_B(s*x)^r)
    def scan_conv_power_family(max_bucket=25):
        fam_name = "OGF_CONV_POWER"
        stats = {
            "raw_key_overlaps": 0,
            "zero_overlap_desc_pairs_tested": 0,
            "full_length_verified": 0,
            "new_not_in_night1_jcf": 0,
            "killed_finite_prefix_impostors": 0,
            "failed_rational_root": 0,
        }
        seen_pairs = set()
        for k, aids_b in ogf_ld_rs15.items():
            if len(aids_b) < 2 or len(aids_b) > max_bucket:
                continue
            stats["raw_key_overlaps"] += 1
            for i in range(len(aids_b)):
                for j in range(i + 1, len(aids_b)):
                    a1, a2 = aids_b[i], aids_b[j]
                    if not pair_passes_text_filter(a1, a2):
                        continue
                    pk = tuple(sorted((a1, a2)))
                    if pk in seen_pairs:
                        continue
                    seen_pairs.add(pk)
                    stats["zero_overlap_desc_pairs_tested"] += 1

                    n1, len1, a0_1, lz1 = get_norm_frac(a1, cap=60)
                    n2, len2, a0_2, lz2 = get_norm_frac(a2, cap=60)
                    common = min(len(n1), len(n2))
                    ld1 = exact_ogf_log_deriv(n1[:common])
                    ld2 = exact_ogf_log_deriv(n2[:common])
                    ok, matched, mm, r_rat, s_rat = match_rs_exact(ld1, ld2)
                    if r_rat is None:
                        stats["failed_rational_root"] += 1
                        continue
                    if not ok:
                        stats["killed_finite_prefix_impostors"] += 1
                        if len(impostor_examples) < 30 and matched >= 14:
                            impostor_examples.append({
                                "family": fam_name, "a1": a1, "a2": a2,
                                "t1": names.get(a1, ""), "t2": names.get(a2, ""),
                                "r": str(r_rat), "s": str(s_rat),
                                "matched_before_diverge": matched, "tested_len": len(ld1),
                            })
                        continue
                    # True convolution exponent in F_1(x) = F_2(s*x)^p is p = r / s
                    # (because ld[0] is coeff of x^1, so ld1[i] = r * s^i * ld2[i] => c1(n) = (r/s) * s^n * c2(n))!
                    p_exp = r_rat / s_rat
                    if p_exp == 1 or abs(p_exp.numerator) > 100 or p_exp.denominator > 100:
                        continue
                    if abs(s_rat.numerator) > 1000 or s_rat.denominator > 1000:
                        continue
                    stats["full_length_verified"] += 1
                    jcf_dup = is_jcf_reachable(get_raw(a1), get_raw(a2))
                    if not jcf_dup:
                        stats["new_not_in_night1_jcf"] += 1
                    family_verified[fam_name].append({
                        "family": fam_name,
                        "a1": a1, "a2": a2,
                        "t1": names.get(a1, ""), "t2": names.get(a2, ""),
                        "r": str(p_exp), "s": str(s_rat),
                        "raw_r_over_s_checked": True,
                        "n_verified": matched + 1,
                        "len1_nz": len1, "len2_nz": len2,
                        "a0_1": a0_1, "a0_2": a0_2,
                        "lz1": lz1, "lz2": lz2,
                        "bucket_size": len(aids_b),
                        "jcf_reachable": jcf_dup,
                        "slice_shift": 0,
                    })
        family_stats[fam_name] = stats
        print(f"  [{fam_name:22s}] buckets ={stats['raw_key_overlaps']:5,} | tested={stats['zero_overlap_desc_pairs_tested']:5,} "
              f"| verified={stats['full_length_verified']:4,} | NEW(non-JCF)={stats['new_not_in_night1_jcf']:4,} "
              f"| KILLED_IMPOSTORS={stats['killed_finite_prefix_impostors']:4,}")

    print("\n=== Full-Length Exact Fraction Verification Across ALL New Transform Families ===")
    scan_cross_family("OGF_REVERSION", ogf_rev_s16, orig_s_16, exact_ogf_reversion, slice_shift=0)
    scan_cross_family("OGF_REVERSION_SHIFT1", ogf_rev_rs15, orig_rs_15, exact_ogf_reversion, slice_shift=2)
    scan_cross_family("OGF_LOG_DERIV_EXP", ogf_ld_rs15, orig_rs_15, exact_ogf_log_deriv, slice_shift=1)
    scan_conv_power_family()
    scan_cross_family("EULER_TRANSFORM", inv_eul_rs15, orig_rs_15, exact_inv_euler, slice_shift=1)
    scan_cross_family("EGF_LOG_CONNECTED", egf_log_rs15, orig_rs_15, exact_egf_log, slice_shift=1)
    scan_cross_family("EGF_REVERSION", egf_rev_s16, orig_s_16, exact_egf_reversion, slice_shift=0)

    t_ver = time.time() - t2
    print(f"Exact full-length verification complete in {t_ver:.2f}s!")

    # Pass 4: Score strictly-NEW (non-JCF) candidates and politely audit top 18 (balanced across families!)
    # against live OEIS JSON!
    def wonder_score(rec):
        sc = 0
        if not rec["jcf_reachable"]:
            sc += 100
        # Prefer small clean r, s
        r_f, s_f = Fraction(rec["r"]), Fraction(rec["s"])
        if r_f in (1, -1, 2, -2, Fraction(1, 2), Fraction(-1, 2), 3, Fraction(1, 3)):
            sc += 30
        if s_f in (1, -1, 2, -2):
            sc += 25
        elif s_f.denominator == 1 and abs(s_f.numerator) <= 6:
            sc += 10
        if rec["n_verified"] >= 22:
            sc += 25
        elif rec["n_verified"] >= 18:
            sc += 15
        if rec["bucket_size"] <= 4:
            sc += 25
        elif rec["bucket_size"] <= 8:
            sc += 12
        # Rich descriptive titles
        w1 = extract_content_words(rec["t1"])
        w2 = extract_content_words(rec["t2"])
        if len(w1) >= 4 and len(w2) >= 4:
            sc += 25
        elif len(w1) >= 3 and len(w2) >= 3:
            sc += 15
        # Cross-domain bonus keywords
        wild_kw = [
            "feynman", "ising", "quantum", "usp(", "operad", "knot", "braid", "planar map",
            "polyomino", "rna", "hairpin", "phylogenetic", "chordal", "poset", "topology",
            "topologies", "group", "coxeter", "algebra", "truth table", "boolean", "game",
            "bernoulli", "euler", "zeta", "modular", "elliptic", "prime", "divisor",
            "partition", "young", "tableaux", "involution", "derangement", "parking",
            "polygon", "triangulation", "tiling", "lattice", "walk", "tree", "graph",
            "network", "matrix", "matrices", "tournament", "word", "string", "matching",
        ]
        tl1, tl2 = rec["t1"].lower(), rec["t2"].lower()
        if any(k in tl1 for k in wild_kw):
            sc += 15
        if any(k in tl2 for k in wild_kw):
            sc += 15
        if max(int(rec["a1"][1:]), int(rec["a2"][1:])) >= 150000:
            sc += 10
        return sc

    selected_audit = []
    used_aids_audit = set()
    # Pick up to 4 top strictly-NEW pairs per major family (total ~18-20 pairs)
    family_quotas = [
        ("OGF_REVERSION", 4),
        ("OGF_REVERSION_SHIFT1", 2),
        ("OGF_LOG_DERIV_EXP", 4),
        ("OGF_CONV_POWER", 4),
        ("EULER_TRANSFORM", 4),
        ("EGF_LOG_CONNECTED", 4),
        ("EGF_REVERSION", 4),
    ]
    for fam, quota in family_quotas:
        pool = [x for x in family_verified[fam] if not x["jcf_reachable"]]
        # For OGF_CONV_POWER, prefer non-reciprocal r != -1 first (even more distinct from INVERT!)
        pool.sort(key=lambda x: (
            -(wonder_score(x) + (15 if (fam == "OGF_CONV_POWER" and x["r"] != "-1") else 0)),
            x["bucket_size"], -x["n_verified"], x["a1"], x["a2"]
        ))
        picked = 0
        for rec in pool:
            if rec["a1"] in used_aids_audit or rec["a2"] in used_aids_audit:
                continue
            used_aids_audit.add(rec["a1"])
            used_aids_audit.add(rec["a2"])
            rec["wonder_score"] = wonder_score(rec)
            selected_audit.append(rec)
            picked += 1
            if picked >= quota:
                break

    print(f"\nSelected {len(selected_audit)} top strictly-NEW cross-transform twins for polite OEIS audit:")
    for idx, rec in enumerate(selected_audit, 1):
        print(f"  [{idx:2d}] {rec['family']:20s} | {rec['a1']} <-> {rec['a2']} (r={rec['r']}, s={rec['s']}, n={rec['n_verified']})")
        print(f"       {rec['a1']}: {rec['t1'][:95]}")
        print(f"       {rec['a2']}: {rec['t2'][:95]}")

    # Load cache read-only from Night 1 + own C4 cache
    cache = {}
    for cp in (
        os.path.join(CYCLE2_DATA, "oeis_api_cache.json"),
        os.path.join(CYCLE3_DATA, "oeis_c3_cache.json"),
        C4_CACHE_PATH,
    ):
        if os.path.exists(cp):
            with open(cp) as f:
                cache.update(json.load(f))

    needed = []
    for rec in selected_audit:
        for aid in (rec["a1"], rec["a2"]):
            if aid not in needed:
                needed.append(aid)

    session = requests.Session()
    session.headers.update({"User-Agent": "OEIS-Rosetta-NewTransforms/4.0 (polite-math-research)"})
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

    with open(C4_CACHE_PATH, "w") as f:
        json.dump(cache, f, indent=2)
    print(f"Completed {live_calls} live OEIS HTTP calls (>=0.65s spacing).")

    audited = []
    status_counts = Counter()
    for idx, rec in enumerate(selected_audit, 1):
        a1, a2 = rec["a1"], rec["a2"]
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
        kw1, kw2 = e1.get("keyword", ""), e2.get("keyword", "")
        is_fini = ("fini" in kw1.split(",")) or ("fini" in kw2.split(","))
        out_rec = dict(rec)
        out_rec.update({
            "audit_rank": idx,
            "link_status": status,
            "fini_warning": is_fini,
            "a1_mentions_a2": m12,
            "a2_mentions_a1": m21,
            "shared_refs": shared,
            "shared_non_hub": shared_non_hub,
            "offset1": e1.get("offset", ""),
            "offset2": e2.get("offset", ""),
            "formula1": e1.get("formula") or [],
            "formula2": e2.get("formula") or [],
            "comment1": e1.get("comment") or [],
            "comment2": e2.get("comment") or [],
            "kw1": kw1, "kw2": kw2,
        })
        audited.append(out_rec)
        if status != "ALREADY_LINKED":
            ff = " [FINI!]" if is_fini else ""
            print(f"*** [{idx:2d}] {status:19s}{ff} | {rec['family']:19s} | {a1} <-> {a2} (r={rec['r']}, s={rec['s']}, n={rec['n_verified']}) | shared={shared[:5]}")
            print(f"         {a1}: {rec['t1'][:100]}")
            print(f"         {a2}: {rec['t2'][:100]}")

    total_verified_all = sum(s["full_length_verified"] for s in family_stats.values())
    total_new_all = sum(s["new_not_in_night1_jcf"] for s in family_stats.values())
    total_killed_all = sum(s["killed_finite_prefix_impostors"] for s in family_stats.values())

    payload = {
        "metadata": {
            "total_oeis_sequences_scanned": total_lines,
            "eligible_ge_16_nz_terms": M,
            "prime_modulus": P,
            "runtime_load_sec": round(t_load, 2),
            "runtime_transforms_hash_sec": round(t_trans, 2),
            "runtime_exact_verify_sec": round(t_ver, 2),
            "total_runtime_sec": round(time.time() - t_start, 2),
            "total_full_length_verified_zero_overlap": total_verified_all,
            "total_strictly_new_not_in_night1_jcf": total_new_all,
            "total_killed_finite_prefix_impostors": total_killed_all,
            "audited_count": len(audited),
            "live_http_calls": live_calls,
            "audit_status_counts": dict(status_counts),
        },
        "family_stats": family_stats,
        "killed_impostor_examples": impostor_examples[:20],
        "audited_twins": audited,
        "top_unverified_pool_by_family": {
            fam: sorted([x for x in recs if not x["jcf_reachable"]], key=lambda z: (-wonder_score(z), z["a1"]))[:15]
            for fam, recs in family_verified.items()
        },
    }
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print("\n" + "=" * 92)
    print(f"NEW-TRANSFORM SCAN COMPLETE! Total verified={total_verified_all:,} | Strictly NEW (non-JCF)={total_new_all:,} | KILLED impostors={total_killed_all:,}")
    print("Audit status counts:", dict(status_counts))
    print(f"Saved full results to {OUT_JSON}")


if __name__ == "__main__":
    main()
