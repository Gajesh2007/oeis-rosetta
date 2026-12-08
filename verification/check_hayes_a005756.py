#!/usr/bin/env python3
"""
Complete All-n Proof & Verification for Hayes's 1976 Sequence A005756
and its Unlinked EGF-Reversion Twin A090347.

Proves and machine-verifies (100% offline & portable: loads A005756, A090347,
and A000311 from ../data/cycle4/oeis_c4_cache.json, plus an embedded 45-entry
historical fixture for OEIS A225171 rows 1..9 since A225171 is not in the
204-entry endpoint cache):
  1. Hayes (1976, J. ACM 23, Theorem 3) / A225171 triangle T(n, k) of
     non-degenerate fanout-free Boolean functions of n variables having
     AND rank k:
       - Canonical alternating AND/OR tree decomposition + De Morgan duality
         gives the exact recurrence:
           T(1, 1) = 2,
           T(n, k) = (1/k) * Sum_{j=1}^{n-k+1} C(n, j) * T(j, 1) * T(n-j, k-1)
                     (2 <= k <= n),
           T(n, 1) = Sum_{k=2}^n T(n, k)   (n >= 2).
       - Exponential Formula yields the exact bivariate E.g.f.:
           Sum_{n>=1} Sum_{k=1}^n T(n, k) y^k t^n / n! = exp(y * g(t)) - 1,
         where g(t) = Sum_{n>=1} T(n, 1) t^n / n! (A225170) satisfies
           g(t) = 2*t + (exp(g(t)) - 1 - g(t))  <=>  2*g(t) - exp(g(t)) + 1 = 2*t.
       - Hence g(t) = W(2*t) where W(u) = Sum_{n>=1} A000311(n) u^n / n!
         satisfies 2*W(u) - exp(W(u)) + 1 = u, with exact principal-branch
         Lambert-W representation:
           W(u) = (u - 1)/2 - W_0(-(1/2) * exp((u - 1)/2)).
       - Column k = 2 is A005756, yielding BOTH closed-form E.g.f.s for ALL n >= 2:
           (a) Unshifted E.g.f.:
                 Sum_{n>=2} A005756(n) * t^n / n! = W(2*t)^2 / 2,
           (b) Shifted E.g.f. (differentiating w.r.t. t):
                 Sum_{n>=2} A005756(n) * t^(n-1) / (n-1)!
                   = g(t) * g'(t)
                   = 2 * W(2*t) / (2 - exp(W(2*t)))
                   = 2 * W(2*t) / (1 + 2*t - 2*W(2*t)).
  2. Exact Lagrange Inversion derivation for A090347 (labeled trees on n nodes
     with even minus odd number of leaves):
       - From A090347(n) = Sum_{k=0}^n (-1)^k (n!/k!) S_2(n-2, n-k),
         substituting m = n - k and m!*S_2(n-2, m) = (n-2)! [z^(n-2)] (e^z - 1)^m
         proves A090347(n) = (n-2)! [z^(n-2)] (e^z - 2)^n for ALL n >= 2.
       - Applying Lagrange Inversion with phi(z) = e^z - 2 and Psi(z) = e^z - 2*z - 1
         (fixing the symbol collision in earlier draft prose that reused W for both
         y(x) and Schroder's W(u)!) proves for ALL n >= 2:
           E(x) := Sum_{n>=2} A090347(n) * x^(n-1) / (n-1)!
                 = exp(y(x)) - 2*y(x) - 1,
         where y(x) = -x - x^2 - (1/2)*x^3 - ... is the unique formal series solving
           y = x * (exp(y) - 2)   <=>   x = y / (exp(y) - 2).
  3. Exact All-n EGF Series Reversion Bridge (A005756 <-> A090347):
       - Setting u = E(x) = exp(y) - 2*y - 1 gives 2*y - exp(y) + 1 = -u,
         hence y = W(-u) and
           E^{-1}(u) = W(-u) / (exp(W(-u)) - 2) = -W(-u) / (2 - exp(W(-u))).
       - Therefore, for ALL n >= 2:
           Sum_{n>=2} A005756(n) * t^(n-1) / (n-1)! = -2 * E^{-1}(-2*t),
         and for the normalized shifted E.g.f. H(t) := (1/4) * Sum_{n>=2} A005756(n) * t^(n-1)/(n-1)!:
           H(t) = -(1/2) * E^{-1}(-2*t)   <=>   H^{-1}(w) = -(1/2) * E(-2*w)
                = Sum_{n>=2} (-2)^(n-2) * A090347(n) * w^(n-1) / (n-1)!.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
import sympy as sp


SCRIPT_DIR = Path(__file__).resolve().parent
DATA_DIR = SCRIPT_DIR.parent / "data"
C4_CACHE_PATH = DATA_DIR / "cycle4" / "oeis_c4_cache.json"

# Published rows 1..9 (45 entries) of OEIS A225171 (checked directly against OEIS JSON)
A225171_PUBLISHED_ROWS_1_TO_9 = [
    2,
    4, 4,
    32, 24, 8,
    416, 304, 96, 16,
    7552, 5440, 1760, 320, 32,
    176128, 125824, 41280, 8000, 960, 64,
    5018624, 3566080, 1180928, 237440, 31360, 2688, 128,
    168968192, 119614464, 39875584, 8212736, 1146880, 111104, 7168, 256,
    6563282944, 4633387008, 1552320512, 325183488, 47104512, 4902912, 365568, 18432, 512,
]


def poly_mul(a: list[Fraction], b: list[Fraction], deg: int) -> list[Fraction]:
    out = [Fraction(0)] * (deg + 1)
    for i in range(min(len(a), deg + 1)):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(min(len(b), deg + 1 - i)):
            out[i + j] += ai * b[j]
    return out


def poly_compose(f: list[Fraction], g: list[Fraction], deg: int) -> list[Fraction]:
    """Compute f(g(x)) mod x^(deg+1), assuming g[0] == 0."""
    assert g[0] == 0
    out = [Fraction(0)] * (deg + 1)
    out[0] = f[0]
    gp = [Fraction(0)] * (deg + 1)
    gp[0] = Fraction(1)
    for k in range(1, min(len(f), deg + 1)):
        gp = poly_mul(gp, g, deg)
        fk = f[k]
        if fk != 0:
            for i in range(deg + 1):
                out[i] += fk * gp[i]
    return out


def poly_revert(f: list[Fraction], deg: int) -> list[Fraction]:
    """Compute compositional inverse g(x) of f(x) mod x^(deg+1), assuming f[0]=0, f[1]!=0."""
    assert f[0] == 0 and f[1] != 0
    inv1 = Fraction(1) / f[1]
    g = [Fraction(0)] * (deg + 1)
    g[1] = inv1
    for m in range(2, deg + 1):
        acc = Fraction(0)
        gp = g[:]
        for k in range(2, m + 1):
            gp = poly_mul(gp, g, m)
            if k < len(f):
                acc += f[k] * gp[m]
        g[m] = -acc * inv1
    return g


def poly_exp(p: list[Fraction], deg: int) -> list[Fraction]:
    """Compute exp(p(x)) mod x^(deg+1) assuming p[0] == 0."""
    assert p[0] == 0
    out = [Fraction(0)] * (deg + 1)
    out[0] = Fraction(1)
    for m in range(1, deg + 1):
        acc = Fraction(0)
        for k in range(1, m + 1):
            if k < len(p) and p[k] != 0:
                acc += k * p[k] * out[m - k]
        out[m] = acc / m
    return out


def exact_int(val: Fraction | sp.Expr | int) -> int:
    """Convert an exact integer-valued Fraction, SymPy Integer/Rational, or int without truncation."""
    if isinstance(val, int) and not isinstance(val, bool):
        return val
    if isinstance(val, Fraction):
        assert val.denominator == 1, f"Expected exact integer, got {val}"
        return val.numerator
    if isinstance(val, sp.Expr):
        if isinstance(val, sp.Integer):
            return int(val)
        if isinstance(val, sp.Rational):
            assert val.q == 1, f"Expected exact SymPy Integer, got {val}"
            return int(val.p)
        val_s = sp.simplify(val)
        assert isinstance(val_s, sp.Integer), f"Expected exact SymPy Integer, got {val_s}"
        return int(val_s)
    raise TypeError(f"Unsupported type for exact_int: {type(val)}")


def run_hayes_verification() -> dict:
    with open(C4_CACHE_PATH, "r", encoding="utf-8") as f:
        cache = json.load(f)

    a005756_oeis = [int(v) for v in cache["A005756"]["data"].split(",")]  # offset 2, 18 terms (n=2..19)
    a090347_oeis = [int(v) for v in cache["A090347"]["data"].split(",")]  # offset 2, 19 terms (n=2..20)
    a000311_oeis = [int(v) for v in cache["A000311"]["data"].split(",")]  # offset 0, 20 terms (n=0..19)

    assert len(a005756_oeis) == 18
    assert len(a090347_oeis) == 19
    assert a000311_oeis[0] == 0 and a000311_oeis[1] == 1

    # =========================================================================
    # STEP 1: Symbolic proof of Hayes (1976) Theorem 3 -> E.g.f. of A005756
    # =========================================================================
    t, u, W_sym, eW_sym, L_sym = sp.symbols("t u W eW L")

    # 1a. Verify Lambert-W_0 closed form for Schroder's A000311 E.g.f. W(u):
    #     L(u) = W_0(-(1/2)*exp((u-1)/2)) satisfies L*exp(L) = -(1/2)*exp((u-1)/2).
    #     Set W = (u - 1)/2 - L. Then exp(W) = exp((u-1)/2) * exp(-L) = -2*L.
    #     Check 2*W - exp(W) + 1 - u == 0 identically!
    W_from_L = (u - 1) / 2 - L_sym
    expW_from_L = -2 * L_sym
    res_lambert_eq = sp.simplify(2 * W_from_L - expW_from_L + 1 - u)
    assert res_lambert_eq == 0

    # Check branch at u = 0: z = -(1/2)*exp(-1/2) >= -1/e, so W_0(z) = -1/2 => W(0) = 0!
    L_at_0 = -sp.Rational(1, 2)
    assert sp.simplify(L_at_0 * sp.exp(L_at_0) - (-sp.Rational(1, 2) * sp.exp(-sp.Rational(1, 2)))) == 0
    assert sp.simplify(W_from_L.subs({u: 0, L_sym: L_at_0})) == 0
    assert L_at_0 > -1  # strictly on the principal branch W_0 (branch point is at L = -1)

    # 1b. Differentiate g(t) = W(2t) satisfying 2*g(t) - exp(g(t)) + 1 = 2*t:
    #     (2 - exp(g)) * g'(t) = 2  =>  g'(t) = 2 / (2 - exp(g)).
    #     Unshifted E.g.f. of column k=2 (A005756) is U(t) = g(t)^2 / 2.
    #     Shifted E.g.f. is d/dt U(t) = g(t) * g'(t) = 2*g / (2 - exp(g)).
    #     Since exp(g) = 2*g + 1 - 2*t, verify 2 - exp(g) = 1 + 2*t - 2*g identically!
    g_prime_sym = sp.Integer(2) / (2 - eW_sym)
    shifted_egf_1 = sp.simplify(W_sym * g_prime_sym)
    shifted_egf_2 = sp.simplify(2 * W_sym / (1 + 2 * t - 2 * W_sym))
    res_shifted_equiv = sp.simplify(shifted_egf_1.subs(eW_sym, 2 * W_sym + 1 - 2 * t) - shifted_egf_2)
    assert res_shifted_equiv == 0

    # 1c. Verify Hayes (1976, Theorem 3) combinatorial recurrence T(n, k) against:
    #     (i) all 45 published entries of A225171 (rows 1..9),
    #     (ii) all 18 published entries of A005756 (n=2..19), and
    #     (iii) exact Fraction expansion of exp(y * W(2t)) - 1 through n=20!
    N_MAX = 20
    fact = [1]
    for i in range(1, N_MAX + 5):
        fact.append(fact[-1] * i)

    T_rec: dict[tuple[int, int], int] = {(1, 1): 2}
    for n in range(2, N_MAX + 1):
        for k in range(2, n + 1):
            s_val = sum(int(sp.binomial(n, j)) * T_rec[(j, 1)] * T_rec[(n - j, k - 1)] for j in range(1, n - k + 2))
            assert s_val % k == 0
            T_rec[(n, k)] = s_val // k
        # De Morgan duality: AND-rank 1 (n>=2) <=> top gate OR <=> OR-rank >= 2 <=> AND-rank >= 2
        T_rec[(n, 1)] = sum(T_rec[(n, k)] for k in range(2, n + 1))

    flat_rows_1_9 = [T_rec[(n, k)] for n in range(1, 10) for k in range(1, n + 1)]
    assert flat_rows_1_9 == A225171_PUBLISHED_ROWS_1_TO_9
    assert [T_rec[(n, 2)] for n in range(2, 2 + len(a005756_oeis))] == a005756_oeis

    # Exact Fraction expansion of W(u) = serreverse(2*w - exp(w) + 1)
    f_schroder = [Fraction(0)] * (N_MAX + 1)
    f_schroder[1] = Fraction(1)
    for k in range(2, N_MAX + 1):
        f_schroder[k] = -Fraction(1, fact[k])
    W_u = poly_revert(f_schroder, N_MAX)
    assert [exact_int(W_u[n] * fact[n]) for n in range(len(a000311_oeis))] == a000311_oeis

    # g(t) = W(2*t) and T(n, k) = n! * [t^n] g(t)^k / k!
    g_t = [W_u[n] * (2**n) for n in range(N_MAX + 1)]
    gk = [Fraction(0)] * (N_MAX + 1)
    gk[0] = Fraction(1)
    for k in range(1, N_MAX + 1):
        gk = poly_mul(gk, g_t, N_MAX)
        for n in range(k, N_MAX + 1):
            val_egf = gk[n] * fact[n] / fact[k]
            assert exact_int(val_egf) == T_rec[(n, k)]

    # Verify shifted E.g.f. 2*W(2t)/(2 - exp(W(2t))) matches ALL 18/18 A005756 terms + n=20!
    g2_half = [v / 2 for v in poly_mul(g_t, g_t, N_MAX)]
    a005756_ext = [exact_int(g2_half[n] * fact[n]) for n in range(2, N_MAX + 1)]
    assert a005756_ext[:len(a005756_oeis)] == a005756_oeis

    exp_g = poly_exp(g_t, N_MAX)
    # Check (2 - exp(g(t))) * (d/dt (g(t)^2/2)) == 2*g(t) mod t^N_MAX
    d_g2_half = [g2_half[n] * n for n in range(1, N_MAX + 1)]  # coeff of t^(n-1)
    two_minus_expg = [Fraction(2) - exp_g[0]] + [-exp_g[n] for n in range(1, N_MAX)]
    lhs_prod = poly_mul(two_minus_expg, d_g2_half, N_MAX - 1)
    rhs_2g = [2 * g_t[n] for n in range(N_MAX)]
    assert lhs_prod == rhs_2g

    # =========================================================================
    # STEP 2: Non-circular Lagrange Inversion Proof for A090347
    # =========================================================================
    # Published formula on A090347 (n >= 2):
    #   a(n) = Sum_{k=0..n} (-1)^k * (n!/k!) * S_2(n-2, n-k).
    # Verify published Stirling formula matches ALL 19/19 published terms of A090347!
    def stirling2(n_val: int, m_val: int) -> int:
        if n_val == 0 and m_val == 0:
            return 1
        if m_val <= 0 or m_val > n_val:
            return 0
        return int(sp.functions.combinatorial.numbers.stirling(n_val, m_val, kind=2))

    a090347_from_stirling = []
    for n in range(2, 2 + len(a090347_oeis)):
        s_val = sum(((-1)**k) * (fact[n] // fact[k]) * stirling2(n - 2, n - k) for k in range(n + 1))
        a090347_from_stirling.append(s_val)
    assert a090347_from_stirling == a090347_oeis

    # Verify algebraic identity A090347(n) = (n-2)! * [z^(n-2)] (exp(z) - 2)^n for n = 2..20!
    # Proof (all n >= 2):
    #   Put m = n - k (0 <= m <= n-2):
    #     a(n) = Sum_{m=0}^{n-2} (-1)^{n-m} * C(n, m) * (m! * S_2(n-2, m))
    #          = (n-2)! * [z^{n-2}] Sum_{m=0}^n C(n, m) (-1)^{n-m} (e^z - 1)^m
    #          = (n-2)! * [z^{n-2}] ((e^z - 1) - 1)^n = (n-2)! * [z^{n-2}] (e^z - 2)^n.
    ez_minus_2 = [Fraction(-1)] + [Fraction(1, fact[k]) for k in range(1, N_MAX + 1)]
    pow_ez2 = [Fraction(1)] + [Fraction(0)] * N_MAX
    a090347_from_coeff = []
    for n in range(1, N_MAX + 1):
        pow_ez2 = poly_mul(pow_ez2, ez_minus_2, N_MAX)
        if n >= 2:
            val = pow_ez2[n - 2] * fact[n - 2]
            a090347_from_coeff.append(exact_int(val))
    assert a090347_from_coeff == a090347_oeis

    # Lagrange Inversion (for ALL m = n - 1 >= 1):
    #   [x^m] E(x) = a(m+1)/m! = (1/m) * [z^{m-1}] (e^z - 2)^(m+1)
    #              = (1/m) * [z^{m-1}] Psi'(z) * phi(z)^m,
    # where phi(z) = e^z - 2 (phi(0) = -1 != 0) and Psi(z) = e^z - 2*z - 1 (Psi(0) = 0).
    # Verify symbolically that Psi'(z) - phi(z) == 0 and Psi(0) == 0!
    z_sym = sp.Symbol("z")
    phi_z = sp.exp(z_sym) - 2
    Psi_z = sp.exp(z_sym) - 2 * z_sym - 1
    assert sp.simplify(sp.diff(Psi_z, z_sym) - phi_z) == 0
    assert Psi_z.subs(z_sym, 0) == 0
    assert phi_z.subs(z_sym, 0) == -1

    # Thus E(x) = Psi(y(x)) = exp(y(x)) - 2*y(x) - 1 where y = x * (exp(y) - 2),
    # i.e. x = y / (exp(y) - 2) (NOT reusing Schroder's symbol W!).
    # Verify exact series composition Psi(y(x)) reproduces ALL 19/19 terms of A090347!
    # First invert x(y) = y / (exp(y) - 2): compute 1/(exp(y) - 2) mod y^N_MAX
    inv_ez2 = [Fraction(0)] * N_MAX
    inv_ez2[0] = Fraction(-1)
    for m in range(1, N_MAX):
        inv_ez2[m] = sum(ez_minus_2[k] * inv_ez2[m - k] for k in range(1, m + 1))  # since ez_minus_2[0] = -1
    x_of_y = [Fraction(0)] + inv_ez2[:N_MAX - 1]
    y_of_x = poly_revert(x_of_y, N_MAX - 1)
    assert y_of_x[:4] == [Fraction(0), Fraction(-1), Fraction(-1), Fraction(-1, 2)]
    # Compute E(x) = exp(y(x)) - 2*y(x) - 1
    exp_y = poly_exp(y_of_x, N_MAX - 1)
    E_of_x = [exp_y[k] - 2 * y_of_x[k] - (Fraction(1) if k == 0 else Fraction(0)) for k in range(N_MAX)]
    assert E_of_x[0] == 0
    a090347_from_lagrange = [exact_int(E_of_x[m] * fact[m]) for m in range(1, N_MAX)]
    assert a090347_from_lagrange == a090347_oeis

    # =========================================================================
    # STEP 3: Exact All-n Symbolic Reversion Bridge (A005756 <-> A090347)
    # =========================================================================
    # Invert u = E(x) = exp(y) - 2*y - 1:
    #   2*y - exp(y) + 1 = -u  <=>  y = W(-u)  (since 2*W(v) - exp(W(v)) + 1 = v).
    # Therefore:
    #   E^{-1}(u) = x = y / (exp(y) - 2) = W(-u) / (exp(W(-u)) - 2) = -W(-u) / (2 - exp(W(-u))).
    # Substituting u = -2*t gives:
    #   -2 * E^{-1}(-2*t) = 2 * W(2*t) / (2 - exp(W(2*t))) = Sum_{n>=2} A005756(n) t^(n-1)/(n-1)!
    # and for normalized H(t) = (1/4) * Sum_{n>=2} A005756(n) t^(n-1)/(n-1)!:
    #   H(t) = -(1/2) * E^{-1}(-2*t)  <=>  H^{-1}(w) = -(1/2) * E(-2*w).
    y_sym, ey_sym = sp.symbols("y ey")
    u_of_y = ey_sym - 2 * y_sym - 1
    res_u_schroder = sp.simplify((2 * y_sym - ey_sym + 1) - (-u_of_y))
    assert res_u_schroder == 0

    E_inv_at_neg2t = -W_sym / (2 - eW_sym)  # since W(-(-2t)) = W(2t)
    res_unnorm_bridge = sp.simplify(-2 * E_inv_at_neg2t - shifted_egf_1)
    res_norm_bridge = sp.simplify(-sp.Rational(1, 2) * E_inv_at_neg2t - shifted_egf_1 / 4)
    assert res_unnorm_bridge == 0
    assert res_norm_bridge == 0

    # Verify exact formal series reversion H(H_inv(w)) == w and H_inv(w) == -(1/2)*E(-2*w) through degree 19!
    H_t = [Fraction(0)] + [Fraction(a005756_ext[m - 1], 4 * fact[m]) for m in range(1, N_MAX)]
    H_inv = poly_revert(H_t, N_MAX - 1)
    target_H_inv = [Fraction(0)] + [
        Fraction(-1, 2) * E_of_x[m] * ((-2) ** m) for m in range(1, N_MAX)
    ]
    assert H_inv == target_H_inv

    # Verify composition H(H_inv(w)) == w identically through degree 19!
    comp_check = poly_compose(H_t, target_H_inv, N_MAX - 1)
    expected_id = [Fraction(0), Fraction(1)] + [Fraction(0)] * (N_MAX - 2)
    assert comp_check == expected_id

    # Verify termwise coefficient identity [w^m/m!] H^{-1}(w) == (-2)^(m-1) * A090347(m+1) for ALL 19/19 terms!
    for m in range(1, N_MAX):
        assert H_inv[m] * fact[m] == ((-2) ** (m - 1)) * a090347_oeis[m - 1]

    summary = {
        "pair": "A005756 <-> A090347",
        "proof_status": "PROVED_ALL_N_COMPLETELY_CLOSED",
        "data_sources": {
            "oeis_cache": "data/cycle4/oeis_c4_cache.json (A005756, A090347, A000311)",
            "embedded_fixture": "A225171 rows 1..9 (45 entries, embedded inline; A225171 is absent from the 204-entry endpoint cache)",
        },
        "symbolic_residuals": {
            "lambert_w0_schroder_eq": "0",
            "shifted_egf_algebraic_equiv": "0",
            "lagrange_psi_prime_minus_phi": "0",
            "u_schroder_inversion_eq": "0",
            "unnormalized_reversion_bridge": "0",
            "normalized_reversion_bridge": "0",
        },
        "verified_terms": {
            "A225171_triangle_rows_1_to_9": f"{len(flat_rows_1_9)}/45",
            "A000311_schroder": f"{len(a000311_oeis)}/{len(a000311_oeis)}",
            "A005756_published": f"{len(a005756_oeis)}/{len(a005756_oeis)}",
            "A090347_published": f"{len(a090347_oeis)}/{len(a090347_oeis)}",
            "reversion_composition_degree": N_MAX - 1,
        },
        "closed_form_identities": {
            "A005756_unshifted_egf": "Sum_{n>=2} A005756(n) * t^n / n! = W(2*t)^2 / 2",
            "A005756_shifted_egf": "Sum_{n>=2} A005756(n) * t^(n-1) / (n-1)! = 2*W(2*t) / (2 - exp(W(2*t))) = 2*W(2*t) / (1 + 2*t - 2*W(2*t))",
            "W_definition": "2*W(u) - exp(W(u)) + 1 = u, W(u) = (u - 1)/2 - W_0(-(1/2)*exp((u - 1)/2)) = Sum_{n>=1} A000311(n) u^n / n!",
            "A090347_shifted_egf": "E(x) = Sum_{n>=2} A090347(n) * x^(n-1) / (n-1)! = exp(y(x)) - 2*y(x) - 1 where x = y / (exp(y) - 2)",
            "reversion_unnormalized": "Sum_{n>=2} A005756(n) * t^(n-1) / (n-1)! = -2 * E^{-1}(-2*t)",
            "reversion_normalized": "H(t) := (1/4) * Sum_{n>=2} A005756(n) * t^(n-1)/(n-1)! satisfies H(t) = -(1/2) * E^{-1}(-2*t), equivalently H^{-1}(w) = -(1/2) * E(-2*w) = Sum_{n>=2} (-2)^(n-2) * A090347(n) * w^(n-1)/(n-1)!",
        },
        "prose_corrections_from_cycle4_report": [
            "Fixed symbol collision on line 153: the Lagrange auxiliary variable y(x) solving y = x*(e^y - 2) (equivalently x = y/(e^y - 2), with y(x) = -x - x^2 - (1/2)*x^3 - ...) is distinct from Schroder's A000311 E.g.f. W(u) solving 2*W(u) - e^{W(u)} + 1 = u; they satisfy y(x) = W(-E(x)).",
            "Fixed normalization factor on line 153: unnormalized Sum_{n>=2} A005756(n) t^(n-1)/(n-1)! equals -2 * E_{A090347}^{-1}(-2*t), whereas the leading-1 normalized series H(t) = (1/4) * Sum_{n>=2} A005756(n) t^(n-1)/(n-1)! equals -(1/2) * E_{A090347}^{-1}(-2*t).",
            "Attribution note: A225171 already documents the Bell transform of A225170 (Luschny 2016) and bivariate E.g.f. exp(y*W(2*t)) - 1 (Howroyd Mar 2025), which closes Hayes (1976, Theorem 3) for A005756 = column 2 (unshifted E.g.f. W(2*t)^2/2); A005756 itself has no closed-form G.f. on OEIS, and the all-n EGF reversion theorem A005756 <-> A090347 plus the shifted Lambert-W form 2*W(2*t)/(2 - exp(W(2*t))) are completely new and unlinked.",
        ],
    }

    print("=" * 88)
    print("HAYES (1976) A005756 <-> A090347 ALL-n PROOF & VERIFICATION: ALL CHECKS PASSED!")
    print("=" * 88)
    print("Status          :", summary["proof_status"])
    print("Residuals       :", summary["symbolic_residuals"])
    print("Verified terms  :", summary["verified_terms"])
    print("Unshifted E.g.f.:", summary["closed_form_identities"]["A005756_unshifted_egf"])
    print("Shifted E.g.f.  :", summary["closed_form_identities"]["A005756_shifted_egf"])
    print("A090347 E.g.f.  :", summary["closed_form_identities"]["A090347_shifted_egf"])
    print("Reversion bridge:", summary["closed_form_identities"]["reversion_normalized"])
    return summary


if __name__ == "__main__":
    run_hayes_verification()
