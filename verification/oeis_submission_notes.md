# Machine-Verified OEIS `FORMULA` and `CROSSREFS` Submission Notes

All sequence identities, index offsets, and sign conventions below are proved for all $n$ in the companion manuscript (with cited external combinatorial and number-theoretic inputs where applicable), checked via symbolic identities and exact term-by-term prefix verification against cached OEIS JSON entries (`data/cycle4/oeis_c4_cache.json`) via `verification/verify_all_theorems.py` and `verification/check_hayes_a005756.py` (with core analytic, algebraic, reversion, and valuation steps additionally kernel-checked across 135 public theorems in Lean 4 under `lean/OEISRosetta/`). All proposed cross-references reflect missing links observed in the December 6, 2026 OEIS catalog snapshot.

---

## Part A: Resolved Open OEIS Conjectures and Hayes (1976)

### 1. `A000587` $\leftrightarrow$ `A007549` (Proves Peter Bala's Feb 24, 2025 Conjecture)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
- **Add to `A007549` (`FORMULA`):**
  ```
  E.g.f. A(x) = Sum_{n>=1} a(n)*x^n/n! is the series reversion of Integral_{0..x} exp(1 - exp(t)) dt = Sum_{n>=1} A000587(n-1)*x^n/n!. (Proof: the species decomposition gives A'(x) = exp(exp(A(x)) - 1) with A(0) = 0, so dx/dA = exp(1 - exp(A)).)
  Proof of Peter Bala's Feb 24 2025 conjecture: setting u = exp(A(x)) - 1 yields A'(x) = exp(u) and du/dx = exp(A(x))*A'(x) = (1 + u)*exp(u), so d/dx = exp(u)*(1 + u)*d/du =: D, whence a(n) = A^(n)(0) = D^(n-1)(exp(u))|_{u=0} for all n >= 1.
  ```
- **Add to `A007549` (`CROSSREFS`):** `Cf. A000587.`
- **Add to `A000587` (`CROSSREFS`):** `Cf. A007549.`

### 2. `A094577` $\leftrightarrow$ `A207864` (Proves Peter Bala's Mar 12, 2012 Dobiński Conjecture)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
- **Add to `A207864` (`FORMULA`):**
  ```
  a(n+1) = Sum_{k=0..n} binomial(n, k) * A094577(k) = (1/e) * Sum_{m>=0} (1 + m + m^2)^n / m! for all n >= 0. (Proof: the chromatic polynomial of the (n+1)-ladder graph L_{n+1} is x*(x-1)*(x^2 - 3*x + 3)^n; applying the stable-partition functional Lambda(f) = (1/e)*Sum_{k>=0} f(k)/k! and shifting k = m + 2 gives (m+2)*(m+1)/(m+2)! = 1/m! and (m+2)^2 - 3*(m+2) + 3 = 1 + m*(m+1), proving Peter Bala's Mar 12 2012 formula and the binomial transform identity with A094577.)
  ```
- **Add to `A207864` (`CROSSREFS`):** `Cf. A094577.`
- **Add to `A094577` (`CROSSREFS`):** `Cf. A207864.`

### 3. `A005558` $\leftrightarrow$ `A145847` (Proves Benjamin Phillabaum's Feb 25, 2011 Bessel Conjecture)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
- **Add to `A005558` (`FORMULA`):**
  ```
  Proof of Benjamin Phillabaum's Feb 25 2011 E.g.f. I_1(2*x)*(I_0(2*x) + I_1(2*x))/x: from Paul D. Hanna's closed form, a(2*k) = (2*k)!*(2*k+1)!/(k!^2*(k+1)!^2) and a(2*k+1) = (2*k+1)!*(2*k+2)!/(k!*(k+1)!^2*(k+2)!), which match the even and odd coefficients of I_1(2*x)*I_0(2*x)/x + I_1(2*x)^2/x for all k >= 0 by Watson's Bessel product formula. (This also equals Peter Bala's Nov 05 2025 product via the Kummer identities Sum_{n>=0} (-1)^n*C(n)*x^n/n! = exp(-2*x)*(I_0(2*x) + I_1(2*x)) and Sum_{n>=0} C(n+1)*x^n/n! = exp(2*x)*I_1(2*x)/x.)
  Binomial transform is A145847.
  ```
- **Add to `A145847` (`FORMULA`):**
  ```
  a(n) = Sum_{k=0..n} binomial(n, k) * A005558(k) for all n >= 0. (Since E.g.f.(A145847) = (exp(x)*I_1(2*x)/x)*(I_0(2*x) + I_1(2*x)) = exp(x)*E.g.f.(A005558).)
  ```
- **Add to `A005558` / `A145847` (`CROSSREFS`):** `Cf. A145847.` / `Cf. A005558.`

### 4. `A069731` $\leftrightarrow$ `A151483` (Proves R. J. Mathar's Jun 14, 2016 Recurrence Conjecture)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
- **Add to `A151483` (`FORMULA`):**
  ```
  a(n) = Sum_{k=0..n} (-1)^k * 6^(n-k) * binomial(n, k) * A069731(k+1) = Sum_{k=0..n} (-1)^k * 6^(n-k) * 2^(k-1) * binomial(n, k) * A000108(k+2) for all n >= 0. (Follows directly from applying (1/(1 - 6*x))*F(-x/(1 - 6*x)) to the shifted g.f. F(x) = Sum_{k>=0} A069731(k+1)*x^k; differentiating the resulting radical g.f. also proves R. J. Mathar's Jun 14 2016 recurrence (n+3)*a(n) - 4*n*a(n-1) - 12*(n-1)*a(n-2) = 0 for all n >= 2.)
  ```
- **Add to `A151483` / `A069731` (`CROSSREFS`):** `Cf. A069731.` / `Cf. A151483.`

### 5. `A005756` $\leftrightarrow$ `A090347` (Closed-Form E.g.f. and All-$n$ E.g.f. Reversion for Hayes 1976)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
*Attribution note:* `A005756` already records `Column 2 of A225171`, and `A225171` records Peter Luschny's (Jan 29, 2016) Bell-transform relation to `A225170` and Andrew Howroyd's (Mar 28, 2025) bivariate E.g.f. `exp(y*W(2*x)) - 1`, from which the unshifted column-2 E.g.f. `W(2*x)^2/2` follows immediately. However, `A005756` itself lists no closed-form generating function and no cross-reference to `A090347` or `A000311`; the shifted Lambert-$W$ identity and all-$n$ reversion equivalence to `A090347` are new.
- **Add to `A005756` (`FORMULA`):**
  ```
  E.g.f. (unshifted, n >= 2): Sum_{n>=2} a(n)*x^n/n! = W(2*x)^2 / 2, where W(u) = (u - 1)/2 - LambertW(-exp((u - 1)/2)/2) = Sum_{n>=1} A000311(n)*u^n/n! satisfies 2*W(u) - exp(W(u)) + 1 = u (column k = 2 of A225171 via Hayes 1976, Theorem 3).
  E.g.f. (shifted, n >= 2): F(x) = Sum_{n>=2} a(n)*x^(n-1)/(n-1)! = 2*W(2*x)/(2 - exp(W(2*x))) = 2*W(2*x)/(1 + 2*x - 2*W(2*x)) = -2*E^{-1}(-2*x), where E(x) = Sum_{n>=2} A090347(n)*x^(n-1)/(n-1)!.
  Equivalently, H(x) = (1/4)*F(x) is the series reversion of (-1/2)*E(-2*x) = Sum_{n>=2} (-2)^(n-2)*A090347(n)*x^(n-1)/(n-1)!.
  ```
- **Add to `A090347` (`FORMULA`):**
  ```
  E.g.f. (shifted, n >= 2): E(x) = Sum_{n>=2} a(n)*x^(n-1)/(n-1)! = exp(y(x)) - 2*y(x) - 1, where y(x) = -x - x^2 - (1/2)*x^3 - ... satisfies y(x) = x*(exp(y(x)) - 2) (via Lagrange inversion on a(n) = (n-2)!*[z^(n-2)](exp(z) - 2)^n).
  Series reversion satisfies E^{-1}(u) = -W(-u)/(2 - exp(W(-u))), whence (-1/2)*E(-2*x) is the series reversion of (1/4)*Sum_{n>=2} A005756(n)*x^(n-1)/(n-1)!.
  ```
- **Add to `A005756` / `A090347` (`CROSSREFS`):** `Cf. A000311, A090347, A225170, A225171.` / `Cf. A000311, A005756.`

---

## Part B: Flagship Zero-Link Proved Cross-Domain Bridges

### 6. `A138541` $\leftrightarrow$ `A145870` ($USp(6)$ Random-Matrix Moments $\leftrightarrow$ Reverse-Complement Involutions)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
- **Add to `A145870` (`FORMULA`):**
  ```
  a(n) = Sum_{k=0..n} (-1)^k * binomial(n, k) * A138541(k) = E[(1 - tr(A^2))^n] for a Haar-random matrix A in USp(6). (Proof: factoring the 3x3 Hankel-Bessel determinant e.g.f. of A138541 at -x times exp(x) gives (exp(x)*I_1(2*x)/x) * (I_1(2*x)^2/x^2 + 2*I_0(2*x)*I_1(2*x)/x^2 - 2*(I_0(2*x)^2 - I_1(2*x)^2)/x), whose bracketed factor has even/odd coefficients C_k*C_{k+1} and C_{k+1}^2 by Watson's Bessel product formula.)
  ```
- **Add to `A145870` / `A138541` (`CROSSREFS`):** `Cf. A138541.` / `Cf. A145870.`

### 7. `A005149` $\leftrightarrow$ `A308836` ($\Gamma_0(2)$ Hauptmodul Reversion $\leftrightarrow$ Ramanujan Signature-4 Nome)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
- **Add to `A308836` (`FORMULA`):**
  ```
  a(n) = Sum_{k=1..n} binomial(n-1, k-1) * 64^(n-k) * A005149(k) for n >= 1. (Proof: setting x = 64*h(q)/(1 + 64*h(q)) with h(q) = eta(2*tau)^24/eta(tau)^24 = q*Product_{k>=1} (1 + q^k)^24 and A = 2*E_2(2*tau) - E_2(tau), Sturm's bound on M_4(Gamma_0(2)) and Ramanujan's differential identities show that T_R = sqrt(A) and T_C = log(q)*sqrt(A) form the canonical Frobenius basis of 3*T - d/dx(16*x*(1-x)*dT/dx) = 0, so q = Sum_{n>=1} a(n)*(x/64)^n is the 64-binomial transform of A005149 = REVERT(A014103).)
  ```
- **Add to `A308836` / `A005149` (`CROSSREFS`):** `Cf. A005149.` / `Cf. A308836.`

### 8. `A045743` $\leftrightarrow$ `A236339` (Noncrossing Graphs with No Triangular Faces $\leftrightarrow$ 2D Algebra Association Types)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
- **Add to `A045743` / `A236339` (`FORMULA`):**
  ```
  1 + Sum_{n>=2} A045743(n)*x^(n-1) = 1 / (1 - Sum_{n>=1} A236339(n)*x^n); i.e., A045743(n) (n >= 2) is the INVERT transform of A236339(n) (n >= 1). (Proof: substituting F = 1/(1 - C) transforms x*F^4 = (1 - F)*(1 - 3*F + F^2) identically into the Au-Bagherzadeh-Bremner / Bremner-Madariaga quartic C^4 - 2*C^2 + C - x = 0.)
  ```
- **Add to `A045743` / `A236339` (`CROSSREFS`):** `Cf. A236339.` / `Cf. A045743.`

### 9. `A151366` $\leftrightarrow$ `A217216` (Six-Step Quarter-Plane Excursions $\leftrightarrow$ Baxter Hopf Algebra Generators)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
*Priority note:* Bostan, Tirrell, Westbury, and Zhang (Eur. J. Comb. 105 (2022), 103554, Theorem 4.4 and Corollary 4.14; arXiv:2110.13753) previously proved the binomial-transform link between `A151366` and `A001181` as well as Mathar's 2017 recurrence; composing this with Giraudo (2012) yields the direct unlinked `(1,2,-1)` bridge to `A217216`.
- **Add to `A151366` (`FORMULA`):**
  ```
  2-binomial transform is A001181(n+1) (shifted Baxter numbers): A001181(n+1) = Sum_{k=0..n} binomial(n, k) * 2^(n-k) * a(k) for all n >= 0 (proved in Bostan, Tirrell, Westbury, and Zhang, Eur. J. Comb. 105 (2022), 103554, Thm. 4.4 & Cor. 4.14, which also settles R. J. Mathar's Jul 21 2017 recurrence; equivalently from Fuchsian ODE conjugacy under z = x/(1 + 2*x), B(z) = (1 + 2*x)*A(x)).
  ```
- **Add to `A217216` (`FORMULA`):**
  ```
  G.f. G(z) = Sum_{n>=0} a(n+1)*z^n satisfies G(z) = B(z)/(1 + z*B(z)), where B(z) = (1/(1 - 2*z))*F_{A151366}(z/(1 - 2*z)) = Sum_{n>=0} A001181(n+1)*z^n (combining Giraudo 2012 with Bostan-Tirrell-Westbury-Zhang 2022).
  ```
- **Add to `A151366` / `A217216` (`CROSSREFS`):** `Cf. A001181, A217216.` / `Cf. A151366.`

### 10. `A007425` $\leftrightarrow$ `A159297` (Piltz Divisor Function $d_3(n)$ $\leftrightarrow$ 3D Positive-Integer Matrices)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
- **Add to `A159297` (`FORMULA`):**
  ```
  a(n) = Sum_{m=1..n} binomial(n - 1, m - 1) * A007425(m) for all n >= 1 (binomial transform of d_3(n) = A007425(n); follows by grouping triples (i, j, k) with i*j*k = m in Joel B. Lewis's formula).
  ```
- **Add to `A159297` / `A007425` (`CROSSREFS`):** `Cf. A007425.` / `Cf. A159297.`

### 11. `A049401` $\leftrightarrow$ `A138349` and `A302188` $\leftrightarrow$ `A138354` ($USp(4)$ Random-Matrix Bridges)
*Link status:* Both pairs completely unlinked (`0` direct links, `0` shared references).
- **Add to `A049401` (`FORMULA`):**
  ```
  a(n) = Sum_{k=0..n} binomial(n, k) * A138349(k) = E[(1 + tr(A))^n] for a Haar-random matrix A in USp(4) (from expanding the 2x2 Weyl-Haar determinant det[I_{i-j}(2*x) - I_{i+j}(2*x)]_{1<=i,j<=2}).
  ```
- **Add to `A302188` (`FORMULA`):**
  ```
  E.g.f.: exp(2*x) * I_0(2*x) * (I_0(2*x) + I_1(2*x)), proving R. J. Mathar's Oct 29 2025 order-4 recurrence (n+1)^2*a(n) - 2*(n+2)*(2*n+1)*a(n-1) + 4*(-4*n^2+9*n+1)*a(n-2) + 8*(2*n+5)*(n-2)*a(n-3) + 48*(n-2)*(n-3)*a(n-4) = 0 for all n >= 4.
  a(n) = Sum_{k=0..n} (-1)^k * 3^(n-k) * binomial(n, k) * A138354(k) = E[(2 - tr(A^4))^n] for a Haar-random matrix A in USp(4).
  ```
- **Add `CROSSREFS`:** `A049401 <-> A138349` and `A302188 <-> A138354`.

### 12. `A037239` $\leftrightarrow$ `A130188` (and Wolfdieter Lang's 2013 Numerator Formula on `A130187`)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
- **Add to `A130188` (`FORMULA`):**
  ```
  a(n) = 2^(n - 3) * A037239(n + 1) = 2^(n + v_2(n + 1)) for all n >= 0. (Proof: r(n) = -2*z(2*n+1) = (2*n+1)!/(2^(2*n)*(n+1)!) = ((2*n+1)!!/odd(n+1)) / 2^(n + v_2(n+1)), where odd(n+1) <= 2*n+1 divides (2*n+1)!!, simultaneously proving A130187(n) = (2*n+1)!!/odd(n+1) = A001147(n+1)/A000265(n+1); on the zeta side, writing 4*m/((2^(2*m)-1)*|B_{2*m}|) = 2^(2*m+1)/T_{2*m-1} in terms of the positive integer tangent number T_{2*m-1} and using von Staudt-Clausen v_2(B_{2*m}) = -1 gives v_2(T_{2*m-1}) = 2*m - 2 - v_2(m) and reduced numerator A037239(m) = 2^(3 + v_2(m)) = 8*2^(v_2(m)) for all m >= 1.)
  ```
- **Add `CROSSREFS`:** `A037239 <-> A130188` (and `A130187`).

### 13. `A045890` $\leftrightarrow$ `A127540` (Catafusenes $\leftrightarrow$ Odd-Length Root Branches in Ordered Trees)
*Link status:* Completely unlinked (`0` direct links, `0` shared references).
- **Add to `A045890` / `A127540` (`FORMULA`):**
  ```
  A045890(n) = Sum_{k=0..n} binomial(n, k) * A127540(k + 1) for all n >= 0 (equivalently A127540(n + 1) = Sum_{k=0..n} (-1)^(n-k) * binomial(n, k) * A045890(k); follows directly from applying F(x/(1 + x))/(1 + x) to F(x) = (1 - x - sqrt(1 - 6*x + 5*x^2))^3 / (8*x^3)).
  ```
- **Add `CROSSREFS`:** `A045890 <-> A127540`.

### 14. Top Non-Affine Zero-Link Bridges Missed by the Depth-8 JCF Key (`A078678`/`A301773`, `A291824`/`A167403`, `A119915`/`A218185`, `A126899`/`A296515`, `A102866`/`A007179`, `A394948`/`A004113`, `A003107`/`A192687`)
- **`A078678` $\leftrightarrow$ `A301773` (`OGF_LOG_DERIV_EXP`):**
  `G.f. of A078678: exp((1/2) * Sum_{n>=1} A301773(n) * x^n / n).` (Verified identically via `x*F'(x)/F(x) = (1/2)*G(x)`.)
- **`A291824` $\leftrightarrow$ `A167403` (`OGF_LOG_DERIV_EXP`):**
  `G.f. of A291824: exp(Sum_{n>=1} A167403(n) * x^n / n).` (Lagrange-Bürmann inversion on `G(x) = x*(1 - G(x)^10)/(1 - G(x))` with `H(u) = log((1 - u^10)/(1 - u))`.)
- **`A119915` $\leftrightarrow$ `A218185` (`OGF_REVERSION`):**
  `P_1(-P_2(-x)) = x`, where `P_1(x) = Sum_{n>=1} A119915(n)*x^n = x*(1-x^2)/(1-2*x-x^2)^2` and `P_2(x) = Sum_{n>=1} A218185(n+1)*x^n`.
- **`A126899` $\leftrightarrow$ `A296515` (`OGF_CONV_POWER`):**
  `G.f. of A126899 is (G.f.(A296515) / x^2)^3 = ((1 + x + x^2)/(1 - x)^2)^3` (exact convolution cube).
- **`A102866` $\leftrightarrow$ `A007179` (`EULER_TRANSFORM`):**
  `G.f. of A102866: Product_{k>=1} (1 - x^k)^(-2 * A007179(k))` (2-colored Euler transform; follows from `Product_{k>=1} (1 + x^k)^(2^k)` and `x/(1-2*x) - x^2/(1-2*x^2) = x*(1-x)/((1-2*x)*(1-2*x^2))`).
- **`A394948` $\leftrightarrow$ `A004113` (`EULER_TRANSFORM`):**
  `G.f. of A394948: Product_{k>=1} (1 - x^k)^(-A004113(k))` (exact Euler transform of `A004113`, since `A004113(1) = 1` and `A004113(n) = 2*A394948(n-1)` for `n >= 2`).
- **`A003107` $\leftrightarrow$ `A192687` (`EULER_TRANSFORM`):**
  `G.f. of A003107: Product_{k>=1} (1 - x^k)^(-A192687(k - 1))` (exact Euler transform, since by Stoll (Fibonacci Quart. 46/47 (2008/2009), 62–67) `A192687(k - 1) = 1` iff `k` is a Fibonacci number `F_i`, `i >= 2`, and `0` otherwise).
