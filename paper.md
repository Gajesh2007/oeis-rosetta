# An Algebraic Rosetta Stone for the OEIS: Canonical Orbit-Invariant Hashing, Machine-Verified Cross-Domain Bridges, and Finite-Prefix Impostors

**Author:** Gajesh Naik (`gajesh@eigenlabs.org`), Eigen Labs  
**Date:** December 2026  
**MSC 2020:** Primary 11Y55; Secondary 05A15, 05A19, 11A55, 68W30  
**Keywords:** On-Line Encyclopedia of Integer Sequences (OEIS), integer sequences, Jacobi continued fractions, transform-invariant hashing, Lagrange inversion, generating functions, symbolic proof verification, Lean 4 formalization, finite-prefix impostors  
**Companion LaTeX Manuscript:** [`paper.tex`](paper.tex) | **Compiled PDF:** [`paper.pdf`](paper.pdf)

---

## Abstract

Two branches of mathematics often encounter the same underlying generating function disguised by a standard combinatorial transformation—such as a $c$-binomial shift, a $\lambda$-INVERT map, an argument rescaling $x \mapsto sx$, a series reversion, a logarithmic derivative, a convolution power, or a bosonic Euler transform—creating a “dialect barrier” invisible to exact prefix search and single-query sequence tools.
To break the $O(N^2)$ comparison barrier across the entire $402{,}424$-sequence On-Line Encyclopedia of Integer Sequences (OEIS), we develop and execute a two-track canonical orbit-invariant hashing and formal verification pipeline whose hashing phase runs in expected $O(N)$ total time for $N$ records at fixed depth.
In *Track A*, Chebyshev's $O(m^2)$ mixed-moments algorithm modulo $P = 2^{61}-1$ indexes $229{,}865$ depth-$8$ Jacobi continued fraction survivors in $68.40\text{ s}$ via invariants $\mathcal{K}_{\mathrm{prim}}$ and $\mathcal{K}_{\mathrm{scale}}$ that are complete on normalized non-degenerate depth-$8$ prefixes modulo $x^{16}$ over $\mathbb{F}_P$ (with generic scale recovery in $\mathbb{F}_P^\times$ and constant-tail scale recovery up to a square root in $\overline{\mathbb{F}}_P$, paired separately with bounded rational reconstruction $2B^2 < P$).
In *Track B*, a provably signed-$64$-bit overflow-free vectorized NumPy engine modulo $P = 7 \cdot 2^{26} + 1$ scans all $344{,}065$ eligible sequences across five orthogonal non-affine transform families (seven sub-families) in $30.13\text{ s}$ of local compute (capped at $40/60$ terms of `stripped.gz`), yielding $842$ directed family-verified descriptive hits of which $840$ ($99.76\%$) are missed by Track A's operational depth-$8$ J-fraction scale-key test.

Across four rate-limited, disk-cached live OEIS JSON audits totaling $101$ high-distance pairs ($204$ unique entries cached), $81/101$ ($80.2\%$) carry no direct OEIS cross-reference ($56$ completely unlinked in scanned outgoing fields).
Because finite-prefix matching never constitutes proof, our portable Python verification suite checks $51$ curated cross-domain bridge records via symbolic generating-function or recurrence identities (where applicable), exact prefix verification, and cited external theorems—independently rediscovering prior links unreflected in OEIS cross-references (such as Bostan–Tirrell–Westbury–Zhang's $G_2$ and quarter-plane–Baxter binomial relations) while establishing new bridges linking $\operatorname{USp}(6)$ and $\operatorname{USp}(4)$ random-matrix moments to pattern-avoiding involutions and $3$D lattice walks, $\Gamma_0(2)$ modular Hauptmoduln to Ramanujan signature-$4$ Picard–Fuchs equations, QED $1$PI Feynman diagrams to Riccati double-factorial transforms, and six-step quarter-plane excursions to Baxter Hopf algebra generators.
These bridges settle six dated OEIS conjecture targets—Peter Bala's 2025 operator conjecture on [A007549](https://oeis.org/A007549), Bala's 2012 Dobiński conjecture on [A207864](https://oeis.org/A207864), Benjamin Phillabaum's 2011 Bessel conjecture on [A005558](https://oeis.org/A005558), R. J. Mathar's 2016 and 2025 recurrence conjectures on [A151483](https://oeis.org/A151483) and [A302188](https://oeis.org/A302188), and Wolfdieter Lang's 2013 numerator conjecture on [A130187](https://oeis.org/A130187)—and establish a closed all-$n$ Schröder/Lambert-$W$ exponential generating function and reversion theorem linking John P. Hayes's 1976 fanout-free Boolean-function sequence [A005756](https://oeis.org/A005756) to leaf parity in labeled trees [A090347](https://oeis.org/A090347).
To elevate the core arguments beyond computer algebra, a companion Lean 4 formalization (`v4.28.0`/Mathlib) kernel-checks $135$ public theorems formalizing core negative-control, invariance, conjecture-step, and algebraic bridge results across four modules with zero `sorry` and zero custom axioms.
Finally, mandatory negative controls filter $7{,}093$ modular collisions across distinct rejection categories ($120$ primary Track A mismatches on exact checking, $17$ Track A scale parameter-recovery/mismatch exclusions, and $6{,}956$ Track B directed mismatches on exact checking) and expose two deep negative controls matching $100\%$ of all common published OEIS terms: a finite-domain control terminating at $n = 31$ ([A004729](https://oeis.org/A004729) $\leftrightarrow$ [A117998](https://oeis.org/A117998), the $32$ divisors of $2^{32}-1$) and an infinite-domain $54$-term numerical impostor breaking at $k = 54$ ($3^{12}\cdot 2 < 2^{12}\cdot 263$), quantifying why automated mathematical discovery must pair fast orbit hashing with formal all-$n$ proof.

---

## 1. Introduction

### 1.1 The Dialect Barrier in Mathematical Literature

The Online Encyclopedia of Integer Sequences (OEIS) [34] is one of the most comprehensive structured repositories in modern mathematics, cataloging $402{,}424$ integer sequences spanning enumerative combinatorics, number theory, representation theory, mathematical physics, theoretical computer science, and mathematical chemistry.  When two researchers independently encounter the *exact same* sequence of integers, standard prefix search in the OEIS unifies their work immediately.

A far more pervasive barrier arises when two mathematical worlds produce the same underlying generating function disguised by a standard combinatorial transformation [5].  An extra stay-in-place step in a lattice walk applies a $c$-binomial transform to the generating function; passing from connected to arbitrary objects applies an INVERT, exponential, or bosonic Euler transform; switching between an algebraic series and its compositional inverse performs Lagrange inversion; and renormalizing a moment sequence scales the argument by $x \mapsto s x$ or strips leading zeros.  Because every such transform scrambles the numerical prefix completely, and because authors in disparate disciplines—say, compact symplectic random matrices versus pattern-avoiding involutions, $\Gamma_0(2)$ modular forms versus Ramanujan Picard–Fuchs equations, or fanout-free Boolean circuits versus leaf parity in labeled trees—share virtually no vocabulary, neither numerical lookup nor keyword search can bridge this *dialect barrier*.

Checking all $\binom{402{,}424}{2} \approx 8.1 \times 10^{10}$ pairs of OEIS sequences across continuous or multi-parameter transform families is computationally infeasible by brute force.  To break this quadratic barrier, one needs *transform-invariant algebraic fingerprints* computable in linear time per sequence over a finite field $\mathbb{F}_P$, so that any two sequences lying in the same transformation orbit map automatically to the same bucket in an $O(N)$ hash table—regardless of which parameters $(s, c, \lambda, r, p)$ connect them—leaving only small candidate buckets for pairwise enumeration and exact verification.

### 1.2 Relation to Prior Sequence-Identification Tools

Classical computer-algebra and OEIS identification systems operate predominantly in a *single-query* regime.  Sloane's `Superseeker` [42, 43, 5] applies a curated library of fixed discrete transformations (binomial, INVERT, Euler, reversion, differences, and related operators) to a single user-supplied sequence and searches the database for matches.  Complementarily, Salvy and Zimmermann's Maple package `gfun` [38] and Kauers's Mathematica package `Guess` [29] infer candidate rational, algebraic, or holonomic (D-finite) recurrences and differential equations from the initial terms of an individual input sequence.

These tools are indispensable for analyzing a single target sequence, and automated guessing directly complements downstream formal verification.  However, single-query lookup cannot discover unlinked equivalences across the entire $402{,}424$-sequence catalog simultaneously, nor can a fixed discrete transform battery exhaust multi-parameter rational orbits such as arbitrary $(s, c, \lambda) \in \mathbb{Q}^\times \times \mathbb{Q}^2$ affine J-fraction shifts or rational convolution powers $F_A(x) = F_B(sx)^p$ ($p \in \mathbb{Q} \setminus \{1\}$).  Our canonical orbit-invariant hashing solves the orthogonal *all-pairs catalog discovery* problem: rather than applying a grid of candidate transforms to one query at a time, we project every OEIS entry once onto finite-field algebraic invariants that are constant across transformation orbits, collapsing $\approx 8.1 \times 10^{10}$ potential pairs into an $O(N)$ hashing pass followed by targeted bucket verification in under two minutes of single-machine CPU time.

### 1.3 Architecture and Summary of Contributions

In this paper we design, analyze, and execute a two-track, dialect-blind mathematical discovery and formal verification pipeline across the complete $402{,}424$-sequence OEIS catalog (snapshot of December 6, 2026), summarized visually in Figure 1.  Our investigation proceeds through three experimental stages—an initial affine/scale catalog scan (Stage I), a high-distance cross-domain harvest (Stage II), and an automated all-$n$ symbolic prover combined with a Wave 2 harvest, five-family non-affine expansion, and Lean 4 formalization (Stage III)—and yields six main contributions:

![Figure 1](figures/fig1_pipeline_funnel.png)

*Figure 1.* Overview of the two-track OEIS Rosetta Stone discovery and verification pipeline across all $402{,}424$ cataloged sequences.  *Track A* (left) indexes $229{,}865$ depth-$8$ Jacobi continued fraction survivors modulo $P = 2^{61} - 1$ in $68.40\text{ s}$, invariant under leading-zero shifts, scalar scaling, $x \mapsto sx$, $c$-binomial, and $\lambda$-INVERT transforms (checked up to $120$ terms of `stripped.gz`).  *Track B* (right) vectorizes five orthogonal non-affine transform families (seven sub-families) across all $344{,}065$ eligible sequences modulo $P = 7 \cdot 2^{26} + 1$ in $30.13\text{ s}$ local compute (checked up to $40/60$ terms of `stripped.gz`), yielding $842$ directed family-verified hits of which $840$ ($99.76\%$) are missed by Track A's operational depth-$8$ J-fraction scale key.  Exact arbitrary-precision checking and all-$n$ proof filter $7{,}093$ modular collisions across distinct rejection categories ($120$ Track A primary mismatches on exact checking, $17$ Track A scale parameter-recovery/mismatch exclusions, and $6{,}956$ Track B directed mismatches on exact checking) plus $2$ deep negative controls passing all common published terms (a finite-domain control terminating at $n = 31$ and an infinite-domain $54$-term numerical impostor breaking at $k = 54$).

1. **Finite-Field Affine and Scale-Normalized J-Fraction Invariants (Track A, Section 2).**
  Using Chebyshev's $O(m^2)$ mixed-moments algorithm [24] over $\mathbb{F}_P$ ($P = 2^{61} - 1$, depth $m = 8$), we index all $402{,}424$ OEIS sequences in $68.40\text{ s}$ of pure Python via exact Jacobi continued fraction parameters $(\alpha_0, \dots, \alpha_7;\, \beta_1, \dots, \beta_7)$ [22].  We prove (Theorem 2.3) that on normalized non-degenerate depth-$m$ prefixes modulo $x^{2m}$ over $\mathbb{F}_P$, the primary key $\mathcal{K}_{\mathrm{prim}}$ is a complete invariant under $(1, c, \lambda)$ transforms and the scale-normalized key $\mathcal{K}_{\mathrm{scale}}$ is a complete invariant under $(s, c, \lambda)$ transforms (uniquely recovering $s \in \mathbb{F}_P^\times$ in the generic non-constant-tail case, and up to a square root $s \in \overline{\mathbb{F}}_P^\times$ in the constant-tail case), while rational series of Hankel-rank bound $D \le 7$ terminate automatically with $\beta_k = 0$ (Proposition 2.4).  Of $344{,}065$ sequences with at least $16$ nonzero-stripped terms, $114{,}200$ terminate early and $229{,}865$ survive to depth $8$, forming $1{,}089$ non-trivial transformed primary equivalence classes ($3{,}313$ sequences) plus $835$ additional multi-primary-key scale groups.  Bounded Euclidean rational reconstruction ($2B^2 < P$) [48] and exact arbitrary-precision verification over `stripped.gz` (capped at $120$ terms in the bulk sweep) retain $1{,}955$ primary zero-title-overlap pairs ($582$ with two non-formula descriptive titles) and $199$ of $216$ descriptive scale-invariant pairs.

2. **Overflow-Free Vectorized Non-Affine Discovery (Track B, Section 3).**
  To reach generating-function bridges outside affine J-fractions—and to include the $114{,}200$ early-terminating sequences—we formulate and vectorize five orthogonal non-affine transform families (seven sub-families) in NumPy over the NTT-safe prime $P = 469{,}762{,}049 = 7 \cdot 2^{26} + 1$: OGF series reversion (and offset-$1$ reversion), OGF logarithmic derivatives (exponential-logarithmic bridges and non-trivial rational convolution powers $F_A(x) = F_B(sx)^p$ with $p \neq 1$), inverse Euler transforms via Möbius inversion, EGF connected-component logarithms, and EGF series reversions [23].  We prove (Proposition 3.1) that $16(P-1)^2 \approx 3.53 \times 10^{18} < 2^{63} - 1$ guarantees zero signed $64$-bit overflow across all degree-$16$ convolutions.  Across all $344{,}065$ eligible sequences (historical run: $1.57\text{ s}$ load, $9.14\text{ s}$ vectorized hashing, $19.42\text{ s}$ exact arbitrary-precision checking capped at $40/60$ terms of `stripped.gz`), this yields $842$ directed family-verified zero-overlap descriptive hits—of which $840$ ($99.76\%$) are missed by Track A's operational depth-$8$ J-fraction scale-key test.

3. **Polite Live OEIS Audits and Verified Cross-Domain Bridges (Sections 4, 5, and 7).**
  Across four rate-limited, disk-cached live audits totaling $101$ high-distance pairs ($75$ from three disjoint Track A waves and $26$ stratified across Track B; $204$ unique OEIS entries cached), $81$ pairs ($80.2\%$) carry no direct OEIS cross-reference—$56$ completely unlinked (zero direct links and zero common outgoing A-number mentions in scanned fields) and $25$ directly unlinked—while $20$ already-linked pairs serve as positive controls (including independent rediscovery of Defant's 2019 conjecture [A151347](https://oeis.org/A151347) $\leftrightarrow$ [A307786](https://oeis.org/A307786) [18], proved by Sankar [39]).  Our portable verification suite checks $51$ curated cross-domain bridge records via symbolic generating-function or recurrence identities (where applicable), exact prefix verification against cached OEIS entries, and cited external enumerative or number-theoretic theorems ($10$ Stage I pairs, $17/18$ resolved Stage II pairs, $14$ Wave 2 pairs, and $10$ Track B pairs).  Several rediscovered unlinked pairs match previously proved relations in the literature—notably Bostan, Tirrell, Westbury, and Zhang [10] for the $G_2$–enhanced-partition ([A059710](https://oeis.org/A059710) $\leftrightarrow$ [A108307](https://oeis.org/A108307)) and quarter-plane–Baxter ([A151366](https://oeis.org/A151366) $\leftrightarrow$ [A001181](https://oeis.org/A001181)) binomial bridges, and Bouvel, Guerrini, Rechnitzer, and Rinaldi [13] for [A151363](https://oeis.org/A151363) $\leftrightarrow$ [A281784](https://oeis.org/A281784)—while others compose known factors into new unlinked bridges (such as linking six-step quarter-plane excursions [8] to Giraudo's Baxter Hopf generators [A217216](https://oeis.org/A217216) [25]) or expose genuinely new connections across $\operatorname{USp}(6)$ and $\operatorname{USp}(4)$ random matrices, $\Gamma_0(2)$ modular Hauptmoduln, QED $1$PI Feynman diagrams, and $2$D algebra association types.

4. **Settlement of Six Open OEIS Conjectures and Hayes's 1976 Sequence (Sections 6 and 7).**
  Several unlinked twins supply the exact structural equation needed to settle conjectures recorded in the OEIS database itself.  We present self-contained, non-circular all-$n$ proofs of six dated OEIS conjecture targets: Peter Bala's February 2025 differential-operator conjecture on [A007549](https://oeis.org/A007549) (via its unlinked EGF reversion to the Rao–Uppuluri–Carpenter numbers [A000587](https://oeis.org/A000587) [37]), Peter Bala's March 2012 Dobiński conjecture on ladder-graph colorings [A207864](https://oeis.org/A207864) (via its unlinked binomial bridge to central Peirce numbers [A094577](https://oeis.org/A094577) [35]), Benjamin Phillabaum's February 2011 conjectured Bessel EGF on first-octant walks [A005558](https://oeis.org/A005558) [27] (via its unlinked binomial twin [A145847](https://oeis.org/A145847) [21], clarifying its Kummer equivalence to Bala's November 2025 expression), R. J. Mathar's June 2016 recurrence conjecture on [A151483](https://oeis.org/A151483), and two corollaries in Section 7 (Mathar's October 2025 order-$4$ recurrence on [A302188](https://oeis.org/A302188) and Wolfdieter Lang's January 2013 numerator formula on [A130187](https://oeis.org/A130187)).  In addition, the completely unlinked EGF reversion [A005756](https://oeis.org/A005756) $\leftrightarrow$ [A090347](https://oeis.org/A090347) yields a closed all-$n$ theorem connecting John P. Hayes's 1976 fanout-free Boolean-function sequence [A005756](https://oeis.org/A005756) [28] (which notes column $2$ of [A225171](https://oeis.org/A225171) but lists no generating function or link to [A090347](https://oeis.org/A090347) or [A000311](https://oeis.org/A000311)) to leaf parity in labeled trees ([A090347](https://oeis.org/A090347)) via a shifted Lambert-$W$ / Schröder EGF.

5. **Mandatory Negative Controls and Finite-Prefix Impostors (Section 4).**
  Exact arbitrary-precision screening filtered $7{,}093$ modular collisions across distinct rejection categories ($120$ Track A primary mismatches on exact checking, $17$ Track A scale parameter-recovery/mismatch exclusions, and $6{,}956$ Track B directed family-record mismatches on exact checking; $7{,}076$ exact-checking mismatches across primary Track A and Track B).  Most instructively, all-$n$ auditing exposed two deep negative controls that agree across $100\%$ of all common published OEIS terms: a *finite-domain negative control* [A004729](https://oeis.org/A004729) $\leftrightarrow$ [A117998](https://oeis.org/A117998) ($23/23$ common published terms and all $32$ defined indices $0 \le n \le 31$, rejecting an infinite-domain identification because [A004729](https://oeis.org/A004729) terminates with keyword `fini` as the $32$ divisors of $2^{32} - 1$ while $\mathrm{A117998}(32) = 2^{32}(2^{32}+1)$ continues infinitely), and an *infinite-domain numerical impostor* [A137489](https://oeis.org/A137489) $\leftrightarrow$ [A379542](https://oeis.org/A379542) ($34/34$ published terms and $54$ consecutive terms exact, before $3^{12} \cdot 2 = 1{,}062{,}882$ overtakes $2^{12} \cdot 263 = 1{,}077{,}248$ at index $k = 54$).  Symbolic auditing also caught an indexing bug in our first pass of `OGF_CONV_POWER` ($r \neq 1$ versus $p = r/s \neq 1$), illustrating why automated discovery must be paired with formal proof.

6. **Kernel-Checked Formalization in Lean 4 (Section 8).**
  To elevate the core algebraic, number-theoretic, and analytic steps beyond computer-algebra scripts, we formalize the array-level J-fraction invariance and positive rational convolution-power identities, both deep negative controls, the formalized analytic, summability, Bessel, and recurrence steps of the four Section 6 conjecture proofs plus the Hermite–Lang valuation bridge, and the conditional residual-equivalence, uniqueness, and Hayes reversion theorems for the flagship algebraic and non-affine bridges inside the Lean 4 proof assistant (`v4.28.0` with Mathlib [17]), building cleanly ($135$ public theorems) with zero `sorry`, zero custom axioms, and explicit documentation of the boundary between kernel-checked theorems and external combinatorial enumerations.

### 1.4 Organization of the Paper

The remainder of the paper is organized as follows.  Section 2 establishes the algebra, Chebyshev algorithm, finite-field invariance theorems, and full-catalog scan statistics of the Track A Jacobi continued fraction hash.  Section 3 develops the overflow-free vectorized Track B non-affine transform engine across five orthogonal families and documents its performance and orthogonality statistics.  Section 4 details our four-stage verification, lexical distance scoring, and polite live OEIS auditing protocols, followed by an explicit anatomical study of five classes of caught finite-prefix impostors and negative controls.  Section 5 presents the complete Stage I–II formal proof ledgers together with full proofs and priority attributions for six flagship cross-field bridges.  Section 6 proves the open OEIS formula and recurrence conjectures together with the Hayes–labeled-tree EGF reversion theorem.  Section 7 surveys our cross-domain atlas of proved Wave 2 and non-affine bridges and synthesizes recurring structural corridors.  Section 8 presents the kernel-checked Lean 4 formalization and its exact fidelity boundary.  Finally, Section 9 discusses implications for automated mathematical discovery, limitations of finite-prefix empirical matching, and directions for future holonomic and formal-proof tooling.

## 2. Jacobi Continued Fraction Invariants over $\mathbb{F}_P$

To match integer sequences across affine-type generating-function transformations without knowing the transformation parameters in advance, we map each eligible OEIS sequence to a canonical fingerprint derived from its Jacobi continued fraction (J-fraction) over a prime field $\mathbb{F}_P$.  This section states and proves the algebraic foundations of the J-fraction hash, establishes the exact correctness and $O(m^2)$ complexity of Chebyshev's mixed-moments algorithm over $\mathbb{F}_P$, explains its structural rejection of low-order linear recurrences, and reports the full-catalog scan across all $402{,}424$ OEIS sequences.

### 2.1 Normalization and Formal J-Fractions

Let $(u_n)_{n \ge 0}$ be a sequence of integers from the OEIS catalog.  Because many combinatorially identical sequences differ by a shift of index (leading zeros) or by an overall constant factor (such as counting labeled versus symmetry-reduced objects), we first strip any maximal prefix of leading zeros to obtain $(v_n)_{n \ge 0}$ with $v_0 \neq 0$.  Fix the Mersenne prime

$$
P \;=\; 2^{61} - 1 \;=\; 2{,}305{,}843{,}009{,}213{,}693{,}951, \tag{2.1}
$$

which fits in a signed $64$-bit word and is large enough that accidental modular collisions across $O(10^5)$ sequences are negligible.  Provided that $v_0 \not\equiv 0 \pmod{P}$ (a condition violated by $0$ of the $402{,}424$ OEIS entries), we pass to the normalized sequence

$$
a_n \;\equiv\; v_0^{-1} v_n \pmod{P} \qquad (n \ge 0),
$$

so that $a_0 = 1$, and form its ordinary generating function $F(x) = \sum_{n=0}^{\infty} a_n x^n \in \mathbb{F}_P[[x]]$.

> **Definition 2.1** **(Jacobi continued fraction of depth $m$)**.
>
> Let $F(x) = \sum_{n=0}^{\infty} a_n x^n \in \mathbb{F}_P[[x]]$ with $a_0 = 1$, and let $m \ge 1$.  We say that $F$ admits a *non-degenerate J-fraction of depth $m$* over $\mathbb{F}_P$ if there exist $\alpha_0, \dots, \alpha_{m-1} \in \mathbb{F}_P$ and nonzero $\beta_1, \dots, \beta_{m-1} \in \mathbb{F}_P^\times$ such that
>
> $$
> F(x) \;\equiv\; \cfrac{1}{1 - \alpha_0 x - \cfrac{\beta_1 x^2}{1 - \alpha_1 x - \cfrac{\beta_2 x^2}{\ddots \,-\, \cfrac{\beta_{m-1} x^2}{1 - \alpha_{m-1} x}}}} \pmod{x^{2m}}.
> $$

As shown by Flajolet [22], the parameters $(\alpha_k)$ and $(\beta_k)$ encode weighted Motzkin-path step weights and equivalently the three-term recurrence of the formal orthogonal polynomials associated with the moment sequence $(a_n)$.  In our full-catalog scan we set $m = 8$, which consumes exactly $2m = 16$ nonzero-stripped terms $(a_0, a_1, \dots, a_{15})$ and produces $2m - 1 = 15$ parameters $(\alpha_0, \dots, \alpha_7;\, \beta_1, \dots, \beta_7)$.

### 2.2 Chebyshev's Mixed-Moments Algorithm over $\mathbb{F}_P$

Direct power-series inversion of (2.2) requires repeated polynomial division, whereas Chebyshev's classical mixed-moments algorithm [24] extracts $(\alpha_0, \dots, \alpha_{m-1};\, \beta_1, \dots, \beta_{m-1})$ in $O(m^2)$ field operations without constructing the orthogonal polynomials explicitly.  Because we work over the finite field $\mathbb{F}_P$ rather than $\mathbb{R}$, positivity of an inner product is unavailable; we therefore verify the algorithm purely algebraically via Hankel determinants.

> **Proposition 2.2** **(Chebyshev mixed-moments algorithm over $\mathbb{F}_P$)**.
>
> Let $F(x) = \sum_{n=0}^{\infty} a_n x^n \in \mathbb{F}_P[[x]]$ with $a_0 = 1$, and define the Hankel determinants $\Delta_k := \det(a_{i+j})_{0 \le i,j \le k} \in \mathbb{F}_P$ (with $\Delta_{-1} := 1$).  Then $F$ admits a non-degenerate J-fraction (2.2) of depth $m$ over $\mathbb{F}_P$ if and only if $\Delta_k \neq 0$ for all $0 \le k \le m - 1$.  When this holds, the parameters $(\alpha_0, \dots, \alpha_{m-1};\, \beta_1, \dots, \beta_{m-1})$ are unique and are computed by initializing $\sigma_{0,\ell} = a_\ell$ ($0 \le \ell \le 2m-1$), $h_0 = 1$, $\alpha_0 = a_1$, $r_0 = a_1$, and iterating for $k = 1, \dots, m - 1$:
>
> $$
> \begin{aligned}
> \sigma_{k,\ell} &= \sigma_{k-1,\ell+1} - \alpha_{k-1}\sigma_{k-1,\ell} - \beta_{k-1}\sigma_{k-2,\ell}
>     \qquad (k \le \ell \le 2m - 1 - k),  \\
> h_k &= \sigma_{k,k}, \qquad \beta_k = h_k h_{k-1}^{-1},  \\
> r_k &= \sigma_{k,k+1} h_k^{-1}, \qquad \alpha_k = r_k - r_{k-1},
> \end{aligned}
> $$
>
> with the convention $\beta_0 = 0$ (so the third term in (2.3) is absent when $k = 1$).  The algorithm executes $m(m-1)$ inner-loop iterations and $m-1$ field inversions.

*Proof.* Define the $\mathbb{F}_P$-linear moment functional $\mathcal{L} \colon \mathbb{F}_P[t] \to \mathbb{F}_P$ by $\mathcal{L}(t^n) = a_n$.  For each $0 \le k \le m$, a monic polynomial $P_k(t) = t^k + \sum_{i=0}^{k-1} c_{k,i} t^i$ satisfies the orthogonality conditions $\mathcal{L}(P_k(t)\, t^j) = 0$ ($0 \le j < k$) if and only if $(c_{k,0}, \dots, c_{k,k-1})$ solves the $k \times k$ linear system with Hankel matrix $H_{k-1} = (a_{i+j})_{0 \le i,j \le k-1}$.  Assuming $\Delta_0, \dots, \Delta_{m-1}$ are all nonzero in $\mathbb{F}_P$, each $P_k$ ($0 \le k \le m$) exists uniquely, and cofactor expansion of $\Delta_k$ yields

$$
h_k \;:=\; \mathcal{L}(P_k(t)\, t^k) \;=\; \mathcal{L}(P_k(t)^2) \;=\; \frac{\Delta_k}{\Delta_{k-1}} \;\neq\; 0 \qquad (0 \le k \le m-1).
$$

Since $\{P_0, \dots, P_k\}$ is a basis of polynomials of degree at most $k$ and $\mathcal{L}(P_j P_\ell) = h_j \delta_{j\ell}$ for $0 \le j, \ell \le m-1$ (as well as $\mathcal{L}(P_m P_j) = 0$ for $j < m$), expanding the degree-$\le k$ polynomial $t P_k(t) - P_{k+1}(t)$ in the basis $\{P_0, \dots, P_k\}$ for $0 \le k \le m-1$ gives the three-term recurrence

$$
P_{k+1}(t) \;=\; (t - \alpha_k) P_k(t) - \beta_k P_{k-1}(t), \tag{2.6}
$$

where $P_{-1} \equiv 0$, $\beta_0 = 0$, and testing (2.6) against $P_{k-1}$ for $k \ge 1$ gives

$$
\beta_k h_{k-1} \;=\; \mathcal{L}\bigl(t P_k(t)\, P_{k-1}(t)\bigr) \;=\; \mathcal{L}\bigl(P_k(t)\, t P_{k-1}(t)\bigr) \;=\; \mathcal{L}(P_k(t)^2) \;=\; h_k,
$$

whence $\beta_k = h_k h_{k-1}^{-1} \in \mathbb{F}_P^\times$.

Now set $\sigma_{k,\ell} := \mathcal{L}(P_k(t)\, t^\ell)$ for $0 \le k \le m - 1$ and $k \le \ell \le 2m - 1 - k$.  Then $\sigma_{0,\ell} = a_\ell$ and $\sigma_{k,k} = \mathcal{L}(P_k(t)\, t^k) = h_k$.  Multiplying (2.6) (with index $k-1$) by $t^\ell$ and applying $\mathcal{L}$ produces (2.3) immediately.  Writing $P_k(t) = t^k - s_k t^{k-1} + O(t^{k-2})$ with $s_0 = 0$, comparing coefficients of $t^k$ in (2.6) gives $s_{k+1} = s_k + \alpha_k$.  Since $t^{k+1} - P_{k+1}(t) - s_{k+1} P_k(t)$ has degree at most $k - 1$, it is $\mathcal{L}$-orthogonal to $P_k(t)$, so

$$
\sigma_{k,k+1} \;=\; \mathcal{L}(P_k(t)\, t^{k+1}) \;=\; s_{k+1} \mathcal{L}(P_k(t)^2) \;=\; s_{k+1} h_k.
$$

Thus $r_k := \sigma_{k,k+1} h_k^{-1} = s_{k+1}$ for $0 \le k \le m - 1$, yielding $r_0 = s_1 = \alpha_0 = a_1$ and $\alpha_k = s_{k+1} - s_k = r_k - r_{k-1}$ for $1 \le k \le m - 1$, which establishes (2.4)–(2.5).

To connect (2.6) to the J-fraction (2.2), define the formal Stieltjes series $R_k(x) := \mathcal{L}\bigl(P_k(t)/(1 - xt)\bigr) = \sum_{\ell \ge k} \sigma_{k,\ell} x^\ell \in \mathbb{F}_P[[x]]$ for $0 \le k \le m$, so $R_0(x) = F(x)$ and $R_k(x) = h_k x^k + O(x^{k+1})$ for $k < m$, while $R_m(x) = O(x^m)$.  Using $\frac{xt}{1-xt} = \frac{1}{1-xt} - 1$, applying $\mathcal{L}\bigl(\frac{x}{1-xt} \cdot (\cdot)\bigr)$ to (2.6), and recalling $\mathcal{L}(P_0) = 1$ while $\mathcal{L}(P_k) = 0$ for $k \ge 1$ yields

$$
\begin{aligned}
(1 - \alpha_0 x) R_0(x) - x R_1(x) &= 1,  \\
(1 - \alpha_k x) R_k(x) - x R_{k+1}(x) &= \beta_k x R_{k-1}(x) \qquad (1 \le k \le m - 1).
\end{aligned}
$$

Setting $T_0(x) := R_0(x) = F(x)$ and $T_k(x) := R_k(x) / (\beta_k x R_{k-1}(x)) \in 1 + x\mathbb{F}_P[[x]]$ for $1 \le k \le m - 1$, and dividing the $k$-th relation by $\beta_k x R_{k-1}(x)$, we obtain

$$
T_k(x) \;=\; \frac{1}{1 - \alpha_k x - \beta_{k+1} x^2 T_{k+1}(x)} \qquad (0 \le k \le m - 2),
$$

together with $T_{m-1}(x) = (1 - \alpha_{m-1} x - x R_m(x)/R_{m-1}(x))^{-1} \equiv (1 - \alpha_{m-1} x)^{-1} \pmod{x^2}$ since $x R_m(x)/R_{m-1}(x) = O(x^2)$.  Backward induction on $k = m-1, m-2, \dots, 0$ shows that each substitution multiplies the $O(x^2)$ error by $x^2$, so the depth-$m$ convergent (2.2) agrees with $T_0(x) = F(x)$ modulo $x^{2m}$.

Conversely, if $F(x)$ satisfies (2.2) with all $\beta_1, \dots, \beta_{m-1} \in \mathbb{F}_P^\times$, the recursion (2.6) defines monic polynomials $P_0, \dots, P_m$ associated to the depth-$m$ tridiagonal Jacobi matrix $J$ (whose resolvent moments $e_0^\top J^n e_0$ agree with $a_n$ for $0 \le n \le 2m-1$); formal orthogonality through degree $m-1$ yields diagonal norms $h_k = \beta_1 \cdots \beta_k \neq 0$, and unitriangular change of basis from the monomial basis preserves the Hankel determinants, forcing $\Delta_k = \prod_{j=0}^k h_j \neq 0$ for $0 \le k \le m - 1$.  Uniqueness of $(\alpha_k, \beta_k)$ follows from the uniqueness of $(P_k)$ modulo the invertible Hankel matrices $H_{k-1}$.  Finally, for each $k \in \{1, \dots, m - 1\}$, the index $\ell$ in (2.3) takes $(2m - 1 - k) - k + 1 = 2(m - k)$ values, so the total inner-loop count is $\sum_{k=1}^{m-1} 2(m - k) = m(m - 1)$ with one inversion $h_k^{-1}$ per outer step (reusing $h_{k-1}^{-1}$ from the previous step). $\square$

### 2.3 Exact Invariance under Affine, INVERT, and Scaling Transforms

The power of the J-fraction representation for sequence discovery lies in how cleanly standard OEIS generating-function transformations [5] act on $(\alpha_k, \beta_k)$.  We consider the three-parameter family $\mathcal{T}_{s,c,\lambda}$ acting on normalized series $F(x) = \sum_{n \ge 0} a_n x^n$ ($a_0 = 1$) by composing:

(i) *$x$-scaling* by $s \in \mathbb{F}_P^\times$: $F_1(x) = F(sx) = \sum_{n \ge 0} s^n a_n x^n$;

(ii) *$c$-binomial transform* ($c \in \mathbb{F}_P$): $F_2(x) = \frac{1}{1 - cx} F_1\!\left(\frac{x}{1 - cx}\right) = \sum_{n \ge 0} \bigl(\sum_{k=0}^n \binom{n}{k} c^{n-k} s^k a_k\bigr) x^n$;

(iii) *$\lambda$-INVERT transform* ($\lambda \in \mathbb{F}_P$): $F_3(x) = \frac{F_2(x)}{1 - \lambda x F_2(x)}$.

In closed form, the composite transform is the fractional-linear composition

$$
(\mathcal{T}_{s,c,\lambda} F)(x) \;=\; \frac{F\!\left(\frac{sx}{1 - cx}\right)}{1 - cx - \lambda x \, F\!\left(\frac{sx}{1 - cx}\right)}. \tag{2.7}
$$

Note that setting $(s, c, \lambda) = (1, \pm 1, 0)$ recovers the ordinary binomial and inverse binomial transforms, $s = -1$ incorporates alternating sign flips, and $(s, c, \lambda) = (1, 0, \pm 1)$ captures the classical Sloane INVERT and inverse INVERT transforms (shifted by one leading term via $1 + x \cdot \frac{F(x)}{1 - x F(x)} = \frac{1}{1 - x F(x)}$).

> **Theorem 2.3** **(J-fraction action and complete affine/scale invariants)**.
>
> Let $F(x) \in \mathbb{F}_P[[x]]$ ($a_0 = 1$) admit a non-degenerate J-fraction of depth $m \ge 3$ with parameters $(\alpha_0, \dots, \alpha_{m-1};\, \beta_1, \dots, \beta_{m-1})$.  For any $s \in \mathbb{F}_P^\times$ and $c, \lambda \in \mathbb{F}_P$, the transformed series $G = \mathcal{T}_{s,c,\lambda} F$ also admits a non-degenerate J-fraction of depth $m$, with parameters
>
> $$
> \alpha'_0 \;=\; s\alpha_0 + c + \lambda, \qquad
> \alpha'_k \;=\; s\alpha_k + c \;\; (1 \le k \le m - 1), \qquad
> \beta'_k \;=\; s^2 \beta_k \;\; (1 \le k \le m - 1).
> $$
>
> Consequently:
>
> (a) The *primary invariant key*
>
>
> $$
> \mathcal{K}_{\mathrm{prim}}(F) \;:=\; \bigl(\alpha_2 - \alpha_1,\; \alpha_3 - \alpha_2,\; \dots,\; \alpha_{m-1} - \alpha_{m-2};\; \beta_1, \beta_2, \dots, \beta_{m-1}\bigr) \in \mathbb{F}_P^{2m-3}
> $$
>
>   is invariant under leading-zero stripping, overall scalar multiplication, and every transform $\mathcal{T}_{1,c,\lambda}$.  Moreover, $\mathcal{K}_{\mathrm{prim}}$ is a complete invariant on depth-$m$ prefixes: two normalized series $F_1, F_2$ satisfy $\mathcal{K}_{\mathrm{prim}}(F_1) = \mathcal{K}_{\mathrm{prim}}(F_2)$ if and only if $F_2 \equiv \mathcal{T}_{1,c,\lambda} F_1 \pmod{x^{2m}}$ for the unique parameters
>
>
> $$
> c \;=\; \alpha_1^{(2)} - \alpha_1^{(1)}, \qquad \lambda \;=\; \alpha_0^{(2)} - \alpha_0^{(1)} - c.
> $$
>
> (b) Set $\delta_k := \alpha_k - \alpha_1$ and $\tilde{\beta}_k := \beta_k \beta_1^{-1}$ for $2 \le k \le m - 1$.  Define the *scale-normalized key* $\mathcal{K}_{\mathrm{scale}}(F)$ by
>
>
> $$
> \mathcal{K}_{\mathrm{scale}}(F) \;:=\;
> \begin{cases}
> \bigl(0;\; \tilde{\beta}_2, \dots, \tilde{\beta}_{m-1}\bigr) & \text{if } \delta_2 = \cdots = \delta_{m-1} = 0, \\[4pt]
> \bigl(1,\; r,\; \delta_r^2 \beta_1^{-1},\; (\delta_j \delta_r^{-1})_{j=r+1}^{m-1},\; (\tilde{\beta}_k)_{k=2}^{m-1}\bigr) & \text{otherwise,}
> \end{cases}
> $$
>
>   where $r := \min\{k \in \{2, \dots, m - 1\} : \delta_k \neq 0\}$.  Then $\mathcal{K}_{\mathrm{scale}}(F)$ is invariant under leading-zero stripping, overall scalar multiplication, and every transform $\mathcal{T}_{s,c,\lambda}$ with $s \in \mathbb{F}_P^\times$ and $c, \lambda \in \mathbb{F}_P$.  Conversely, if $\mathcal{K}_{\mathrm{scale}}(F_1) = \mathcal{K}_{\mathrm{scale}}(F_2)$ for normalized non-degenerate depth-$m$ prefixes over $\mathbb{F}_P$, then: in the generic branch ($\delta \not\equiv 0$), $F_2 \equiv \mathcal{T}_{s,c,\lambda} F_1 \pmod{x^{2m}}$ holds over $\mathbb{F}_P$ for the unique parameters $s = \delta_r^{(2)}/\delta_r^{(1)} \in \mathbb{F}_P^\times$, $c = \alpha_1^{(2)} - s\alpha_1^{(1)}$, and $\lambda = \alpha_0^{(2)} - s\alpha_0^{(1)} - c$; in the constant-tail branch ($\delta \equiv 0$), the congruence holds over the algebraic closure $\overline{\mathbb{F}}_P$ for either square root $s \in \overline{\mathbb{F}}_P^\times$ of $\beta_1^{(2)}/\beta_1^{(1)}$ (with $c, \lambda$ given by the same formulas in $\mathbb{F}_P(s)$, which lies in $\mathbb{F}_P$ precisely when $\beta_1^{(2)}/\beta_1^{(1)}$ is a quadratic residue modulo $P$).

*Proof.* Write the tails of (2.2) as $T_k(x) = \bigl(1 - \alpha_k x - \beta_{k+1} x^2 T_{k+1}(x)\bigr)^{-1}$ for $0 \le k \le m - 1$ (with $\beta_m = 0$ modulo $x^{2m}$).  We trace each elementary map in $\mathcal{T}_{s,c,\lambda}$ directly on the continued fraction:

(i) Replacing $x$ by $sx$ substitutes $\alpha_k x \mapsto (s\alpha_k)x$ and $\beta_k x^2 \mapsto (s^2 \beta_k) x^2$ at every level, preserving non-degeneracy since $s^2 \beta_k \neq 0$.

(ii) Given $F_1$ with tails $T_k^{(1)}$ and parameters $(\alpha_k^{(1)}, \beta_k^{(1)})$, define $\widetilde{T}_k(x) := \frac{1}{1-cx} T_k^{(1)}\!\bigl(\frac{x}{1-cx}\bigr)$ for $0 \le k \le m - 1$.  Multiplying the defining identity of $T_k^{(1)}\!\bigl(\frac{x}{1-cx}\bigr)$ by $\frac{1}{1-cx}$ yields

  
$$
\widetilde{T}_k(x)
\;=\; \frac{1}{(1 - cx) - \alpha_k^{(1)} x - \beta_{k+1}^{(1)} x^2 \cdot \frac{1}{1-cx} T_{k+1}^{(1)}\!\bigl(\frac{x}{1-cx}\bigr)}
\;=\; \frac{1}{1 - (\alpha_k^{(1)} + c) x - \beta_{k+1}^{(1)} x^2 \widetilde{T}_{k+1}(x)}.
$$

  Since $\widetilde{T}_0(x) = F_2(x)$, every $\alpha_k^{(1)}$ shifts by $+c$ while every $\beta_k^{(1)}$ is unchanged.

(iii) Finally, applying the $\lambda$-INVERT map to $F_2(x) = \bigl(1 - \alpha_0^{(2)} x - \beta_1^{(2)} x^2 \widetilde{T}_1(x)\bigr)^{-1}$ yields

  
$$
F_3(x) \;=\; \frac{1}{F_2(x)^{-1} - \lambda x} \;=\; \frac{1}{1 - (\alpha_0^{(2)} + \lambda) x - \beta_1^{(2)} x^2 \widetilde{T}_1(x)},
$$

  which shifts $\alpha_0^{(2)}$ by $+\lambda$ and leaves all $\alpha_k^{(2)}$ ($k \ge 1$) and $\beta_k^{(2)}$ ($k \ge 1$) untouched.

Composing (i)–(iii) establishes (2.8).

For (a), equation (2.8) with $s = 1$ gives $\alpha'_k - \alpha'_{k-1} = (\alpha_k + c) - (\alpha_{k-1} + c) = \alpha_k - \alpha_{k-1}$ for all $2 \le k \le m - 1$ and $\beta'_k = \beta_k$ for all $1 \le k \le m - 1$, proving invariance of $\mathcal{K}_{\mathrm{prim}}$.  Conversely, if $\mathcal{K}_{\mathrm{prim}}(F_1) = \mathcal{K}_{\mathrm{prim}}(F_2)$, defining $(c, \lambda)$ by (2.10) gives $\alpha_k^{(2)} = \alpha_k^{(1)} + c$ for $k = 1$ by definition and for $2 \le k \le m - 1$ by telescoping $\alpha_k - \alpha_1 = \sum_{j=2}^k (\alpha_j - \alpha_{j-1})$, together with $\alpha_0^{(2)} = \alpha_0^{(1)} + c + \lambda$ and $\beta_k^{(2)} = \beta_k^{(1)}$.  By Proposition 2.2, $\mathcal{T}_{1,c,\lambda} F_1$ and $F_2$ share the same depth-$m$ J-fraction and therefore agree modulo $x^{2m}$.

For (b), under (2.8) we have $\delta'_k = \alpha'_k - \alpha'_1 = s\delta_k$ and $\beta'_k = s^2 \beta_k$.  Since $s \neq 0$, the vanishing condition $\delta \equiv 0$ and the minimal nonzero index $r$ are invariant, as are the homogeneous ratios $\tilde{\beta}_k = \beta'_k/\beta'_1$, $\delta'_j/\delta'_r = \delta_j/\delta_r$, and $(\delta'_r)^2/\beta'_1 = (s^2 \delta_r^2)/(s^2 \beta_1) = \delta_r^2/\beta_1$.  Conversely, if $\mathcal{K}_{\mathrm{scale}}(F_1) = \mathcal{K}_{\mathrm{scale}}(F_2)$ in the second branch, setting $s := \delta_r^{(2)}/\delta_r^{(1)} \in \mathbb{F}_P^\times$ forces $s^2 = (\delta_r^{(2)})^2/(\delta_r^{(1)})^2 = \beta_1^{(2)}/\beta_1^{(1)}$, hence $\beta_k^{(2)} = s^2 \beta_k^{(1)}$ and $\delta_k^{(2)} = s\delta_k^{(1)}$ for all $k$; choosing $c = \alpha_1^{(2)} - s\alpha_1^{(1)}$ and $\lambda = \alpha_0^{(2)} - s\alpha_0^{(1)} - c$ gives $F_2 \equiv \mathcal{T}_{s,c,\lambda} F_1 \pmod{x^{2m}}$.  In the first branch ($\delta \equiv 0$), any square root $s \in \overline{\mathbb{F}}_P^\times$ of $\beta_1^{(2)}/\beta_1^{(1)}$ yields the same conclusion. $\square$

Notice that $\mathcal{K}_{\mathrm{prim}}(F)$ leaves out $\alpha_0$ and $\alpha_1$ while retaining $2m - 3 = 13$ independent field coordinates ($6$ consecutive differences $\alpha_k - \alpha_{k-1}$ and $7$ coefficients $\beta_k$), and $\mathcal{K}_{\mathrm{scale}}(F)$ retains $2m - 4 = 12$ independent coordinates in the generic branch (with lower dimension on vanishing strata).  Two precision boundaries deserve explicit emphasis.  First, Theorem 2.3 is a finite-field prefix statement modulo $x^{2m}$ over $\mathbb{F}_P$: in the constant-tail branch ($\delta \equiv 0$), because $P = 2^{61} - 1 \equiv 3 \pmod{4}$, $-1$ is a quadratic non-residue in $\mathbb{F}_P$ (and in $\mathbb{Q}$), so two constant-tail J-fractions with $\alpha \equiv 0$, $\beta_k^{(1)} = 1$, and $\beta_k^{(2)} = -1$ share the same $\mathcal{K}_{\mathrm{scale}}$ yet have no connecting $s \in \mathbb{F}_P$ or $\mathbb{Q}$.  Second, reducing rational generating functions modulo $P$ can conflate distinct rationals differing by a multiple of $P$, or lose a true rational equivalence if a parameter denominator or leading scale vanishes modulo $P$; lifting modular parameters back to $\mathbb{Q}$ is therefore treated separately via bounded rational reconstruction ($2B^2 < P$) and exact verification in Section 4.  Computationally, at fixed depth $m = 8$, expected hash-table insertion scales linearly as $O(N)$ across the $N = 402{,}424$ catalog entries (the $68.40\text{ s}$ scan phase below); subsequent candidate enumeration across collision buckets $B$ costs $\sum_B \binom{|B|}{2}$, and exact verification depends on sequence lengths and integer heights.

### 2.4 Early Termination and Automatic Filtering of Linear Recurrences

A notable side effect of requiring full depth $m = 8$ ($\beta_1, \dots, \beta_7 \neq 0$) is that it automatically filters out low-order rational generating functions and degenerate prefixes.

> **Proposition 2.4** **(Hankel termination of rational series)**.
>
> Suppose $F(x) = P(x)/Q(x) \in \mathbb{F}_P[[x]]$ is a rational generating function in lowest terms with $Q(0) = 1$, and define its Hankel-rank bound $D := \max(\deg P + 1,\, \deg Q)$ for the sequence starting at $a_0$ (note that in dynamical systems terminology, the McMillan degree of $P/Q$ can be smaller when $\deg P = \deg Q$, e.g., a constant transfer function has dynamical degree $0$ but Hankel rank $D = 1$).  If $D < m$, then Chebyshev's algorithm terminates early with $h_k = 0$ (equivalently $\beta_k = 0$) at some step $k \le D < m$.

*Proof.* Write $Q(x) = 1 + q_1 x + \cdots + q_d x^d$ with $d \le D$.  Because $\deg P \le D - 1$, comparing coefficients of $x^n$ in $Q(x) F(x) = P(x)$ gives $a_n + q_1 a_{n-1} + \cdots + q_d a_{n-d} = 0$ for every $n \ge D$.  Consequently, in the $(D+1)\times(D+1)$ Hankel matrix $H_D = (a_{i+j})_{0 \le i,j \le D}$, the last row $(a_{D+j})_{j=0}^D$ is a linear combination of the preceding $d \le D$ rows, so $\Delta_D = \det H_D = 0$.  By Proposition 2.2, either some earlier $\Delta_k = 0$ ($k < D$) or $h_D = \Delta_D/\Delta_{D-1} = 0$, forcing termination at or before step $D$. $\square$

For $m = 8$, Proposition 2.4 guarantees that every homogeneous linear recurrence of order $d \le 7$ holding from index $n \ge d$ onward (and every polynomial of degree at most $6$) is rejected automatically, along with aerated sequences whose even/odd parity causes a leading principal Hankel minor to vanish (for instance, $a_1 = a_2 = 0$ gives $\Delta_1 = 0$).  Because elementary linear recurrences generate dense, mathematically routine collisions under affine shifts, rejecting them focuses the J-fraction index sharply on algebraic, holonomic, modular, and hypergeometric generating functions.  Sequences with low-order rational generating functions are not permanently lost, however: they remain fully eligible in our non-affine pipeline (Section 3), which does not require non-vanishing Hankel determinants.

### 2.5 Pre-Scan Unit-Test Benchmarks

Before scanning the OEIS catalog, our implementation (`oeis_jacobi_scan.py`) executes eight exact algebraic unit tests over $\mathbb{F}_P$ ($P = 2^{61} - 1$, $m = 8$), all of which pass:

1. *Catalan numbers* ([A000108](https://oeis.org/A000108)): yields $\alpha = (1,2,2,2,2,2,2,2)$ and $\beta = (1,1,1,1,1,1,1)$, with exact $16$-term round-trip reconstruction from (2.2).

2. *Bell numbers* ([A000110](https://oeis.org/A000110)): yields $\alpha_k = k + 1$ ($0 \le k \le 7$) and $\beta_k = k$ ($1 \le k \le 7$), matching Flajolet's classical J-fraction [22], with exact round-trip reconstruction.

3. *Factorials* ([A000142](https://oeis.org/A000142)): yields $\alpha_k = 2k + 1$ and $\beta_k = k^2$.

4. *$c$-binomial shifts*: transforming Bell numbers with $c \in \{3, -5, 17\}$ shifts every $\alpha_k$ by $+c \bmod P$ and leaves every $\beta_k$ unchanged.

5. *$\lambda$-INVERT shifts*: transforming Bell numbers with $\lambda \in \{1, -4, 13\}$ shifts only $\alpha_0$ by $+\lambda \bmod P$ and leaves $\alpha_1, \dots, \alpha_7$ and $\beta_1, \dots, \beta_7$ invariant.

6. *Combined transform and parameter recovery*: applying $c = -7$ followed by $\lambda = 11$ to factorials preserves $\mathcal{K}_{\mathrm{prim}}$ identically and recovers $(c, \lambda) = (-7, 11) \bmod P$ via (2.10).

7. *Early-terminating linear recurrences*: both Fibonacci ([A000045](https://oeis.org/A000045), $D = 2$) and the degree-$5$ recurrence $a_n = a_{n-1} + 2a_{n-2} - a_{n-3} + a_{n-4} + 3a_{n-5}$ ($D = 5$) terminate with $\beta_k = 0$ and return `None`.

8. *Random round-trip verification*: a deterministic pseudorandom $16$-term sequence with entries in $\{1, \dots, 999\}$ reconstructs identically through bottom-up continued-fraction expansion.

### 2.6 Full-Catalog Scan Statistics

On December 6, 2026, we downloaded the complete OEIS sequence catalog `stripped.gz` ($33{,}972{,}843$ bytes; $402{,}424$ sequences) and title catalog `names.gz` ($7{,}860{,}759$ bytes; $403{,}014$ entries) [34].  Scanning all $402{,}424$ sequences in pure Python took $68.40$ seconds ($\approx 5{,}883$ sequences/s), including simultaneous computation of auxiliary EGF-logarithm and inverse-Euler pre-transformed J-fractions.  Table 1 summarizes the exact accounting.

**Table 1.** Full-catalog Jacobi continued fraction scan of the OEIS (`stripped.gz`, $m = 8$, $P = 2^{61} - 1$, pure-Python wall-clock runtime $68.40\text{ s}$).

| Metric / Stage | Count | Share |
| :--- | ---: | ---: |
| Total sequences in `stripped.gz` | $402{,}424$ | $100.00\%$ |
| Fewer than $16$ raw terms | $56{,}960$ | $14.15\%$ |
| Fewer than $16$ terms after stripping leading zeros | $1{,}399$ | $0.35\%$ |
| Leading nonzero term divisible by $P = 2^{61} - 1$ | $0$ | $0.00\%$ |
| Eligible sequences ($\ge 16$ nonzero-stripped terms) | $344{,}065$ | $85.50\%$ |
| Early termination ($\beta_k \equiv 0 \pmod{P}$ for some $k < 8$) | $114{,}200$ | $28.38\%$ |
| Survived full J-fraction depth $m = 8$ | $229{,}865$ | $57.12\%$ |
| Unique primary invariant keys $\mathcal{K}_{\mathrm{prim}}$ | $220{,}807$ | — |
| Unique scale-normalized keys $\mathcal{K}_{\mathrm{scale}}$ | $219{,}684$ | — |
| Total primary collision groups (size $\ge 2$) | $5{,}939$ | ($14{,}997$ seqs) |
| Groups with identical normalized $16$-term prefixes only | $4{,}850$ | ($11{,}684$ seqs) |
| Non-trivial transformed groups ($\ge 2$ distinct prefixes) | $1{,}089$ | ($3{,}313$ seqs) |
| Size $2$ / Size $3\text{--}5$ / Size $6\text{--}20$ / Size $> 20$ | $754$ / $255$ / $73$ / $7$ | — |
| Additional multi-primary-key scale groups (size $\le 40$) | $835$ | — |
| Auxiliary EGF-log J-fraction survivors ($m = 8$) | $289{,}010$ | ($84$ cross-hits) |
| Auxiliary inverse-Euler J-fraction survivors ($m = 8$) | $260{,}972$ | ($171$ cross-hits) |

Of the $229{,}865$ depth-$8$ survivors, exactly $14{,}997$ sequences participate in $5{,}939$ primary buckets of size at least $2$ (contributing $9{,}058 = 229{,}865 - 220{,}807$ excess bucket insertions beyond the first member of each bucket).  Removing $4{,}850$ groups whose members share identical normalized $16$-term prefixes leaves $1{,}089$ genuinely transformed equivalence classes covering $3{,}313$ sequences, led by the $36$-sequence Catalan–Motzkin–Fine family (for which $\delta_k = 0$ and $\beta_k = 1$).  As detailed in Section 4, exact arbitrary-precision verification over `stripped.gz` (capped at $120$ common terms in the bulk Stage I pass) of all $2{,}075$ zero-title-overlap primary pairs retains $1{,}955$ pairs ($582$ with two non-formula descriptive titles), alongside $199$ of $216$ descriptive scale-invariant pairs from the $835$ additional scale groups.  The auxiliary EGF-log and inverse-Euler probes inside this initial pass (yielding $84$ and $171$ descriptive cross-hits, respectively) motivated the dedicated, vectorized non-affine discovery engine presented next.

## 3. Vectorized Non-Affine Transform Discovery over $\mathbb{F}_P$

The Jacobi continued fraction hash of Section 2 is complete for fractional-linear affine transformations (2.7) on non-degenerate depth-$m$ prefixes over $\mathbb{F}_P$ in the primary $(1,c,\lambda)$ and generic scale branches (and up to a square root in $\overline{\mathbb{F}}_P$ in the constant-tail branch, Theorem 2.3), yet vast portions of enumerative combinatorics, statistical physics, and number theory are linked by *non-affine* operators [5, 23]: compositional inversion (Lagrange inversion), logarithmic differentiation, rational convolution powers, the bosonic Euler transform, and exponential generating function (EGF) connected-component logarithms and reversions.  Moreover, Section 2 discards the $114{,}200$ sequences whose J-fraction terminates before depth $8$.  In this section we develop a complementary, vectorized modular hashing engine (`oeis_new_transforms.py`) covering five orthogonal non-affine transform families (seven sub-families) across all $344{,}065$ OEIS sequences with at least $16$ nonzero-stripped terms, proving that it executes in native $64$-bit signed integer arithmetic with zero overflow and yielding $840/842$ ($99.76\%$) directed family-verified hits missed by Track A's operational depth-$8$ J-fraction scale-key test.

### 3.1 Overflow-Free Vectorization Modulo an NTT-Safe Prime

Computing nonlinear power-series transforms such as degree-$16$ series reversion for $344{,}065$ sequences in pure Python loops would be prohibitively slow, whereas vectorizing across batches of $B = 50{,}000$ sequences in NumPy `int64` arrays achieves near-native memory bandwidth—provided intermediate convolution accumulations never overflow signed $64$-bit integers ($2^{63} - 1 \approx 9.22 \times 10^{18}$).  The Mersenne prime $2^{61} - 1$ of Section 2 cannot be squared inside `int64`.  Instead, we adopt the classical number-theoretic transform (NTT) prime

$$
P \;=\; 7 \cdot 2^{26} + 1 \;=\; 469{,}762{,}049, \tag{3.1}
$$

which admits fast $2$-adic roots of unity for future extensions while satisfying a tight uniform non-overflow guarantee for degree-$16$ convolutions.

> **Proposition 3.1** **(Zero `int64` overflow for degree-$16$ modular convolutions)**.
>
> Let $P = 469{,}762{,}049 = 7 \cdot 2^{26} + 1$ and $N = 16$.  Suppose every coefficient stored in the input and state arrays lies in $\{0, 1, \dots, P - 1\}$.  Then every unreduced accumulation across all five vectorized transform kernels (OGF reversion, OGF logarithmic derivative, inverse Euler transform, EGF logarithm, and EGF reversion) remains strictly within the signed $64$-bit integer range $[-2^{63},\, 2^{63} - 1]$ before its end-of-loop reduction modulo $P$.

*Proof.* Because $P - 1 = 469{,}762{,}048 < 4.70 \times 10^8$, we have the exact identity

$$
16 (P - 1)^2 \;=\; 3{,}530{,}822{,}107{,}858{,}468{,}864 \;\approx\; 3.53 \times 10^{18}
\;<\; 9{,}223{,}372{,}036{,}854{,}775{,}807 \;=\; 2^{63} - 1, \tag{3.2}
$$

occupying only $38.28\%$ of the positive signed $64$-bit range.  We check the worst-case unreduced intermediate value in each kernel for $N = 16$ ($0 \le n \le 15$):

(i) *OGF reversion*: computing $g_n = -\sum_{m=1}^{n} a_m [y^{n-m}]G^{m+1}$ accumulates at most $n \le 15$ products in $[0, (P-1)^2]$, bounded by $15(P-1)^2$; updating the power table $[y^n]G^m = \sum_{j=0}^{n} ([y^j]G^{m-1})\, g_{n-j}$ accumulates at most $n + 1 \le 16$ products, bounded by $16(P-1)^2 < 2^{63} - 1$.

(ii) *OGF logarithmic derivative*: computing $c_n = n a_n - \sum_{k=1}^{n-1} c_k a_{n-k}$ accumulates $s \in [0, 14(P-1)^2]$ and forms $n a_n - s \in [-14(P-1)^2,\, 15(P-1)]$, strictly inside $(-2^{63}, 2^{63})$.

(iii) *Inverse Euler transform*: computing $e_n = n^{-1}\bigl(c_n - \sum_{d \mid n,\, d < n} d e_d\bigr)$ accumulates $\sum_{d \mid n,\, d < n} d e_d \le (\max_{1 \le n \le 15} (\sigma_1(n) - n))(P - 1) = 16(P - 1)$ (attained at $n = 12$), after which reducing modulo $P$ and multiplying by $n^{-1} \bmod P$ stays within $[0, (P-1)^2]$.

(iv) *EGF logarithm*: computing $g_n = a_n - \sum_{k=1}^{n-1} \binom{n-1}{k-1} g_k a_{n-k}$ first forms $\binom{n-1}{k-1} g_k \le \binom{14}{7}(P-1) = 3{,}432(P-1) < 1.62 \times 10^{12}$, reduces it modulo $P$, multiplies by $a_{n-k} \le P - 1$, and reduces the running sum every $12$ terms (carrying at most a residue in $[0, P-1]$ across periodic reductions, and bounded globally by $14(P-1)^2 < 2^{63} - 1$ even without periodic reduction since $n - 1 \le 14$).

(v) *EGF reversion*: scales each column by $(k+1)!^{-1} \bmod P$ ($\le (P-1)^2$), invokes OGF reversion ($\le 16(P-1)^2$), and rescales by $(k+1)! \bmod P$ ($\le (P-1)^2$).

Every intermediate quantity is therefore bounded in magnitude by $16(P - 1)^2 < 2^{63} - 1$, proving zero signed $64$-bit overflow. $\square$

By Proposition 3.1, the inner accumulation loops of the OGF reversion, logarithmic-derivative, and inverse-Euler kernels require no per-summand modular reduction (using a single final modular reduction per output degree for OGF reversion and logarithmic-derivative, and two post-sum reductions---before and after modular-inverse multiplication---for inverse Euler, whereas the EGF-logarithm kernel reduces its binomial-weighted factor inside each inner iteration and reduces the running sum periodically), keeping the entire five-family transform and hashing pass over $344{,}065$ sequences to $9.14\text{ s}$ in vectorized NumPy.

### 3.2 Canonical Scale-and-Factor Invariant Hashing

As in Section 2, each eligible sequence is stripped of leading zeros and normalized by $a_0^{-1} \bmod P$ to $a = (1, a_1, \dots, a_{15}) \in \mathbb{F}_P^{16}$ (all $344{,}065$ sequences with $\ge 16$ nonzero-stripped terms are retained; none has $a_0 \equiv 0 \pmod{P}$).  Across non-affine transforms, two mathematically equivalent sequences still routinely differ by an exponential argument rescaling $x \mapsto s x$ and, for logarithmic or Euler targets, by an overall constant multiplier $r$ (corresponding to colorings, half-counts, or powers).  To detect pairs satisfying $u_i = r s^i v_i$ simultaneously without searching over $(r, s)$, we map any transformed vector $u = (u_0, \dots, u_{K-1}) \in \mathbb{F}_P^K$ with at least $4$ nonzero entries to a hash key:

- *General $(r, s)$-invariant key* ($K = 15$): Let $k_1 < k_2$ be the indices of the first two nonzero entries of $u$, and set $d := k_2 - k_1$ and $w_i := u_i u_{k_1}^{-1} \in \mathbb{F}_P$.  In the common dense-start case ($k_1 = 0, k_2 = 1$, processed in vectorized NumPy), setting $\rho := w_1 = u_1 u_0^{-1}$ gives

  
$$
z_i \;:=\; w_i \rho^{-i} \qquad (2 \le i \le K - 1), \tag{3.3}
$$

  with key $(0, 1, (z_2, \dots, z_{K-1}))$.  In the sparse or aerated case ($d > 1$ or $k_1 > 0$), we compute

  
$$
\zeta_i \;:=\;
\begin{cases}
w_i^d \, w_{k_2}^{-(i - k_1)} & \text{if } w_i \neq 0, \\
0 & \text{if } w_i = 0
\end{cases}
\qquad (k_1 < i < K,\; i \neq k_2), \tag{3.4}
$$

  with key $(k_1, d, (\zeta_i))$.  Under $u_i \mapsto r s^i u_i$ ($r, s \in \mathbb{F}_P^\times$), we have $w_i \mapsto s^{i - k_1} w_i$ and $w_{k_2} \mapsto s^d w_{k_2}$, so $w_i^d w_{k_2}^{-(i - k_1)}$ is strictly invariant.  Unlike the dense key (3.3), however, the sparse-power key (3.4) is an *invariant only*, not a complete orbit invariant: raising $w_i$ to the $d$-th power discards compatible $d$-th-root constraints across coordinates.  For example, the vectors $(1, 0, 1, 2, 3)$ and $(1, 0, 1, 2, -3)$ share identical $d = 2$ sparse keys even though matching positions $0$ and $2$ forces $r = 1$ and $s^2 = 1$, hence $s^4 = 1$, making it impossible to map $3$ to $-3$.  Similarly, requiring at least $4$ nonzero entries, discarding trivial geometric or aerated geometric progressions ($z_i \equiv 1$ or $\zeta_i \in \{0, 1\}$ for all $i$) to avoid low-entropy bucket blowup, and reducing modulo $P$ (which can annihilate nonzero integer coordinates) trade exhaustive characteristic-zero recall for speed, reinforcing why exact rational checking in Section 4 is mandatory.

- *Pure $s$-invariant key* ($K = 16$, fixed $u_0 = 1$): For direct OGF and EGF series reversions where the leading term $1$ is fixed ($r = 1$), we apply the same normalization with $k_1 = 0$ and $w_i = u_i$, yielding a key invariant solely under $u_i \mapsto s^i u_i$.

### 3.3 The Five Orthogonal Non-Affine Transform Families

Given normalized series $F_A(x) = \sum_{n=0}^{\infty} a_n x^n$ ($a_0 = 1$) and $F_B(x) = \sum_{n=0}^{\infty} b_n x^n$ ($b_0 = 1$), we compute five transform spaces over $\mathbb{F}_P$ for every eligible sequence and cross-match them against the original sequence tables (and, for convolution powers, against themselves), generating seven distinct discovery sub-families:

**Family 1.** **OGF Series Reversion / Lagrange Inversion (`OGF_REVERSION` and `OGF_REVERSION_SHIFT1`).**
  Associate to $F_A(x)$ the vanishing-constant-term series $P_A(x) := x F_A(x) = x + \sum_{m=1}^{\infty} a_m x^{m+1}$.  Its unique formal compositional inverse $R_A(y) = y G_A(y) = y \sum_{n=0}^{\infty} g_n y^n$ ($g_0 = 1$) satisfies $P_A(R_A(y)) = y$, equivalently

  
$$
y G_A(y) + \sum_{m=1}^{N-1} a_m y^{m+1} G_A(y)^{m+1} \;\equiv\; y \pmod{y^{N+1}}.
$$

  Extracting $[y^{n+1}]$ yields the exact recurrence

  
$$
g_n \;=\; -\sum_{m=1}^{n} a_m \, [y^{n-m}] G_A(y)^{m+1} \qquad (1 \le n \le N - 1), \tag{3.5}
$$

  evaluated in $O(N^3)$ field operations per sequence by maintaining the incremental Cauchy-product table $\mathrm{GP}[m, j] = [y^j] G_A(y)^m$ for $m + j \le N$.

  - `OGF_REVERSION` hashes $(g_0, \dots, g_{15})$ with the $s$-only key against $(b_0, \dots, b_{15})$, detecting $g_n = s^n b_n$, i.e., $P_A\!\bigl(s^{-1} P_B(sy)\bigr) = y$.

- `OGF_REVERSION_SHIFT1` hashes the offset-$1$ tail $(g_1, \dots, g_{15})$ with the $(r, s)$-key against $(b_0, \dots, b_{14})$, capturing OEIS pairs in which the reverted sequence omits its leading constant term ($g_{n+1} = r s^n b_n$).

**Family 2.** **OGF Logarithmic Derivative (`OGF_LOG_DERIV_EXP` and `OGF_CONV_POWER`).**
  Define the logarithmic derivative $L_A(x) := x F_A'(x) / F_A(x) = \sum_{n=1}^{\infty} c_n x^n$.  Equating coefficients of $x^n$ in $x F_A'(x) = L_A(x) F_A(x)$ produces the Newton–Girard recurrence

  
$$
c_n \;=\; n a_n - \sum_{k=1}^{n-1} c_k a_{n-k} \qquad (1 \le n \le N - 1). \tag{3.6}
$$

  Hashing $(c_1, \dots, c_{15})$ with the $(r, s)$-invariant key yields two sub-families:

  - `OGF_LOG_DERIV_EXP` (cross-collision $L_A$ versus $F_B$): detects $c_n = r s^{n-1} b_{n-1}$ ($n \ge 1$), which integrates to the exponential-logarithmic bridge

  
$$
F_A(x) \;=\; \exp\!\left(r \sum_{n=1}^{\infty} s^{n-1} b_{n-1} \frac{x^n}{n}\right). \tag{3.7}
$$

- `OGF_CONV_POWER` (self-collision $L_A$ versus $L_B$): detects $c_n^{(A)} = r s^{n-1} c_n^{(B)}$ ($n \ge 1$).  Because $c_1$ is the coefficient of $x^1$ (not $x^0$), rewriting $c_n^{(A)} = (r/s) s^n c_n^{(B)}$ yields $L_A(x) = (r/s) L_B(sx)$, which integrates to the rational convolution power

  
$$
F_A(x) \;=\; F_B(sx)^p, \qquad p \;:=\; \frac{r}{s}. \tag{3.8}
$$

  Enforcing $p = r/s \neq 1$ (and bounded height $|p|_{\mathrm{num}}, p_{\mathrm{den}} \le 100$) separates genuine non-trivial powers (such as convolution cubes, squares, square roots, and reciprocals) from trivial scalings $F_A(x) = F_B(sx)$.  As documented in Section 4, testing $p = r/s \neq 1$ rather than $r \neq 1$ proved critical and was caught by our own symbolic audit.

**Family 3.** **Inverse Euler Transform (`EULER_TRANSFORM`).**
  In unlabeled multiset combinatorics (Flajolet–Sedgewick's $\operatorname{MSET}$ operator [23], or bosonic partition functions), an OGF $F_A(x) = \prod_{k=1}^{\infty} (1 - x^k)^{-e_k}$ satisfies

  
$$
L_A(x) \;=\; x \frac{F_A'(x)}{F_A(x)} \;=\; \sum_{k=1}^{\infty} \frac{k e_k x^k}{1 - x^k} \;=\; \sum_{n=1}^{\infty} \left(\sum_{d \mid n} d e_d\right) x^n.
$$

  By Möbius inversion, the exponents $(e_1, \dots, e_{15})$ are recovered directly from (3.6) via

  
$$
e_n \;=\; \frac{1}{n} \sum_{d \mid n} \mu(n/d)\, c_d \;=\; \frac{1}{n}\left(c_n - \sum_{\substack{d \mid n \\ d < n}} d e_d\right) \qquad (1 \le n \le N - 1). \tag{3.9}
$$

  Cross-colliding $(e_1, \dots, e_{15})$ against $(b_0, \dots, b_{14})$ via the $(r, s)$-key detects scaled, signed, and $r$-colored Euler transforms

  
$$
F_A(x) \;=\; \prod_{k=1}^{\infty} (1 - x^k)^{-r s^{k-1} b_{k-1}}. \tag{3.10}
$$

**Family 4.** **EGF Logarithm / Connected Labeled Components (`EGF_LOG_CONNECTED`).**
  Interpreting the normalized prefix as an exponential generating function $E_A(x) = 1 + \sum_{n=1}^{\infty} a_n \frac{x^n}{n!}$, the connected-component EGF $G_A(x) = \log E_A(x) = \sum_{n=1}^{\infty} g_n \frac{x^n}{n!}$ satisfies $E_A'(x) = G_A'(x) E_A(x)$, giving the Riddell–Uhlenbeck recurrence

  
$$
g_n \;=\; a_n - \sum_{k=1}^{n-1} \binom{n-1}{k-1} g_k a_{n-k} \qquad (1 \le n \le N - 1). \tag{3.11}
$$

  Cross-colliding $(g_1, \dots, g_{15})$ against $(b_0, \dots, b_{14})$ via the $(r, s)$-key detects labeled exponential bridges

  
$$
E_A(x) \;=\; \exp\!\left(r \sum_{n=1}^{\infty} s^{n-1} b_{n-1} \frac{x^n}{n!}\right) \;=\; \exp\!\left(\frac{r}{s}\, \widetilde{E}_B(sx)\right), \tag{3.12}
$$

  where $\widetilde{E}_B(u) := \sum_{n=1}^{\infty} b_{n-1} u^n / n!$.

**Family 5.** **EGF Series Reversion (`EGF_REVERSION`).**
  Interpreting $(a_0 = 1, a_1, \dots)$ as the vanishing-constant-term EGF $E_A(x) = \sum_{m=1}^{\infty} a_{m-1} \frac{x^m}{m!}$, its compositional inverse $E_A^{-1}(y) = \sum_{m=1}^{\infty} \tilde{g}_{m-1} \frac{y^m}{m!}$ is computed in $\mathbb{F}_P$ by dividing $a_k$ by $(k+1)!$, invoking (3.5), and multiplying the result by $(k+1)!$.  Cross-colliding $(\tilde{g}_0, \dots, \tilde{g}_{15})$ against $(b_0, \dots, b_{15})$ with the $s$-only key detects $\tilde{g}_{m-1} = s^{m-1} b_{m-1}$, equivalently

  
$$
E_A^{-1}(y) \;=\; \frac{1}{s}\, E_B(sy) \quad \Longleftrightarrow \quad E_A(t) \;=\; \frac{1}{s}\, E_B^{-1}(st). \tag{3.13}
$$

Before scanning the OEIS catalog, all five vectorized kernels pass exact unit tests over $\mathbb{F}_P$: (i) OGF reversion maps $x C(x)$ ([A000108](https://oeis.org/A000108)) to $y(1 - y)$ and $x/(1-x)^2$ to $y \sum_{n \ge 0} (-1)^n C_{n+1} y^n$; (ii) OGF logarithmic derivative satisfies $L(C^2) = 2 L(C)$ and produces identical $(r, s)$-keys for $C(x)$ and $C(x)^2 = (C(x)-1)/x$; (iii) inverse Euler maps integer partitions ([A000041](https://oeis.org/A000041)) to $(1, 1, 1, \dots)$ and plane partitions ([A000219](https://oeis.org/A000219)) to $(1, 2, 3, 4, \dots)$; (iv) EGF-log maps Bell numbers ([A000110](https://oeis.org/A000110)) to $(1, 1, 1, \dots)$; and (v) EGF reversion maps $x e^{-x}$ to the Lambert-$W$ tree EGF $-W_0(-y) = \sum_{m \ge 1} m^{m-1} y^m/m!$ ([A000169](https://oeis.org/A000169)).

### 3.4 Whole-Catalog Performance, Orthogonality, and Collision Statistics

In the December 6, 2026 scan, running `oeis_new_transforms.py` across all $402{,}424$ sequences in `stripped.gz` ($344{,}065$ eligible sequences with $\ge 16$ nonzero-stripped terms) took $1.57\text{ s}$ to load and normalize, $9.14\text{ s}$ to compute and hash all five transform spaces in $50{,}000$-sequence batches, and $19.42\text{ s}$ to run exact arbitrary-precision `Fraction` checking over the common prefix in `stripped.gz` capped at $40$ terms for $O(N^3)$ reversion and $60$ terms for $O(N^2)$ transforms ($30.13\text{ s}$ total local compute; $31.92\text{ s}$ wall-clock including JSON export and incremental live audit).  Candidate collisions are restricted to buckets of size at most $25$ and filtered for zero title-word overlap, zero shared title A-numbers, and non-formula descriptive titles on both sides (Section 4).  Every surviving family-verified hit is also tested operationally against Track A's depth-$8$ scale-invariant J-fraction key $\mathcal{K}_{\mathrm{scale}}$ of Section 2, recording a hit as *missed by Track A* whenever either sequence terminates early (leaving $\mathcal{K}_{\mathrm{scale}}$ undefined) or their depth-$8$ keys differ.

**Table 2.** Full-catalog non-affine transform scan across all $402{,}424$ OEIS sequences ($344{,}065$ eligible; $P = 469{,}762{,}049$; historical run time $1.57\text{ s}$ load $+ 9.14\text{ s}$ transforms/hash $+ 19.42\text{ s}$ exact checking capped at $40/60$ terms of `stripped.gz`).  Row totals sum directed family records (symmetric reversion pairs can appear in both orientations in the pooled count).

| Transform Sub-Family | Raw Key Overlaps | Desc. Hits Tested | Capped Exact Verified | Missed by JCF Key | Killed Impostors |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `OGF_REVERSION` | $1{,}418$ | $172$ | $96$ | $96$ ($100.0\%$) | $76$ |
| `OGF_REVERSION_SHIFT1` | $427$ | $152$ | $65$ | $65$ ($100.0\%$) | $83$ |
| `OGF_LOG_DERIV_EXP` | $915$ | $297$ | $194$ | $194$ ($100.0\%$) | $103$ |
| `OGF_CONV_POWER`$^\dagger$ | $13{,}530$ | $7{,}518$ | $207$ | $207$ ($100.0\%$) | $6{,}283$ |
| `EULER_TRANSFORM` | $706$ | $444$ | $123$ | $123$ ($100.0\%$) | $321$ |
| `EGF_LOG_CONNECTED` | $648$ | $199$ | $111$ | $111$ ($100.0\%$) | $88$ |
| `EGF_REVERSION` | $469$ | $48$ | $46$ | $44$ ($95.7\%$) | $2$ |
| **Total (Directed Family Sum)** | $\mathbf{18{,}113}$ | $\mathbf{8{,}830}$ | $\mathbf{842}$ | $\mathbf{840}$ ($\mathbf{99.76\%}$) | $\mathbf{6{,}956}$ |

*$^\dagger$In `OGF_CONV_POWER`, $1{,}021$ exact matches with trivial exponent $p = r/s = 1$ (pure scaling) or large rational height ($|p|_{\mathrm{num}}, p_{\mathrm{den}} > 100$ or $|s|_{\mathrm{num}}, s_{\mathrm{den}} > 1{,}000$) and $7$ candidates failing rational $d$-th root extraction (alongside $4$ in `OGF_REVERSION_SHIFT1`) are excluded prior to counting verified hits.*

Table 2 and Figure 2 display the exact yield and impostor-rejection profile across all seven sub-families.  Three structural findings stand out:

1. *Operational orthogonality to depth-$8$ J-fraction hashing*: $840$ of the $842$ directed family-verified non-affine hits ($99.76\%$) are missed by our operational depth-$8$ $\mathcal{K}_{\mathrm{scale}}$ test (either because one partner terminates before Hankel depth $8$ or because their depth-$8$ keys differ; six of the seven sub-families show $100.0\%$ separation, and only $2$ of $46$ `EGF_REVERSION` hits share a depth-$8$ $\mathcal{K}_{\mathrm{scale}}$ key).  Note that the pooled $842$ total sums the seven per-family counters and includes both directed orientations of symmetric reversion twins (for instance, both directions of [A119915](https://oeis.org/A119915)/[A218185](https://oeis.org/A218185), [A084078](https://oeis.org/A084078)/[A176006](https://oeis.org/A176006), and [A005756](https://oeis.org/A005756)/[A090347](https://oeis.org/A090347) appear in the archived pools); distinct unordered pairs are deduplicated during auditing and proof verification.

2. *Massive finite-prefix impostor attrition*: $6{,}956$ of the $8{,}830$ tested descriptive modular collisions ($78.8\%$) failed exact arbitrary-precision checking (note that sparse-power key collisions can mismatch even before index $16$, as shown by the $d = 2$ counterexample above), concentrated heavily in `OGF_CONV_POWER` ($6{,}283$ mismatches) where self-collision of logarithmic derivatives amplifies shared low-degree rational behavior.  By contrast, `EGF_REVERSION` is extraordinarily selective: $46$ of $48$ descriptive collisions ($95.8\%$) survive capped exact checking, with only $2$ mismatches.

3. *High unlinked discovery rate*: Auditing $26$ distinct unordered non-affine pairs missed by Track A's depth-$8$ J-fraction key (stratified across all seven sub-families: four per sub-family except two for shifted reversion) against the live OEIS JSON API (Section 4) revealed $16$ completely unlinked pairs and $6$ directly unlinked pairs—$22/26$ ($84.6\%$) unlinked overall, with only $4$ already linked.  Standout proved non-affine discoveries—including the EGF reversion [A000587](https://oeis.org/A000587) $\leftrightarrow$ [A007549](https://oeis.org/A007549) (settling an open 2025 OEIS conjecture), the EGF reversion [A005756](https://oeis.org/A005756) $\leftrightarrow$ [A090347](https://oeis.org/A090347) (yielding a closed-form Lambert-$W$ / Schröder EGF for Hayes's 1976 Boolean-function sequence [28]), and bridges in OGF reversion, logarithmic derivatives, convolution cubes, and Euler transforms—are proved and cataloged in Sections 6 and 7.

![Figure 2](figures/fig2_transform_families.png)

*Figure 2.* Yield, exact-checking mismatch attrition, and live OEIS audit outcomes across all seven non-affine transform sub-families over $344{,}065$ eligible OEIS sequences (log-scale directed family counts from `new_transform_twins.json`, checked up to $40/60$ terms of `stripped.gz`).  Of $842$ directed family-verified descriptive hits, $840$ ($99.76\%$) are missed by Track A's operational depth-$8$ J-fraction scale-key test, while $6{,}956$ modular collisions fail exact arbitrary-precision checking; the right-hand panels report the stratified live audit of $26$ distinct unordered pairs ($22/26 = 84.6\%$ unlinked).

## 4. Multi-Stage Verification, Live OEIS Auditing, and Finite-Prefix Impostors

A modular collision over a $16$-term prefix is never a theorem; it is merely an efficient proposal mechanism.  Even exact equality across every term published in the OEIS can fail at higher index, as we prove quantitatively below.  To prevent finite-prefix artifacts, self-referential title duplicates, or implementation bugs from entering our results, every candidate pair passes through a strict four-stage verification funnel: (i) exact rational parameter reconstruction and full-length arbitrary-precision verification over `stripped.gz`; (ii) lexical filtering and cross-domain conceptual distance scoring; (iii) rate-limited live OEIS JSON cross-reference auditing; and (iv) mandatory negative-control diagnostics and all-$n$ symbolic proof (Sections 5–6).

### 4.1 Rational Reconstruction and Exact Full-Length Verification

#### Affine and Scale J-Fraction Parameters

Given two sequences $A_1, A_2$ colliding under $\mathcal{K}_{\mathrm{prim}}$ in Section 2, equation (2.10) yields candidate residues $c_{\bmod}, \lambda_{\bmod} \in \mathbb{F}_P$ ($P = 2^{61} - 1$).  To lift a modular residue $u \in \mathbb{F}_P$ back to a small exact rational number $p/q \in \mathbb{Q}$, we apply Wang's Euclidean rational reconstruction algorithm [48] (`rational_reconstruct` in `verify_full_sequences.py`): starting from $(r_0, r_1) = (P, u)$ and $(t_0, t_1) = (0, 1)$, we iterate the extended Euclidean step $(r_{k+1}, t_{k+1}) = (r_{k-1} - q_k r_k,\, t_{k-1} - q_k t_k)$ with $q_k = \lfloor r_{k-1}/r_k \rfloor$ until $r_k \le \lfloor\sqrt{P/2}\rfloor \approx 1.07 \times 10^9$.  Normalizing $t_k > 0$, we accept $p/q = r_k / t_k$ if and only if $|r_k| \le B$, $t_k \le B$, $\gcd(|r_k|, t_k) = 1$, and $r_k \equiv u t_k \pmod{P}$ (with bound $B = 1{,}000$, which satisfies $2B^2 < P$ and therefore guarantees uniqueness among rationals of height at most $B$ with invertible denominator, rather than an unrestricted all-rational search).  In Stage I, $0$ of the $2{,}075$ zero-word-overlap primary pairs failed rational reconstruction.

For scale-invariant collisions under $\mathcal{K}_{\mathrm{scale}}$, we first reconstruct $s^2 = \beta_1^{(2)} (\beta_1^{(1)})^{-1} \bmod P$ via Wang's algorithm ($B = 1{,}000$), require $s^2 \in \mathbb{Q}_{>0}$ to be an exact rational square via integer square roots, and test both signs $\pm s$ against the compatibility condition $\alpha_k^{(2)} - \alpha_{k-1}^{(2)} \equiv s(\alpha_k^{(1)} - \alpha_{k-1}^{(1)}) \pmod{P}$ ($2 \le k \le 7$) before reconstructing $c$ and $\lambda$.

Once exact rational parameters $(s, c, \lambda) \in \mathbb{Q}^\times \times \mathbb{Q} \times \mathbb{Q}$ are recovered, we strip leading zeros from the raw OEIS entries in `stripped.gz`, normalize both sequences by their first nonzero terms $v_0^{(1)}, v_0^{(2)}$ inside Python's arbitrary-precision `fractions.Fraction`, apply $\mathcal{T}_{s,c,\lambda}$ in exact rational arithmetic, and check equality term by term across the common stored length in `stripped.gz` (explicitly capped at $120$ terms in `verify_full_sequences.py`, distinct from longer external OEIS `b`-files such as [A005756](https://oeis.org/A005756)'s $199$-term `b`-file covering indices $2$–$200$).  Of the $2{,}075$ primary zero-overlap pairs tested in Stage I, $120$ failed exact arbitrary-precision checking, leaving $1{,}955$ pairs matching across all tested terms ($1{,}730$ with $\ge 20$ common terms; $582$ with two non-formula descriptive titles).  Among the $216$ descriptive scale-invariant candidate pairs, $199$ verified across all tested terms while $17$ were rejected by the scale verification procedure—a combined bucket encompassing parameter-recovery/selection failures (such as non-square or out-of-height-bound $s^2$ or failing sign compatibility) alongside exact-checking mismatches, rather than $17$ separately tabulated numerical discrepancies.

#### Non-Affine Exact Verification

In the non-affine scan (`oeis_new_transforms.py`), every zero-overlap descriptive modular collision is recomputed from the raw OEIS integers in exact `Fraction` arithmetic using exact analogues of (3.5)–(3.11) across the common `stripped.gz` length capped at $40$ terms for $O(N^3)$ reversion and $60$ terms for $O(N^2)$ transforms (taking the minimum common length before dropping the leading term on shifted outputs; e.g., [A064911](https://oeis.org/A064911)/[A199331](https://oeis.org/A199331) have $102$ and $77$ terms in `stripped.gz` but $60$ comparisons, and [A078678](https://oeis.org/A078678)/[A301773](https://oeis.org/A301773) have $29$ comparable outputs with $28$ checked in the scan).  To test $u_i = r s^i v_i$ without modular ambiguity, let $k_1 < k_2$ be the first two common nonzero indices and $d = k_2 - k_1$.  We compute the exact rational $s^d = (u_{k_2}/v_{k_2}) / (u_{k_1}/v_{k_1})$, propose rational $d$-th root candidates $\pm s$ (note that while the *acceptance* check $s^d = (u_{k_2}/v_{k_2}) / (u_{k_1}/v_{k_1})$ and $u_i = r s^i v_i$ is exact in `Fraction` arithmetic, the initial root guess in the archived scan used floating-point `pow`, which can miss roots exceeding $53$-bit double precision such as $(2^{53}+1)^2$; an integer $d$-th-root routine eliminates that recall limitation), set $r = (u_{k_1}/v_{k_1}) s^{-k_1}$, and require exact equality $u_i = r s^i v_i$ at every index $0 \le i < L$ together with bounded parameter height ($|r|_{\mathrm{num}}, r_{\mathrm{den}}, |s|_{\mathrm{num}}, s_{\mathrm{den}} \le 1{,}000$; for `OGF_CONV_POWER`, $|p|_{\mathrm{num}}, p_{\mathrm{den}} \le 100$ with $p = r/s \neq 1$).  As shown in Table 2, this exact stage eliminated $6{,}956$ directed family-record divergences out of $8{,}830$ tested hits.

### 4.2 Lexical Filtering and Cross-Domain Distance Scoring

Many true OEIS collisions are mathematically trivial: an entry may explicitly be defined as the binomial transform, row sum, or shift of another, or both entries may describe minor variants within the same subfield.  To surface genuinely unexpected cross-field bridges prior to making any network request, we enforce three purely local filters on `names.gz`:

1. *Zero content-word and reference overlap*: From each title we extract all explicit A-number references $R(t)$ and all alphabetic tokens of length at least $3$, apply simple plural stemming, and strip a curated list of $140$ domain-neutral mathematical stopwords (such as `number`, `sequence`, `expansion`, `generating`, `function`, `binomial`, `invert`, `triangle`, `polynomial`, `coefficients`).  A pair $(A_1, A_2)$ is retained only if $A_2 \notin R(t_1)$, $A_1 \notin R(t_2)$, $R(t_1) \cap R(t_2) = \emptyset$, and $W(t_1) \cap W(t_2) = \emptyset$.

2. *Descriptive-title and non-shift filtering*: We exclude pure-formula and explicit-transform titles (matching prefixes or phrases such as `Expansion of`, `G.f.:`, `a(n) =`, `Binomial transform of`, `INVERT transform of`, `Riordan array`, and—in the Stage II, Wave 2, and non-affine harvests—expanded regex noise lists removing `duplicate of`, `autosequence`, `partial sums of`, `first difference`, `row sum`, `Euler transform`, `series reversion`, and `convolution`).  Simple index shifts ($v^{(1)}_{k+1} = v^{(2)}_k$ or vice versa) are also removed.

3. *Cross-domain conceptual distance scoring*: To prioritize distant mathematical worlds without manual cherry-picking, Stage II (`oeis_harvest.py`) classifies descriptive titles across an $11$-domain, three-tier regex taxonomy:

  - *Tier 3 (distant applied/structural domains)*: statistical mechanics & physics, Lie groups & random matrices, algebras & operads, logic & formal languages, cellular automata & games, chemistry & biology;

- *Tier 2 (analytic/geometric domains)*: topology & polyhedra, number theory & special-function analysis;

- *Tier 1 (core enumerative combinatorics)*: graphs, posets, and matrices; permutations and tableaux; walks, trees, and polygons.

  Pairs receive higher distance scores when their domain tag sets are disjoint, span higher tiers, belong to small equivalence buckets ($\le 5$ sequences), and verify over $\ge 20$ terms; selection enforces at most one pair per scale-invariant J-fraction equivalence class $\mathcal{K}_{\mathrm{scale}}$ and at most two pairs per narrow subtheme.  From the $769$ untouched descriptive pairs remaining after Stage I, Stage II scored $69$ disjoint-domain pairs and selected the top $24$.  For Stage III's Wave 2 harvest (`oeis_wave2_harvest.py`), we refined and consolidated the taxonomy into $10$ domains (merging logic, computer science, and games, and expanding biological, chemical, algebraic, and geometric patterns), narrowed the $379$ remaining untouched non-shift pairs outside all prior J-fraction buckets to $90$ clean cross-domain pairs, and selected the top $39$ distinct-bucket pairs (adding automatic inspection of OEIS `keyword` metadata for `fini` flags).

### 4.3 Polite Live OEIS JSON Audit Protocol

All sequence ingestion, modular hashing, exact checking, lexical filtering, and distance scoring are executed $100\%$ offline against the bulk OEIS snapshots `stripped.gz` and `names.gz`.  Live HTTP queries were restricted to the small set of top-ranked candidate pairs via the official JSON endpoint [https://oeis.org/search?q=id:Axxxxxx&fmt=json](https://oeis.org/search?q=id:Axxxxxx&fmt=json), with an identifying academic `User-Agent` header, conservative inter-request delays ($0.45\text{ s}$ in Stage I; $1.05\text{ s}$ in Stage II; $0.65\text{ s}$ in Wave 2 and the non-affine audit), and monotonic disk caching (`oeis_api_cache.json` [$24$ records] $\to$ `oeis_c3_cache.json` [$72$ records] $\to$ `oeis_c4_cache.json` [$204$ unique OEIS records], comprising the $202$ distinct endpoints of the $101$ audited pairs plus the two self-caught bug-audit endpoints [A032121](https://oeis.org/A032121) and [A049332](https://oeis.org/A049332)).

For every audited pair $(A_1, A_2)$, we extract the sets of outgoing referenced A-numbers $N(A_1), N(A_2)$ (excluding self-references) from the JSON record fields.  Specifically, the Stage I pilot auditor (`check_oeis_links.py`) scanned the nine fields `name`, `comment`, `formula`, `xref`, `link`, `reference` (singular in the OEIS JSON schema), `maple`, `mathematica`, and `program`, while Stages II and III additionally included `example` and `ext`.  Each pair is assigned one of three mutually exclusive snapshot link classifications:

- `ALREADY_LINKED` ($0$-hop): $A_2 \in N(A_1)$ or $A_1 \in N(A_2)$.

- `DIRECTLY_UNLINKED` ($1$-hop only): $A_2 \notin N(A_1)$ and $A_1 \notin N(A_2)$, while $N(A_1) \cap N(A_2) \neq \emptyset$.  Within this class we also track whether the intersection $N(A_1) \cap N(A_2)$ consists solely of a $26$-sequence list of ubiquitous *famous hubs* (such as [A000108](https://oeis.org/A000108) Catalan, [A000110](https://oeis.org/A000110) Bell, [A000045](https://oeis.org/A000045) Fibonacci, [A000142](https://oeis.org/A000142) factorials, [A007318](https://oeis.org/A007318) Pascal's triangle), whose shared citation does not imply awareness of a direct bridge.

- `COMPLETELY_UNLINKED`: $A_2 \notin N(A_1)$, $A_1 \notin N(A_2)$, and $N(A_1) \cap N(A_2) = \emptyset$—zero direct links and zero common outgoing A-number mentions in the scanned fields of the two archived records (note that snapshot link absence cannot rule out an incoming mention from a third-party OEIS entry or an external literature proof).

**Table 3.** Summary of all four polite live OEIS JSON cross-reference audits ($101$ total audited pairs across $204$ cached unique OEIS entries).

| Audit Stage | Track | Audited Pairs | Completely Unlinked | Directly Unlinked | Already Linked | Unlinked Rate |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Stage I (Initial Pilot) | JCF Affine/Scale | $12$ | $6$ | $5$ | $1$ | $91.7\%$ |
| Stage II (Cross-Domain Harvest) | JCF Affine/Scale | $24$ | $13$ | $5$ | $6$ | $75.0\%$ |
| Stage III (Wave 2 Harvest) | JCF Affine/Scale | $39$ | $21$ | $9$ | $9$ | $76.9\%$ |
| *Subtotal (Track A)* | *JCF Affine/Scale* | $\mathit{75}$ | $\mathit{40}$ | $\mathit{19}$ | $\mathit{16}$ | $\mathit{78.7\%}$ |
| Stage III (5 Non-Affine Families) | Non-Affine | $26$ | $16$ | $6$ | $4$ | $84.6\%$ |
| **Grand Total** | **Both Tracks** | $\mathbf{101}$ | $\mathbf{56}$ | $\mathbf{25}$ | $\mathbf{20}$ | $\mathbf{80.2\%}$ |

Table 3 summarizes all $101$ audited pairs.  Across both discovery tracks, $81$ of $101$ pairs ($80.2\%$) have no direct OEIS link, and $56$ ($55.4\%$) are completely unlinked in the scanned outgoing fields at both $0$-hop and $1$-hop distance.  Importantly, the $20$ `ALREADY_LINKED` hits serve as *positive controls* confirming that the pipeline rediscovers genuine literature connections—for example, Stage I independently rediscovered Colin Defant's 2019 binomial-transform conjecture linking quarter-plane walks [A151347](https://oeis.org/A151347) to valid hook configurations of $312$-avoiding permutations [A307786](https://oeis.org/A307786) [18], which was subsequently proved by Maya Sankar [39].

### 4.4 Negative Controls and Anatomy of Caught Finite-Prefix Impostors

A central methodological finding of this study is that empirical agreement over $16$, $24$, $34$, or even $54$ consecutive integer terms is insufficient to establish an infinite-domain identity.  We document five distinct failure mechanisms caught and neutralized during our experiments; the two deepest negative controls are visualized in Figure 3.

> **Example 4.1** **(Stage I finite breaks: primary JCF Kolakoski spirals and auxiliary inverse-Euler coins)**.
>
> Exact verification in Stage I eliminated $120$ of $2{,}075$ zero-overlap primary J-fraction pairs ($5.78\%$) as mismatches on exact checking (the archive retains selected examples rather than a complete first-mismatch index ledger); separately, the auxiliary inverse-Euler J-fraction probe surfaced its own finite-prefix break:
>
> (a) *Primary JCF mismatch—spiral array versus binomial Kolakoski* ([A331349](https://oeis.org/A331349) $\leftrightarrow$ [A054355](https://oeis.org/A054355)): among the $120$ primary J-fraction breaks, the square-spiral RUNS-transform sequence [A331349](https://oeis.org/A331349) collided with the binomial transform of the Kolakoski sequence [A054355](https://oeis.org/A054355) ($c = 1, \lambda = 0$) and matched $20$ of $32$ common terms (and similarly matched the inverse binomial transform [A397648](https://oeis.org/A397648) for $20$ of $36$ terms) before diverging at zero-based index $20$.
>
> (b) *Auxiliary inverse-Euler hit—coin change versus characteristic function of squares* ([A000008](https://oeis.org/A000008) $\leftrightarrow$ [A010052](https://oeis.org/A010052)): outside the $120$ primary JCF mismatches, Stage I's auxiliary inverse-Euler probe matched the number of ways to make change for $n$ cents using coins of $\{1, 2, 5, 10\}$ cents, whose OGF $\prod_{d \in \{1,2,5,10\}} (1 - x^d)^{-1}$ has $1$-indexed inverse Euler transform $b_n = \mathbf{1}_{n \in \{1,2,5,10\}}$.  Re-indexed from $0$ as $(b_{k+1})_{k=0}^{15}$, its nonzero indices are $\{0, 1, 4, 9\} = \{0^2, 1^2, 2^2, 3^2\}$, agreeing identically on the entire $16$-term window $0 \le k \le 15$ with the characteristic function of squares [A010052](https://oeis.org/A010052) and breaking precisely at $k = 16 = 4^2$ (where $\mathrm{A010052}(16) = 1$ while $b_{17} = 0$).

> **Proposition 4.2** **(Stage II finite-domain negative control: [A004729](https://oeis.org/A004729) $\leftrightarrow$ [A117998](https://oeis.org/A117998) terminates at $n = 32$)**.
>
> Let $a(n) = \mathrm{A004729}(n)$ ($0 \le n \le 31$) be the finite sequence of sorted positive divisors of $2^{32} - 1$, and let $b(n) = \mathrm{A117998}(n)$ ($n \ge 0$) be the infinite sequence of decimal integers formed by the $n$-th generation of the Rule $102$ elementary cellular automaton.  Then:
>
> (a) $b(n) = 2^n a(n)$ holds identically at every index $0 \le n \le 31$ where both OEIS sequences are defined—encompassing all $23/23$ common terms stored in `stripped.gz`;
>
> (b) an infinite-domain identification is rejected at $n = 32$ because [A004729](https://oeis.org/A004729) has domain $\{0, \dots, 31\}$ (exactly $32$ divisors of $2^{32} - 1$, flagged `fini` in the OEIS, irrespective of the primality of later Fermat numbers, although $F_5 = 2^{32} + 1 = 641 \times 6{,}700{,}417$ is also composite), whereas [A117998](https://oeis.org/A117998) continues infinitely with
>
>
> $$
> \mathrm{A117998}(32) \;=\; 2^{32} (2^{32} + 1) \;=\; 18{,}446{,}744{,}078{,}004{,}518{,}912,
> $$
>
>   creating a numerical discrepancy only under zero-extension of [A004729](https://oeis.org/A004729) past index $31$.

*Proof.* By Rule $102$'s additive linearity over $\mathbb{F}_2$, the $n$-th generation polynomial is $(1 + x)^n \bmod 2$ evaluated at $x = 2$ and shifted by $2^n$ (equivalently $b(n) = 2^n \cdot \mathrm{A001317}(n)$).  Writing $n = \sum_{j \ge 0} n_j 2^j$ in binary ($n_j \in \{0, 1\}$), Lucas's theorem gives

$$
\mathrm{A001317}(n) \;=\; \prod_{j :\, n_j = 1} \bigl(2^{2^j} + 1\bigr) \;=\; \prod_{j :\, n_j = 1} F_j,
$$

where $F_j = 2^{2^j} + 1$ is the $j$-th Fermat number.  Because $F_0 = 3$, $F_1 = 5$, $F_2 = 17$, $F_3 = 257$, and $F_4 = 65{,}537$ are five distinct primes satisfying $2^{32} - 1 = \prod_{j=0}^{4} F_j$, the fixed integer $2^{32} - 1$ has exactly $2^5 = 32$ positive divisors, given by the squarefree products $\prod_{j \in S} F_j$ ($S \subseteq \{0,1,2,3,4\}$).  Moreover, since $\prod_{j=0}^{k-1} F_j = 2^{2^k} - 1 = F_k - 2 < F_k$ for every $k \ge 1$, ordering subsets $S$ by their binary integer $n = \sum_{j \in S} 2^j$ automatically sorts these $32$ divisors in strictly increasing order.  Hence $a(n) = \mathrm{A001317}(n)$ and $b(n) = 2^n a(n)$ for all $0 \le n \le 31$, matching all $23$ stored terms of [A117998](https://oeis.org/A117998).  At $n = 32$, however, [A004729](https://oeis.org/A004729) has no term (domain termination at length $32$, whereas in the related constructible-polygon interpretation $F_5 = 641 \times 6{,}700{,}417$ fails to be prime), while $b(32) = 2^{32} F_5 = 18{,}446{,}744{,}078{,}004{,}518{,}912$. $\square$

Proposition 4.2 was the sole rejected infinite-domain candidate among the $18$ unlinked Stage II pairs (Rank $6$ of `oeis_harvest_results.json`), serving as a clean *finite-domain negative control* that motivated automatic `fini`-keyword checking in Wave 2; the remaining $17/18$ pairs were proved for all $n \to \infty$ (Section 5).  In sharp contrast to this domain-termination rejection, our Wave 2 harvest uncovered a genuinely *infinite-domain*, completely unlinked pair carrying zero `fini` keywords that matches all $34/34$ published OEIS terms—and $54$ consecutive terms in total—before producing two unequal OEIS values at term $55$.

> **Proposition 4.3** **(Wave 2 $54$-term prime-difference impostor: [A137489](https://oeis.org/A137489) $\leftrightarrow$ [A379542](https://oeis.org/A379542))**.
>
> Let $a(m) = \mathrm{A137489}(m)$ ($m \ge 1$, $a(1) = 12{,}288$) be the increasing sequence of positive integers with exactly $26$ divisors, and let $b(k) = \mathrm{A379542}(k)$ ($k \ge 0$, $b(0) = 3$) be the second term of the $k$-th forward differences of the prime numbers,
>
> $$
> b(k) \;=\; \sum_{j=0}^{k} (-1)^{k-j} \binom{k}{j} p_{j+2},
> $$
>
> where $p_1 = 2, p_2 = 3, p_3 = 5, \dots$ are the primes.  Define the normalized $(-1)$-binomial transform of $a$ by
>
> $$
> \tilde{a}(k) \;:=\; \sum_{j=0}^{k} (-1)^{k-j} \binom{k}{j} \frac{a(j+1)}{a(1)} \qquad (k \ge 0).
> $$
>
> Then $\tilde{a}(k) = b(k)/3$ holds identically for all $0 \le k \le 53$ ($54$ consecutive terms, encompassing all $34/34$ published OEIS terms of both sequences), and fails for the first time at $k = 54$ with exact discrepancy
>
> $$
> \tilde{a}(54) - \frac{b(54)}{3} \;=\; \frac{3^{12} \cdot 2 - 2^{12} \cdot 263}{12{,}288} \;=\; -\frac{14{,}366}{12{,}288} \;=\; -\frac{7{,}183}{6{,}144}.
> $$

*Proof.* Because $26 = 2 \cdot 13$ is semiprime, a positive integer $N$ has $\tau(N) = 26$ if and only if $N = p^{25}$ for some prime $p$, or $N = p^{12} q$ for distinct primes $p \neq q$.  The smallest prime power of the first type is $2^{25} = 33{,}554{,}432$, and the smallest number of the second type with $p \ge 3$ is

$$
3^{12} \cdot 2 \;=\; 531{,}441 \cdot 2 \;=\; 1{,}062{,}882.
$$

For $p = 2$, the numbers $2^{12} q = 4{,}096\, q$ run over all odd primes $q = p_2, p_3, \dots$.  Since

$$
\frac{3^{12} \cdot 2}{2^{12}} \;=\; \frac{1{,}062{,}882}{4{,}096} \;=\; 259.49267578125,
$$

and the $55$-th and $56$-th primes are $p_{55} = 257 < 259.49 < 263 = p_{56}$, every term $a(j+1)$ for $0 \le j \le 53$ is strictly of the form $2^{12} p_{j+2}$ (reaching $a(54) = 4{,}096 \cdot 257 = 1{,}052{,}672$).  Dividing by $a(1) = 4{,}096 \cdot 3 = 12{,}288$ therefore gives $a(j+1)/a(1) = p_{j+2}/3$ for all $0 \le j \le 53$, whose $(-1)$-binomial transform is identically $b(k)/3$ for every $0 \le k \le 53$.  At $j = 54$ ($55$-th term), however, $3^{12} \cdot 2 = 1{,}062{,}882$ overtakes $2^{12} \cdot 263 = 1{,}077{,}248$, so $a(55) = 1{,}062{,}882$ replaces $2^{12} p_{56}$, producing the exact $k = 54$ discrepancy $(a(55) - 2^{12} p_{56})/12{,}288 = -14{,}366 / 12{,}288 = -7{,}183 / 6{,}144$. $\square$

![Figure 3](figures/fig4_impostor_divergence.png)

*Figure 3.* Anatomy of the two flagship deep negative controls that matched all common published OEIS terms.  *Left* (a): finite-domain negative control [A004729](https://oeis.org/A004729) (the $32$ divisors of $2^{32}-1$, domain $\{0,\dots,31\}$) versus [A117998](https://oeis.org/A117998) (Rule $102$ cellular automaton, $s = 2$) agree at all $23/23$ common stored terms and all $32$ defined indices $0 \le n \le 31$, rejecting an infinite-domain identification at $n = 32$ because [A004729](https://oeis.org/A004729) ends at $n = 31$ (`fini`) while [A117998](https://oeis.org/A117998) continues with $2^{32} F_5$ ($F_5 = 641 \times 6{,}700{,}417$; Proposition 4.2).  *Right* (b): infinite-domain numerical impostor [A137489](https://oeis.org/A137489) (numbers with $26$ divisors) versus the $(-1)$-binomial dual of [A379542](https://oeis.org/A379542) ($4{,}096\, p_{k+2}$) agree identically for $54$ consecutive terms ($k = 0, \dots, 53$, covering all $34/34$ published OEIS terms) before $3^{12} \cdot 2 = 1{,}062{,}882$ overtakes $2^{12} \cdot 263 = 1{,}077{,}248$ at $k = 54$ (Proposition 4.3).

> **Example 4.4** **(Non-affine finite-prefix kills: Gregorian leap days versus $q$-Catalan)**.
>
> Across the seven non-affine sub-families, exact `Fraction` checking eliminated $6{,}956$ directed modular collisions as mismatches on exact checking (the archived JSON retains $20$ illustrative `OGF_REVERSION` mismatch examples rather than a complete first-mismatch index ledger across all $6{,}956$ records).  Illustrative archived near-misses include [A131921](https://oeis.org/A131921) (years between consecutive Gregorian leap days) colliding under `OGF_REVERSION` ($r = 1, s = -1/2$) with [A090192](https://oeis.org/A090192) (Carlitz–Riordan $q$-Catalan numbers for $q = -1$) for $24$ of $40$ tested terms before diverging, and the set-partition family [A274865](https://oeis.org/A274865), [A274866](https://oeis.org/A274866), [A274867](https://oeis.org/A274867) colliding with [A090192](https://oeis.org/A090192) ($r = 1, s = -1$) for $17$, $19$, and $21$ of $35$ terms, respectively.

> **Example 4.5** **(Self-caught exponent bug in `OGF_CONV_POWER`: [A032121](https://oeis.org/A032121) $\leftrightarrow$ [A049332](https://oeis.org/A049332))**.
>
> Beyond catching mathematical coincidences, mandatory symbolic verification caught a genuine indexing bug in our initial implementation of `OGF_CONV_POWER`.  Recall from (3.8) that the logarithmic derivative array `ld` stores $[x^{i+1}] L(x) = c_{i+1}$ at $0$-based index $i$, so matching $`ld`_1[i] = r s^i `ld`_2[i]$ means $c_n^{(1)} = (r/s) s^n c_n^{(2)}$ and therefore $F_1(x) = F_2(sx)^{r/s}$.  Our first run mistakenly filtered trivial powers using $r \neq 1$ instead of $p = r/s \neq 1$, allowing pure $x \mapsto s x$ scalings with $r = s \neq 1$ to pass.  When we audited the high-ranked candidate [A032121](https://oeis.org/A032121) (reversible $n$-bead strings in $4$ colors, G.f. $(1 - 10x^2)/((1 - 4x)(1 - 4x^2))$) against [A049332](https://oeis.org/A049332) (conjugacy classes in the Clifford group $\mathrm{CL}(n)$, G.f. $(2 - 5x^2)/((1 - x^2)(1 - 2x))$), SymPy immediately revealed $r = 2, s = 2 \implies p = r/s = 1$, i.e., $F_{\text{A032121}}(x) = \frac{1}{2} F_{\text{A049332}}(2x)$—a pure scaling of degree-$3$ rational generating functions (excluded from Stage I only by Proposition 2.4).  Fixing the filter to $p = r/s \neq 1$ changed the `OGF_CONV_POWER` filter output from $365$ candidates under the buggy rule to $207$ genuine non-trivial convolution-power hits (all missed by Track A's depth-$8$ J-fraction scale key), illustrating a repaired exclusion rule rather than an additional mismatch counter.

Taken together, Examples 4.1–4.5 and Propositions 4.2–4.3 establish why our discovery architecture treats modular hashing and full-length exact checking strictly as candidate generation, insisting on formal symbolic proof (Sections 5–6) before claiming any identity for all $n$.

## 5. Formally Proved Cross-Domain Theorems

As the finite-prefix impostors analyzed in Section 4 demonstrate, even exact agreement across every published term of two OEIS entries provides only heuristic evidence for an identity. To separate genuine mathematical equivalences from prolonged coincidences, each candidate pair selected for the Stage I (Cycle 2) and Stage II (Cycle 3) Jacobi continued fraction proof ledgers was subjected to symbolic all-$n$ verification. Specifically, our verification suite takes the published or derived generating functions, closed forms, algebraic equations, or differential operators for both sequences, checks their finite Taylor expansions against the cached OEIS prefixes to catch transcription errors, and symbolically verifies equivalence under the reconstructed affine or scale-affine transformation with exact zero residual (while clearly distinguishing this symbolic equivalence certification from external combinatorial or enumerative derivations of the input formulas).

### 5.1 Complete Formal Proof Ledgers

In Stage I, twelve high-scoring cross-domain Jacobi continued fraction pairs (ten primary, two scale-invariant) were audited against live OEIS records. One pair ([A151347](https://oeis.org/A151347) $\leftrightarrow$ [A307786](https://oeis.org/A307786)) was already cross-referenced, independently rediscovering Defant's 2019 binomial-transform conjecture [18], subsequently proved by Sankar [39]. A second pair ([A187848](https://oeis.org/A187848) $\leftrightarrow$ [A233824](https://oeis.org/A233824)) was directly unlinked but shared the parent sequence [A003319](https://oeis.org/A003319) and was set aside from the ten-pair Stage I proof ledger. All ten remaining directly unlinked pairs—including all six completely unlinked pairs, spanning non-D-finite quarter-plane walks [9] and $1342$-avoiding permutations [6]—were formally verified for all $n \ge 0$, as summarized in Table 4. Note that three of these unlinked OEIS pairs independently rediscover relations with prior literature derivations: [A151363](https://oeis.org/A151363) $\leftrightarrow$ [A281784](https://oeis.org/A281784) was previously derived by Bouvel, Guerrini, Rechnitzer, and Rinaldi [13, eqs. (17)–(18) and Lemma 26] (who insert two colors of idle step; both OEIS records cite [9] in their external links while sharing zero A-number references), and both [A059710](https://oeis.org/A059710) $\leftrightarrow$ [A108307](https://oeis.org/A108307) and the central binomial factor [A151366](https://oeis.org/A151366) $\leftrightarrow$ [A001181](https://oeis.org/A001181) were previously proved by Bostan, Tirrell, Westbury, and Zhang [10], as detailed in Section 5.2.

**Table 4.** Formal all-$n$ proof ledger for the ten directly unlinked cross-domain pairs proved in Stage I (Cycle 2). Link status distinguishes completely unlinked pairs (Comp., zero direct or 1-hop shared references) from directly unlinked pairs sharing one intermediate sequence (Dir.).

| Pair | Link | $(s, c, \lambda)$ | Domains Bridged | Terms | Proof Method |
| :--- | :--- | :--- | :--- | ---: | :--- |
| [A045743](https://oeis.org/A045743) $\leftrightarrow$ [A236339](https://oeis.org/A236339) | Comp. | $(1,0,-1)$ | Noncrossing graphs / 2D algebra | 21/21 | Quartic alg. eq. |
| [A059712](https://oeis.org/A059712) $\leftrightarrow$ [A369432](https://oeis.org/A369432) | Comp. | $(1,-1,0)$ | Directed animals / Dyck catast. | 25/25 | Radical G.f. |
| [A151366](https://oeis.org/A151366) $\leftrightarrow$ [A217216](https://oeis.org/A217216) | Comp. | $(1,2,-1)$ | Quarter-plane walks / Baxter alg. | 24/24 | D-finite ODE + INV. |
| [A151363](https://oeis.org/A151363) $\leftrightarrow$ [A281784](https://oeis.org/A281784) | Comp. | $(1,2,0)$ | 5-step walks / vincular perms. | 30/30 | Step-set bijection |
| [A022558](https://oeis.org/A022558) $\leftrightarrow$ [A194729](https://oeis.org/A194729) | Comp. | $(-4,32,-27)$ | $1342$-avoid. perms. / 9-ary words | 19/19 | Radical G.f. |
| [A130783](https://oeis.org/A130783) $\leftrightarrow$ [A292029](https://oeis.org/A292029) | Comp. | $(2,0,0)$ | Max perm. diff. / folded cube | 25/25 | Closed-form G.f. |
| [A059710](https://oeis.org/A059710) $\leftrightarrow$ [A108307](https://oeis.org/A108307) | Dir. ([A000108](https://oeis.org/A000108)) | $(1,1,0)$ | $G_2$ invariants / 3-nc. partitions | 25/25 | D-finite ODE |
| [A073157](https://oeis.org/A073157) $\leftrightarrow$ [A258973](https://oeis.org/A258973) | Dir. ([A000108](https://oeis.org/A000108)) | $(1,1,0)$ | Schröder paths / $\lambda$-terms | 23/23 | Quadratic alg. eq. |
| [A233389](https://oeis.org/A233389) $\leftrightarrow$ [A372310](https://oeis.org/A372310) | Dir. ([A000139](https://oeis.org/A000139)) | $(1,0,2)$ | Ternary trees / $1324$-avoid. | 25/25 | Rational in [A000139](https://oeis.org/A000139) |
| [A039919](https://oeis.org/A039919) $\leftrightarrow$ [A280891](https://oeis.org/A280891) | Dir. ([A000108](https://oeis.org/A000108)) | $(1,-1,0)$ | Catafusenes / nc. partitions | 26/26 | Radical G.f. |

In Stage II, all 18 unlinked twins surfaced by the expanded Cycle 3 cross-domain harvest (13 completely unlinked and 5 directly unlinked) were resolved exhaustively. Seventeen of the eighteen—including all 13/13 completely unlinked pairs—were proved symbolically for all $n$ across nine distinct symbolic techniques: radical generating-function rationalization (6), algebraic resultant elimination with nonvanishing Jacobian branch certification (3), modified Bessel exponential generating functions (2), mixed E.g.f.–O.g.f. bridging (1), modular $\Gamma_0(2)$ Picard–Fuchs differential algebra (1), Riccati ODE equivalence (1), rational generating functions (1), closed-form binomial inversion (1), and closed-form scaling (1). The sole remaining pair (Rank 6, [A004729](https://oeis.org/A004729) $\leftrightarrow$ [A117998](https://oeis.org/A117998)) was resolved as a finite-domain negative control: the two sequences agree on all $32$ defined indices $0 \le n \le 31$, rejecting an infinite-domain identification at $n = 32$ where [A004729](https://oeis.org/A004729) terminates (`fini`, the $32$ divisors of $2^{32}-1$; $F_5 = 2^{32}+1 = 641 \times 6{,}700{,}417$ is also composite), as detailed in Proposition 4.2. Table 5 records the complete 18-row resolution ledger.

**Table 5.** Complete 18-row resolution ledger for all unlinked Stage II (Cycle 3) cross-domain twins. Ranks correspond to the pre-audit cross-domain distance ranking; 17 pairs are symbolically proved equivalent for all $n$ with exact zero residual, and Rank 6 is rejected as an infinite-domain bridge at $n=32$ (finite-domain negative control).

| Rk | Pair | Link | $(s, c, \lambda)$ | Terms | Verdict | Proof Technique |
| ---: | :--- | :--- | :--- | :--- | ---: | :--- |
| 1 | [A138378](https://oeis.org/A138378) $\leftrightarrow$ [A074664](https://oeis.org/A074664) | Dir. ([A000110](https://oeis.org/A000110)) | $(1,-1,-1)$ | 24/24 | Proved | E.g.f.–O.g.f. bridge |
| 2 | [A262543](https://oeis.org/A262543) $\leftrightarrow$ [A218186](https://oeis.org/A218186) | Comp. | $(1,4,0)$ | 24/24 | Proved | Radical G.f. |
| 3 | [A006026](https://oeis.org/A006026) $\leftrightarrow$ [A052706](https://oeis.org/A052706) | Comp. | $(1,-1,0)$ | 24/24 | Proved | Algebraic resultant |
| 5 | [A053175](https://oeis.org/A053175) $\leftrightarrow$ [A202814](https://oeis.org/A202814) | Dir. ([A081085](https://oeis.org/A081085)) | $(\tfrac12,-2,0)$ | 20/20 | Proved | E.g.f. Bessel |
| 6 | [A004729](https://oeis.org/A004729) $\leftrightarrow$ [A117998](https://oeis.org/A117998) | Dir. ([A001317](https://oeis.org/A001317)) | $(2,0,0)$ | 23/23 | **Finite** ($n=32$) | Finite-domain ($F_5$) |
| 8 | [A005149](https://oeis.org/A005149) $\leftrightarrow$ [A308836](https://oeis.org/A308836) | Comp. | $(1,64,0)$ | 16/16 | Proved | Modular Picard–Fuchs |
| 9 | [A005412](https://oeis.org/A005412) $\leftrightarrow$ [A274844](https://oeis.org/A274844) | Dir. ([A005411](https://oeis.org/A005411)) | $(2,0,2)$ | 17/17 | Proved | Riccati ODE |
| 10 | [A035601](https://oeis.org/A035601) $\leftrightarrow$ [A209404](https://oeis.org/A209404) | Comp. | $(1,1,0)$ | 26/26 | Proved | Rational G.f. |
| 11 | [A008269](https://oeis.org/A008269) $\leftrightarrow$ [A186246](https://oeis.org/A186246) | Comp. | $(-2,2,0)$ | 16/16 | Proved | Closed-form binomial |
| 12 | [A045890](https://oeis.org/A045890) $\leftrightarrow$ [A127540](https://oeis.org/A127540) | Comp. | $(1,-1,0)$ | 25/25 | Proved | Radical G.f. |
| 13 | [A038151](https://oeis.org/A038151) $\leftrightarrow$ [A088218](https://oeis.org/A088218) | Comp. | $(1,1,-1)$ | 27/27 | Proved | Radical G.f. |
| 14 | [A138541](https://oeis.org/A138541) $\leftrightarrow$ [A145870](https://oeis.org/A145870) | Comp. | $(-1,1,0)$ | 25/25 | Proved | E.g.f. Bessel (Watson) |
| 15 | [A026945](https://oeis.org/A026945) $\leftrightarrow$ [A218045](https://oeis.org/A218045) | Comp. | $(1,-1,1)$ | 21/21 | Proved | Algebraic resultant |
| 16 | [A194730](https://oeis.org/A194730) $\leftrightarrow$ [A220910](https://oeis.org/A220910) | Comp. | $(-\tfrac13,12,-\tfrac{32}{3})$ | 18/18 | Proved | Radical G.f. |
| 17 | [A166587](https://oeis.org/A166587) $\leftrightarrow$ [A386670](https://oeis.org/A386670) | Comp. | $(2,6,1)$ | 22/22 | Proved | Radical G.f. |
| 18 | [A030980](https://oeis.org/A030980) $\leftrightarrow$ [A121545](https://oeis.org/A121545) | Comp. | $(1,2,-1)$ | 21/21 | Proved | Algebraic resultant |
| 20 | [A069731](https://oeis.org/A069731) $\leftrightarrow$ [A151483](https://oeis.org/A151483) | Comp. | $(-1,6,0)$ | 23/23 | Proved | Radical G.f. |
| 24 | [A055303](https://oeis.org/A055303) $\leftrightarrow$ [A380082](https://oeis.org/A380082) | Dir. (2 refs) | $(2,0,0)$ | 18/18 | Proved | Closed-form scaling |

### 5.2 Six Deep Cross-Domain Bridges

We now present self-contained proofs of the six deepest cross-domain equivalences established in Tables 4 and 5, spanning compact Lie groups and random matrices, modular forms and Picard–Fuchs equations, perturbative quantum electrodynamics, algebraic operads, quarter-plane lattice walks, and exceptional Lie invariant theory.

> **Theorem 5.1** **(Symplectic random matrices and reverse-complement involutions)**.
>
> Let $a_n = \mathrm{A138541}(n) = \mathbb{E}_{A \in \operatorname{USp}(6)}[(\operatorname{tr} A^2)^n]$ be the $n$-th moment of $\operatorname{tr}(A^2)$ for a Haar-random matrix $A \in \operatorname{USp}(6)$, and let $b_n = \mathrm{A145870}(n)$ be the number of involutions of length $2n$ that are invariant under the reverse-complement map and avoid decreasing subsequences of length $8$. Then for every integer $n \ge 0$,
>
> $$
> b_n \;=\; \sum_{k=0}^{n} (-1)^k \binom{n}{k} a_k \;=\; \mathbb{E}_{A \in \operatorname{USp}(6)}\!\bigl[(1 - \operatorname{tr} A^2)^n\bigr].
> $$

*Proof.* By the Weyl integration formula on the compact symplectic group $\operatorname{USp}(2g)$ with $g=3$ (cf. [20, 30]), the moment generating function $E_{\operatorname{USp}(6)}(t) = \sum_{n \ge 0} a_n t^n/n!$ is the $3 \times 3$ Hankel determinant

$$
E_{\operatorname{USp}(6)}(t) = \det\!\bigl[F_{i+j-2}(t)\bigr]_{1 \le i,j \le 3},
$$

where

$$
F_m(t) = \sum_{j=0}^{m} \binom{m}{j}\bigl(B_{(2j-m)/2}(t) - B_{(2j-m+2)/2}(t)\bigr),
$$

with $B_\nu(t) = I_\nu(2t)$ (the modified Bessel function of the first kind) when $\nu \in \mathbb{Z}$ and $B_\nu(t) = 0$ otherwise. Using the symmetry $I_{-k}(z) = I_k(z)$ and the contiguous recurrence $I_{k+1}(2t) = I_{k-1}(2t) - \frac{k}{t}I_k(2t)$ to express every $F_m$ in terms of $I_0 = I_0(2t)$ and $I_1 = I_1(2t)$, we obtain explicitly:

$$
\begin{gathered}
F_0(t) = I_0 - I_1, \qquad F_1(t) = 0, \qquad F_2(t) = \frac{I_1}{t}, \\
F_3(t) = 0, \qquad F_4(t) = \frac{2\bigl(t I_0 + t I_1 - I_1\bigr)}{t^2}.
\end{gathered}
$$

Because $F_1 = F_3 = 0$, the Hankel matrix $[F_{i+j-2}(t)]_{1 \le i,j \le 3}$ decouples into a $1\times 1$ block $F_2(t)$ and a $2 \times 2$ block, giving

$$
E_{\operatorname{USp}(6)}(t) = F_2(t)\bigl(F_0(t)F_4(t) - F_2(t)^2\bigr).
$$

Applying the signed binomial transformation $(s=-1, c=1)$ in exponential generating function space replaces $E_{\operatorname{USp}(6)}(t)$ by $e^t E_{\operatorname{USp}(6)}(-t)$. Since $I_0(-2t) = I_0(2t)$ and $I_1(-2t) = -I_1(2t)$, we have $F_2(-t) = I_1/t$, $F_0(-t) = I_0 + I_1$, and $F_4(-t) = \frac{2I_1}{t^2} - \frac{2(I_0 - I_1)}{t}$. Substituting these into the determinant factorization yields

$$
\begin{aligned}
e^t E_{\operatorname{USp}(6)}(-t)
&= \left(e^t\,\frac{I_1(2t)}{t}\right)\left[(I_0 + I_1)\!\left(\frac{2I_1}{t^2} - \frac{2(I_0 - I_1)}{t}\right) - \frac{I_1^2}{t^2}\right]   \\
&= \left(e^t\,\frac{I_1(2t)}{t}\right)\left[\frac{I_1^2}{t^2} + \frac{2 I_0 I_1}{t^2} - \frac{2(I_0^2 - I_1^2)}{t}\right]. \tag{5.2}
\end{aligned}
$$

The first factor is the exponential generating function $E_M(t) = \sum_{n \ge 0} M_n t^n/n!$ of the Motzkin numbers $M_n = \mathrm{A001006}(n)$, since $[t^n/n!]\bigl(e^t I_1(2t)/t\bigr) = \sum_{j=0}^{\lfloor n/2\rfloor}\binom{n}{2j} C_j = M_n$.

To extract the coefficients of the bracketed factor $Q(t)$ in (5.2), observe its parity decomposition: $Q_{\mathrm{even}}(t) = I_1(2t)^2/t^2$ is even in $t$, whereas $Q_{\mathrm{odd}}(t) = \frac{2I_0 I_1}{t^2} - \frac{2I_0^2}{t} + \frac{2I_1^2}{t}$ is odd in $t$. By Watson's product formula for modified Bessel functions [49, §5.41], for nonnegative integers $\mu,\nu$,

$$
I_\mu(2t)\,I_\nu(2t) = \sum_{m=0}^{\infty} \frac{(2m+\mu+\nu)!}{m!\,(m+\mu)!\,(m+\nu)!\,(m+\mu+\nu)!}\, t^{2m+\mu+\nu}. \tag{5.3}
$$

Let $C_k = \frac{(2k)!}{k!(k+1)!}$ denote the $k$-th Catalan number. For any even index $j = 2k \ge 0$, applying (5.3) with $(\mu,\nu) = (1,1)$ and $m=k$ gives

$$
(2k)!\,[t^{2k}]Q_{\mathrm{even}}(t) = (2k)!\,\frac{(2k+2)!}{k!\,(k+1)!^2\,(k+2)!} = C_k C_{k+1} = C_{\lfloor (j+1)/2 \rfloor} C_{\lceil (j+1)/2 \rceil}.
$$

For any odd index $j = 2k+1 \ge 1$, applying (5.3) to the three terms of $Q_{\mathrm{odd}}(t)$ with $(\mu,\nu,m) \in \{(0,1,k+1),(0,0,k+1),(1,1,k)\}$ gives

$$
\begin{aligned}
(2k+1)!\,[t^{2k+1}]Q_{\mathrm{odd}}(t)
&= 2(2k+1)!\left(\frac{(2k+3)!}{(k+1)!^2(k+2)!^2} - \frac{(2k+2)!}{(k+1)!^4} + \frac{(2k+2)!}{k!(k+1)!^2(k+2)!}\right)  \\
&= 2(2k+1)!\,\frac{(2k+2)!}{(k+1)!^2(k+2)!^2}\Bigl((2k+3) - (k+2)^2 + (k+1)(k+2)\Bigr)  \\
&= 2(2k+1)!\,(k+1)\,\frac{(2k+2)!}{(k+1)!^2(k+2)!^2} = \left(\frac{(2k+2)!}{(k+1)!(k+2)!}\right)^2 = C_{k+1}^2,
\end{aligned}
$$

which again equals $C_{\lfloor (j+1)/2 \rfloor} C_{\lceil (j+1)/2 \rceil}$. Multiplying the exponential generating functions $E_M(t)$ and $Q(t)$ therefore gives

$$
[t^n/n!]\bigl(e^t E_{\operatorname{USp}(6)}(-t)\bigr) = \sum_{j=0}^{n} \binom{n}{j} C_{\lfloor (j+1)/2 \rfloor} C_{\lceil (j+1)/2 \rceil} M_{n-j},
$$

which coincides identically with Egge's exact enumeration formula for $b_n = \mathrm{A145870}(n)$ [21, §7, Theorem 7.2(i)] (also recorded on [A145870](https://oeis.org/A145870)). $\square$

> **Theorem 5.2** **(Modular $\Gamma_0(2)$ Hauptmodul reversion and the Ramanujan signature-4 nome)**.
>
> Let $\mathrm{A005149}(n)$ ($n \ge 1$) be the series reversion of the $\Gamma_0(2)$ Hauptmodul $h(q) = \eta(2\tau)^{24}/\eta(\tau)^{24} = q \prod_{k \ge 1}(1+q^k)^{24}$ (where $q = e^{2\pi i \tau}$), so that $q = \sum_{n \ge 1}\mathrm{A005149}(n)\,h(q)^n$ [32]. Let $\mathrm{A308836}(n)$ ($n \ge 0$, with $\mathrm{A308836}(0)=0$) be the nome coefficients $q = \exp(T_C/T_R) = \sum_{n \ge 0}\mathrm{A308836}(n)(x/64)^n$ determined by the canonical Frobenius basis $(T_R, T_C)$ of the Ramanujan signature-$4$ Picard–Fuchs equation
>
> $$
> 3T - \frac{d}{dx}\!\left(16 x(1-x)\frac{dT}{dx}\right) = 0
> $$
>
> at $x = 0$, normalized by $T_R(0) = 1$ and $T_C(x) = T_R(x)\log(x/64) + O(x)$ (equivalently $q \sim x/64$ as $x \to 0$) [4, 1]. Then for every integer $n \ge 1$,
>
> $$
> \mathrm{A308836}(n) = \sum_{k=1}^{n} \binom{n-1}{k-1} 64^{n-k}\,\mathrm{A005149}(k).
> $$

*Proof.* Consider the level-$2$ modular forms on $\Gamma_0(2)$ defined by the Dedekind eta quotients

$$
f_1(\tau) = \frac{\eta(\tau)^{16}}{\eta(2\tau)^8} = 1 - 16q + 112q^2 - \cdots, \qquad
f_2(\tau) = \frac{\eta(2\tau)^{16}}{\eta(\tau)^8} = q + 8q^2 + 28q^3 + \cdots,
$$

both belonging to $M_4(\Gamma_0(2))$, together with the weight-$2$ holomorphic modular form $A(\tau) = 2E_2(2\tau) - E_2(\tau) = 1 + 24q + 24q^2 + \cdots \in M_2(\Gamma_0(2))$, where $E_2(\tau) = 1 - 24\sum_{m \ge 1}\sigma_1(m)q^m$ and $E_4(\tau) = 1 + 240\sum_{m \ge 1}\sigma_3(m)q^m$. Because $[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(2)] = 3$, the Sturm bound [47] for $M_4(\Gamma_0(2))$ is

$$
\frac{4}{12}\,[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(2)] = 1.
$$

Thus any identity among elements of $M_4(\Gamma_0(2))$ holds identically on the upper half-plane once it is verified through the coefficient of $q^1$. Direct comparison of the $q^0$ and $q^1$ coefficients (and machine-checked in `verify_all_theorems.py` across $29$ coefficients $q^0, \dots, q^{28}$, alongside $28$ total transformed bridge coefficients—$12$ beyond the $16$ cached terms) proves the three exact weight-$4$ identities:

$$
A(\tau)^2 = f_1(\tau) + 64 f_2(\tau), \qquad
E_4(\tau) = f_1(\tau) + 256 f_2(\tau), \qquad
E_4(2\tau) = f_1(\tau) + 16 f_2(\tau). \tag{5.6}
$$

Note in particular that $h(q) = f_2(\tau)/f_1(\tau)$. Set $z = x/64$ and define the Möbius parameter

$$
x \;=\; \frac{64 h(q)}{1 + 64 h(q)} \;=\; \frac{64 f_2}{f_1 + 64 f_2} \;=\; \frac{64 f_2}{A^2},
$$

so that $h(q) = \frac{z}{1 - 64z}$. Under this substitution, the $q$-expansion of $q$ in powers of $z = x/64$ is precisely the $64$-binomial transform of $\mathrm{A005149}$:

$$
q = \sum_{k=1}^{\infty} \mathrm{A005149}(k)\left(\frac{z}{1 - 64z}\right)^k
= \sum_{n=1}^{\infty} \left(\sum_{k=1}^{n} \binom{n-1}{k-1} 64^{n-k}\,\mathrm{A005149}(k)\right) z^n.
$$

It remains to verify that $T_R = \sqrt{A(\tau)}$ and $T_C = (\log q)\sqrt{A(\tau)}$ form the canonical Frobenius basis of (5.4) at $x=0$. Let $D = q\frac{d}{dq}$, and write $P = E_2(\tau) = 2Q - A$ and $Q = E_2(2\tau)$. By Ramanujan's differential identity $D E_2(\tau) = (E_2(\tau)^2 - E_4(\tau))/12$ [36] together with $D\log \eta(\tau) = E_2(\tau)/24$ and the relations (5.6), the derivation $D$ acts on the generators $(A, Q, f_2)$ by

$$
\begin{aligned}
D P &= \frac{P^2 - (A^2 + 192 f_2)}{12}, &
D Q &= \frac{Q^2 - (A^2 - 48 f_2)}{6},  \\
D A &= 2\,DQ - DP = \frac{AQ - A^2 + 96 f_2}{3}, &
D f_2 &= \frac{4Q - P}{3}\,f_2 = \frac{A + 2Q}{3}\,f_2.
\end{aligned}
$$

Differentiating $x = 64 f_2/A^2$ via the quotient rule eliminates $Q$ completely:

$$
D x = \frac{64 f_2}{3 A^3}\Bigl(A(A+2Q) - 2(AQ - A^2 + 96 f_2)\Bigr)
= \frac{64 f_2(A^2 - 64 f_2)}{A^3} = x(1-x)A.
$$

Consequently, the Sturm–Liouville flux operator in (5.4) simplifies to

$$
16 x(1-x)\frac{dT}{dx} = \frac{16 x(1-x)}{Dx}\,DT = \frac{16}{A}\,DT.
$$

For $T_R = \sqrt{A}$, this gives $\frac{16}{A}D(\sqrt{A}) = \frac{8\,DA}{A^{3/2}} = \frac{8(AQ - A^2 + 96 f_2)}{3 A^{3/2}}$. Applying $D$ once more in the differential polynomial ring $\mathbb{Q}[A^{\pm 1/2}, Q, f_2]$ yields

$$
D\!\left(\frac{8\,DA}{A^{3/2}}\right) = \frac{192 f_2(A^2 - 64 f_2)}{A^{5/2}} = 3\sqrt{A}\,x(1-x)A = 3 T_R\,Dx,
$$

whence $3 T_R - \frac{d}{dx}(16 x(1-x)\frac{dT_R}{dx}) = 0$. For the logarithmic companion $T_C = (\log q)\,T_R$, since $D(\log q) = 1$, we have

$$
16 x(1-x)\frac{dT_C}{dx} = \frac{16}{A}\bigl(T_R + (\log q)\,DT_R\bigr) = \frac{16}{\sqrt{A}} + (\log q)\cdot 16 x(1-x)\frac{dT_R}{dx}.
$$

Applying $\frac{d}{dx} = \frac{1}{Dx}D$, the two non-logarithmic contributions cancel identically:

$$
D\!\left(\frac{16}{\sqrt{A}}\right) + \frac{16}{A}\,D(\sqrt{A}) = -\frac{8\,DA}{A^{3/2}} + \frac{8\,DA}{A^{3/2}} = 0.
$$

Therefore $T_C$ also satisfies (5.4). At the regular singular point $x=0$, the indicial equation of (5.4) is $r^2 = 0$, so its holomorphic solution normalized by $T_R(0) = 1$ (matching $\sqrt{A} = 1 + 12q + \cdots = 1 + O(x)$) and its logarithmic companion of the form $T_C(x) = T_R(x)\log(x/64) + O(x)$ (matching $(\log q)\sqrt{A}$ because $q = x/64 + O(x^2)$) are unique. Thus $\exp(T_C/T_R) = q$ identically as formal power series in $x/64$, establishing (5.5). $\square$

> **Remark**.
>
> Because both [A005149](https://oeis.org/A005149) and [A308836](https://oeis.org/A308836) had only $16$ nonzero terms in the catalog snapshot, this pair represented the highest risk of a finite-prefix coincidence in the Stage II harvest; Theorem 5.2 confirms that the $16$-term collision reflects an exact modular identity on $\Gamma_0(2)$ rather than a coincidence.

> **Theorem 5.4** **(QED 1PI Feynman diagrams and inverse multinomial transform of $((2n-1)!!)^2$)**.
>
> Let $F_1(x) = \sum_{n \ge 0}\mathrm{A005412}(n+1)x^n$ be the shifted ordinary generating function of the number of nonvanishing one-particle-irreducible (1PI) vacuum polarization or electron self-energy Feynman diagrams of order $2(n+1)$ in quantum electrodynamics [16] (cf. [15] for perturbative diagram enumeration), and let $F_2(z) = \sum_{n \ge 0}\mathrm{A274844}(n+1)z^n$ be the shifted ordinary generating function of the inverse multinomial transform of $((2n-1)!!)^2$. Then as formal power series in $\mathbb{Q}[[z]]$,
>
> $$
> F_2(z) = \frac{F_1(2z)}{1 - 2z\,F_1(2z)}.
> $$

*Proof.* By the zero-dimensional Dyson–Schwinger equation of Cvitanović, Lautrup, and Pearson [16, eq. (3.55)] (cf. [45]), the series $A(x) = x F_1(x) = \sum_{n \ge 1}\mathrm{A005412}(n)x^n$ satisfies $A(x) = x + 2x^2 A'(x) + A(x)^2$. Substituting $A(x) = x F_1(x)$ and dividing by $x$ yields the first-order Riccati differential equation

$$
2x^2 F_1'(x) + (2x - 1)F_1(x) + x F_1(x)^2 + 1 = 0, \qquad F_1(0) = 1. \tag{5.8}
$$

On the other hand, by definition of the inverse multinomial (logarithmic) transform [5], $\mathrm{A274844}(n) = n[z^n]\log Y(z)$ for $n \ge 1$, where

$$
Y(z) = \sum_{n=0}^{\infty} \frac{\bigl((2n-1)!!\bigr)^2}{n!}\,z^n,
$$

so that $F_2(z) = Y'(z)/Y(z)$ with $F_2(0) = 1$. The coefficients $y_n = ((2n-1)!!)^2/n!$ satisfy $(n+1)y_{n+1} = (2n+1)^2 y_n = \bigl(4n(n-1) + 8n + 1\bigr)y_n$, which translates into the linear second-order ODE $4z^2 Y''(z) + (8z - 1)Y'(z) + Y(z) = 0$. Dividing by $Y(z)$ and using $Y''/Y = F_2' + F_2^2$ gives the Riccati equation

$$
4z^2\bigl(F_2'(z) + F_2(z)^2\bigr) + (8z - 1)F_2(z) + 1 = 0, \qquad F_2(0) = 1. \tag{5.9}
$$

Define $\widetilde{F}_1(2z) = \frac{F_2(z)}{1 + 2z F_2(z)}$, which is equivalent to (5.7) with $F_1$ replaced by $\widetilde{F}_1$. Setting $x = 2z$ so that $\frac{d}{dx} = \frac{1}{2}\frac{d}{dz}$, we compute

$$
\frac{d\widetilde{F}_1}{dx} = \frac{1}{2}\,\frac{F_2'(z) - 2 F_2(z)^2}{\bigl(1 + 2z F_2(z)\bigr)^2}.
$$

Substituting $x=2z$, $\widetilde{F}_1$, and $\frac{d\widetilde{F}_1}{dx}$ into the left-hand side of (5.8) produces

$$
\begin{aligned}
&2(2z)^2 \cdot \frac{F_2' - 2F_2^2}{2(1+2zF_2)^2}
+ (4z - 1)\frac{F_2}{1+2zF_2}
+ 2z\frac{F_2^2}{(1+2zF_2)^2} + 1  \\
&\qquad = \frac{4z^2(F_2' + F_2^2) + (8z - 1)F_2 + 1}{(1 + 2z F_2)^2} = 0
\end{aligned}
$$

by (5.9). Because (5.8) determines the coefficients of $F_1(x) = \sum_{n \ge 0} c_n x^n$ recursively via $c_n = 2n c_{n-1} + \sum_{k=0}^{n-1} c_k c_{n-1-k}$ from $c_0 = 1$, its formal power series solution is unique; hence $\widetilde{F}_1 = F_1$, proving (5.7). $\square$

> **Theorem 5.5** **(Noncrossing graphs with no triangular faces and 2D algebra association types)**.
>
> Let $a_n = \mathrm{A045743}(n)$ ($n \ge 2$) be the number of noncrossing connected graphs on $n$ vertices on a circle having no triangular faces, and let $c_n = \mathrm{A236339}(n)$ ($n \ge 1$) be the number of association types in $2$-dimensional algebra (equivalently, rectangular decompositions of the unit square under the interchange law [14, 2]). Then their generating functions $F(x) = 1 + \sum_{n \ge 2} a_n x^{n-1}$ and $C(x) = \sum_{n \ge 1} c_n x^n$ are related by the $\mathrm{INVERT}$ transform:
>
> $$
> F(x) = \frac{1}{1 - C(x)}.
> $$

*Proof.* Setting $u(x) := F(x) - 1 = \sum_{m \ge 1} a_{m+1} x^m$, the enumeration of noncrossing connected graphs on a circle having no triangular faces recorded in [A045743](https://oeis.org/A045743) satisfies $u = x(1+u)^4 / (1 + u - u^2)$ (by Lagrange inversion, $[x^m]u = \frac{1}{m}\sum_i \binom{m+i-1}{i}\binom{3m-i}{m-1-2i}$, matching the recorded closed sum for $m = n - 1$). Substituting $u = F - 1$ shows that $F(x) = 1 + x + 3x^2 + \cdots$ is the unique formal power series solution with $F(0)=1$ of the quartic equation

$$
P(x,F) := x F^4 - (1 - F)(1 - 3F + F^2) = 0.
$$

On the other hand, Au, Bagherzadeh, and Bremner [2] (specializing their rectangular-partition enumeration of the $d$-dimensional hypercube to $d = p = 2$; cf. [14]) show that $C(x) = x + 2x^2 + 8x^3 + \cdots$ is the unique formal power series solution with $C(0)=0$ of

$$
Q(x,C) := C^4 - 2C^2 + C - x = 0.
$$

Setting $\widetilde{F}(x) = (1 - C(x))^{-1} \in 1 + x\mathbb{Z}[[x]]$, we obtain directly

$$
\begin{aligned}
(1 - C)^4\,P\!\left(x,\frac{1}{1-C}\right)
&= x - (-C)(1-C)\bigl((1-C)^2 - 3(1-C) + 1\bigr)  \\
&= x + C(1 - C)(C^2 + C - 1)  \\
&= x - C + 2C^2 - C^4 = -Q(x,C) = 0.
\end{aligned}
$$

Since $\frac{\partial P}{\partial F}(0,1) = 1 - 3 + 1 = -1 \neq 0$, the formal implicit function theorem guarantees a unique power series root of $P(x,F)=0$ with constant term $1$. Hence $\widetilde{F}(x) = F(x)$, proving (5.10). $\square$

> **Theorem 5.6** **(Six-step quarter-plane excursions and Baxter Hopf algebra generators)**.
>
> Let $a_n = \mathrm{A151366}(n)$ ($n \ge 0$) be the number of $n$-step walks in the quarter plane $\mathbb{N}^2$ starting and ending at $(0,0)$ with step set $\{(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0)\}$, let $B_n = \mathrm{A001181}(n+1)$ ($n \ge 0$) be the shifted Baxter numbers, and let $g_n = \mathrm{A217216}(n)$ ($n \ge 1$) be the graded dimension of the algebraic generators of Giraudo's free Baxter Hopf algebra [25]. Then for all $n \ge 0$,
>
> $$
> B_n = \sum_{k=0}^{n} \binom{n}{k} 2^{n-k} a_k,
> $$
>
> and the ordinary generating functions $B(z) = \sum_{n \ge 0} B_n z^n$ and $G(z) = \sum_{n \ge 0} g_{n+1} z^n$ satisfy
>
> $$
> G(z) = \frac{B(z)}{1 + z B(z)}.
> $$

*Proof.* Let $\theta_x = x\frac{d}{dx}$ and $\theta_z = z\frac{d}{dz}$. By the classification of quarter-plane walks [11, 8], the generating function $A(x) = \sum_{n \ge 0} a_n x^n$ admits the hypergeometric representation

$$
A(x) = \frac{-1 - 3x - 5x^2}{3x^3} + \frac{(1+3x)^3}{3x^3\sqrt{1+24x+36x^2}}\,{}_2F_1\!\left(\tfrac14,\tfrac34;\,2;\,\frac{64x(1+3x)^3}{(1+24x+36x^2)^2}\right).
$$

Using the Gauss hypergeometric differential equation $w(1-w)U'' + (2-2w)U' - \frac{3}{16}U = 0$ for ${}_2F_1(\tfrac14,\tfrac34;2;w)$, direct differentiation (canceling the apparent $x^{-3}$ poles at the regular branch with value $+1$) shows that $A(x)$ satisfies the second-order inhomogeneous Fuchsian differential equation $\mathcal{L}_{151}[A(x)] = 12$, where

$$
\begin{aligned}
\mathcal{L}_{151}
&= (\theta_x^2 + 7\theta_x + 12) - x(\theta_x^2 + \theta_x)  \\
&\quad - 12x^2(2\theta_x^2 + 7\theta_x + 5) - 36x^3(\theta_x^2 + 3\theta_x + 2).
\end{aligned}
$$

(Extracting $[x^n]$ for $n \ge 1$ recovers the recurrence conjectured by Mathar in 2017 on [A151366](https://oeis.org/A151366), which was previously proved by Bostan, Tirrell, Westbury, and Zhang [10, Corollary 4.14].) Meanwhile, the known shifted Baxter recurrence $(n+4)(n+3)B_n = (7n^2+21n+12)B_{n-1} + 8n(n-1)B_{n-2}$ ($n \ge 1$, $B_0 = 1$; see [10]) for $B_n = \sum_{k=1}^{n+1} \binom{n+2}{k-1}\binom{n+2}{k}\binom{n+2}{k+1} / \bigl(\binom{n+2}{1}\binom{n+2}{2}\bigr)$ is equivalent to $\mathcal{L}_{\mathrm{Bax}}[B(z)] = 12$, where

$$
\mathcal{L}_{\mathrm{Bax}}
= (\theta_z^2 + 7\theta_z + 12) - z(7\theta_z^2 + 35\theta_z + 40) - 8z^2(\theta_z^2 + 3\theta_z + 2).
$$

Now make the $2$-binomial change of variables $z = \frac{x}{1+2x}$ and $\widetilde{B}(z) = (1+2x)A(x)$ (equivalently $x = \frac{z}{1-2z}$ and $\widetilde{B}(z) = \frac{1}{1-2z}A(\frac{z}{1-2z})$). By the chain rule, $\theta_z = x(1+2x)\frac{d}{dx}$. Expanding $\mathcal{L}_{\mathrm{Bax}}[\widetilde{B}(z)]$ in terms of $x$ and $\theta_x$ yields the exact operator identity

$$
\mathcal{L}_{\mathrm{Bax}}\!\bigl[(1+2x)A(x)\bigr] \equiv \mathcal{L}_{151}[A(x)] = 12.
$$

Since the leading indicial coefficient $(n+4)(n+3)$ of $\mathcal{L}_{\mathrm{Bax}}$ is strictly positive for all $n \ge 0$, the equation $\mathcal{L}_{\mathrm{Bax}}[Y(z)] = 12$ admits a unique formal power series solution in $\mathbb{Q}[[z]]$. Hence $\widetilde{B}(z) = B(z)$, proving (5.11). Finally, Giraudo [25] proved that the free associative Hopf algebra $\mathrm{Baxter}$ has Hilbert series $1 + \sum_{n \ge 1} \mathrm{A001181}(n)z^n = 1 + z B(z) = (1 - z G(z))^{-1}$, which rearranges immediately to (5.12). $\square$

> **Remark 5.7** **(Priority attribution for Theorem 5.6)**.
>
> Bostan, Tirrell, Westbury, and Zhang [10, Theorem 4.4 and Corollary 4.14] previously established the binomial-transform relation (5.11) between [A151366](https://oeis.org/A151366) and the shifted Baxter numbers [A001181](https://oeis.org/A001181) (as two iterated ordinary binomial steps) and proved Mathar's 2017 recurrence on [A151366](https://oeis.org/A151366), while Giraudo [25] established the free-generator INVERT relation (5.12). Our Jacobi continued fraction scan independently rediscovered the unlinked OEIS entries [A151366](https://oeis.org/A151366) and [A217216](https://oeis.org/A217216) (which shared zero outgoing OEIS cross-references) and composed these two factors into the direct $(s,c,\lambda) = (1,2,-1)$ bridge between six-step quarter-plane excursions and Baxter Hopf algebra generators.

> **Theorem 5.8** **(Exceptional Lie group $G_2$ tensor invariants and enhanced $3$-noncrossing partitions)**.
>
> Let $a_n = \mathrm{A059710}(n)$ ($n \ge 0$) be the dimension of the invariant subspace $(V_7^{\otimes n})^{G_2}$ of the $n$-th tensor power of the $7$-dimensional irreducible representation of the exceptional Lie group $G_2$ [31], and let $b_n = \mathrm{A108307}(n)$ ($n \ge 0$) be the number of set partitions of $\{1,\dots,n\}$ avoiding enhanced $3$-crossings [12]. Then for every integer $n \ge 0$,
>
> $$
> b_n = \sum_{k=0}^{n} \binom{n}{k} a_k.
> $$

*Proof.* The generating functions $A(x) = \sum_{n \ge 0} a_n x^n$ and $B(z) = \sum_{n \ge 0} b_n z^n$ satisfy the proved D-finite recurrences recorded in [A059710](https://oeis.org/A059710) and [A108307](https://oeis.org/A108307) (see [31, 12, 10]):

$$
\begin{aligned}
(n+5)(n+6)a_n &= 2(n-1)(2n+5)a_{n-1} + (n-1)(19n+18)a_{n-2} + 14(n-1)(n-2)a_{n-3} && (n \ge 3),  \\
(n+6)(n+5)b_n &= (7n^2 + 25n + 10)b_{n-1} + 8(n+1)(n-1)b_{n-2} && (n \ge 2),
\end{aligned}
$$

with initial values $a_0 = 1$, $a_1 = 0$, $a_2 = 1$ and $b_0 = b_1 = 1$. In operator form with $\theta_x = x\frac{d}{dx}$ and $\theta_z = z\frac{d}{dz}$, noting that $[z^n]\bigl(z(7\theta_z^2 + 39\theta_z + 42)B(z)\bigr) = \bigl(7(n-1)^2 + 39(n-1) + 42\bigr)b_{n-1} = (7n^2 + 25n + 10)b_{n-1}$ and $[z^n]\bigl(8z^2(\theta_z^2 + 4\theta_z + 3)B(z)\bigr) = 8(n+1)(n-1)b_{n-2}$, these recurrences are equivalent to the inhomogeneous Fuchsian equations $\mathcal{L}_{G_2}[A(x)] = 30$ and $\mathcal{L}_{\mathrm{3nc}}[B(z)] = 30$, where

$$
\begin{aligned}
\mathcal{L}_{G_2}
&= (\theta_x^2 + 11\theta_x + 30) - 2x(2\theta_x^2 + 7\theta_x)  \\
&\quad - x^2(19\theta_x^2 + 75\theta_x + 56) - 14x^3(\theta_x^2 + 3\theta_x + 2),  \\
\mathcal{L}_{\mathrm{3nc}}
&= (\theta_z^2 + 11\theta_z + 30) - z(7\theta_z^2 + 39\theta_z + 42) - 8z^2(\theta_z^2 + 4\theta_z + 3).
\end{aligned}
$$

Under the $1$-binomial transformation $z = \frac{x}{1+x}$ and $\widetilde{B}(z) = (1+x)A(x)$, the Euler operator transforms as $\theta_z = x(1+x)\frac{d}{dx}$. Direct algebraic expansion confirms the exact operator identity

$$
\mathcal{L}_{\mathrm{3nc}}\!\bigl[(1+x)A(x)\bigr] \equiv \mathcal{L}_{G_2}[A(x)] = 30.
$$

Because the indicial factor $(n+6)(n+5)$ of $\mathcal{L}_{\mathrm{3nc}}$ is strictly positive for every $n \ge 0$, the equation $\mathcal{L}_{\mathrm{3nc}}[Y(z)] = 30$ has a unique formal power series solution in $\mathbb{Q}[[z]]$. Thus $\widetilde{B}(z) = B(z)$, proving (5.13). $\square$

> **Remark 5.9** **(Priority attribution for Theorem 5.8)**.
>
> The exact binomial-transform relation (5.13) linking the $G_2$ invariant sequence [A059710](https://oeis.org/A059710) and the enhanced $3$-noncrossing partition sequence [A108307](https://oeis.org/A108307) was previously proved by Bostan, Tirrell, Westbury, and Zhang [10, Figure 1 and §3]. Although [A059710](https://oeis.org/A059710) and [A108307](https://oeis.org/A108307) carried no direct OEIS cross-reference at the time of our catalog audit (sharing only the ubiquitous Catalan sequence [A000108](https://oeis.org/A000108)), our automated Jacobi continued fraction hash independently rediscovered this exact binomial bridge directly from the unlinked catalog sequences without bibliographic input.

## 6. Resolution of Open OEIS Formula Conjectures and Hayes's 1976 Sequence

A notable byproduct of dialect-blind sequence hashing is that connecting an entry to an unlinked twin in another subfield often imports the exact structural equation needed to settle an open conjecture recorded on one of the entries. In this section we give complete, self-contained, non-circular proofs of three open OEIS formula conjectures (by Peter Bala in 2025 and 2012, and Benjamin Phillabaum in 2011), R. J. Mathar's 2016 recurrence conjecture on [A151483](https://oeis.org/A151483), and a complete all-$n$ theorem closing the exponential generating function and Lagrange-reversion bridge for John P. Hayes's 1976 Boolean-function sequence [A005756](https://oeis.org/A005756). All symbolic identities in this section are independently verified with zero remainder in our reproducible Python suite, and their core analytic and algebraic theorems are formally kernel-checked in Lean 4 (Section 8).

### 6.1 Bala's 2025 Operator Conjecture on Increasing Block Graphs ([A007549](https://oeis.org/A007549))

The non-affine `EGF_REVERSION` scan linked the Rao–Uppuluri–Carpenter (or complementary Bell) numbers [A000587](https://oeis.org/A000587) [37] to [A007549](https://oeis.org/A007549) (increasing rooted connected graphs in which every block is a complete graph), with zero direct or indirect OEIS cross-references. This bridge immediately resolves Peter Bala's February 24, 2025 open conjecture on [A007549](https://oeis.org/A007549).

> **Theorem 6.1** **(E.g.f. reversion [A000587](https://oeis.org/A000587) $\leftrightarrow$ [A007549](https://oeis.org/A007549) and Bala's 2025 conjecture)**.
>
> Let $a_n = \mathrm{A007549}(n)$ ($n \ge 1$) be the number of increasing rooted connected graphs on $\{1,\dots,n\}$ in which every block is a complete graph, with exponential generating function $A(x) = \sum_{n \ge 1} a_n x^n/n!$, and let $c_n = \mathrm{A000587}(n)$ ($n \ge 0$) be the Rao–Uppuluri–Carpenter numbers with exponential generating function $\sum_{n \ge 0} c_n t^n/n! = \exp(1 - e^t)$. Then:
>
> (a) The compositional inverse $A^{-1}(y)$ of $A(x)$ is the integrated complementary Bell exponential generating function:
>
>
> $$
> A^{-1}(y) = \int_0^y \exp(1 - e^t)\,dt = \sum_{n=1}^{\infty} \mathrm{A000587}(n-1)\,\frac{y^n}{n!}.
> $$
>
> (b) (Conjecture of Peter Bala, Feb. 24, 2025.) Letting $D = e^u(1+u)\frac{d}{du}$, every term satisfies
>
>
> $$
> \mathrm{A007549}(n) = \left. D^{n-1}(e^u)\right|_{u=0} \qquad (n \ge 1).
> $$

*Proof.* In an increasing rooted connected graph on $\{1,\dots,n\}$ whose blocks are cliques, the root must carry label $1$. Deleting the root decomposes the remaining $n-1$ labeled vertices into an unordered set of blocks incident to the root; each such block is a complete graph formed by attaching the root to a nonempty unordered set of subgraphs of the same species (each rooted at its unique block-attachment vertex, whose label is minimal within its subgraph because vertex labels increase away from the root). By the symbolic method for labeled combinatorial species [23], the exponential generating function $A(x) = \sum_{n \ge 1} a_n x^n/n!$ satisfies the autonomous differential equation

$$
A'(x) = \exp\!\bigl(e^{A(x)} - 1\bigr), \qquad A(0) = 0. \tag{6.3}
$$

(Note that (6.3) is equivalent to the classical remark on [A007549](https://oeis.org/A007549) that $A(x)$ shifts left when exponentiated twice.)

*(a)* Writing $y = A(x)$, since $A'(0) = 1 \neq 0$, the inverse formal power series $x = A^{-1}(y)$ satisfies

$$
\frac{dx}{dy} = \frac{1}{A'(x)} = \exp(1 - e^y), \qquad x(0) = 0.
$$

Integrating from $0$ to $y$ yields $A^{-1}(y) = \int_0^y \exp(1 - e^t)\,dt = \sum_{n \ge 1} c_{n-1} y^n/n!$, proving (6.1).

*(b)* Define the auxiliary series $u(x) := e^{A(x)} - 1$, so that $u(0) = 0$ and $A'(x) = e^{u(x)}$ by (6.3). Differentiating $u(x)$ via the chain rule gives

$$
\frac{du}{dx} = e^{A(x)} A'(x) = (1 + u)\,e^u.
$$

Therefore, on any smooth function of $u(x)$, differentiation with respect to $x$ acts as the first-order operator

$$
\frac{d}{dx} = \frac{du}{dx}\,\frac{d}{du} = e^u(1+u)\,\frac{d}{du} = D.
$$

By induction on $n \ge 1$, the $n$-th derivative of $A(x)$ equals $A^{(n)}(x) = \frac{d^{n-1}}{dx^{n-1}}\bigl(A'(x)\bigr) = D^{n-1}(e^u)\big|_{u = u(x)}$. Evaluating at $x = 0$ (where $u(0) = 0$) gives $a_n = A^{(n)}(0) = D^{n-1}(e^u)\big|_{u=0}$, establishing (6.2). $\square$

### 6.2 Bala's 2012 Dobiński Conjecture on Ladder-Graph Colorings ([A207864](https://oeis.org/A207864))

In the Wave 2 Jacobi continued fraction harvest (Rank 35), the central Peirce numbers [A094577](https://oeis.org/A094577) [35] collided under the $+1$-binomial transform with [A207864](https://oeis.org/A207864), which enumerates proper colorings (up to color permutations, i.e., stable vertex partitions) of the $n \times 2$ ladder graph $L_n = P_n \square K_2$. The entry [A207864](https://oeis.org/A207864) has carried since March 12, 2012 an unproved Dobiński-type observation by Peter Bala (“It appears that...”). Combining the elementary chromatic polynomial of $L_{n+1}$ with a two-step Dobiński index shift proves both Bala's 2012 formula and the binomial bridge to [A094577](https://oeis.org/A094577).

> **Theorem 6.2** **(Binomial bridge [A094577](https://oeis.org/A094577) $\leftrightarrow$ [A207864](https://oeis.org/A207864) and Bala's 2012 conjecture)**.
>
> Let $\mathrm{A207864}(n)$ ($n \ge 1$) be the number of stable vertex partitions of the $n$-rung ladder graph $L_n = P_n \square K_2$, and let $\mathrm{A094577}(n)$ ($n \ge 0$) be the central Peirce numbers (set partitions of $\{1,\dots,2n+1\}$ in which $n+1$ is minimal in its block). Then for every integer $n \ge 0$,
>
> $$
> \mathrm{A207864}(n+1)
> \;=\; \frac{1}{e}\sum_{m=0}^{\infty} \frac{(1 + m + m^2)^n}{m!}
> \;=\; \sum_{j=0}^{n} \binom{n}{j}\,\mathrm{A094577}(j).
> $$

*Proof.* We first derive the chromatic polynomial $\chi_{L_{n+1}}(x)$ of the $(n+1)$-rung ladder graph $L_{n+1}$ directly by induction on $n \ge 0$. For $n = 0$, $L_1 \cong K_2$ has $\chi_{L_1}(x) = x(x-1)$. Given any proper $x$-coloring of $L_r$ whose rightmost rung has distinct colors $(c_1, c_2)$, we extend it to rung $r+1$ with colors $(d_1, d_2)$ subject to $d_1 \neq c_1$, $d_2 \neq c_2$, and $d_1 \neq d_2$:

- If $d_1 = c_2$ ($1$ choice), then $d_2$ may be any color other than $c_2$ ($x - 1$ choices).

- If $d_1 \notin \{c_1, c_2\}$ ($x - 2$ choices), then $d_2$ may be any color other than $c_2$ and $d_1$ ($x - 2$ choices).

Thus every proper $x$-coloring of $L_r$ extends in $(x-1) + (x-2)^2 = x^2 - 3x + 3$ ways to $L_{r+1}$, proving

$$
\chi_{L_{n+1}}(x) = x(x-1)(x^2 - 3x + 3)^n \qquad (n \ge 0).
$$

Now let $p_r(G)$ denote the number of stable partitions of a graph $G$ into exactly $r$ nonempty independent blocks. Since an ordered proper $x$-coloring using exactly $r$ colors assigns $r$ distinct colors out of $x$ to the $r$ blocks, we have the falling-factorial expansion $\chi_G(x) = \sum_{r \ge 0} p_r(G)\,x^{\underline{r}}$, while the total number of stable partitions is $\sum_{r \ge 0} p_r(G)$. Define the linear functional $\Lambda : \mathbb{Q}[x] \to \mathbb{Q}$ on the falling-factorial basis by $\Lambda(x^{\underline{r}}) = 1$ for all $r \ge 0$. Because $x^m = \sum_{r=0}^m S_2(m,r)\,x^{\underline{r}}$, $\Lambda(x^m) = B_m$ is the $m$-th Bell number, and by Dobiński's identity $B_m = \frac{1}{e}\sum_{k \ge 0} k^m/k!$ we have $\Lambda(f(x)) = \frac{1}{e}\sum_{k=0}^{\infty} f(k)/k!$ for every polynomial $f \in \mathbb{Q}[x]$. Applying $\Lambda$ to $\chi_{L_{n+1}}(x)$ yields

$$
\mathrm{A207864}(n+1) = \Lambda\bigl(\chi_{L_{n+1}}(x)\bigr) = \frac{1}{e}\sum_{k=0}^{\infty} \frac{k(k-1)(k^2 - 3k + 3)^n}{k!}.
$$

The summands at $k=0$ and $k=1$ vanish identically. Substituting $k = m + 2$ ($m \ge 0$), we observe that $\frac{(m+2)(m+1)}{(m+2)!} = \frac{1}{m!}$ and $(m+2)^2 - 3(m+2) + 3 = m^2 + m + 1 = 1 + m(m+1)$. Therefore

$$
\mathrm{A207864}(n+1) = \frac{1}{e}\sum_{m=0}^{\infty} \frac{(1 + m + m^2)^n}{m!},
$$

which proves Peter Bala's March 2012 Dobiński conjecture (with absolute convergence for every $n \ge 0$ by factorial decay). Expanding $(1 + m(m+1))^n = \sum_{j=0}^n \binom{n}{j}(m(m+1))^j$ and applying the central Peirce representation—in a partition of $\{1,\dots,2j+1\}$ in which $j+1$ is minimal in its block, choosing which $r$ of the $j$ larger elements stay outside that distinguished block and partitioning them together with $\{1,\dots,j\}$ gives $\mathrm{A094577}(j) = \sum_{r=0}^j \binom{j}{r} B_{j+r} = \Lambda\bigl((x^2+x)^j\bigr) = \frac{1}{e}\sum_{m=0}^{\infty} \frac{(m(m+1))^j}{m!}$—immediately yields the second equality in (6.4). $\square$

### 6.3 Phillabaum's 2011 Bessel Conjecture on First-Octant Walks ([A005558](https://oeis.org/A005558))

Rank 1 of the Wave 2 Jacobi continued fraction harvest paired [A005558](https://oeis.org/A005558) ($n$-step square-lattice walks remaining in the first octant $0 \le y \le x$ [27, 33]) with the completely unlinked sequence [A145847](https://oeis.org/A145847) (reverse-complement invariant involutions of length $2n$ avoiding $654321$ [21, §7, Theorem 7.2(i)]) via the $+1$-binomial transform. Since February 25, 2011, [A005558](https://oeis.org/A005558) has carried an unproved Bessel exponential generating function conjectured by Benjamin Phillabaum. We prove Phillabaum's conjecture directly from the closed form for first-octant walks via Watson's Bessel product identity, establish the binomial bridge to [A145847](https://oeis.org/A145847), and clarify its exact relationship to a subsequent November 2025 Catalan-product formula by Peter Bala.

> **Theorem 6.3** **(Phillabaum's 2011 conjecture on [A005558](https://oeis.org/A005558) and binomial bridge to [A145847](https://oeis.org/A145847))**.
>
> Let $a_n = \mathrm{A005558}(n)$ ($n \ge 0$) be the number of $n$-step walks on $\mathbb{Z}^2$ starting at $(0,0)$ and remaining in the octant $0 \le y \le x$, and let $b_n = \mathrm{A145847}(n)$ ($n \ge 0$) be the number of reverse-complement invariant involutions of length $2n$ avoiding decreasing subsequences of length $6$. Then:
>
> (a) (Conjecture of Benjamin Phillabaum, Feb. 25, 2011.) The exponential generating function of [A005558](https://oeis.org/A005558) is
>
>
> $$
> \sum_{n=0}^{\infty} \mathrm{A005558}(n)\,\frac{t^n}{n!} = \frac{I_1(2t)\bigl(I_0(2t) + I_1(2t)\bigr)}{t}.
> $$
>
> (b) For every integer $n \ge 0$,
>
>
> $$
> \mathrm{A145847}(n) = \sum_{k=0}^{n} \binom{n}{k}\,\mathrm{A005558}(k).
> $$

*Proof.* *(a)* By the reflection-principle enumeration of walks in the first octant [27, 33] (recorded in closed form by Paul D. Hanna on [A005558](https://oeis.org/A005558)), $a_0 = 1$ and for all $n \ge 1$,

$$
a_n = \binom{n+1}{\lceil n/2 \rceil}\binom{n}{\lfloor n/2 \rfloor} - \binom{n+1}{\lceil (n-1)/2 \rceil}\binom{n}{\lfloor (n-1)/2 \rfloor}.
$$

We evaluate $a_n$ separately for even and odd indices and compare against Watson's Bessel product expansion (5.3). For even $n = 2k \ge 0$ (with the standard convention $\binom{0}{-1} = 0$), using $\binom{2k}{k} - \binom{2k}{k-1} = \frac{(2k)!}{k!(k+1)!}$, we obtain

$$
a_{2k} = \binom{2k+1}{k}\left[\binom{2k}{k} - \binom{2k}{k-1}\right]
= \frac{(2k+1)!}{k!(k+1)!}\cdot\frac{(2k)!}{k!(k+1)!}
= (2k)!\,\frac{(2k+1)!}{k!^2\,(k+1)!^2},
$$

which by (5.3) with $(\mu,\nu) = (1,0)$ equals $(2k)!\,[t^{2k}]\bigl(I_1(2t)I_0(2t)/t\bigr)$. Similarly, for odd $n = 2k+1 \ge 0$, using $\binom{2k+2}{k+1} - \binom{2k+2}{k} = \frac{(2k+2)!}{(k+1)!(k+2)!}$, we obtain

$$
\begin{aligned}
a_{2k+1} &= \binom{2k+1}{k}\left[\binom{2k+2}{k+1} - \binom{2k+2}{k}\right]
= \frac{(2k+1)!}{k!(k+1)!}\cdot\frac{(2k+2)!}{(k+1)!(k+2)!}  \\
&= (2k+1)!\,\frac{(2k+2)!}{k!\,(k+1)!^2\,(k+2)!},
\end{aligned}
$$

which by (5.3) with $(\mu,\nu) = (1,1)$ equals $(2k+1)!\,[t^{2k+1}]\bigl(I_1(2t)^2/t\bigr)$. Since $I_1(2t)I_0(2t)/t$ is even and $I_1(2t)^2/t$ is odd, summing over all $n \ge 0$ proves (6.5).

*(b)* Multiplying (6.5) by $e^t$ gives

$$
e^t \sum_{n=0}^{\infty} a_n \frac{t^n}{n!} = \left(e^t\,\frac{I_1(2t)}{t}\right)\bigl(I_0(2t) + I_1(2t)\bigr).
$$

The first factor is the Motzkin E.g.f. $\sum_{j \ge 0} M_j t^j/j!$, while the second factor is the E.g.f. of the central binomial sequence $\mathrm{A001405}(m) = \binom{m}{\lfloor m/2 \rfloor}$ (since $[t^{2k}/(2k)!]I_0(2t) = \binom{2k}{k}$ and $[t^{2k+1}/(2k+1)!]I_1(2t) = \binom{2k+1}{k}$). Extracting $[t^n/n!]$ yields $\sum_{j=0}^n \binom{n}{j} M_j \binom{n-j}{\lfloor (n-j)/2 \rfloor}$, which coincides with Egge's exact formula for $b_n = \mathrm{A145847}(n)$ [21, §7, Theorem 7.2(i)], proving (6.6). $\square$

> **Remark 6.4** **(Equivalence to Bala's November 2025 Catalan-product E.g.f.)**.
>
> On November 5, 2025, Peter Bala added an alternative E.g.f. to [A005558](https://oeis.org/A005558) without noting its equivalence to Phillabaum's 2011 conjecture (this observation is not counted as an additional conjecture target):
>
> $$
> E_{\mathrm{Bala}}(t) = \left(\sum_{n=0}^{\infty} C_{n+1}\,\frac{t^n}{n!}\right)\left(\sum_{n=0}^{\infty} (-1)^n C_n\,\frac{t^n}{n!}\right).
> $$
>
> The two expressions are identically equal via Kummer's confluent hypergeometric transformation. Specifically, $y_1(t) = \sum_{n \ge 0}(-1)^n C_n t^n/n! = {}_1F_1(\tfrac12; 2; -4t)$ satisfies $(n+2)c_{n+1} = -2(2n+1)c_n$, i.e., $t y_1'' + (4t+2)y_1' + 2y_1 = 0$ with $y_1(0) = 1$, whose indicial roots at $t=0$ are $\{0,-1\}$; direct substitution confirms that $e^{-2t}(I_0(2t)+I_1(2t))$ solves the same ODE with value $1$ at $t=0$, so $y_1(t) = e^{-2t}(I_0(2t)+I_1(2t))$ by Frobenius uniqueness. Likewise, $y_2(t) = \sum_{n \ge 0} C_{n+1} t^n/n! = {}_1F_1(\tfrac32; 3; 4t)$ solves $t y_2'' + (3-4t)y_2' - 6y_2 = 0$ (indicial roots $\{0,-2\}$) with $y_2(0)=1$, matching $e^{2t} I_1(2t)/t$. Upon multiplying $y_1(t)y_2(t)$, the exponential factors $e^{-2t}$ and $e^{2t}$ cancel identically, recovering (6.5).

### 6.4 Mathar's 2016 Recurrence Conjecture on Quarter-Plane Walks ([A151483](https://oeis.org/A151483))

Rank 20 of Stage II (Table 5) proved that [A151483](https://oeis.org/A151483) ($n$-step walks in $\mathbb{N}^2$ starting at $(0,0)$ and ending on the vertical axis with the six-step set of Theorem 5.6) is the $(s=-1, c=6)$ transform of [A069731](https://oeis.org/A069731) (unicursal planar maps rooted at a vertex of odd valency, $\mathrm{A069731}(k) = 2^{k-2} C_{k+1}$). This resolves R. J. Mathar's June 14, 2016 recurrence conjecture on [A151483](https://oeis.org/A151483).

> **Corollary 6.5** **(Mathar's 2016 recurrence conjecture on [A151483](https://oeis.org/A151483))**.
>
> Let $a_n = \mathrm{A151483}(n)$ ($n \ge 0$). Then for every integer $n \ge 0$,
>
> $$
> a_n = \sum_{k=0}^{n} (-1)^k 6^{n-k}\binom{n}{k}\mathrm{A069731}(k+1) = \sum_{k=0}^{n} (-1)^k 6^{n-k} 2^{k-1}\binom{n}{k} C_{k+2},
> $$
>
> and for all $n \ge 2$ the sequence satisfies Mathar's conjectured recurrence
>
> $$
> (n+3)a_n - 4n\,a_{n-1} - 12(n-1)\,a_{n-2} = 0.
> $$

*Proof.* Applying $(s=-1, c=6)$ to the generating function $F_1(x) = \sum_{k \ge 0}\mathrm{A069731}(k+1)x^k = \frac{1 - 4x - 8x^2 - \sqrt{1-8x}}{32x^3}$ yields $\frac{1}{1-6z}F_1\bigl(\frac{-z}{1-6z}\bigr) = \frac{(1-6z)\sqrt{1-4z-12z^2} - 4z^2 + 8z - 1}{32z^3}$, which equals the proved generating function $F_2(z) = \sum_{n \ge 0} a_n z^n$ of [A151483](https://oeis.org/A151483) [11, 8] identically (verified algebraically under the rationalizing substitution $z = (w^2+2w)/(6w^2+12w+8)$). Differentiating $F_2(z)$ directly verifies the first-order inhomogeneous differential identity

$$
\bigl(z F_2'(z) + 3 F_2(z) - 3 - 4z\bigr) - 4z\bigl(z F_2'(z) + F_2(z) - 1\bigr) - 12z^2\bigl(z F_2'(z) + F_2(z)\bigr) = 0.
$$

Extracting the coefficient of $z^n$ for every $n \ge 2$ gives (6.7). $\square$

### 6.5 Hayes's 1976 Fanout-Free Boolean Functions and Labeled-Tree Leaf Parity ([A005756](https://oeis.org/A005756) $\leftrightarrow$ [A090347](https://oeis.org/A090347))

Perhaps the most striking discovery of the non-affine `EGF_REVERSION` scan is the completely unlinked collision between John P. Hayes's 1976 enumeration of non-degenerate fanout-free Boolean functions of $n$ variables having AND-rank $2$ ([A005756](https://oeis.org/A005756) [28], whose OEIS entry records `Column 2 of A225171` and cites Hayes's Theorem 3 recurrence, while listing no generating function and no cross-reference to [A090347](https://oeis.org/A090347) or [A000311](https://oeis.org/A000311)) and [A090347](https://oeis.org/A090347) (the excess of labeled trees on $n$ vertices with an even number of leaves over those with an odd number of leaves). We establish a complete, self-contained all-$n$ proof of both the explicit Lambert-$W$ / Schröder exponential generating function of [A005756](https://oeis.org/A005756) and its exact compositional reversion equivalence to [A090347](https://oeis.org/A090347).

> **Theorem 6.6** **(Closed-form E.g.f. for Hayes's 1976 [A005756](https://oeis.org/A005756) and E.g.f. reversion to [A090347](https://oeis.org/A090347))**.
>
> Let $W(u) = \sum_{n \ge 1} \mathrm{A000311}(n)\frac{u^n}{n!}$ be the exponential generating function for Schröder's fourth problem [41, 44], uniquely determined in $u\mathbb{Q}[[u]]$ by
>
> $$
> 2 W(u) - e^{W(u)} + 1 = u, \qquad
> W(u) = \frac{u - 1}{2} - W_0\!\left(-\frac{1}{2}e^{(u-1)/2}\right),
> $$
>
> where $W_0$ denotes the principal branch of the Lambert $W$ function. Define the shifted exponential generating functions
>
> $$
> F(t) := \sum_{n=2}^{\infty} \mathrm{A005756}(n)\,\frac{t^{n-1}}{(n-1)!}, \qquad
> E(x) := \sum_{n=2}^{\infty} \mathrm{A090347}(n)\,\frac{x^{n-1}}{(n-1)!},
> $$
>
> and the leading-$1$ normalized series $H(t) := \tfrac{1}{4} F(t) = t + 3t^2 + \cdots$. Then:
>
> (a) (Closed-form E.g.f.s for Hayes's [A005756](https://oeis.org/A005756).) For all $n \ge 2$,
>
>
> $$
> \begin{aligned}
> \sum_{n=2}^{\infty} \mathrm{A005756}(n)\,\frac{t^n}{n!} &= \frac{W(2t)^2}{2},   \\
> F(t) = \sum_{n=2}^{\infty} \mathrm{A005756}(n)\,\frac{t^{n-1}}{(n-1)!} &= \frac{2 W(2t)}{2 - e^{W(2t)}} = \frac{2 W(2t)}{1 + 2t - 2 W(2t)}.
> \end{aligned}
> $$
>
> (b) (Lagrange representation for [A090347](https://oeis.org/A090347).) Let $y(x) = -x - x^2 - \tfrac{1}{2}x^3 - \cdots \in x\mathbb{Q}[[x]]$ be the unique formal power series satisfying $y(x) = x\bigl(e^{y(x)} - 2\bigr)$ (equivalently $x = \frac{y}{e^y - 2}$). Then
>
>
> $$
> E(x) = e^{y(x)} - 2y(x) - 1.
> $$
>
> (c) (All-$n$ E.g.f. reversion bridge [A005756](https://oeis.org/A005756) $\leftrightarrow$ [A090347](https://oeis.org/A090347).) As formal power series,
>
>
> $$
> F(t) = -2\,E^{-1}(-2t),
> $$
>
>   and equivalently, for the normalized series $H(t) = \tfrac{1}{4}F(t)$,
>
>
> $$
> H(t) = -\frac{1}{2}\,E^{-1}(-2t)
> \quad\Longleftrightarrow\quad
> H^{-1}(w) = -\frac{1}{2}\,E(-2w) = \sum_{n=2}^{\infty} (-2)^{n-2}\mathrm{A090347}(n)\,\frac{w^{n-1}}{(n-1)!}.
> $$

*Proof.* *(a)* Let $T(n,k)$ ($1 \le k \le n$, recorded as triangle [A225171](https://oeis.org/A225171)) denote the number of non-degenerate fanout-free Boolean functions of $n$ labeled variables $\{x_1,\dots,x_n\}$ having AND-rank $k$, so that $\mathrm{A005756}(n) = T(n,2)$ for $n \ge 2$ and $T(1,1) = 2$ (counting the two single-variable functions $x_1$ and $\bar{x}_1$). By Hayes's canonical alternating AND/OR tree decomposition [28, Theorem 3], every non-degenerate fanout-free Boolean function of $n \ge 2$ variables with AND-rank $k \ge 2$ decomposes uniquely as an unordered conjunction of $k$ fanout-free subfunctions on disjoint nonempty variable blocks, each subfunction having AND-rank $1$. By the exponential formula for labeled sets [23], letting $g(t) = \sum_{n \ge 1} T(n,1)\,t^n/n!$ (enumerated by [A225170](https://oeis.org/A225170)), the exponential generating function of column $k$ is $g(t)^k/k!$ for every $k \ge 1$, giving the bivariate exponential generating function

$$
\sum_{n=1}^{\infty}\sum_{k=1}^{n} T(n,k)\,y^k\,\frac{t^n}{n!} = \exp\bigl(y\,g(t)\bigr) - 1,
$$

and the exact recurrence $T(n,k) = \frac{1}{k}\sum_{j=1}^{n-k+1}\binom{n}{j}T(j,1)T(n-j,k-1)$ for $2 \le k \le n$. On the other hand, for $n \ge 2$, a fanout-free function has AND-rank $1$ if and only if its top gate is OR (with OR-rank $\ge 2$); complementing the output via De Morgan's law establishes a bijection between AND-rank $1$ functions and functions of AND-rank $k \ge 2$, so $T(n,1) = \sum_{k=2}^{n} T(n,k)$ for all $n \ge 2$. Summing over $n \ge 1$ in E.g.f. space yields

$$
g(t) = 2t + \sum_{k=2}^{\infty} \frac{g(t)^k}{k!} = 2t + e^{g(t)} - 1 - g(t)
\quad\Longleftrightarrow\quad
2g(t) - e^{g(t)} + 1 = 2t.
$$

Comparing with (6.8) gives $g(t) = W(2t)$. To verify the Lambert-$W$ representation in (6.8), set $L(u) = W_0\bigl(-\tfrac12 e^{(u-1)/2}\bigr)$, which satisfies $L e^L = -\tfrac12 e^{(u-1)/2}$ and $L(0) = -\tfrac12 > -1$ (strictly on the principal branch). Then $\widetilde{W}(u) := \frac{u-1}{2} - L(u)$ satisfies $\widetilde{W}(0) = 0$ and $e^{\widetilde{W}(u)} = e^{(u-1)/2} e^{-L(u)} = -2 L(u)$, whence $2\widetilde{W}(u) - e^{\widetilde{W}(u)} + 1 = (u-1 - 2L) + 2L + 1 = u$. Taking column $k=2$ of $\exp(y W(2t)) - 1$ immediately proves (6.9). Differentiating $2g(t) - e^{g(t)} + 1 = 2t$ yields $(2 - e^{g(t)})g'(t) = 2$, so differentiating (6.9) gives

$$
F(t) = \frac{d}{dt}\!\left(\frac{g(t)^2}{2}\right) = g(t)g'(t) = \frac{2 W(2t)}{2 - e^{W(2t)}} = \frac{2 W(2t)}{1 + 2t - 2 W(2t)},
$$

where the final equality substitutes $e^{W(2t)} = 2W(2t) + 1 - 2t$, proving (6.10).

*(b)* From the Stirling-number enumeration of labeled trees by leaf count (recorded on [A090347](https://oeis.org/A090347)), for every $n \ge 2$,

$$
\mathrm{A090347}(n) = \sum_{k=0}^{n} (-1)^k\,\frac{n!}{k!}\,S_2(n-2, n-k).
$$

Setting $m = n - k$ (with $0 \le m \le n-2$) and applying the classical identity $m!\,S_2(n-2, m) = (n-2)!\,[z^{n-2}](e^z - 1)^m$ yields

$$
\begin{aligned}
\mathrm{A090347}(n)
&= \sum_{m=0}^{n-2} (-1)^{n-m}\binom{n}{m}\bigl(m!\,S_2(n-2,m)\bigr)  \\
&= (n-2)!\,[z^{n-2}]\sum_{m=0}^{n}\binom{n}{m}(-1)^{n-m}(e^z - 1)^m
= (n-2)!\,[z^{n-2}](e^z - 2)^n.
\end{aligned}
$$

Now set $r = n - 1 \ge 1$, $\phi(z) := e^z - 2$ (so $\phi(0) = -1 \neq 0$), and $\Psi(z) := e^z - 2z - 1$ (so $\Psi(0) = 0$ and $\Psi'(z) = \phi(z)$). Then for every $r \ge 1$,

$$
[x^r] E(x) = \frac{\mathrm{A090347}(r+1)}{r!} = \frac{1}{r}[z^{r-1}](e^z - 2)^{r+1} = \frac{1}{r}[z^{r-1}]\,\Psi'(z)\,\phi(z)^r.
$$

By the Lagrange–Bürmann inversion formula [23], $E(x) = \Psi(y(x)) = e^{y(x)} - 2y(x) - 1$, where $y(x) = -x - x^2 - \tfrac{1}{2}x^3 - \cdots$ is the unique formal power series satisfying $y(x) = x\,\phi(y(x)) = x(e^{y(x)} - 2)$, proving (6.11).

*(c)* To invert $u = E(x) = e^y - 2y - 1$ (where $y = y(x)$ satisfies $x = \frac{y}{e^y - 2}$), rewrite the relation as

$$
2y - e^y + 1 = -u.
$$

Comparing with (6.8) gives $y = W(-u)$ as formal power series in $u$. Substituting $y = W(-u)$ into $x = \frac{y}{e^y - 2}$ yields the exact compositional inverse

$$
E^{-1}(u) = \frac{W(-u)}{e^{W(-u)} - 2} = -\frac{W(-u)}{2 - e^{W(-u)}}.
$$

Evaluating at $u = -2t$ and comparing with (6.10) gives

$$
-2\,E^{-1}(-2t) = \frac{2 W(2t)}{2 - e^{W(2t)}} = F(t),
$$

proving (6.12). Finally, dividing by $4$ gives $H(t) = \tfrac{1}{4}F(t) = -\tfrac{1}{2}E^{-1}(-2t)$, and inverting both sides yields $H^{-1}(w) = -\tfrac{1}{2}E(-2w) = \sum_{n \ge 2}(-2)^{n-2}\mathrm{A090347}(n)\frac{w^{n-1}}{(n-1)!}$, establishing (6.13). $\square$

> **Remark 6.7** **(Attribution and OEIS record context)**.
>
> The auxiliary triangle [A225171](https://oeis.org/A225171) already records both Peter Luschny's 2016 Bell-transform connection to [A225170](https://oeis.org/A225170) and Andrew Howroyd's March 2025 bivariate exponential generating function $\exp(y W(2t)) - 1$, from which the unshifted formula (6.9) follows as column $k=2$. However, the primary entry [A005756](https://oeis.org/A005756) for Hayes's 1976 sequence lists neither a closed-form generating function nor any cross-reference to [A090347](https://oeis.org/A090347) or [A000311](https://oeis.org/A000311) (recording only that it is column $2$ of [A225171](https://oeis.org/A225171) and citing Hayes's recurrence); both the shifted Lambert-$W$ identity (6.10) and the all-$n$ E.g.f. reversion theorem (6.12)–(6.13) linking fanout-free Boolean functions to leaf parity in labeled trees are new and unlinked on the OEIS.

## 7. A Cross-Domain Atlas of Unlinked Mathematical Bridges

Beyond the Stage I and Stage II proof ledgers of Section 5 and the resolved conjectures of Section 6, the Wave 2 Jacobi continued fraction harvest (39 audited pairs; 30 without a direct OEIS link, including 21 completely unlinked) and the whole-OEIS non-affine transform scan (26 audited distinct pairs; 22 without a direct link, including 16 completely unlinked) expose a dense network of previously unlinked bridges across ostensibly distant branches of mathematics. Figure 4 visualizes fourteen curated proved cross-domain bridges carrying no direct OEIS cross-reference ($12$ completely unlinked, plus the $G_2$ and QED bridges which each share a single intermediate sequence) spanning eight mathematical domains across both discovery tracks.

![Figure 4](figures/fig3_cross_domain_network.png)

*Figure 4.* Curated cross-domain network of fourteen proved bridges carrying no direct OEIS cross-reference ($12$ completely unlinked, plus $G_2$ and QED which are directly unlinked with one shared intermediate) illustrated across eight manually grouped mathematical domains from Track A (Jacobi continued fraction affine and scale-affine invariants, solid blue edges) and Track B (non-affine generating-function transforms, dashed vermilion edges). Every edge shown is proved for all $n$; edges marked with $\star$ resolve open OEIS formula conjectures (Bala 2012/2025, Phillabaum 2011) or establish the closed-form E.g.f. and reversion bridge for Hayes's 1976 Boolean-function sequence [A005756](https://oeis.org/A005756).

### 7.1 Standout Wave 2 Jacobi Continued Fraction Twins

Table 6 summarizes ten standout completely unlinked cross-domain discoveries from the Wave 2 J-fraction harvest (complementing the two Wave 2 conjecture proofs [A005558](https://oeis.org/A005558) $\leftrightarrow$ [A145847](https://oeis.org/A145847) and [A094577](https://oeis.org/A094577) $\leftrightarrow$ [A207864](https://oeis.org/A207864) presented in Section 6, as well as the verified pairs [A007334](https://oeis.org/A007334) $\leftrightarrow$ [A127670](https://oeis.org/A127670) and [A007345](https://oeis.org/A007345) $\leftrightarrow$ [A063016](https://oeis.org/A063016)).

**Table 6.** Ten standout completely unlinked cross-domain twins from the Wave 2 Jacobi continued fraction harvest (excluding the two conjecture pairs proved in Section 6). Each bridge is proved for all $n$ in the text below and checked in `verify_all_theorems.py` via symbolic generating-function or recurrence identities together with exact prefix comparisons against the cached OEIS entries.

| Pair | $(s, c, \lambda)$ | Domains Bridged | Terms | Exact Relation / Proof |
| :--- | :--- | :--- | ---: | :--- |
| [A007425](https://oeis.org/A007425) $\leftrightarrow$ [A159297](https://oeis.org/A159297) | $(1,1,0)$ | Divisor $d_3(n)$ / 3D matrices | 29/29 | $\sum_{k=1}^n\binom{n-1}{k-1}d_3(k)$ (comb.) |
| [A302188](https://oeis.org/A302188) $\leftrightarrow$ [A138354](https://oeis.org/A138354) | $(-1,3,0)$ | 3D walks type `bce` / $\operatorname{USp}(4)$ $\operatorname{tr} A^4$ | 25/25 | $\mathbb{E}[(2-\operatorname{tr} A^4)^n]$ (Weyl/Watson) |
| [A049401](https://oeis.org/A049401) $\leftrightarrow$ [A138349](https://oeis.org/A138349) | $(1,-1,0)$ | Tableaux ht. $\le 5$ / $\operatorname{USp}(4)$ $\operatorname{tr} A$ | 29/29 | $\mathbb{E}[(1+\operatorname{tr} A)^n]$ (Weyl det.) |
| [A130813](https://oeis.org/A130813) $\leftrightarrow$ [A001849](https://oeis.org/A001849) | $(2,-1,0)$ | Block-free $7$-sets / 7D lattice | 29/29 | Rational G.f. (proved) |
| [A003576](https://oeis.org/A003576) $\leftrightarrow$ [A105072](https://oeis.org/A105072) | $(\tfrac12,1,0)$ | Dowling ($b=4$) / local-max perms | 21/21 | E.g.f. $e^{(6t-1+e^{2t})/4}$ (proved) |
| [A002293](https://oeis.org/A002293) $\leftrightarrow$ [A291096](https://oeis.org/A291096) | $(3,0,0)$ | Polygon dissect. / octahedra | 19/19 | $3^n \mathrm{A002293}(n)$ (quartic) |
| [A037239](https://oeis.org/A037239) $\leftrightarrow$ [A130188](https://oeis.org/A130188) | $(2,0,0)$ | $\zeta(2n)$ num. / Hermite Sheffer | 30/30 | $2^{n+v_2(n+1)}$ (tangent/$2$-adic) |
| [A007555](https://oeis.org/A007555) $\leftrightarrow$ [A131178](https://oeis.org/A131178) | $(1,1,0)$ | Comp. poset / 0-1-2 trees | 21/21 | E.g.f. hyperbolic (proved) |
| [A282010](https://oeis.org/A282010) $\leftrightarrow$ [A098630](https://oeis.org/A098630) | $(2,2,0)$ | Turán $T(2n,n)$ / multigraphs | 16/16 | $2^n B_{2n}$ (binomial inv.) |
| [A124355](https://oeis.org/A124355) $\leftrightarrow$ [A137775](https://oeis.org/A137775) | $(1,-3,0)$ | $K_n$ Ham. cyc. / perm. triples | 19/19 | E.g.f. $e^{-3t}/(1-t)^3$ (proved) |

Three pairs in Table 6 illustrate the algebraic and combinatorial breadth of the Wave 2 harvest.

> **Proposition 7.1** **(Divisor function $d_3(n)$ and 3D positive-integer matrices)**.
>
> For every integer $n \ge 1$, the number $\mathrm{A159297}(n)$ of $3$-dimensional arrays of positive integers whose entries sum to $n$ is the binomial transform of the Piltz divisor function $d_3(n) = \mathrm{A007425}(n)$:
>
> $$
> \mathrm{A159297}(n) = \sum_{m=1}^{n} \binom{n-1}{m-1} d_3(m).
> $$

*Proof.* A $3$-dimensional positive-integer matrix of dimensions $i \times j \times k$ whose entries sum to $n$ is uniquely specified by its shape $(i,j,k) \in \mathbb{N}_{>0}^3$ together with an ordered composition of $n$ into $m = ijk$ positive parts. Since there are $\binom{n-1}{m-1}$ compositions of $n$ into $m$ positive parts and exactly $d_3(m) = \#\{(i,j,k) \in \mathbb{N}_{>0}^3 : ijk = m\}$ shapes of volume $m$, grouping by $m = ijk \le n$ yields the identity immediately. $\square$

> **Proposition 7.2** **(Bounded-height Young tableaux and $\operatorname{USp}(4)$ trace moments)**.
>
> For every integer $n \ge 0$, the number $\mathrm{A049401}(n)$ of standard Young tableaux of size $n$ and height at most $5$ equals the binomial transform of the trace moment sequence $\mathrm{A138349}(n) = \mathbb{E}_{A \in \operatorname{USp}(4)}[(\operatorname{tr} A)^n]$:
>
> $$
> \mathrm{A049401}(n) = \sum_{k=0}^{n} \binom{n}{k}\mathrm{A138349}(k) = \mathbb{E}_{A \in \operatorname{USp}(4)}\!\bigl[(1 + \operatorname{tr} A)^n\bigr].
> $$

*Proof.* By the Weyl integration formula for $\operatorname{USp}(4)$ [20, 30], the exponential moment generating function of $\operatorname{tr}(A) = 2\cos\theta_1 + 2\cos\theta_2$ is the $2 \times 2$ Toeplitz–Hankel Bessel determinant

$$
\begin{aligned}
E_{\mathrm{A138349}}(t)
&= \det\begin{pmatrix} I_0(2t) - I_2(2t) & I_1(2t) - I_3(2t)  \\ I_1(2t) - I_3(2t) & I_0(2t) - I_4(2t) \end{pmatrix}  \\
&= I_0^2 - I_0 I_2 - I_0 I_4 - I_1^2 + 2 I_1 I_3 + I_2 I_4 - I_3^2.
\end{aligned}
$$

Multiplying by $e^t$ matches identically the published Gessel-determinant exponential generating function for standard Young tableaux of height at most $5$ recorded in [A049401](https://oeis.org/A049401) (Table 6 records the inverse direction $(1,-1,0)$ from [A049401](https://oeis.org/A049401) to [A138349](https://oeis.org/A138349)). $\square$

> **Proposition 7.3** **($2$-adic valuation bridge for $\zeta(2n)$ and Hermite Sheffer denominators)**.
>
> Let $\mathrm{A037239}(m)$ ($m \ge 1$) be the reduced numerator of $\pi^{2m}/\bigl(\Gamma(2m)(1-2^{-2m})\zeta(2m)\bigr)$, and let $\mathrm{A130188}(n)$ ($n \ge 0$) be the reduced denominator of $-2 z_{2n+1}$ in the Sheffer $z$-sequence of the Hermite matrix [A060821](https://oeis.org/A060821). Then $\mathrm{A037239}(m) = 8 \cdot 2^{v_2(m)}$ for all $m \ge 1$, and for all $n \ge 0$,
>
> $$
> \mathrm{A130188}(n) = 2^n \cdot \frac{\mathrm{A037239}(n+1)}{8} = 2^{n + v_2(n+1)}.
> $$

*Proof.* From the exponential generating function $z(x) = -2(e^{x^2/4}-1)/x$ of the Hermite Sheffer $z$-sequence ([A130187](https://oeis.org/A130187)–[A130188](https://oeis.org/A130188)), the odd-indexed rationals are

$$
r(n) = -2 z_{2n+1} = \frac{(2n+1)!}{2^{2n}(n+1)!} = \frac{(2n+1)!!}{2^n (n+1)} = \frac{(2n+1)!!/\operatorname{odd}(n+1)}{2^{n + v_2(n+1)}},
$$

where $\operatorname{odd}(n+1) = (n+1)/2^{v_2(n+1)}$ is the odd part of $n+1$. Because $\operatorname{odd}(n+1)$ is an odd positive integer at most $n+1 \le 2n+1$, it divides the odd double factorial $(2n+1)!!$, leaving an odd integer numerator $(2n+1)!!/\operatorname{odd}(n+1)$ (which simultaneously proves Wolfdieter Lang's January 2013 formula conjecture on [A130187](https://oeis.org/A130187)) and reduced denominator $2^{n + v_2(n+1)}$.

For the reduced numerator $\mathrm{A037239}(m)$, define the $m$-th positive integer tangent number

$$
T_{2m-1} := (2m-1)!\,[z^{2m-1}]\tan z = \frac{2^{2m}(2^{2m}-1)|B_{2m}|}{2m} \in \mathbb{Z}_{>0},
$$

whose integrality follows immediately from $(\tan z)' = 1 + \tan^2 z$ (which inductively yields positive-integer derivative polynomials in $\tan z$, evaluated at $z = 0$). By Euler's identity $\zeta(2m) = (-1)^{m+1}(2\pi)^{2m}B_{2m}/(2(2m)!)$, the rational number defining $\mathrm{A037239}(m)$ simplifies to

$$
\frac{\pi^{2m}}{\Gamma(2m)(1-2^{-2m})\zeta(2m)}
= \frac{4m}{(2^{2m}-1)|B_{2m}|}
= \frac{2^{2m+1}}{T_{2m-1}}.
$$

Because the numerator $2^{2m+1}$ is a pure power of $2$, every odd prime factor of the integer $T_{2m-1}$ is coprime to the numerator and cannot cancel it. By the von Staudt–Clausen theorem, $v_2(|B_{2m}|) = -1$ for all $m \ge 1$ while $v_2(2^{2m}-1) = 0$, giving $v_2(T_{2m-1}) = 2m + (-1) - (1 + v_2(m)) = 2m - 2 - v_2(m)$. Canceling the exact $2$-adic common factor leaves the reduced numerator $2^{(2m+1)-(2m-2-v_2(m))} = 2^{3 + v_2(m)} = 8 \cdot 2^{v_2(m)}$ for all $m \ge 1$, whence $\mathrm{A130188}(n) = 2^{n-3}\mathrm{A037239}(n+1)$ for all $n \ge 0$. $\square$

Similarly, the remaining seven proven entries in Table 6 follow directly from their published generating functions and Weyl integrals:

- [A302188](https://oeis.org/A302188) $\leftrightarrow$ [A138354](https://oeis.org/A138354): by Dershowitz's classification [19] (and Tebni's binomial relation to [A150500](https://oeis.org/A150500)), $\mathrm{A302188}(n) = \sum_{k=0}^n\binom{n}{k}\sum_{j=0}^k\binom{k}{j}\binom{j}{\lfloor j/2\rfloor}^2$. By Watson's product formula (5.3), $\binom{j}{\lfloor j/2\rfloor}^2$ has E.g.f. $I_0(2t)(I_0(2t)+I_1(2t))$, so $E_{\mathrm{A302188}}(t) = e^{2t} I_0(2t)(I_0(2t)+I_1(2t))$. Meanwhile, the $\operatorname{USp}(4)$ Weyl integral for the central moments $\mathrm{A138354}(n) = \mathbb{E}_{A \in \operatorname{USp}(4)}[(\operatorname{tr} A^4 + 1)^n]$ evaluates to $E_{\mathrm{A138354}}(t) = e^t I_0(2t)(I_0(2t)-I_1(2t)) = e^{3t} E_{\mathrm{A302188}}(-t)$, proving $\mathrm{A302188}(n) = \mathbb{E}_{A \in \operatorname{USp}(4)}[(2 - \operatorname{tr} A^4)^n]$ for all $n \ge 0$. As an immediate corollary, applying the corresponding shifted Euler-operator polynomials in $\theta = t\partial_t$ to $E_{\mathrm{A302188}}(t)$ and reducing via $\frac{d}{dt} I_0(2t) = 2 I_1(2t)$ and $\frac{d}{dt} I_1(2t) = 2 I_0(2t) - \frac{1}{t} I_1(2t)$ vanishes identically, proving R. J. Mathar's October 29, 2025 order-$4$ recurrence conjecture on [A302188](https://oeis.org/A302188):

  
$$
\begin{aligned}
(n+1)^2 a_n - 2(n+2)(2n+1)a_{n-1} + 4(-4n^2+9n+1)a_{n-2} \\
+ 8(2n+5)(n-2)a_{n-3} + 48(n-2)(n-3)a_{n-4} = 0 \qquad (n \ge 4).
\end{aligned}
$$

- [A130813](https://oeis.org/A130813) $\leftrightarrow$ [A001849](https://oeis.org/A001849): under $(s,c)=(2,-1)$, $\frac{1}{1+z}\bigl(1 - \frac{2z}{1+z}\bigr)^{-8} = \frac{(1+z)^7}{(1-z)^8}$, identifying the $7$-subset counts $\mathrm{A130813}(k+7)/128$ with the $7$-dimensional cubic crystal ball sequence.

- [A003576](https://oeis.org/A003576) $\leftrightarrow$ [A105072](https://oeis.org/A105072): under $(s,c)=(\tfrac12,1)$ in E.g.f. space, $e^t \exp\!\bigl(\frac{t}{2} + \frac{e^{2t}-1}{4}\bigr) = \exp\!\bigl(\frac{6t - 1 + e^{2t}}{4}\bigr)$, giving $\mathrm{A105072}(n+1) = \sum_{k=0}^n \binom{n}{k} 2^{-k} \mathrm{A003576}(k)$.

- [A002293](https://oeis.org/A002293) $\leftrightarrow$ [A291096](https://oeis.org/A291096): scaling $x \mapsto 3x$ maps the quartic $A(x) = 1 + x A(x)^4$ identically to $B(x) = 1 + 3x B(x)^4$, proving $\mathrm{A291096}(n) = 3^n \mathrm{A002293}(n)$.

- [A007555](https://oeis.org/A007555) $\leftrightarrow$ [A131178](https://oeis.org/A131178): multiplying $E_{\mathrm{A007555}}(t) = e^{-t}\bigl(\cosh\frac{t}{\sqrt{2}} - \sqrt{2}\sinh\frac{t}{\sqrt{2}}\bigr)^{-2}$ by $e^t$ yields $\frac{d}{dt}\frac{2(e^{\sqrt{2}t}-1)}{(2+\sqrt{2})-(2-\sqrt{2})e^{\sqrt{2}t}}$, giving $\mathrm{A131178}(n+1) = \sum_{k=0}^n \binom{n}{k}\mathrm{A007555}(k)$.

- [A282010](https://oeis.org/A282010) $\leftrightarrow$ [A098630](https://oeis.org/A098630): since $\mathrm{A282010}(n) = \sum_{j=0}^n (-1)^{n-j}\binom{n}{j}B_{2j}$ and $\mathrm{A098630}(n) = 2^n B_{2n}$, binomial inversion immediately yields $\mathrm{A098630}(n) = 2^n \sum_{k=0}^n \binom{n}{k}\mathrm{A282010}(k)$.

- [A124355](https://oeis.org/A124355) $\leftrightarrow$ [A137775](https://oeis.org/A137775): since $\mathrm{A124355}(k+3)/2 = (k+2)!/2$ has E.g.f. $(1-t)^{-3}$, multiplying by $e^{-3t}$ yields $e^{-3t}/(1-t)^3 = E_{\mathrm{A137775}}(t)$.

### 7.2 Standout Non-Affine Twins Missed by Track A

Table 7 lists eight standout completely unlinked cross-domain theorems discovered by the five non-affine transform families of Section 3 (complementing the two flagship `EGF_REVERSION` theorems [A000587](https://oeis.org/A000587) $\leftrightarrow$ [A007549](https://oeis.org/A007549) and [A005756](https://oeis.org/A005756) $\leftrightarrow$ [A090347](https://oeis.org/A090347) proved in Section 6; additional verified scan hits outside our $51$-row proof ledger include the `OGF_REVERSION` hit [A084078](https://oeis.org/A084078) $\leftrightarrow$ [A176006](https://oeis.org/A176006) in the context of Sankoff's RNA branching configurations [40]). Every bridge in Table 7 is missed by Track A's operational depth-$8$ J-fraction scale-key test.

**Table 7.** Eight standout completely unlinked non-affine twins from the whole-OEIS five-family scan (excluding the two `EGF_REVERSION` theorems in Section 6). The *Terms* column reports the exact number of transformed output coefficients compared in the bulk scan (after taking the minimum common prefix and dropping the constant term on logarithmic-derivative and Euler outputs; [A078678](https://oeis.org/A078678)/[A301773](https://oeis.org/A301773) and [A291824](https://oeis.org/A291824)/[A167403](https://oeis.org/A167403) have $29$ and $26$ comparable outputs in the cache). All eight bridges are proved for all $n$ in the text below (relying on Stoll [46] for [A003107](https://oeis.org/A003107)/[A192687](https://oeis.org/A192687) and Au–Bremner [3] for [A394948](https://oeis.org/A394948)/[A004113](https://oeis.org/A004113)) and checked in `verify_all_theorems.py` via symbolic identities (where applicable) and exact prefix verification.

| Family | Pair | Params | Domains Bridged | Terms | Exact Identity |
| :--- | :--- | :--- | :--- | ---: | :--- |
| `OGF_REV` | [A119915](https://oeis.org/A119915) $\leftrightarrow$ [A218185](https://oeis.org/A218185) | $s=-1$ | Ternary words / $m$-impl. truth | 23/23 | $P_1(-P_2(-y)) = y$ |
| `OGF_LOGD` | [A078678](https://oeis.org/A078678) $\leftrightarrow$ [A301773](https://oeis.org/A301773) | $r=2$ | Zigzag-free str. / Möbius cyc. | 28/28 | $F = \exp(\tfrac12\sum b_n x^n/n)$ |
| `OGF_LOGD` | [A291824](https://oeis.org/A291824) $\leftrightarrow$ [A167403](https://oeis.org/A167403) | $r=1$ | Outdeg-$\le 9$ trees / digit sum | 25/25 | $F = \exp(\sum b_n x^n/n)$ |
| `OGF_POW` | [A126899](https://oeis.org/A126899) $\leftrightarrow$ [A296515](https://oeis.org/A296515) | $p=3$ ($\leftarrow$) | $\mathbb{Z}[\zeta_9]$ lattice / planar edges | 34/34 | $F_1 = (F_2/x^2)^3$ |
| `OGF_POW` | [A032091](https://oeis.org/A032091) $\leftrightarrow$ [A054549](https://oeis.org/A054549) | $p=\tfrac13$ ($\rightarrow$) | Bead strings / $D_4$ $9\times 9$ mat. | 30/30 | $F_2 = (F_1/(2x^6))^3$ |
| `EULER` | [A102866](https://oeis.org/A102866) $\leftrightarrow$ [A007179](https://oeis.org/A007179) | $r=2$ | Binary lang. / rev.-comp. pairs | 29/29 | $\prod(1-x^k)^{-2 b_k}$ |
| `EULER` | [A394948](https://oeis.org/A394948) $\leftrightarrow$ [A004113](https://oeis.org/A004113) | $r=1$ | Comm. brackets / 2-col. trees | 26/26 | $\prod(1-x^k)^{-b_k}$ |
| `EULER` | [A003107](https://oeis.org/A003107) $\leftrightarrow$ [A192687](https://oeis.org/A192687) | $r=1$ | Fib. partitions / Hofstadter | 53/53 | $\prod(1-x^k)^{-b_{k-1}}$ |

We record formal proofs of four representative bridges spanning three of the four transform classes in Table 7 (with the two rational convolution cubes and remaining two Euler bridges detailed immediately below).

> **Theorem 7.4** **(Representative non-affine cross-domain equivalences)**.
>
> The following four identities hold as exact identities of formal power series:
>
> (a) (`OGF_REVERSION`: [A119915](https://oeis.org/A119915) $\leftrightarrow$ [A218185](https://oeis.org/A218185)) Let $P_1(x) = \sum_{n \ge 1}\mathrm{A119915}(n)x^n = \frac{x(1-x^2)}{(1-2x-x^2)^2}$ count ternary words of length $n$ with exactly one odd-length run of $0$s, and let $P_2(y) = \sum_{n \ge 1}\mathrm{A218185}(n+1)y^n = \frac{-1-\sqrt{1-8y}+\sqrt{1-8y}\sqrt{1-4y}+\sqrt{1-4y}+4y}{4y}$ count `TRUE` rows in truth tables of bracketed $m$-implication formulas (case 3). Then
>
>
> $$
> P_1\bigl(-P_2(-y)\bigr) = y.
> $$
>
> (b) (`OGF_LOG_DERIV_EXP`: [A078678](https://oeis.org/A078678) $\leftrightarrow$ [A301773](https://oeis.org/A301773)) Let $F(x) = \sum_{n \ge 0}\mathrm{A078678}(n)x^n$ count balanced binary strings avoiding $101$ and $010$, and let $b_n = \mathrm{A301773}(n)$ ($n \ge 1$) be the odd-chordless-cycle sequence of $2n$-Möbius ladder graphs (extended to $n = 0, 1$ by the catalog recurrence, so $b_1 = 4$, accounting for the normalized scan factor $r = 2$). Then
>
>
> $$
> F(x) = \exp\!\left(\frac{1}{2}\sum_{n=1}^{\infty} b_n\,\frac{x^n}{n}\right).
> $$
>
> (c) (`OGF_LOG_DERIV_EXP`: [A291824](https://oeis.org/A291824) $\leftrightarrow$ [A167403](https://oeis.org/A167403)) Let $A(x) = \sum_{n \ge 0}\mathrm{A291824}(n)x^n$ count ordered rooted trees with $n$ non-root nodes and all outdegrees $\le 9$, and let $d_n = \mathrm{A167403}(n)$ count decimal integers with at most $n$ digits and digit sum $n$. Then
>
>
> $$
> A(x) = \exp\!\left(\sum_{n=1}^{\infty} d_n\,\frac{x^n}{n}\right).
> $$
>
> (d) (`EULER_TRANSFORM`: [A102866](https://oeis.org/A102866) $\leftrightarrow$ [A007179](https://oeis.org/A007179)) Let $L(x) = \sum_{n \ge 0}\mathrm{A102866}(n)x^n$ count finite languages of nonempty binary words of total length $n$, and let $r_k = \mathrm{A007179}(k)$ ($k \ge 1$) count unordered pairs of distinct reverse-complement binary words of length $k$ (equivalently, dual pairs of integrals from reflection coefficients). Then
>
>
> $$
> L(x) = \prod_{k=1}^{\infty} (1 - x^k)^{-2 r_k}.
> $$

*Proof.* *(a)* Put $s_4 = \sqrt{1+4y}$ and $s_8 = \sqrt{1+8y}$, so that $y = (s_4^2-1)/4$ and $s_8^2 = 2s_4^2 - 1$. Writing $u = -P_2(-y) = \frac{-1 - s_8 + s_4 s_8 + s_4 - (s_4^2 - 1)}{s_4^2 - 1}$ and clearing denominators in $P_1(u) - y = \frac{u(1-u^2)}{(1-2u-u^2)^2} - \frac{s_4^2-1}{4}$ yields a polynomial numerator whose remainder modulo $s_8^2 - (2s_4^2 - 1)$ vanishes identically.

*(b)* From the published generating functions $F(x) = \sqrt{\frac{1+x+x^2}{1-3x+x^2}}$ ([A078678](https://oeis.org/A078678)) and $G(x) = \sum_{n \ge 1} b_n x^n = \frac{4x(1-x^2)}{(1-3x+x^2)(1+x+x^2)}$ ([A301773](https://oeis.org/A301773)), logarithmic differentiation gives

$$
x\frac{F'(x)}{F(x)} = \frac{x}{2}\left(\frac{1+2x}{1+x+x^2} - \frac{-3+2x}{1-3x+x^2}\right) = \frac{2x(1-x^2)}{(1+x+x^2)(1-3x+x^2)} = \frac{1}{2}G(x).
$$

Dividing by $x$, integrating with $F(0)=1$, and exponentiating gives the result.

*(c)* The generating function $A(x)$ of [A291824](https://oeis.org/A291824) satisfies $G(x) := x A(x) = x\,\phi(G(x))$ where $\phi(u) = \frac{1-u^{10}}{1-u} = \sum_{j=0}^9 u^j$ satisfies $\phi(0) = 1$. Applying the Lagrange–Bürmann inversion formula [23] to $H(u) = \log \phi(u)$ yields, for every $n \ge 1$,

$$
[x^n]\log A(x) = [x^n]\log \phi(G(x))
= \frac{1}{n}[u^{n-1}]\,\frac{\phi'(u)}{\phi(u)}\,\phi(u)^n
= \frac{1}{n^2}[u^{n-1}]\,\frac{d}{du}\bigl(\phi(u)^n\bigr)
= \frac{1}{n}[u^n]\,\phi(u)^n.
$$

Since $[u^n]\phi(u)^n = [u^n](1 + u + \cdots + u^9)^n$ is precisely the number $d_n = \mathrm{A167403}(n)$ of $n$-tuples in $\{0,\dots,9\}^n$ summing to $n$, exponentiation gives $A(x) = \exp(\sum_{n \ge 1} d_n x^n/n)$.

*(d)* Since there are $2^k$ binary words of length $k$ and a finite language selects a subset of words, $L(x) = \prod_{k \ge 1}(1+x^k)^{2^k} = \prod_{k \ge 1} \frac{(1-x^{2k})^{2^k}}{(1-x^k)^{2^k}} = \prod_{m \ge 1}(1-x^m)^{-e_m}$, where $e_m = 2^m$ for odd $m$ and $e_m = 2^m - 2^{m/2}$ for even $m$. The ordinary generating function of $e_m/2$ is

$$
\sum_{m=1}^{\infty} \frac{e_m}{2} x^m = \sum_{m=1}^{\infty} 2^{m-1} x^m - \sum_{j=1}^{\infty} 2^{j-1} x^{2j} = \frac{x}{1-2x} - \frac{x^2}{1-2x^2} = \frac{x(1-x)}{(1-2x)(1-2x^2)},
$$

which coincides identically with the generating function of $r_m = \mathrm{A007179}(m)$. Thus $e_m = 2 r_m$ for all $m \ge 1$. $\square$

The remaining four entries in Table 7 are equally transparent:

- [A126899](https://oeis.org/A126899) $\leftrightarrow$ [A296515](https://oeis.org/A296515): the coordination sequence of the $6$-dimensional cyclotomic lattice $\mathbb{Z}[\zeta_9]$ has generating function $\frac{(1+x+x^2)^3}{(1-x)^6}$, while the edge count of maximal planar graphs has generating function $x^2 + \frac{3x^3}{(1-x)^2} = x^2\frac{1+x+x^2}{(1-x)^2}$, yielding an exact convolution cube.

- [A032091](https://oeis.org/A032091) $\leftrightarrow$ [A054549](https://oeis.org/A054549): similarly, $\frac{1}{(1-x)^5(1+x)^2} = \frac{1}{(1-x)^3(1-x^2)^2}$ cubes identically to $\frac{1}{(1-x)^9(1-x^2)^6}$, linking non-palindromic reversible $4$-black-bead strings to $D_4$-invariant symmetric $9 \times 9$ nonnegative integer matrices (recorded as $p = 1/3$ in the ordered scan convention $F_{\mathrm{A032091}}/(2x^6) = F_{\mathrm{A054549}}^{1/3}$ and equivalently $p = 3$ when cubing the normalized [A032091](https://oeis.org/A032091) series in our verifier and Lean 4 proof).

- [A394948](https://oeis.org/A394948) $\leftrightarrow$ [A004113](https://oeis.org/A004113): letting $A(x) = \sum_{m \ge 1} a_m x^m$ denote the positive-degree part of the 2026 commutative multi-operator monomial sequence of Au and Bremner [3], the normalized OGF satisfies $1 + A(x) = \prod_{m \ge 1}(1-x^m)^{-b_m}$ with $b_1=1$ and $b_m = 2a_{m-1}$ ($m \ge 2$), which is the exact defining functional equation (“shifts left and halves under the Euler transform”) of 2-colored rooted trees [A004113](https://oeis.org/A004113).

- [A003107](https://oeis.org/A003107) $\leftrightarrow$ [A192687](https://oeis.org/A192687): by Stoll's exact characterization of Hofstadter's married sequences [46], the female minus male difference $\mathrm{A192687}(k-1) = \mathrm{A005378}(k-1) - \mathrm{A005379}(k-1)$ equals $1$ if and only if $k$ is a Fibonacci number ($k = F_i$, $i \ge 2$) and $0$ otherwise, so its Euler transform $\prod_{k \ge 1}(1-x^k)^{-\mathrm{A192687}(k-1)} = \prod_{i \ge 2}(1-x^{F_i})^{-1}$ is identically the Fibonacci partition function [A003107](https://oeis.org/A003107).

### 7.3 Three Recurring Universal Cross-Domain Bridges

Inspecting the full atlas of proved identities across Sections 5–7 reveals three recurring structural corridors that repeatedly generate unlinked twins across independent subfields:

1. *Compact symplectic random matrices $\leftrightarrow$ pattern-avoiding involutions, Young tableaux, and lattice walks:* Under the Weyl integration formula on $\operatorname{USp}(2g)$ [20, 30], trace moments $\mathbb{E}[(\operatorname{tr} A^r)^n]$ are governed by small Hankel–Toeplitz determinants of modified Bessel functions $I_k(2t)$. Shifting the trace variable by an affine translation $\alpha + \beta \operatorname{tr}(A^r)$ multiplies the E.g.f. by $e^{\alpha t}$ and rescales $t \mapsto \beta t$, transforming random-matrix moments directly into bounded-height tableaux ([A049401](https://oeis.org/A049401) $\leftrightarrow$ [A138349](https://oeis.org/A138349)), reverse-complement involutions avoiding $654321$ or $87654321$ ([A005558](https://oeis.org/A005558) $\leftrightarrow$ [A145847](https://oeis.org/A145847), [A138541](https://oeis.org/A138541) $\leftrightarrow$ [A145870](https://oeis.org/A145870)), and constrained $2$D/$3$D walks ([A302188](https://oeis.org/A302188) $\leftrightarrow$ [A138354](https://oeis.org/A138354)).

2. *Boolean logic and circuit enumeration $\leftrightarrow$ chemical graphs, formal languages, and labeled trees:* Propositional truth-table counts for bracketed connectives and fanout-free Boolean circuits satisfy algebraic or autonomous functional equations whose generating functions appear—modulo binomial shifts, OGF reversion, or EGF reversion—in benzenoid chemistry ([A262543](https://oeis.org/A262543) $\leftrightarrow$ [A218186](https://oeis.org/A218186)), Motzkin bisections ([A026945](https://oeis.org/A026945) $\leftrightarrow$ [A218045](https://oeis.org/A218045)), constrained ternary words ([A119915](https://oeis.org/A119915) $\leftrightarrow$ [A218185](https://oeis.org/A218185)), and leaf-parity enumerations of labeled trees ([A005756](https://oeis.org/A005756) $\leftrightarrow$ [A090347](https://oeis.org/A090347)).

3. *Arithmetic and modular functions $\leftrightarrow$ lattice geometry and Picard–Fuchs equations:* Classical arithmetic sequences—modular Hauptmoduln, Piltz divisor functions, and $2$-adic zeta numerators—reappear in geometric and differential-equation contexts after Möbius, binomial, or convolution-power transformations ([A005149](https://oeis.org/A005149) $\leftrightarrow$ [A308836](https://oeis.org/A308836), [A007425](https://oeis.org/A007425) $\leftrightarrow$ [A159297](https://oeis.org/A159297), [A126899](https://oeis.org/A126899) $\leftrightarrow$ [A296515](https://oeis.org/A296515), [A037239](https://oeis.org/A037239) $\leftrightarrow$ [A130188](https://oeis.org/A130188)).

### 7.4 Low-Entropy and Definitional Collisions

Scientific honesty requires distinguishing genuinely surprising structural bridges from mathematically valid yet *low-entropy* or *definitional* hits that also pass full-length exact verification and zero-link auditing. Among the 26 audited non-affine twins, three completely unlinked pairs fall into this category:

- *Definitional prime-list match ([A062876](https://oeis.org/A062876) $\leftrightarrow$ [A353155](https://oeis.org/A353155), `EGF_LOG_CONNECTED`, $r=3, s=1$):* The circle-lattice-point sequence [A062876](https://oeis.org/A062876) satisfies $a(1)=4$ and $a(n) = 4 p_n$ for $n \ge 2$, so normalizing by $a(1)=4$ produces $1, 3, 5, 7, 11, \dots$, whose exponential logarithm is by definition [A353155](https://oeis.org/A353155) (“Logarithmic transform of odd primes”).

- *Eventually-constant low-entropy match ([A124504](https://oeis.org/A124504) $\leftrightarrow$ [A266678](https://oeis.org/A266678), `EGF_LOG_CONNECTED`, $r=1, s=1$):* Set partitions avoiding blocks of size $3$ ([A124504](https://oeis.org/A124504)) have E.g.f. $\exp(e^x - 1 - x^3/6)$, whose logarithm has coefficients $1, 1, 0, 1, 1, 1, \dots$; this collides with the middle column of the elementary cellular automaton Rule 175 ([A266678](https://oeis.org/A266678)), which stabilizes immediately at $a(n) = 1$ for all $n \ge 3$.

- *Finite-support polynomial match ([A292748](https://oeis.org/A292748) $\leftrightarrow$ [A329678](https://oeis.org/A329678), `EGF_REVERSION`, $r=1, s=-1$):* The $4$-good tree sequence [A292748](https://oeis.org/A292748) is defined via the E.g.f. reversion of the degree-$4$ polynomial $x - \frac{x^2}{2!} + \frac{x^3}{3!} - \frac{x^4}{4!}$, so its signed reversion coefficients $(1,1,1,1,0,0,\dots)$ collide trivially with the finite-support Motzkin-excursion sequence [A329678](https://oeis.org/A329678) (G.f. $1 + t + t^2 + t^3$).

Unlike the finite-prefix impostors of Section 4, these three identities hold for all $n$. Nevertheless, their informational content is minimal because one partner has trivial support or encodes the transform's definition directly. Incorporating an automated complexity filter (such as rejecting eventually constant, periodic, or finite-support partners prior to live auditing) is a straightforward refinement for future catalog-wide discovery runs.

## 8. Kernel-Checked Formalization in Lean 4

Computer-algebra scripts in SymPy and exact rational arithmetic eliminate arithmetic slips and check all $51$ curated bridge records via symbolic generating-function or recurrence identities (where applicable) together with exact prefix verification and cited external theorems, yet they remain exposed to subtle specification errors—such as branch ambiguity on radicals, truncation limits, or implicit domain assumptions. To establish the core algebraic, number-theoretic, analytic, and formal power-series steps inside an independent, small-kernel proof assistant, we developed a companion formalization in Lean 4 [17] (`leanprover/lean4:v4.28.0` against Mathlib `v4.28.0`) under `lean/OEISRosetta/`.

### 8.1 Architecture, Build Hygiene, and Axiom Audit

The library consists of four domain modules imported by the root module `lean/OEISRosetta.lean`: `Impostors`, `TransformInvariance`, `Conjectures`, and `AlgebraicBridges`. Across all four modules ($2{,}650$ lines of Lean 4 source), the library exports **$135$ public kernel-checked theorems** and compiles cleanly under `lake build` ($8{,}031$ jobs, exit code $0$) with zero warnings, zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` shortcuts. Automated inspection via `#print axioms` across all $135$ public declarations confirms that exactly $4$ theorems depend solely on propositional extensionality (`[propext]`) and the remaining $131$ depend exclusively on Lean's three standard foundational axioms (`[propext, Classical.choice, Quot.sound]`). Table 8 summarizes the module structure and exact theorem scope.

**Table 8.** Summary of the kernel-checked Lean 4 formalization (`leanprover/lean4:v4.28.0`, Mathlib `v4.28.0`, `lean/OEISRosetta/`). All $135$ public theorems compile with zero warnings, zero `sorry`, zero custom axioms, and zero `native_decide`.

| Module | Lines | Public Thms | Axioms | Formalized Paper Steps |
| :--- | ---: | ---: | :--- | :--- |
| `Impostors.lean` | $530$ | $40$ | Standard$^\dagger$ | Props. 4.2–4.3: $F_5$ finite domain (`A004729Option`) & $54$-term $26$-divisor break |
| `TransformInvariance.lean` | $622$ | $37$ | Standard$^\dagger$ | Thm. 2.3 (array action/recovery), Prop. 3.1 (sum bound), Lucas primality, pos. powers/inv. |
| `Conjectures.lean` | $713$ | $29$ | Standard | Core steps of Thms. 6.1–6.3 (Bala 2025/2012, Phillabaum 2011) & Prop. 7.3 (Hermite/Lang) |
| `AlgebraicBridges.lean` | $785$ | $29$ | Standard | Thms. 5.4, 5.5 (residual iff/uniq.), 6.6, Cor. 6.5, Prop. 7.1, Thm. 7.4(b), cubes |
| **Total** | $\mathbf{2{,}650}$ | $\mathbf{135}$ | $\mathbf{0}$ custom | **4 modules; `lake build` exit code 0** |

*$^\dagger$Across all $135$ public theorems, $4$ depend solely on `[propext]` (`fermat_5_eq`, `not_prime_fermat_5`, `nttPrime_eq`, `nttPrime_overflow_exact`) and $131$ depend only on `[propext, Classical.choice, Quot.sound]`.*

### 8.2 Module-by-Module Formalization Highlights

1. **Deep Negative Controls (`OEISRosetta.Impostors`, $40$ public theorems).**
  For Proposition 4.2, the module proves primality of $F_0, \dots, F_4$, proves $\prod_{j=0}^{4} F_j = 2^{32} - 1$, establishes strict monotonicity of the binary Fermat product `A001317`, and identifies the sorted divisor list `A004729List` of $2^{32}-1$ (exact length $32$) with `A001317` on $\{0,\dots,31\}$. Crucially, `A004729Option n := A004729List[n]?` encodes the finite $32$-element domain directly: `A004729Option_eq_some` certifies all $32$ defined terms, while `A004729Option_eq_none` and `A004729Option_32` prove `A004729Option 32 = none` alongside `not_prime_fermat_5` ($F_5 = 641 \cdot 6{,}700{,}417$) and `A117998_32` ($= 18{,}446{,}744{,}078{,}004{,}518{,}912$). For Proposition 4.3, rather than tabulating $55$ values, the module proves the universal characterization `has26Divisors_iff` over all $N \in \mathbb{N}$ ($\tau(N) = 26 \iff N = p^{25} \text{ or } p^{12} q \text{ for distinct primes } p \neq q$), enumerates `A137489` via `Nat.nth`, proves $a(j+1) = 2^{12} p_{j+2}$ for $0 \le j < 54$ and $a(55) = 3^{12} \cdot 2$ (`A137489_54`), and derives both all-prefix equality (`A137489_normBinom_eq_A379542_div_3`) and the exact rational discrepancy $-7{,}183/6{,}144$ at $k = 54$ (`A137489_normBinom_sub_A379542_at_54`).

2. **Transform Invariance and Overflow Bounds (`OEISRosetta.TransformInvariance`, $37$ public theorems).**
  The module proves primality of $P = 7 \cdot 2^{26} + 1 = 469{,}762{,}049$ via a Lucas primality certificate (`nttPrime_prime`) and proves the degree-$16$ signed $64$-bit overflow bound $16(P-1)^2 = 3{,}530{,}822{,}107{,}858{,}468{,}864 < 2^{63}-1$ for any $16$-term sum of reduced products (`nttPrime_overflow_bound`, `nttPrime_degree16_conv_bound`; the kernel-specific implementation reductions are established in Section 3). It formalizes arbitrary-depth J-fractions `jfrac` over any field $K$ with genuine formal power-series scaling, binomial, and INVERT operators (`compositeTransform_jfrac`), and proves parameter recovery (`primaryKey_recovery`, `scaleKey_generic_recovery`) from equalities over *entire parameter arrays* (requiring nonzero pivots in the generic scale case; deriving keys from $2m$ moments and the constant-tail square-root converse remain in Section 2). For Track B, it defines the formal logarithmic derivative `logDeriv` over $\mathbb{Q}[[X]]$ and proves the cleared positive rational convolution-power identity $F_A^q = F_B(sX)^p$ for $p, q \in \mathbb{N}$ with $q > 0$ (`conv_power_rat_exponent`), together with the reciprocal case exponent $-1$ (`conv_power_inv_of_r_eq_neg_s`; general negative rational exponents lie outside that theorem) and the trivial-scaling case $r = s$ (`conv_power_eq_subst_of_r_eq_s`) that exposed Example 4.5.

3. **Formalized Conjecture Steps and Valuation Bridges (`OEISRosetta.Conjectures`, $29$ public theorems).**
  For Bala's 2025 conjecture (Theorem 6.1), the module proves the iterated-operator identity `bala_2025` on real smooth solutions of $A' = \exp(e^A - 1)$, establishes existence of a local *differentiable* (`HasDerivAt`) solution by inverting an integral (`bala_local_solution`, without asserting an analyticity predicate), and deduces the formal derivative of $B$ over $\mathbb{Q}[[X]]$ assuming `A.subst B = X` and the ODE (`bala_formal_inverse_deriv`). For Bala's 2012 conjecture (Theorem 6.2), it proves absolute summability (`summable_bala2012_lhs`, `summable_bala2012_rhs`, `summable_peirce_dobinski`), the falling-factorial Dobiński identity (`dobinski_descFactorial`), the shifted Dobiński series (`bala_2012_dobinski`), and the binomial bridge to central Peirce numbers (`bala_2012_peirce_bridge`). For Phillabaum's 2011 conjecture (Theorem 6.3), it constructs the exact modified Bessel power series `I0_2t`, `I1_2t`, `I1_2t_div_t` in $\mathbb{Q}[[t]]$ and proves both the Watson/Vandermonde Bessel EGF (`phillabaum_2011_egf`) and the binomial bridge to [A145847](https://oeis.org/A145847) (`a145847_eq_binomial_a005558`). Finally, using Mathlib's `padicValNat 2`, it proves both the exact reduced denominator $2^{n + v_2(n+1)}$ (`hermiteZRatio_den`) and Wolfdieter Lang's 2013 reduced numerator formula (`hermiteZRatio_num`) on [A130187](https://oeis.org/A130187)–[A130188](https://oeis.org/A130188).

4. **Algebraic, Differential, and Non-Affine Bridges (`OEISRosetta.AlgebraicBridges`, $29$ public theorems).**
  Working in `PowerSeries Q`, the module proves equivalence of the quartic residual equations for [A045743](https://oeis.org/A045743) $\leftrightarrow$ [A236339](https://oeis.org/A236339) assuming `(1 - C) * F = 1` (`a045743_a236339_quartic_iff`, with branch uniqueness proved separately in `a045743_eq_unique` and `a236339_eq_unique`), and proves equivalence of the QED Riccati residual equations for [A005412](https://oeis.org/A005412) $\leftrightarrow$ [A274844](https://oeis.org/A274844) assuming the cleared change of variables `F1.subst (2 * X) * (1 + 2 * X * F2) = F2` (`a005412_a274844_bridge_iff`, with branch uniqueness proved separately in `a274844_riccati_unique`). For Hayes's 1976 [A005756](https://oeis.org/A005756) $\leftrightarrow$ [A090347](https://oeis.org/A090347) bridge, it proves uniqueness of the Schröder and Lagrange tree series (`schroder_W_unique`, `lagrange_exp_sub_two_unique`) and genuinely derives the two-sided formal compositions from those series hypotheses (`hayes_shifted_egf_exp_eq`, `hayes_a090347_reversion_left`, `hayes_a090347_reversion_right`, and normalized variants). It also proves the exact combinatorial binomial bridge for $d_3(n)$ (`a159297_eq_binomial_transform_d3`), both rational convolution cubes (`a032091_a054549_gf_cube`, `a126899_a296515_gf_cube`), the logarithmic-derivative identity for [A078678](https://oeis.org/A078678) $\leftrightarrow$ [A301773](https://oeis.org/A301773) (`a078678_a301773_log_deriv`), and Mathar's 2016 recurrence plus algebraic uniqueness on [A151483](https://oeis.org/A151483) (`a151483_mathar_recurrence`, `a151483_alg_unique`).

> **Remark 8.1** **(Fidelity boundary between kernel proofs and external inputs)**.
>
> A clean Lean 4 build with standard axioms certifies every theorem *as stated*, not unformalized external identifications. To make the formalization boundary completely transparent:
>
> - *Unconditionally formalized in Lean 4:* all arithmetic, divisor-cardinality, and finite-domain theorems in `Impostors.lean`; arbitrary-depth J-fraction action, parameter-array recovery (with nonzero pivots in the generic scale case), the $16$-term product-sum overflow bound, and positive rational convolution powers plus exponent $-1$ in `TransformInvariance.lean`; the real iterated-operator identity, local differentiable (`HasDerivAt`) existence, conditional formal inverse derivative, summable Dobiński, Vandermonde Bessel, and $2$-adic Hermite/Lang theorems in `Conjectures.lean`; and the conditional residual-equivalence `iff` theorems (assuming `(1 - C) * F = 1` or the cleared Riccati relation), separate branch-uniqueness lemmas, and two-sided Hayes compositions (from the Schröder and tree-series hypotheses) in `AlgebraicBridges.lean`.
>
> - *Outside the Lean 4 kernel (established in Sections 2–7 or external literature):* extracting J-fraction keys from $2m$ moments and proving the constant-tail square-root converse; general negative rational convolution powers (other than $-1$); analyticity (beyond differentiability) in `bala_local_solution`; constructing reciprocal or Riccati witnesses inside a single composite bridge corollary; identifying an OEIS catalog entry's combinatorial definition with its generating function or closed formula (e.g., Rule $102$ cellular automaton dynamics for [A117998](https://oeis.org/A117998), the ladder chromatic polynomial $\chi_{L_{n+1}}$ for [A207864](https://oeis.org/A207864), Egge's involution convolution for [A145847](https://oeis.org/A145847), Hayes's AND-rank-$2$ tree decomposition and column identification for [A005756](https://oeis.org/A005756), and the graph/operad quartics for [A045743](https://oeis.org/A045743)/[A236339](https://oeis.org/A236339)); the von Staudt–Clausen tangent-number reduction for [A037239](https://oeis.org/A037239) in Proposition 7.3 (where Lean defines `A037239 m := 8 * 2^padicValNat 2 m`); the modular-form Sturm bound on $M_4(\Gamma_0(2))$ (Theorem 5.2); Haar–Weyl integration on $\operatorname{USp}(6)$ and $\operatorname{USp}(4)$; and the Python/NumPy catalog-scan implementations themselves.

## 9. Discussion, Limitations, and Future Directions

### 9.1 Automated Mathematical Discovery and Literature Deduplication

The central algorithmic lesson of this study is that breaking the quadratic comparison barrier across a modern mathematical encyclopedia requires hashing *algebraic invariants of transformation orbits* rather than raw prefixes or textual metadata. Computing depth-$8$ Jacobi continued fraction invariants over $\mathbb{F}_{2^{61}-1}$ (Track A, $68.40\text{ s}$) and five orthogonal non-affine transform families over $\mathbb{F}_{7\cdot 2^{26}+1}$ (Track B, $30.13\text{ s}$ local compute) scanned all $402{,}424$ sequences in the OEIS in under two minutes of single-machine CPU time, replacing $\approx 8.1 \times 10^{10}$ pairwise checks with an $O(N)$ hashing pass followed by targeted bucket verification.

Even in a curated repository as mature and heavily cross-referenced as the OEIS [43, 34], the dialect barrier remains substantial. Across $101$ high-distance cross-domain pairs audited across four disjoint waves, $81$ ($80.2\%$) carried no direct OEIS cross-reference and $56$ ($55.4\%$) shared neither a direct link nor any common outgoing $1$-hop reference in the scanned fields. Our portable verification suite checks $51$ curated cross-domain bridge records via symbolic generating-function or recurrence identities (where applicable), exact prefix verification, and cited external theorems (spanning Stage I, Stage II, Wave 2, and Track B), while our Lean 4 library (Section 8) kernel-checks $135$ foundational, negative-control, conjecture-step, and algebraic bridge theorems. Crucially, automated orbit matching did not merely rediscover prior links missing from the OEIS cross-reference graph: importing an autonomous species ODE ([A000587](https://oeis.org/A000587) $\leftrightarrow$ [A007549](https://oeis.org/A007549)), a ladder-graph chromatic polynomial ([A094577](https://oeis.org/A094577) $\leftrightarrow$ [A207864](https://oeis.org/A207864)), a Watson Bessel product factorization ([A005558](https://oeis.org/A005558) $\leftrightarrow$ [A145847](https://oeis.org/A145847)), or a Lagrange inversion identity ([A005756](https://oeis.org/A005756) $\leftrightarrow$ [A090347](https://oeis.org/A090347)) immediately settled six dated OEIS conjecture targets and supplied missing closed-form generating functions.

### 9.2 Why Finite-Prefix Matching Fails Without Formal All-$n$ Proof

Our negative controls provide a quantitative cautionary tale for empirical sequence matching and machine-learning approaches to automated conjecturing. In the spirit of Guy's Strong Law of Small Numbers [26], finite-prefix agreement—even across dozens of exact integer terms—is systematically treacherous at catalog scale:

- Exact arbitrary-precision checking filtered $7{,}093$ modular collisions across distinct rejection categories ($120$ primary Track A mismatches on exact checking, $17$ Track A scale parameter-recovery/mismatch exclusions, and $6{,}956$ Track B directed family-record mismatches on exact checking; $7{,}076$ exact-checking mismatches across primary Track A and Track B), including deceptive near-misses such as Gregorian leap-day intervals ([A131921](https://oeis.org/A131921)) colliding with $q$-Catalan numbers ([A090192](https://oeis.org/A090192)) for $24$ consecutive terms under OGF reversion.

- Most decisively, two unlinked pairs matched *every single common published OEIS term* yet failed as infinite-domain identities for fundamentally different reasons: the directly unlinked *finite-domain negative control* [A004729](https://oeis.org/A004729) $\leftrightarrow$ [A117998](https://oeis.org/A117998) ($23/23$ common stored terms, holding at all $32$ defined indices $0 \le n \le 31$, before [A004729](https://oeis.org/A004729) terminates with keyword `fini` at the $32$ divisors of $2^{32}-1$ while $\mathrm{A117998}(32) = 2^{32} F_5$ continues infinitely) and the completely unlinked *infinite-domain numerical impostor* [A137489](https://oeis.org/A137489) $\leftrightarrow$ [A379542](https://oeis.org/A379542) ($34/34$ published terms, exact for $54$ consecutive terms before $3^{12}\cdot 2 = 1{,}062{,}882$ overtakes $2^{12}\cdot 263 = 1{,}077{,}248$ at index $k = 54$).

Contrast that $54$-term arithmetic disguise with Theorem 5.2 ([A005149](https://oeis.org/A005149) $\leftrightarrow$ [A308836](https://oeis.org/A308836)), where both sequences had only $16$ published nonzero terms yet satisfied an exact modular Picard–Fuchs theorem on $\Gamma_0(2)$. Information-theoretically, no purely statistical, neural, or finite-prefix procedure operating solely on a finite prefix of length $L$ can decide an all-index assertion across arbitrary extensions beyond $L$—a boundary concretely illustrated by comparing a $16$-term modular theorem with a $54$-term number-theoretic impostor. Pairing fast finite-field orbit hashing with rigorous symbolic and kernel-checked proof is therefore essential to achieve scientific reliability.

### 9.3 Methodological Limitations and Data Stewardship

Several clear limitations bound the scope of the present pipeline:

1. *Prefix-length and J-fraction termination thresholds:* Sequences with fewer than $16$ nonzero-stripped terms ($58{,}359$ entries, or $14.5\%$ of the catalog) were excluded from both tracks to limit accidental modular collisions. In Track A, requiring full Jacobi depth $m=8$ excluded $114{,}200$ sequences whose Hankel determinants vanished before order $8$. While this usefully filtered low-order rational generating functions (Hankel-rank bound $D \le 7$), it also excluded non-rational sequences possessing an isolated vanishing Hankel determinant—a class partially recovered by Track B (which operates directly on all $344{,}065$ eligible sequences without Hankel nonvanishing assumptions).

2. *Transform coverage:* Track B expanded discovery to five non-affine families (seven sub-families), recovering $840/842$ ($99.76\%$) directed family-verified hits missed by Track A's operational depth-$8$ J-fraction scale-key test, yet many classical combinatorial operators [5] remain unindexed—notably Stirling and Lah transforms, Hankel transforms, Möbius and Dirichlet convolutions, Boustrophedon and general Riordan-array actions, and multivariate diagonal extractions.

3. *Low-entropy and definitional collisions:* As noted in Section 7.4, zero-word-overlap filtering does not eliminate valid but low-information hits involving finite-support polynomials, eventually constant sequences, or direct transform definitions ([A062876](https://oeis.org/A062876) $\leftrightarrow$ [A353155](https://oeis.org/A353155), [A124504](https://oeis.org/A124504) $\leftrightarrow$ [A266678](https://oeis.org/A266678), [A292748](https://oeis.org/A292748) $\leftrightarrow$ [A329678](https://oeis.org/A329678)). Adding an automated entropy or recurrence-minimality filter before auditing will further sharpen candidate yield.

4. *Polite OEIS API stewardship:* All $402{,}424$-sequence computations were executed exclusively offline against bulk compressed catalog snapshots (`stripped.gz` and `names.gz`). Live JSON queries were strictly rate-limited ($0.45\text{--}1.05\text{ s}$ intervals), cached permanently on disk, and restricted to $204$ unique entries across all audits. Automated mathematical discovery tools must treat community databases as shared scholarly infrastructure rather than unconstrained scraping targets.

### 9.4 Future Directions

Four concrete research directions follow naturally from this work:

- *Generalized continued-fraction and Padé invariants:* Replacing standard Jacobi J-fractions with Stieltjes (S-fraction), Thron (T-fraction), C-fraction, and block Padé/Hankel invariants would gracefully handle isolated vanishing Hankel determinants (non-normal Padé tables), recover linear-recurrent families in structured form, and detect $q$-series and fractional-linear Möbius equivalences directly.

- *Automated holonomic and creative-telescoping provers:* Currently, converting candidate collisions into all-$n$ proofs uses curated SymPy proof templates spanning nine symbolic techniques. Integrating single-sequence D-finite and algebraic guessing tools such as `gfun` [38] and `Guess` [29] with rigorous Ore-algebra, Gröbner-basis, and creative-telescoping engines [7, 8] would enable end-to-end automated certification across the remaining hundreds of unverified capped-length hits in our local collision tables.

- *Extending kernel-checked Lean 4 formalization to analytic frontiers:* Section 8 establishes $135$ kernel-checked Lean 4 theorems covering our array-level J-fraction and positive rational convolution-power invariance framework, both deep negative controls, the formalized analytic, summability, Bessel, and recurrence steps of the four Section 6 conjecture proofs, the Hermite–Lang valuation bridge, and conditional residual-equivalence, uniqueness, and reversion theorems for the flagship algebraic, Riccati, Hayes, and non-affine bridges. Extending this formalization to the remaining analytic frontiers—specifically modular-form valence bounds on $M_4(\Gamma_0(2))$ for Theorem 5.2, Haar–Weyl integration on $\operatorname{USp}(6)$ and $\operatorname{USp}(4)$ for Theorem 5.1 and Proposition 7.2, von Staudt–Clausen tangent-number reduction for [A037239](https://oeis.org/A037239), and automated export of Ore-algebra/creative-telescoping certificates—will close the remaining boundary between computer-algebra proofs and end-to-end kernel verification.

- *Responsible OEIS curation:* To make these findings immediately actionable for the combinatorial and number-theoretic community, our companion repository provides clean, machine-verified `FORMULA` and `CROSSREFS` submission notes (`verification/oeis_submission_notes.md`) for the highest-value unlinked proved pairs and resolved conjectures, ready for human review and contribution to the OEIS.

---

## Data Availability, Reproducibility, and Acknowledgments

It is important to distinguish the two reproducibility tiers of this study. First, *every proof verification, kernel-checked Lean 4 theorem, summary table, and publication figure* is reproducible offline (given the installed Python, Lean 4/Mathlib, and LaTeX dependencies) directly from the companion repository at [https://github.com/Gajesh2007/oeis-rosetta](https://github.com/Gajesh2007/oeis-rosetta), with zero network access required:

- `lean/OEISRosetta/`: four Lean 4 (`v4.28.0` / Mathlib `v4.28.0`) modules (`Impostors`, `TransformInvariance`, `Conjectures`, `AlgebraicBridges`) kernel-checking $135$ public theorems with zero `sorry` and zero custom axioms via `lake build`.

- `verification/verify_all_theorems.py`: checks all $51$ curated cross-domain bridge records via symbolic identities (where applicable), exact prefix verification, and cited external results, alongside all $6$ dated OEIS conjecture targets and both flagship deep negative controls ($n = 31$ finite-domain termination and $k = 54$ numerical divergence) in SymPy and exact rational arithmetic from archived JSON snapshots under `data/`, emitting `verification/verification_summary.json`.

- `verification/check_hayes_a005756.py`: independently checks all six symbolic residuals and published term counts ($18/18$ on [A005756](https://oeis.org/A005756), $19/19$ on [A090347](https://oeis.org/A090347), and $45/45$ entries of rows $1$–$9$ of [A225171](https://oeis.org/A225171) via an embedded historical fixture) for Theorem 6.6.

- `verification/generate_figures.py`: regenerates Figures 1–4 directly from the archived JSON provenance files under `data/`.

- `verification/oeis_submission_notes.md`: provides curated, verified `FORMULA` and `CROSSREFS` notes ready for human review and submission to the OEIS.

Second, the *historical December 6, 2026 whole-catalog discovery scans* (`data/original_scripts/`) operated offline on the bulk OEIS catalog snapshots `stripped.gz` ($33.97\text{ MB}$) and `names.gz` ($7.86\text{ MB}$) [34], which are excluded from the repository due to bulk size and referenced externally via `data/SOURCE_LINKS.md` (because upstream OEIS snapshots evolve daily, exact bit-for-bit replay of the historical whole-catalog scan requires the December 6, 2026 snapshot files, whereas the resulting scan aggregates, selected candidate records, $204$-entry monotonic JSON audit cache `data/cycle4/oeis_c4_cache.json`, and downstream proofs are archived in `data/`).

The author gratefully acknowledges the OEIS Foundation Inc., N. J. A. Sloane, and the worldwide community of OEIS editors and contributors whose decades of careful curation made this investigation possible.

---

## References

[1] Gert Almkvist, Duco van Straten, and Wadim Zudilin, *Generalizations of Clausen's formula and algebraic transformations of Calabi–Yau differential equations*, Proceedings of the Edinburgh Mathematical Society **54** (2011), no. 2, 273–295.

[2] Yu Hin Au, Fatemeh Bagherzadeh, and Murray R. Bremner, *Enumeration and asymptotic formulas for rectangular partitions of the hypercube*, Journal of Integer Sequences **23** (2020), Article 20.1.4, 27 pp., Preprint arXiv:1903.00813, 2019.

[3] Yu Hin Au and Murray R. Bremner, *Enumerating multi-operator monomials in commutative and noncommutative settings*, Preprint arXiv:2604.25731, 2026.

[4] Bruce C. Berndt, *Ramanujan's notebooks, part II*, Springer-Verlag, New York, 1989.

[5] Mira Bernstein and N. J. A. Sloane, *Some canonical sequences of integers*, Linear Algebra and its Applications **226–228** (1995), 57–72, Erratum in *Linear Algebra Appl.* 320 (2000), 210.

[6] Miklós Bóna (ed.), *Handbook of enumerative combinatorics*, CRC Press, Boca Raton, FL, 2015.

[7] Alin Bostan, *Calcul formel pour la combinatoire des marches*, Habilitation à diriger des recherches, Université Paris 13, Laboratoire d'Informatique de Paris Nord, 2017.

[8] Alin Bostan, Frédéric Chyzak, Mark van Hoeij, Manuel Kauers, and Lucien Pech, *Hypergeometric expressions for generating functions of walks with small steps in the quarter plane*, European Journal of Combinatorics **61** (2017), 242–275.

[9] Alin Bostan, Kilian Raschel, and Bruno Salvy, *Non-D-finite excursions in the quarter plane*, Journal of Combinatorial Theory, Series A **121** (2014), 45–63.

[10] Alin Bostan, Jordan Tirrell, Bruce W. Westbury, and Yi Zhang, *On some combinatorial sequences associated to invariant theory*, European Journal of Combinatorics **105** (2022), 103554, 22 pp., Preprint arXiv:2110.13753.

[11] Mireille Bousquet-Mélou and Marni Mishna, *Walks with small steps in the quarter plane*, Algorithmic Probability and Combinatorics, Contemporary Mathematics, vol. 520, American Mathematical Society, Providence, RI, 2010, pp. 1–40.

[12] Mireille Bousquet-Mélou and Guoce Xin, *On partitions avoiding 3-crossings*, Séminaire Lotharingien de Combinatoire **54** (2006), Article B54e, 21 pp.

[13] Mathilde Bouvel, Veronica Guerrini, Andrew Rechnitzer, and Simone Rinaldi, *Semi-Baxter and strong-Baxter: two relatives of the Baxter sequence*, SIAM Journal on Discrete Mathematics **32** (2018), no. 4, 2795–2819, Preprint arXiv:1702.04529, 2017.

[14] Murray Bremner and Sara Madariaga, *Permutation of elements in double semigroups*, Semigroup Forum **92** (2016), no. 2, 335–360.

[15] D. J. Broadhurst and D. Kreimer, *Knots and numbers in $\phi^4$ theory to 7 loops and beyond*, International Journal of Modern Physics C **6** (1995), no. 4, 519–524.

[16] Predrag Cvitanović, Benny Lautrup, and Robert B. Pearson, *The number and weights of Feynman diagrams*, Physical Review D **18** (1978), no. 6, 1939–1949.

[17] Leonardo de Moura and Sebastian Ullrich, *The Lean 4 theorem prover and programming language*, Automated Deduction – CADE 28 (Cham), Lecture Notes in Computer Science, vol. 12699, Springer, 2021, pp. 625–635.

[18] Colin Defant, *Motzkin intervals and valid hook configurations*, Preprint arXiv:1904.10451, 2019.

[19] Nachum Dershowitz, *Touchard's drunkard*, Journal of Integer Sequences **20** (2017), Article 17.1.5.

[20] Persi Diaconis and Mehrdad Shahshahani, *On the eigenvalues of random matrices*, Journal of Applied Probability **31** (1994), no. A, 49–62.

[21] Eric S. Egge, *Enumerating rc-invariant permutations with no long decreasing subsequences*, Annals of Combinatorics **14** (2010), no. 1, 85–101.

[22] Philippe Flajolet, *Combinatorial aspects of continued fractions*, Discrete Mathematics **32** (1980), no. 2, 125–161.

[23] Philippe Flajolet and Robert Sedgewick, *Analytic combinatorics*, Cambridge University Press, Cambridge, 2009.

[24] Walter Gautschi, *Orthogonal polynomials: Computation and approximation*, Numerical Mathematics and Scientific Computation, Oxford University Press, Oxford, 2004.

[25] Samuele Giraudo, *Algebraic and combinatorial structures on pairs of twin binary trees*, Journal of Algebra **360** (2012), 115–157.

[26] Richard K. Guy, *The strong law of small numbers*, American Mathematical Monthly **95** (1988), no. 8, 697–712.

[27] Richard K. Guy, *Catwalks, sandsteps and Pascal pyramids*, Journal of Integer Sequences **3** (2000), Article 00.1.6.

[28] John P. Hayes, *Enumeration of fanout-free Boolean functions*, Journal of the ACM **23** (1976), no. 4, 700–709.

[29] Manuel Kauers, *Guessing handbook*, RISC Report Series 09-07, Research Institute for Symbolic Computation (RISC), Johannes Kepler University, Linz, Austria, 2009.

[30] Kiran S. Kedlaya and Andrew V. Sutherland, *Hyperelliptic curves, $L$-polynomials, and random matrices*, Arithmetic, Geometry, Cryptography and Coding Theory, Contemporary Mathematics, vol. 487, American Mathematical Society, Providence, RI, 2009, pp. 119–162.

[31] Greg Kuperberg, *Spiders for rank 2 Lie algebras*, Communications in Mathematical Physics **180** (1996), no. 1, 109–151.

[32] Morris Newman and Daniel Shanks, *On a sequence arising in series for $\pi$*, Mathematics of Computation **42** (1984), no. 165, 199–217.

[33] Heinrich Niederhausen, *A note on the enumeration of diffusion walks in the first octant by their number of contacts with the diagonal*, Journal of Integer Sequences **8** (2005), Article 05.4.3.

[34] OEIS Foundation Inc., *The On-Line Encyclopedia of Integer Sequences*, [https://oeis.org](https://oeis.org), 2026, Published electronically; catalog snapshot accessed December 2026.

[35] Charles Sanders Peirce, *On the algebra of logic*, American Journal of Mathematics **3** (1880), no. 1, 15–57.

[36] Srinivasa Ramanujan, *On certain arithmetical functions*, Transactions of the Cambridge Philosophical Society **22** (1916), no. 9, 159–184.

[37] V. R. Rao Uppuluri and John A. Carpenter, *Numbers generated by the function $\exp(1-e^x)$*, Fibonacci Quarterly **7** (1969), no. 4, 437–448.

[38] Bruno Salvy and Paul Zimmermann, *GFUN: a Maple package for the manipulation of generating and holonomic functions in one variable*, ACM Transactions on Mathematical Software **20** (1994), no. 2, 163–177.

[39] Maya Sankar, *Further bijections to pattern-avoiding valid hook configurations*, Advances in Applied Mathematics **125** (2021), 102152, 34 pp., Published online December 2020.

[40] David Sankoff, *Simultaneous solution of the RNA folding, alignment and protosequence problems*, SIAM Journal on Applied Mathematics **45** (1985), no. 5, 810–825.

[41] Ernst Schröder, *Vier combinatorische Probleme*, Zeitschrift für Mathematik und Physik **15** (1870), 361–376.

[42] N. J. A. Sloane, *An on-line version of the Encyclopedia of Integer Sequences*, Electronic Journal of Combinatorics **1** (1994), Feature F1, 5 pp.

[43] N. J. A. Sloane and Simon Plouffe, *The encyclopedia of integer sequences*, Academic Press, San Diego, CA, 1995.

[44] Richard P. Stanley, *Enumerative combinatorics, volume 2*, Cambridge University Press, Cambridge, 1999.

[45] A. N. Stokes, *Continued fraction solutions of the Riccati equation*, Bulletin of the Australian Mathematical Society **25** (1982), no. 2, 207–214.

[46] Thomas Stoll, *On Hofstadter's married functions*, The Fibonacci Quarterly **46/47** (2008/2009), no. 1, 62–67.

[47] Jacob Sturm, *On the congruence of modular forms*, Number Theory (New York, 1984–1985), Lecture Notes in Mathematics, vol. 1240, Springer, Berlin, 1987, pp. 275–280.

[48] Paul S. Wang, *A $p$-adic algorithm for univariate partial fractions*, Proceedings of the Fourth ACM Symposium on Symbolic and Algebraic Computation (SYMSAC '81) (New York), ACM, 1981, pp. 212–217.

[49] G. N. Watson, *A treatise on the theory of bessel functions*, 2nd ed., Cambridge University Press, Cambridge, 1944.
