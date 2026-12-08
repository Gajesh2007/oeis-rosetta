# Independent mathematical referee report

## 1. Executive Referee Verdict

**NEEDS FIXES.** The strongest results survive substantial independent checking. The weight-four Sturm argument works with an explicitly normalized nome. The 54-term impostor has the claimed first discrepancy. The Hayes inverse-series identity holds with the stated factors of two and four. Both requested Python programs exit 0, Lean builds, all five source files elaborate without warnings, and all 132 public theorem declarations were checked for axiom dependencies.

There is a false recurrence in the G₂ proof, an incorrect Taylor coefficient in the Hayes theorem, and a missing number-theoretic argument in the zeta numerator proof. There are substantive differences between what the archive measures and what the abstract claims about rational orbits, distinct pairs, checked lengths, novelty and machine certification. Some advertised discoveries have explicit prior proofs. The count 51 is reproducible as a count of bridge records. It is unsuitable as a count of independently machine-proved combinatorial identifications or original results.

The audit used the supplied sources and cached records, independent coefficient computations, local elaboration and selected external primary sources. The exact December 6 bulk inputs are absent. I could verify internal consistency, selected classifications and all standout prefix transforms, but could not independently reproduce the historical whole-catalog run or prove historical priority from the archive. All paths below are relative to the repository. S1 through S8 mean respectively `sections/01_introduction.tex`, `02_methods_jcf.tex`, `03_methods_nonaffine.tex`, `04_verification_impostors.tex`, `05_proved_theorems.tex`, `06_conjectures_and_hayes.tex`, `07_cross_domain_atlas.tex`, and `08_discussion.tex`, all under `sections/`. V is `verification/verify_all_theorems.py`, H is `verification/check_hayes_a005756.py`, NT is `data/original_scripts/cycle4/oeis_new_transforms.py`, and VF is `data/original_scripts/cycle2/verify_full_sequences.py`.

## 2. Critical / Major Issues

1. **The displayed partition recurrence is false.** S5:300–310, V:354–375. In the operator, the term multiplied by z acts on coefficient n−1. Its multiplier is 7(n−1)²+39(n−1)+42 = **7n²+25n+10**. With the printed multiplier and n=2, the claimed equality is 112=172. The second multiplier 8(n+1)(n−1) is correct. The Python recurrence uses n+2 on the left and is correct. Replace the displayed multiplier, state n≥2 for b and n≥3 for a, and test the displayed indexing directly. The binomial identity survives.
2. **Historical priority affects two flagship results.** S5:257–289, 291–320, paper.tex:99–100. Bostan, Tirrell, Westbury and Zhang's Figure 1 and §3 explicitly relate the G₂ and enhanced-partition sequences by binomial transformation. Their Theorem 4.4 identifies the quadrant sequences including A151366 and Baxter, and Corollary 4.14 explicitly proves their OEIS recurrences and binomial relations. The 2-binomial step is two ordinary binomial steps. Credit the earlier proofs. Distinguish the composite bridge to the Hopf generators, its previously known factors, the independent rediscovery and the genuinely new contributions. Mathar's 2017 A151366 conjecture at S5:279 was already settled. [Primary paper](https://arxiv.org/pdf/2110.13753)
3. **A finite domain is mistaken for a counterexample.** S4:81–97, 130, paper.tex:101, S8:14, `lean/OEISRosetta/Impostors.lean:35–38,212`. A004729 has 32 divisors by factorization of the fixed integer. Its defining domain ends at 31 irrespective of the primality of the next Fermat number. The asserted equality holds everywhere both sides exist. At 32 only A117998 has a value. There is neither a pair of unequal OEIS values there nor a proof that all possible later Fermat numbers are composite. Report rejection of an infinite-domain identification, or explicitly introduce the zero extension and compare it with 18,446,744,078,004,518,912. Reclassify this member of the headline total.
4. **The claimed orbit completeness has the wrong field and precision.** paper.tex:94–96, S2:97–128,156, S3:42–61,178. Theorem 2.3 concerns normalized nondegenerate prefixes modulo x^(2m). In the constant-tail-α case let all α be zero, all β be 1 in one fraction and −1 in the other. The scale keys coincide, but −1 has no square root in the scan field (P≡3 mod 4), or in ℚ. Conversely, distinct rational coefficients differing by P can reduce to the same value. Bad denominators or scales reducing to zero can lose a true rational relation. State the finite-field/extension theorem in the abstract and the bounded rational reconstruction problem separately. In Track B the sparse key is an invariant only. For (1,0,1,2,3) and (1,0,1,2,−3), the d=2 keys agree although r=1 and s²=1 force s⁴=1. Exact checking is essential.
5. **840/842 is a search statistic, and the underlying records include reverse duplicates.** NT:480–495,805–826, S3:159–179,186, S7:96, paper.tex:96. Undefined J-fractions and unequal scale keys both return false. Equal keys alone do not establish an affine identity. In the archived pools both directions of A119915/A218185, A084078/A176006 and A005756/A090347 occur. The numerator and denominator sum the family counters, including directed reversion hits. Replace “strictly unreachable” and unqualified “pairs” with the actual test and counting unit. Publish a deduplicated pair/family manifest to claim a number of distinct unordered pairs.
6. **Verification lengths and attrition categories are overclaimed.** S4:13,16 versus paper.tex:96,101, S3:179, S4:136, S7:100. VF:114–115 caps at 120, NT:809–826 caps at 40/60 and takes the minimum before dropping a leading output. A064911/A199331 has stripped lengths 102 and 77 but 60 comparisons. A078678/A301773 has 29 comparable outputs, 28 checked in the scan. A modular collision does not certify 16 equal characteristic-zero coefficients, particularly for sparse keys or 15-output transforms. The 17 scale rejections include parameter-selection failure modes (VF:393–439), with no published reason per pair. A public b-file can exceed the entire data string, e.g. Hayes through index 200. Label all counts by test, index range and data source. Publish the first differing rational values or the reason no candidate was tested. [Hayes entry with b-file](https://oeis.org/A005756)
7. **The zeta numerator needs an all-index reduction proof.** S7:69–80, V:1057–1085, `lean/OEISRosetta/Conjectures.lean:620–624`. Euler's zeta value yields 4m/((2^(2m)−1)|B₂ₘ|). Getting its *reduced numerator* requires control of odd factors as well as the 2-adic valuation. A short completion is to take the integer tangent number T = (2m−1)![z^(2m−1)]tan z = 2^(2m)(2^(2m)−1)|B₂ₘ|/(2m). Integrality follows from the derivative polynomials of tan using tan′=1+tan². The ratio in the paper is 2^(2m+1)/T. Von Staudt–Clausen gives v₂(B₂ₘ)=−1, hence v₂(T)=2m−2−v₂(m). Cancellation gives exactly 2^(3+v₂(m)). Include this argument or cite a theorem of that strength. The Hermite denominator and Lang numerator proofs do work independently.
8. **Python evidence is overstated as end-to-end proof.** paper.tex:99,122–125, S5:3, S7:17,100. V:237–250,991–998,1351–1360 check short expansions of supplied formulas and a symbolic identity conditional on those formulas. V:1391–1409 uses an elementary rearrangement plus finite checks for the Euler fixed point. V:719–756 proves a Bessel identity but takes the enumerative input from outside the checker. S5:3 describes all selected unlinked pairs as subjected to verification and then proved equivalent. S5:7 explicitly sets aside the directly unlinked A187848/A233824. The ten proof records give no disposition for that pair. Clarify the selection and the disposition. Give each row its source theorem, normalization, symbolic certificate, branch/uniqueness argument, and actual number tested. Use a new count only for results whose complete mathematical specification is formalized.
9. **The Hayes theorem specifies an impossible initial expansion.** S6:179,228. Substitution in y=x(exp y−2) gives y=−x−x²−x³/2+O(x⁴). Both occurrences of +x² must change. The Lagrange computation and final EGF use the correct implicit equation, so the correction leaves the inverse formula valid.
10. **Reproducibility of the scan differs from reproducibility of the proof suite.** paper.tex:121–126, `data/SOURCE_LINKS.md:5–14`, `data/cycle4/new_transform_twins.json:2–20`. The original gz files are omitted, current URLs are mutable, and partial candidate listings cannot reconstruct the complete run. The archived discovery programs also use original machine paths. Deposit dated inputs or stable hashes plus retrievable versions, the exact execution environment and all result records. Restrict the current offline reproducibility claim to the available computations and aggregates. Link-field absence cannot certify priority or rule out an incoming third-party reference.

## 3. Minor Issues & Polish Suggestions

1. S2:51 expands a degree k+1 polynomial in a basis ending at degree k. Expand tP_k−P_(k+1) in P₀,…,P_k. S2:222 calls 9,058 sequences colliding. It is the number of excess insertions after the first member of each bucket. Exactly 14,997 sequences participate.
2. paper.tex:94, S2:156. At fixed depth, expected insertion cost is linear in records. Bucket enumeration can cost Σ choose(bucket size,2), and verification depends on lengths and integer heights. State which phase was timed and which phase has the linear bound.
3. S3:34,38. For the EGF log the running sum can carry a residue after periodic reduction. A global bound of 14(P−1)² at this length suffices. Clarify that the speedup is a measured comparison only if a benchmark baseline is supplied. S4:16 and NT:449–459 call the rational root procedure exact. The **acceptance** check is exact. The root guess uses floating point and can miss a true root, e.g. the square of 2^53+1, or overflow converting a huge integer. Use an integer nth-root procedure.
4. S4:36–42. The early auditor `data/original_scripts/cycle2/check_oeis_links.py:57` scans a fixed field list. The JSON field is `reference` (singular). Specify which stages included `example` and `ext`. “Zero shared intermediate ... anywhere” should specify *common outgoing A-number mentions in the records scanned*. Endpoint caches and log counts do not prove a no-retry history.
5. S4:74–78. The coin example is an auxiliary inverse-Euler hit. Label it separately from the 120 primary-JCF mismatches. S7:119 introduces four examples but they cover three of the four table classes. S7:8 and S8:14 use “zero-link” ambiguously. G₂ and QED have shared intermediates, as recorded in S5:24,49 (table rows). `verification/generate_figures.py:646–676` assigns eight domains and edges manually. Identify the 14 edges as curated illustrations and mark any prefix-only edge.
6. S5:125–130,190,194. Specify the logarithmic constant in the theorem itself. S5:194 correctly specifies the snapshot qualification. The comment at V:619 should distinguish 28 total transformed coefficients from 28 *additional* coefficients. S5:231–240 should consistently use the catalog's “no triangular faces” definition.
7. S7:108–113, V:1362–1375. A032091/A054549 has p=1/3 in the ordered scan convention and p=3 in the verifier because the latter cubes the other side. Store the direction with p. S7:172 should define A as the positive-degree part so that 1+A is the normalized monomial OGF.
8. S8:16. Prefix data cannot in general decide an all-index assertion. The absolute classifier claim about two *particular* examples is stronger than that fact. State the information-theoretic claim for arbitrary extensions of a given finite prefix.
9. `references.bib:35,108–117`. Correct the GFUN DOI to 10.1145/178365.178368. The assigned EJC 27(2) P2.1 belongs to Ganguly, Prasad and Spallone. Cite Defant's verified 2019 preprint and Sankar's subsequent proof. [Salvy's bibliography](https://perso.ens-lyon.fr/bruno.salvy/publications/) · [EJC issue contents](https://www.combinatorics.org/ojs/index.php/eljc/issue/view/Volume27-2) · [Defant](https://arxiv.org/abs/1904.10451) · [Sankar](https://doi.org/10.1016/j.aam.2020.102152)

## 4. Headline Numbers & Data Consistency Audit

J = `data/cycle2/jacobi_scan_results.json:2–30`, F = `data/cycle2/verified_full_candidates.json:2–10` plus its scale list, N = `data/cycle4/new_transform_twins.json:2–79`, VJ = `verification/verification_summary.json:2–23`. VJ is a proof summary and contains no whole-catalog collision census. No raw-run claim below gains an independent replication simply because two files copy the same aggregate.

| Quantity | Paper location and value | Archive / independent result | Assessment |
|---|---|---|---|
| Snapshot and pairs | abstract 94, S1:6–10, S2:156,200, S8:25. 402,424 and ≈8.1×10¹⁰ | J, N. N(N−1)/2=80,972,336,676 pairs, approximately 80.97 billion | Snapshot metadata agrees |
| Eligibility | S2:200–206, S3:147, S8:22. 56,960 + 1,399 excluded, 344,065 eligible | J and N. 58,359 excluded, zero rejected for leading residue in J | 14.15%, 0.35%, 85.50% of all entries |
| Depth 8 | abstract 95, S1:25, S2:205–206. 114,200 early, 229,865 survive | J. Sum 344,065 | 28.38% and 57.12% of whole catalog |
| Keys and buckets | S2:208–214,222. 220,807 primary, 219,684 scale, 5,939 primary collision groups | J. 4,850 duplicate-only with 11,684 members, 1,089 transformed with 3,313. Histogram 754/255/73/7. 835 additional scale groups under cutoff | 14,997 members, 9,058 excess. Largest highlighted group 36 |
| Auxiliary passes | S2:216–217. 289,010 log, 260,972 Euler survivors | J. 84 and 171 cross-hits | Different from Track B |
| Primary screening | S4:13,74. 2,075 candidates, 120 mismatches, 1,955 passes | J and F. 1,730 with ≥20 terms. 620 descriptive pre-check, 582 post-check | 120/2,075=5.78% |
| Scale screening | S1:25, S4:13. 216 candidates, 199 successes | J and F. 216−199=17 | 17 unmatched by procedure, not 17 documented late discrepancies |
| Selections | S4:31,55–59. Stage II 769→69→24, Wave 2 379→90→39 | `data/cycle3/oeis_harvest_results.json:2`, `data/cycle4/wave2_harvest.json:2` | Selected, explicitly filtered samples |
| Times | abstract 95–96, S1:25, S2:193, S3:147. 68.40 s and 30.13 s | J scan time only. N lists 1.57+9.14+19.42=30.13 s. N also lists 31.92 wall seconds. NT:607,658,732,958,1144 distinguishes timers | Historical timings, not new benchmarks |
| Track B totals | abstract 96, S3:159–179, S8:23. 842, 840, 6,956 | N. 840/842=99.7625%, 6,956/8,830=78.78%, 46/48=95.83% | Directed/family records, capped comparison, operational JCF criterion |
| Combined rejections | abstract 101, S1:25, S8:13–14. 7,076 / 7,093 / 7,095 | 6,956+120=7,076, +17=7,093, +2=7,095 | Arithmetically consistent. Different reasons and counting units. No ground-truth count of 7,095 distinct pairs of disagreeing values |
| Audited links | abstract 98, S1:37, S4:55–66, S8:7 | 101 distinct audited pairs, 56 no shared or direct mention, 25 common reference only, 20 direct | 81/101=80.2%, 56/101=55.4% |
| Cache sizes | abstract 98, paper.tex:121, S4:36,47 | 24→72→204 cache keys. 202 distinct endpoints of 101 pairs. Two extras A032121 and A049332 | 204 cached entries is correct, 204 audited endpoints would be wrong |
| Proofs and controls | abstract 99–101, S5:7,32, S7:13,96 | VJ 10+17+14+10=51. Stage II 18 dispositions incl. one finite case. One Wave 2 mismatch. `data/cycle4/proved_identities.json:2–21` pertains only to Stage II | 51 distinct bridge records. Eight non-affine atlas entries + two in S6. Ten Wave 2 table entries + two extra + two in S6 |
| Conjectures | abstract 100, S6:3, S7:80,85 | VJ 3 core +1 recurrence +2 bonus =6 distinct listed targets | Four in S6, two in S7. Hayes is separate. Earlier A151366 settlement discussed in §2 above |
| Other parameters | S2:28,43, S3:8,42–61, S4:23–31,41 | 16 terms, 15 Jacobi parameters, 56 updates, 7 inversions, 50,000 rows per batch, hash lengths 15/16, 140 stopwords, 11 domain categories, 26 designated hubs | Configuration choices. 13 primary key coordinates and 12 generic scale coordinates at depth 8 |

**Family table rebuilt from N's seven separate records.** Raw overlaps count hash overlaps as the implementation defines them. They are not a count of all unordered OEIS pairs.

| Family | Raw | Tested | Retained | Missed by JCF criterion | First mismatch recorded in counter | Failed root/parameter recovery | Other exclusions |
|---|---:|---:|---:|---:|---:|---:|---:|
| OGF reversion | 1,418 | 172 | 96 | 96 | 76 | 0 | 0 |
| Shifted reversion | 427 | 152 | 65 | 65 | 83 | 4 | 0 |
| OGF log derivative | 915 | 297 | 194 | 194 | 103 | 0 | 0 |
| OGF power | 13,530 | 7,518 | 207 | 207 | 6,283 | 7 | 1,021 |
| Euler | 706 | 444 | 123 | 123 | 321 | 0 | 0 |
| EGF log | 648 | 199 | 111 | 111 | 88 | 0 | 0 |
| EGF reversion | 469 | 48 | 46 | 44 | 2 | 0 | 0 |
| Total | 18,113 | 8,830 | 842 | 840 | 6,956 | 11 | 1,021 |

The S3:173 footnote reconciles the apparent deficit of 1,032. The 1,021 is the residual count of trivial/height-filtered matches. The archive gives no split of this number by reason. The 365→207 figure at S4:141 is a comparison with a prior filter configuration, not an additional kill counter.

| Snapshot audit | Distinct pairs | No direct or shared reference | Shared reference only | Direct | No direct | Data source |
|---|---:|---:|---:|---:|---:|---|
| Pilot | 12 | 6 | 5 | 1 | 91.7% | cycle2/oeis_link_check_summary.json |
| Stage II | 24 | 13 | 5 | 6 | 75.0% | cycle3/oeis_harvest_results.json |
| Wave 2 | 39 | 21 | 9 | 9 | 76.9% | cycle4/wave2_harvest.json |
| Track A subtotal | 75 | 40 | 19 | 16 | 78.7% | Previous three rows |
| Non-affine | 26 | 16 | 6 | 4 | 84.6% | cycle4/new_transform_twins.json |
| Total | 101 | 56 | 25 | 20 | 80.2% | All four cohorts |

I also re-extracted A-number mentions from endpoint data in the final cache and reproduced these cells. The pilot's direct hit is labeled `LINKED` in its original record. Snapshot classifications are meaningful even if a later entry or an earlier article already contains the same mathematics. The historical HTTP counters 24, 48 and 78 for the first three passes and 2 for the final recorded non-affine run describe cache states, not a reconciliation of every fetch ever made. The final pool has four audited records per non-affine subfamily except shifted reversion with two. I compared all 39 ordered Wave 2 CSV records with the corresponding JSON records. All 25 CSV fields in each row agree, 975 cells total, after rendering JSON scalar values as text. Each of the 24 pilot records is carried over field-for-field into the 72-record cache, and each of those into the 204-record final cache. A151363 and A281784 both cite the same 2014 Bostan–Raschel–Salvy paper in their cached link fields (data/cycle2/oeis_api_cache.json:155,179), although S5:21 rightly classifies the pair as completely unlinked by the A-number rule. The Stage II methods histogram in `data/cycle4/proved_identities.json` is 6 radical, 3 algebraic, 2 Bessel, six singleton proof categories and one finite-domain disposition, totaling 18.

## 5. Section-by-Section Mathematical Proof Audit

### Section 2 — finite Jacobi parameters

* **Definition 2.1, S2:6–28.** Remove the leading zero block, retain internal zeros and divide by the first retained value. Reduction requires a nonzero leading residue. Normalization requires a nonzero sequence and loses both the raw origin and the scalar. Congruence mod x^(2m) uses positions 0,…,2m−1. There are m diagonal and m−1 nonzero off-diagonal parameters. It makes no assertion about the next term.
* **Proposition 2.2, S2:34–79.** The Hankel criterion and mixed moments are correct. With h_k=Δ_k/Δ_(k−1), β_k=h_k/h_(k−1), r_k=L(t^(k+1)P_k)/h_k, coefficient comparison in tP_k gives α_k=r_k−r_(k−1). The orthogonality step and last-tail remainder use the indicated nonzero h's. An explicit converse fills the brief phrase at line 79. For the depth-m tridiagonal Jacobi matrix J, take moments e₀ᵀJⁿe₀ by expanding its resolvent. Monicity and the tridiagonal recurrence give the orthogonal basis up to degree m−1, with diagonal norms 1, β₁, β₁β₂,… . Unitriangular change from monomials preserves the determinant. This only consumes moments through 2m−2. The next moment recovers the last α. For m=1 the criterion is Δ₀=1, α₀=a₁, and the loops are empty. At m=8 one can reuse the previous h inverse to perform seven inversions.
* **Theorem 2.3, S2:97–154.** Scale contributes sα and s²β. Under the binomial substitution each tail becomes T(x/(1−cx))/(1−cx), so every diagonal gains c. INVERT subtracts λx from the reciprocal at the top and adds λ only to α₀. All denominator constants are 1. The primary key determines c=α₁′−α₁ and λ=α₀′−α₀−c uniquely. In the generic scale case the first nonzero δ_r gives the unique s=δ_r′/δ_r. The squared ratio forces s²=β₁′/β₁, and equality of the remaining ratios recovers all coordinates. In the constant case any square root in the algebraic closure works, with c=α₁′−sα₁ and λ=α₀′−sα₀−c in the same extension. Over the odd scan field there are two choices or none. The independent generic coordinate count is 12; vanishing strata have lower dimension. The proof is sound for its explicit local hypotheses. Distinguish it from the broader abstract wording.
* **Proposition 2.4 and benchmarks, S2:158–187.** For D=max(deg P+1,deg Q), the recurrence holds from index D. Column D of the (D+1)-row Hankel matrix is a combination of previous columns. If earlier determinants survive, h_D=0; an earlier zero is also possible. This gives a sufficient rejection condition. S2:171's order bound presumes a homogeneous recurrence starting at its order. With a late starting index a small denominator need not bound D. At S2:164 the specified D is a Hankel-rank bound for the sequence starting at a₀. Explain the realization convention before calling D the McMillan degree (a constant transfer function has standard dynamical degree zero). Catalan, Bell, factorial, translation, INVERT, mixed parameters, recurrence rejection and the 16-term round trip passed on rerunning the original tests.

### Section 3 — vector arithmetic and seven search channels

* **Proposition 3.1, S3:8–38.** Independent integer primality testing gives prime P=469,762,049 and primitive root 3. P−1=7·2²⁶. The residues 3^((P−1)/2) and 3^((P−1)/7) mod P are 469,762,048 and 132,422,475. They certify the full order once primality is known and yield roots of every power-of-two order through 2²⁶. The exact maximum sum of 16 reduced products is 3,530,822,107,858,468,864, or 38.28125% of INT64_MAX to the displayed precision. The maximum count of unrestricted worst-case products for this P is 41 (42 fail). For 16 nonnegative products with a common per-factor bound the maximum bound is 759,250,124. These limits concern a single accumulation. Batch size 50,000 does not multiply the bound. An arbitrarily large raw sequence integer must first be reduced before being stored as int64. The implemented prefix has 16 entries, maximum ordinary coefficient index 15 for normalized arrays and degree 16 for x times that array.
* Reversion uses at most 15 products in solving and 16 in power-table updating. Log derivative uses a signed difference with at most 14 products. The largest proper-divisor sum for n≤15 is 16 at n=12. Euler reduces the difference before modular inversion/multiplication. The EGF-log kernel reduces its binomial-weighted factor before the second multiplication (largest binomial 3,432). Factorial EGF reversion uses (k+1)! and its inverse with k+1≤16<P. This argument covers these implementations; 41 terms alone would not justify extending the other kernels and indexing unchanged.
* **Hashing, S3:42–62.** Dense normalization cancels r and s. Sparse powers preserve the ratios but lose compatible-root information. Requiring ≥4 nonzeros and discarding geometric profiles reduces recall. A nonzero coordinate can disappear modulo P. No assertion of exhaustive characteristic-zero discovery follows.
* **Families, S3:69–143.** Reversion of xF gives g₀=1 and the stated coefficient recurrence. SHIFT1 compares g_(n+1) with b_n. For log derivative c_n=n a_n−Σc_k a_(n−k). Comparing two log arrays with zero-based array index n−1 gives exponent p=r/s, not r. Comparing with ordinary coefficients gives the shifted integral/exponential formula. Inverse Euler follows from c_n=Σ_(d|n)d e_d. For EGF log, differentiating yields choose(n−1,k−1), and EGF reversion requires factorial index k+1 both ways. With E_A,E_B of linear coefficient 1, E_A⁻¹(y)=E_B(sy)/s is correct. Full log, exp, integration and uniqueness arguments belong in characteristic zero. In characteristic P, 1+x^P has zero derivative and unit constant. The truncated operations here are below P. All five original kernel tests passed. NT:548 checks the correct signed C_(n+1) for the inverse of x/(1−x)². Its success message at NT:549 prints C_n. S3:143 has the correct index. S3:145–186 uses the counting conventions of §4 above.

### Section 4 — reconstruction, audit and controls

* **S4:6–32.** Extended Euclidean rational reconstruction establishes uniqueness in height bounds with 2B²<P and invertible denominator, not an all-rational search. Testing both signs of a rational square root is sufficient in the constant-δ case. In generic collisions one can use the δ-ratio directly. The exact comparison must use both first-nonzero indices and scalars. Title/domain scores, stopwords, small groups and hub lists are selection rules, not a measure of mathematical distance with a known error rate.
* **Example 4.1, S4:72–79.** The two named Kolakoski-related breaks are recorded at zero-based 20 with common lengths 32 and 36. The inverse Euler exponents of the coin product are supported on 1,2,5,10. Shifting them gives 0,1,4,9, then a mismatch against squares at 16 (0 versus 1).
* **Proposition 4.2, S4:81–97.** Lucas in characteristic two gives the bit-product. The five primes 3,5,17,257,65537 are distinct, with lower-factor product F_j−2<F_j at the highest differing bit. The 32 subset products therefore enumerate *all sorted* divisors. Exactly 23 common stored terms, 32 equal defined terms, no 33rd divisor. F₅=641·6,700,417. The right term at 32 is 2³²(2³²+1), as reported. This is a valid domain negative control.
* **Proposition 4.3, S4:99–126.** τ(N)=26 forces p²⁵ or p¹²q with unequal primes. The first alternative is at least 33,554,432. Below 2·3¹² the only possibilities are 4096 times odd primes 3 through 257 inclusive, exactly 54. 2·3¹²/4096=259.49267578125, between p₅₅=257 and p₅₆=263. With a one-based and b zero-based, a(54)=1,052,672 and a(55)=1,062,882 replaces 1,077,248. The diagonal binomial coefficient is 1, so the normalized discrepancy is −14,366/12,288=−7,183/6,144. Independently summing signed prime differences gives b(54)=−11,012,785,355,044,818, b(54)/3=−3,670,928,451,681,606 and transformed a(54) in the paper's tilde notation = −22,554,184,407,131,794,447/6,144. The equality holds exactly for k=0,…,53 before this first break. There are 34 common terms in the main data strings.
* **Examples 4.4–4.5, S4:134–143.** Archived examples give 24/40 for Gregorian and 17,19,21/35 in the partition family. The rational functions for the bead/Clifford case obey raw F₁(x)=F₂(2x)/2. At log-array (r,s)=(2,2) this is the trivial normalized power p=1. This illustrates a repaired exclusion rule. The examples do not establish the first mismatch distribution of all rejected records.

### Section 5 — six flagship theorems

1. **A138541/A145870, S5:69–123.** Weyl integration and Andréief with the normalized symplectic eigenangle density give the 3×3 Hankel determinant. The Fourier parity filter gives F₁=F₃=0, F₀=I₀−I₁, F₂=I₁/t, F₄=2(tI₀+tI₁−I₁)/t², with I_j=I_j(2t). Its value at t=0 is 1. Substitution t↦−t and multiplication by exp(t) implement the moment of 1−tr(A²). Factoring off the Motzkin EGF exp(t)I₁/t leaves even EGF coefficients C_k C_(k+1) and odd coefficients C_(k+1)² by the factorial product/Vandermonde formula. The convolution is exactly Egge's catalog formula with j versus n−j interchangeable by reindexing. All t denominators here are removable. Compactness justifies expanding under the integral, or coefficients can be integrated individually. Supply the precise source for the combinatorial enumeration in addition to the sequence match. [Egge's record](https://oeis.org/A145870)
2. **A005149/A308836 and remark, S5:125–195.** For the two eta quotients the exponent pairs at 1,2 are (16,−8) and (−8,16). Their sums give weight 4. Both eta congruences are 0 modulo 24 (one sum is 24 and the other 0), the characters are trivial since the powers of 2 are squares, and the cusp orders at (∞,0) are respectively (0,1) and (1,0). The quasimodular anomalies in A=2E₂(2τ)−E₂(τ) cancel. It is holomorphic at both cusps (under Fricke it transforms to −A in weight two). Thus A²,E₄(τ),E₄(2τ),f₁,f₂ are indeed in the *same* M₄(Γ₀(2)). The index is 2(1+1/2)=3. The bound is floor(4·3/12)=1, requiring q⁰ **and** q¹. Their respective linear coefficients are 48,240,0,−16,1. This proves all three identities by the valence bound, or integral Sturm comparison in all characteristics. V:569–600 checked q⁰,…,q²⁸ inclusive, 29 coefficients for each equality. S5:146 says through q¹⁶, a valid lower bound that understates the actual script precision.
   
   With h=f₂/f₁, x=64h/(1+64h), and z=x/64, h=z/(1−64z), giving choose(n−1,k−1)64^(n−k). With D=q d/dq, substitution yields Dx=x(1−x)A. For the square root with value 1 the flux is 8 DA/A^(3/2), with derivative 3√A Dx. The extra terms for the log companion cancel identically. These manipulations are valid as Laurent/log series locally at the cusp, away from other zeros when dividing analytically. The repeated indicial root 0 leaves addition of a constant multiple of T_R to T_C. Fix T_C=T_R log(x/64)+O(x), equivalently q~x/64. The common OEIS comment using log x gives a nome larger by 64 unless divided by 64. This also specifies the local log branch up to the usual exponential periodicity. The first transformed nontrivial term is −24+64=40. V:619–648 compares 16 cached positive-index terms per side and 28 total generated bridge terms, i.e. 12 additional. The short snapshot is evidence about scan risk, not proof. [Nome record](https://oeis.org/A308836) · [Newman–Shanks](https://doi.org/10.1090/S0025-5718-1984-0725996-9)
3. **A005412/A274844, S5:197–229.** Use x for the original squared coupling and shift each OGF once. From A=x+2x²A′+A² get c₀=1, c_n=2n c_(n−1)+Σc_k c_(n−1−k). For y_n=((2n−1)!!)^2/n!, (n+1)y_(n+1)=(2n+1)² y_n gives 4z²Y″+(8z−1)Y′+Y=0 and F₂=Y′/Y. Substitution F₁(2z)=F₂/(1+2zF₂) gives exactly the factor (1+2zF₂)⁻² times the second Riccati residual. Both denominator constants are 1. Uniqueness follows recursively; the rapidly growing Y need only exist formally. V:653–669 verifies this conjugacy, not enumeration of diagrams. [Cvitanović–Lautrup–Pearson](https://doi.org/10.1103/PhysRevD.18.1939)
4. **A045743/A236339, S5:231–255.** Note the *adjoined* constant 1 in F and the absent constant in C. Clearing (1−C)⁴ in P gives x−C+2C²−C⁴=−Q. At x=0 the selected branches have P_F(0,1)=−1 and Q_C(0,0)=1. This proves the stated transformation given the two enumeration equations. The normalized scanner uses λ=−1 in the opposite rearrangement of the shifted coefficients. Cite a derivation for the Hanna graph quartic or derive it from the binomial sum in the record.
5. **A151366/A217216, S5:257–289.** Independently inserted the displayed hypergeometric pullback into L₁₅₁. With w as printed, use w(1−w)U″+(2−2w)U′−3U/16=0. After elimination the constant residual after subtracting 12 and the U,U′ multipliers were each exactly zero. Take the root with value +1, the regular Gauss solution and cancel the apparent x⁻³ poles. Substituting z=x/(1+2x) conjugates L_Bax[(1+2x)A] to L₁₅₁[A]. The factor (n+3)(n+4) determines every coefficient including n=0. The shifted Baxter binomial sum needs its known recurrence as external input (or supply a telescoping certificate). The free-algebra Hilbert series gives G=B/(1+zB) for the shifted generator OGF. The catalog offsets are 0 and 1. The Python program checks the conjugation and truncated operators at V:382–420, not the general Gauss reduction or Baxter summation recurrence. Prior work settles the central Baxter step. [Invariant-theory paper](https://arxiv.org/pdf/2110.13753) · [Giraudo](https://doi.org/10.1016/j.jalgebra.2012.03.020)
6. **A059710/A108307 and remark, S5:291–320.** The correct n−1 multiplier is given in §2 of this report. The a recurrence has valid shifts and initials 1,0,1. L_A and L_B have the indicated constant source 30. z=x/(1+x) and B̃=(1+x)A conjugate the two operators exactly. Their indicial factor (n+5)(n+6) excludes ambiguity at any n≥0 in ℚ. Hence the *theorem* is true despite the displayed proof error. The remark should identify the earlier binomial-transform theorem explicitly. [Earlier proof and sequence table](https://arxiv.org/pdf/2110.13753)

### Section 6 — four conjectures and Hayes

* **Bala, 24 February 2025, S6:9–45.** Deleting the increasing root gives a set of cliques, each contributing a nonempty set of rooted children. The minimum label accounts for differentiation. Hence A′=exp(exp A−1), A(0)=0, A′(0)=1. The inverse derivative is exp(1−exp y). Zero constant fixes its integration constant and yields the n−1 shift of the complementary Bells. With u=exp A−1, u′=(1+u)exp u. Induction gives D^(n−1)exp(u) at u=0 for n≥1. Local analytic solutions exist, or all operations can be formal over ℚ.
* **Bala, 12 March 2012, S6:51–80.** The extension counts x−1 and (x−2)² and initial K₂ yield x(x−1)(x²−3x+3)^n, first for integer colors ≥2 and then polynomially. Falling factorials correspond to unlabeled color classes. Poisson(1) expectation sends each falling factorial to 1, so the factor x(x−1) shifts k to m+2 and the quadratic becomes 1+m+m². The finite binomial expansion gives the bridge to A094577(j). To justify its Bell representation directly, in a partition of [2j+1] with j+1 smallest in its block, choose which r of the j larger labels stay outside it. Partition them together with the j smaller labels, giving Σ choose(j,r)B_(j+r). This is the central Peirce formula used here, with a forced distinguished block. Factorial decay gives absolute convergence for each n.
* **Phillabaum, 25 February 2011, and Bala, 5 November 2025, S6:86–132.** The reflection/Hanna formula has even term (2k)!(2k+1)!/[k!²(k+1)!²] and odd term (2k+1)!(2k+2)!/[k!(k+1)!²(k+2)!], including a₀=1. These are precisely the two parities of I₁(I₀+I₁)/t. Multiplying by exp(t) supplies the Motzkin factor. The other factor has EGF coefficients choose(m,floor(m/2)), yielding the specified binomial convolution for the length-2n involutions. For the Kummer remark the two regular solutions of parameters (1/2,2;−4t) and (3/2,3;4t) have initial value 1 and match exp(−2t)(I₀+I₁) and exp(2t)I₁/t. The indicial factors have no positive integer root. The t=0 singularity is removable. This establishes equivalence of two proposed expressions; the November observation is not an additional counted conjecture. [Egge's formula](https://oeis.org/A145847) · [Walk record](https://oeis.org/A005558)
* **Mathar, 14 June 2016, S6:138–155.** Use A069731(k+1)=2^(k−1)C_(k+2), including k=0. The (−1,6) transform of its radical is the displayed F₂, with the root equal to 1 at zero. Equivalently 16z³F₂²+(4z²−8z+1)F₂=1−7z, a unique branch. Differentiation gives z(1−4z−12z²)F₂′+(3−4z−12z²)F₂=3. Its n≥2 coefficient is exactly the conjecture, with a₀=a₁=1.
* **Hayes, S6:161–246.** Column-k EGF g^k/k! follows from the canonical AND factorization into an unordered set on disjoint labeled supports. Complementation pairs a top OR with a top AND for n≥2; the two literals at n=1 produce g=2t+exp(g)−1−g. This fixes g=W(2t) uniquely as a formal series. The derivative of w↦2w−exp(w)+1 at zero is 1. The analytic expression selects Lambert W₀ at −exp(−1/2)/2, where its value is −1/2; the other real branch gives the wrong constant. Column 2 is g²/2 and its derivative is 2g/(2−exp g). The shift has F′(0)=4. From Prüfer words the signed leaf sum is (n−2)![z^(n−2)](exp z−2)^n, valid also at n=2. Lagrange inversion for φ=exp z−2 and Ψ′=φ gives E=exp y−2y−1 with y=xφ(y). Then y=W(−E), E⁻¹(u)=−W(−u)/(2−exp W(−u)), F=−2E⁻¹(−2t), and H⁻¹(w)=−E(−2w)/2 with H=F/4. These hold formally with unit denominators. Correct the two printed y coefficients. Luschny's 29 January 2016 Bell transform, and Howroyd's 28 March 2025 PARI program for exp(yW(2t))−1, are documented in the auxiliary record. The unshifted column formula is an immediate consequence. The primary record already identifies column 2. Distinguish an independently derived reversion from a verified broad priority claim. [Hayes](https://doi.org/10.1145/321978.321988) · [Triangle and dated contributions](https://oeis.org/A225171) · [Column identification](https://oeis.org/A005756)

### Section 7 — all atlas results

* **Proposition 7.1, S7:40–49.** Fix an ordered shape (i,j,k) of volume m. Lexicographic traversal gives a composition of n into m positive parts, with choose(n−1,m−1) possibilities. There are d₃(m) such shapes, so summing over 1≤m≤n gives A159297(n). Both catalog offsets are 1. This is a direct independent proof.
* **Proposition 7.2, S7:51–66.** The determinant (I₀−I₂)(I₀−I₄)−(I₁−I₃)² has constant 1 and gives the USp(4) trace EGF. The height-five tableaux EGF is exp(t) times this determinant. The table uses (1,−1,0) from tableaux to trace, the text uses its inverse. Include the bounded-height tableaux enumeration as a sourced formula, since expanding the Haar integral proves only the trace side. [Tableaux formula and references](https://oeis.org/A049401)
* **Proposition 7.3 and Lang, S7:68–81.** The power series for the odd Hermite z-coefficients gives (2n+1)!/(2^(2n)(n+1)!) exactly after multiplication by −2. In odd double-factorial form the odd part of n+1 is itself an odd factor ≤2n+1, hence divides the numerator. The quotient stays odd, so this is lowest terms. This proves Lang's 4 January 2013 numerator conjecture including n=0. The full zeta bridge requires the additional argument in major issue 7. [Lang's conjecture](https://oeis.org/A130187)
* **A302188/A138354 and Mathar, S7:25,85.** The walk count is the twice binomial-transformed square of choose(j,floor(j/2)). The even and odd Watson products give exp(2t)I₀(I₀+I₁). For USp(4), the cos(4θ) Fourier terms in the Weyl integral give exp(t)I₀(I₀−I₁) for the centered variable tr(A⁴)+1; exp(3t)E_walk(−t) equals it. Equivalently walks count moments of 2−tr(A⁴). For the 29 October 2025 conjecture the recurrence multipliers on a_n through a_(n−4) are (n+1)², −2(n+2)(2n+1), 4(−4n²+9n+1), 8(2n+5)(n−2), 48(n−2)(n−3). Apply the translated polynomials in θ=t∂t to the fourth through zeroth EGF derivatives, setting the coefficient index to n−4. The reduction using I₀′=2I₁ and I₁′=2I₀−I₁/t vanishes at V:1543–1562. Valid for n≥4. This is an order-four *recurrence*, not a fourth-order differential operator as written in Python. Include it explicitly in the paper. [Walk classification](https://cs.uwaterloo.ca/journals/JIS/VOL20/Dershowitz/dersh3.pdf)
* **Other Wave 2 results, S7:13,24–33,86–92.** For A130813 use the +7 index and divide by 128; Möbius substitution gives (1+z)⁷/(1−z)⁸. For A003576 the scaled EGF times exp(t) gives exp((6t−1+exp(2t))/4). A002293 is the unit branch of 1+xA⁴, so scaling x by 3 proves the polygon identity. The A007555 hyperbolic derivative has constant 1 and the target offset is +1. The ordinary binomial inversion of the even Bell numbers gives A098630=2^n B_(2n). For A124355 start at 3 and divide by 2, giving EGF (1−t)⁻³. The two extra ledger records are A007334/A127670, obtained by substituting their power formulas including n=1, and A007345/A063016, obtained by de-aerating the cell-count variable into columns and taking the square-root branch with constant 1 (V:1027–1055).
* **Theorem 7.4(a), S7:121–127,145–146.** The input rational series and sign-twisted radical inverse both have zero constant and linear term 1. The roots have constant +1. In −P₂(−y) the numerator vanishes through first order before dividing by 4y. With s₈²=2s₄²−1, clearing denominators gives polynomial remainder zero. Nonzero cleared factors may be canceled in the Laurent field and both resulting expressions are regular at zero. A218185(n+1) supplies the second series.
* **7.4(b), S7:128–131,148–152.** Differentiating the square root yields xF′/F=2x(1−x²)/[(1−3x+x²)(1+x+x²)]=G/2. F(0)=1 fixes the exponential constant. The apparently opposite scan multiplier 2 multiplies the *normalized* second sequence; its first nonzero raw term is 4. The catalog extends the graph count to n=0,1 by recurrence; specify the n=1 convention in the theorem. [Graph record](https://oeis.org/A301773)
* **7.4(c), S7:132–135,154–161.** Root decomposition gives G=xφ(G) with φ=1+u+⋯+u⁹ and A=G/x. Formal logarithm and Lagrange inversion give [xⁿ]log A=[uⁿ]φ(u)^n/n. Leading-zero padding identifies the coefficient with n-digit positions of digit sum n for n≥1. Both degree shift and 1/n factor are necessary.
* **7.4(d), S7:136–140,163–167.** Each of the 2^k binary words can occur once, so the Euler exponent of 1−x^k is minus (2^k−1_(2|k)2^(k/2)). This is twice the number of nonfixed reverse-complement pairs (fixed words exist only at even length). The exponent OGF divided by 2 equals x(1−x)/((1−2x)(1−2x²)). A007179's discarded zeroth coefficient is 0. Products are coefficientwise finite. The cached entry credits the binary-word interpretation to Muñoz and Nuño, November 2, 2026. [Sequence record](https://oeis.org/A007179)
* **Four other non-affine entries, S7:168–174.** A126899 equals the cube of A296515's OGF after division by x², since the latter becomes (1+x+x²)/(1−x)². For A032091 divide by 2x⁶ before cubing, obtaining the normalized A054549. The A394948/A004113 bridge follows from U=2x Euler(U)−x, whose triangular coefficient recursion gives uniqueness, and from the two combinatorial functional equations. For A003107, A192687(k−1) is the indicator of distinct Fibonacci part sizes F_i, i≥2, with 1 occurring once. This uses the Hofstadter difference theorem beyond either a finite recurrence simulation or the Euler product calculation. Give a theorem reference or proof for that step. [Au–Bremner](https://arxiv.org/abs/2604.25731) · [Hofstadter difference record](https://oeis.org/A192687)
* **Atlas/exploratory remarks, S7:8,176–193.** The three thematic groupings impose no further identities. Prime-list equality uses 4 then 4p_n, followed by normalization and the logarithmic-transform definition. Block-size-three exclusion gives EGF log exp(x)−1−x³/6, matching the 1,1,0,1,… Rule 175 tail on the listed indexing. The 4-good-tree inverse polynomial has exactly four nonzero signed EGF coefficients; the Motzkin-excursion OGF is 1+t+t²+t³. These illustrate low-complexity identities. S7:96's A084078/A176006 is a verified scan example outside the 51-row proof ledger. Sankoff 1985 supplies RNA context, not an all-index proof of that particular transform.

### Crosswalk of the individual affine ledger rows

In the following rows the two index/value columns give the first retained raw OEIS index and its actual value. Normalize by those values before applying (s,c,λ), in the stated order. I independently recomputed *every* available common normalized coefficient from the cache using the binomial sum followed by the coefficient recursion for G=H+λxHG. Thus the final numeric column is an actual comparison count. The argument column describes the remaining all-index step or the certificate audited. Ordinary and exponential series conventions are as identified in the argument. The 42 rows include one finite-domain case. The ten non-affine records are reconciled separately in §8.

| Pair in transformation order | First left | First right | (s,c,λ) | Common terms | All-index argument or boundary |
|---|---:|---:|---|---:|---|
| A045743 → A236339 | 2 / 1 | 1 / 1 | 1, 0, -1 | 21 | Quartics with selected unit/zero branches, S5:231. |
| A059712 → A369432 | 1 / 1 | 0 / 1 | 1, -1, 0 | 25 | Radical OGFs conjugate. The raw +1 transform in the reverse direction accounts for the minus sign in this row, V:237. |
| A022558 → A194729 | 0 / 1 | 0 / 1 | -4, 32, -27 | 19 | Rationalized radicals after scale −4, binomial 32 and INVERT −27, V:252. |
| A130783 → A292029 | 1 / 1 | 2 / 1 | 2, 0, 0 | 25 | Radical arguments 1−16z² match after x=2z and the raw leading zero is removed, V:268. |
| A073157 → A258973 | 0 / 1 | 0 / 1 | 1, 1, 0 | 23 | Substitute the binomial change into the two algebraic equations. Nonzero target Jacobian, V:289. |
| A233389 → A372310 | 0 / 1 | 2 / 1 | 1, 0, 2 | 25 | Both OGFs rational in the same ternary-tree series. Eliminate that common series, V:306. |
| A039919 → A280891 | 2 / 1 | 1 / 1 | 1, -1, 0 | 26 | Radical substitution gives inverse binomial relation with different underlying offsets, V:322. |
| A059710 → A108307 | 0 / 1 | 0 / 1 | 1, 1, 0 | 25 | Corrected G₂ operator conjugation and known earlier theorem, S5:291. |
| A151366 → A217216 | 0 / 1 | 1 / 1 | 1, 2, -1 | 24 | Hypergeometric walk equation, Baxter and free generators, S5:257. |
| A151363 → A281784 | 0 / 1 | 1 / 1 | 1, 2, 0 | 30 | Reflect the step set and insert either of two idle steps; identifying permutations of size n+1 with n-step excursions requires the external walk model, V:426. |
| A138378 → A074664 | 1 / 1 | 1 / 1 | 1, -1, -1 | 24 | Convert the shifted Bell EGF to ordinary coefficients before INVERT; the two uses of Bell GFs have different factorials, V:491. |
| A262543 → A218186 | 2 / 2 | 2 / 1 | 1, 4, 0 | 24 | Radical identity with left leading factor 2, V:509. |
| A006026 → A052706 | 1 / 1 | 2 / 1 | 1, -1, 0 | 24 | Transformed algebraic residual is a nonzero multiple of the target residual; select root at 1, V:521. |
| A053175 → A202814 | 0 / 1 | 0 / 1 | 1/2, -2, 0 | 20 | EGF rescaling by 1/2 followed by multiplication by exp(−2t), V:536. |
| A004729 → A117998 | 0 / 1 | 0 / 1 | 2, 0, 0 | 23 | Valid throughout the common domain; first out-of-domain index 32, S4:81. |
| A005149 → A308836 | 1 / 1 | 1 / 1 | 1, 64, 0 | 16 | Sturm and normalized logarithmic solution, S5:125. |
| A005412 → A274844 | 1 / 1 | 1 / 1 | 2, 0, 2 | 17 | Riccati conjugacy with unit denominators, S5:197. |
| A035601 → A209404 | 1 / 2 | 0 / 1 | 1, 1, 0 | 26 | Direct rational substitution after normalization, V:669. |
| A008269 → A186246 | 0 / 1 | 0 / -1 | -2, 2, 0 | 16 | Binomial cancellation and factorial identity with negative target leading value, V:681. |
| A045890 → A127540 | 0 / 1 | 1 / 1 | 1, -1, 0 | 25 | Rationalized square-root OGFs select local root +1, V:693. |
| A038151 → A088218 | 1 / 1 | 0 / 1 | 1, 1, -1 | 27 | Binomial shift then negative INVERT of radical OGF, V:706. |
| A138541 → A145870 | 0 / 1 | 0 / 1 | -1, 1, 0 | 25 | Hankel determinant and Watson coefficients, S5:69. |
| A026945 → A218045 | 0 / 1 | 2 / 1 | 1, -1, 1 | 21 | Substitute into algebraic equation and check target Jacobian, V:758. |
| A194730 → A220910 | 0 / 1 | 0 / 1 | -1/3, 12, -32/3 | 18 | Rationalized radicals with the two fractional parameters, V:775. |
| A166587 → A386670 | 0 / 1 | 1 / 1 | 2, 6, 1 | 22 | Scaled radical with binomial shift and INVERT, V:787. |
| A030980 → A121545 | 1 / 1 | 1 / 1 | 1, 2, -1 | 21 | Substitution into implicit equations with nonvanishing branch derivative, V:799. |
| A069731 → A151483 | 1 / 1 | 0 / 1 | -1, 6, 0 | 23 | Radical and Mathar coefficient recurrence, S6:138. |
| A055303 → A380082 | 3 / 3 | 3 / 12 | 2, 0, 0 | 18 | Factorial/binomial closed forms cancel to the raw factor 2^(n−1), V:829. |
| A005558 → A145847 | 0 / 1 | 0 / 1 | 1, 1, 0 | 26 | Hanna/Watson and Egge convolution, S6:86. |
| A302188 → A138354 | 0 / 1 | 0 / 1 | -1, 3, 0 | 25 | Weyl integral, double binomial shift, S7:85. |
| A007425 → A159297 | 1 / 1 | 1 / 1 | 1, 1, 0 | 29 | Group triples by product, S7:40. |
| A049401 → A138349 | 0 / 1 | 0 / 1 | 1, -1, 0 | 29 | Height-five tableaux determinant and symplectic trace, S7:51. |
| A130813 → A001849 | 7 / 128 | 0 / 1 | 2, -1, 0 | 29 | Rational OGF, shift seven and divide by 128, S7:86. |
| A003576 → A105072 | 0 / 1 | 1 / 1 | 1/2, 1, 0 | 21 | Rescaled Dowling EGF, S7:87. |
| A002293 → A291096 | 0 / 1 | 0 / 1 | 3, 0, 0 | 19 | Unit branch of quaternary-tree equation, S7:88. |
| A007334 → A127670 | 2 / 1 | 1 / 1 | 2, 0, 0 | 18 | Substitute 2m^(m−3) and shifted power formula, V:1027. |
| A007345 → A063016 | 0 / 1 | 0 / 1 | 1, -1, 0 | 22 | Havender tableaux radical de-aerated before inverse binomial substitution, V:1040. |
| A037239 → A130188 | 1 / 8 | 0 / 1 | 2, 0, 0 | 30 | Hermite factorial reduction; zeta numerator needs major issue 7, S7:68. |
| A007555 → A131178 | 0 / 1 | 1 / 1 | 1, 1, 0 | 21 | Hyperbolic EGF derivative, S7:89. |
| A094577 → A207864 | 0 / 1 | 1 / 1 | 1, 1, 0 | 16 | Chromatic polynomial and Poisson falling-factorial expectation, S6:51. |
| A282010 → A098630 | 0 / 1 | 0 / 1 | 2, 2, 0 | 16 | Binomial inversion for even Bell numbers, S7:90. |
| A124355 → A137775 | 3 / 2 | 0 / 1 | 1, -3, 0 | 19 | Factorial EGF times exp(−3t), S7:91. |

### Bibliography and attribution

All 44 BibTeX keys are cited and every citation key resolves. That is a syntactic check. I checked the mathematical use of the references against each argument. I verified individual primary sources where the identification, priority or date mattered. Several bibliographic API lookups were rate-limited. I do not certify page-by-page coverage of every background book.

* S5:121 and S6:123 need Egge's **2010** *Enumerating rc-Invariant Permutations with No Long Decreasing Subsequences*, §7, especially Theorem 7.2(i). Its convolution for bounded ordinary involutions specializes at lengths 6 and 8 to the requisite factors. Egge's 2007 *Restricted symmetric permutations* at `references.bib:235–243` is a distinct paper. The October 21/22, 2008 OEIS records also explicitly give the two formulas. [Egge's paper](https://www.ericegge.net/papers/rc4321.pdf) · [Author's publication list](https://ericegge.net/Papers.html)
* S5:240–247. For the graph side write u=F−1. The claimed equation is u=x(1+u)^4/(1+u−u²). Lagrange gives [x^m]u=(1/m)Σ_i choose(m+i−1,i)choose(3m−i,m−1−2i), exactly the recorded enumeration with m=n−1. For the rectangular partitions use the enumeration by Au, Bagherzadeh and Bremner specialized to d=p=2, which gives x=C−2C²+C⁴. The cited double-semigroup paper discusses several different counts, including Schröder association types before the interchange relation. Cite the counted objects and equation precisely. [Graph record](https://oeis.org/A045743) · [Rectangular-partition enumeration](https://arxiv.org/abs/1903.00813) · [Earlier double-semigroup paper](https://arxiv.org/abs/1405.2889)
* S5:21's A151363/A281784 is another prior derivation. Bouvel, Guerrini, Rechnitzer and Rinaldi explicitly insert two colors of idle step and give the substitution and factor x in equations (17)–(18) and Lemma 26. The factor x is essential for strong-Baxter permutations of size n+1. S4:66 should credit Sankar for proving Defant's positive-control conjecture. S7:173 can cite Stoll's exact result on the two mutually recursive functions. [Strong-Baxter paper](https://arxiv.org/pdf/1702.04529) · [Sankar](https://doi.org/10.1016/j.aam.2020.102152) · [Stoll](https://doi.org/10.1080/00150517.2008.12428190)
* Flajolet and Gautschi support the continued-fraction/mixed-moment setting; the finite-field rank and square-class qualifications are supplied by the local argument. Wang's 1981 SYMSAC paper and Kauers's report 09-07 are appropriate for rational reconstruction and guessing. Salvy–Zimmermann's year, volume and pages agree, but the DOI needs the correction in §3. The Bostan–Chyzak–van Hoeij–Kauers–Pech 2017 article supports the hypergeometric walk method. Cite the exact model and specialization for each use. [Flajolet](https://doi.org/10.1016/0012-365X(80)90050-3) · [Wang](https://doi.org/10.1145/800206.806398) · [Kauers](https://research.jku.at/en/publications/guessing-handbook/) · [Walk paper](https://doi.org/10.1016/j.ejc.2016.10.010)
* Watson's product here also follows directly from the two defining Bessel series by Vandermonde. Diaconis–Shahshahani and Kedlaya–Sutherland support the Haar integral context. The eta quotient cusp check, weight and normalization above supply the missing specifics behind the Berndt, Newman–Shanks, Ramanujan, Sturm and Almkvist citations. Almkvist et al. give a Frobenius construction; the log normalization in the OEIS comment needs the rescaling already noted. [Kedlaya–Sutherland](https://math.mit.edu/~drew/conm487-9529.pdf) · [Sturm](https://doi.org/10.1007/BFb0072985) · [Almkvist–van Straten–Zudilin](https://doi.org/10.1017/S0013091509000959)
* The Cvitanović–Lautrup–Pearson equation is specifically π=g²+g³π′+π², so x=g² gives the paper's 2x²A′ term. Broadhurst–Kreimer and Stokes are background rather than derivations of these QED counts. Giraudo supplies the free-algebra step; Kuperberg and Bousquet-Mélou–Xin supply the G₂/partition settings. The published earlier *relations* are more specific than those background references. Hayes 1976, JACM 23, 700–709, agrees with the auxiliary record and the decomposition. Au–Bremner is indeed an April 2026 preprint. The chapter/book citations to the exponential formula and formal inversion supply mathematical principles, not OEIS-specific identifications. [Original QED equation](https://cns.gatech.edu/~predrag/papers/PRD18-78.pdf) · [Partition paper](https://www.mat.univie.ac.at/~slc/wpapers/s54bousxin.html) · [Au–Bremner](https://arxiv.org/abs/2604.25731)
* The six dated targets are individually identifiable in the archived entries or, for Lang, the external numerator entry. Peirce's 1880 work is historical context, not the modern ladder enumeration. Distinguish the graph recurrence conjectures from the 2025 operator conjecture on the same A-number and the 2011 Bessel formula from other recurrence conjectures on A005558. A citation to an entry with the word “conjecture” establishes the wording and date of the posting, not continued openness on the audit date. [Peirce record](https://oeis.org/A094577) · [Mathar's 2025 record](https://oeis.org/A302188) · [Lang](https://oeis.org/A130187)

## 6. Lean 4 Fidelity Matrix

Each declaration below was queried by its fully qualified name `OEISRosetta.<name>`. Each row quotes the axiom list for that declaration. The scope column describes the step and its surrounding argument. The expandable block after each table gives the individual mathematical statement verbatim from Lean, including hypotheses inherited from the enclosing section. Line numbers refer to `lean/OEISRosetta/<module>.lean`. “Complete” refers to the mathematical substatement described. “Conditional” identifies the exact remaining hypotheses or combinatorial input. “Partial” indicates a strict scope difference from the corresponding paper theorem. No single label in this table means that an OEIS record, external paper, SymPy calculation or NumPy implementation was imported and checked by Lean.

### Impostors

| Source line and public theorem | Paper | Axioms from Lean | Fidelity | Exact scope |
|---|---|---|---|---|
| 40 `fermat_prime_0` | S4:90–95 | `[propext, Classical.choice, Quot.sound]` | Complete | The five specified Fermat numbers are prime in ℕ. No assumption about any later Fermat number. |
| 41 `fermat_prime_1` | S4:90–95 | `[propext, Classical.choice, Quot.sound]` | Complete | The five specified Fermat numbers are prime in ℕ. No assumption about any later Fermat number. |
| 42 `fermat_prime_2` | S4:90–95 | `[propext, Classical.choice, Quot.sound]` | Complete | The five specified Fermat numbers are prime in ℕ. No assumption about any later Fermat number. |
| 43 `fermat_prime_3` | S4:90–95 | `[propext, Classical.choice, Quot.sound]` | Complete | The five specified Fermat numbers are prime in ℕ. No assumption about any later Fermat number. |
| 44 `fermat_prime_4` | S4:90–95 | `[propext, Classical.choice, Quot.sound]` | Complete | The five specified Fermat numbers are prime in ℕ. No assumption about any later Fermat number. |
| 47 `prod_fermat_range` | S4:90–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Finite product formula, its specialization and restriction of the bit product to the first k bits when n<2^k. The Rule 102 polynomial interpretation is external. |
| 57 `prod_fermat_range_5` | S4:90–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Finite product formula, its specialization and restriction of the bit product to the first k bits when n<2^k. The Rule 102 polynomial interpretation is external. |
| 61 `A001317_eq_prod_range` | S4:90–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Finite product formula, its specialization and restriction of the bit product to the first k bits when n<2^k. The Rule 102 polynomial interpretation is external. |
| 135 `A001317_strictMono` | S4:92–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Strict ordering of the bit products globally and below 32, and divisibility by 2³²−1 on that range. |
| 139 `A001317_strictMonoOn_lt_32` | S4:92–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Strict ordering of the bit products globally and below 32, and divisibility by 2³²−1 on that range. |
| 143 `A001317_dvd_two_pow_32_sub_one` | S4:92–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Strict ordering of the bit products globally and below 32, and divisibility by 2³²−1 on that range. |
| 153 `card_divisors_two_pow_32_sub_one` | S4:92–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Counts divisors, identifies their set and sorted list with binary subset products and proves equality on all defined list indices. |
| 170 `image_A001317_eq_divisors` | S4:92–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Counts divisors, identifies their set and sorted list with binary subset products and proves equality on all defined list indices. |
| 181 `A004729List_eq` | S4:92–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Counts divisors, identifies their set and sorted list with binary subset products and proves equality on all defined list indices. |
| 188 `A004729List_length` | S4:92–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Counts divisors, identifies their set and sorted list with binary subset products and proves equality on all defined list indices. |
| 190 `A004729_eq_A001317` | S4:92–95 | `[propext, Classical.choice, Quot.sound]` | Complete | Counts divisors, identifies their set and sorted list with binary subset products and proves equality on all defined list indices. |
| 195 `A117998_eq_two_pow_mul_A004729` | S4:81–95 | `[propext, Classical.choice, Quot.sound]` | Conditional | All 32 terms of the scaled equality from the actual divisor list. A117998 is defined as 2^n times the bit product, so the cellular automaton identification is external. |
| 199 `fermat_5_eq` | S4:83–95 | `[propext]` | Complete | Arithmetic factorization/compositeness of F₅. No implication about length of the divisor list is required. |
| 201 `not_prime_fermat_5` | S4:83–95 | `[propext]` | Complete | Arithmetic factorization/compositeness of F₅. No implication about length of the divisor list is required. |
| 205 `A117998_32` | S4:83–95 | `[propext, Classical.choice, Quot.sound]` | Conditional | Exact value at 32 for the bit-product definition of the automaton sequence. |
| 212 `A117998_ne_two_pow_mul_A004729_at_32` | S4:83–95 | `[propext, Classical.choice, Quot.sound]` | Partial | Distinct values only after A004729.getD defaults to 0. The OEIS list has no value at 32. |
| 286 `has26Divisors_iff` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Divisor-cardinality predicate characterized by the two prime factorizations, including the small natural-number cases. |
| 333 `has26Divisors_3_pow_12_mul_2` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Membership of the two rival numbers, their inequality, and the classification below the first competing term. |
| 336 `has26Divisors_2_pow_12_mul_263` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Membership of the two rival numbers, their inequality, and the classification below the first competing term. |
| 339 `three_pow_12_mul_2_lt_two_pow_12_mul_263` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Membership of the two rival numbers, their inequality, and the classification below the first competing term. |
| 348 `has26Divisors_lt_iff` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Membership of the two rival numbers, their inequality, and the classification below the first competing term. |
| 369 `card_oddPrimesLe257` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Proves the count of 54, the filtered set and infinitude needed for meaningful nth enumeration. No sequence table assumed. |
| 371 `filter_has26Divisors_range_eq` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Proves the count of 54, the filtered set and infinitude needed for meaningful nth enumeration. No sequence table assumed. |
| 387 `card_has26Divisors_lt` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Proves the count of 54, the filtered set and infinitude needed for meaningful nth enumeration. No sequence table assumed. |
| 392 `infinite_has26Divisors` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Proves the count of 54, the filtered set and infinitude needed for meaningful nth enumeration. No sequence table assumed. |
| 424 `nth_prime_55` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Derives the relevant prime index and ordered terms using Nat.nth. Lean j is the paper’s a(j+1) index. |
| 452 `A137489_eq_two_pow_12_mul_prime` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Derives the relevant prime index and ordered terms using Nat.nth. Lean j is the paper’s a(j+1) index. |
| 470 `A137489_zero` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Derives the relevant prime index and ordered terms using Nat.nth. Lean j is the paper’s a(j+1) index. |
| 475 `A137489_54` | S4:115–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Derives the relevant prime index and ordered terms using Nat.nth. Lean j is the paper’s a(j+1) index. |
| 488 `A137489_normBinom_eq_A379542_div_3` | S4:99–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Signed binomial equality for k<54, exact rational arithmetic and first nonzero discrepancy. A379542 uses the actual finite-difference sum of primes. |
| 497 `discrepancy_at_54_arith` | S4:99–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Signed binomial equality for k<54, exact rational arithmetic and first nonzero discrepancy. A379542 uses the actual finite-difference sum of primes. |
| 502 `A137489_normBinom_sub_A379542_at_54` | S4:99–125 | `[propext, Classical.choice, Quot.sound]` | Complete | Signed binomial equality for k<54, exact rational arithmetic and first nonzero discrepancy. A379542 uses the actual finite-difference sum of primes. |

<details>
<summary>Lean statements including all hypotheses (Impostors, 37 declarations)</summary>

```lean
OEISRosetta.fermat_prime_0 : Nat.Prime (OEISRosetta.fermat 0)

OEISRosetta.fermat_prime_1 : Nat.Prime (OEISRosetta.fermat 1)

OEISRosetta.fermat_prime_2 : Nat.Prime (OEISRosetta.fermat 2)

OEISRosetta.fermat_prime_3 : Nat.Prime (OEISRosetta.fermat 3)

OEISRosetta.fermat_prime_4 : Nat.Prime (OEISRosetta.fermat 4)

OEISRosetta.prod_fermat_range : ∀ (k : ℕ), ∏ j ∈ Finset.range k, OEISRosetta.fermat j = 2 ^ 2 ^ k - 1

OEISRosetta.prod_fermat_range_5 : ∏ j ∈ Finset.range 5, OEISRosetta.fermat j = 2 ^ 32 - 1

@OEISRosetta.A001317_eq_prod_range : ∀ {n k : ℕ},
  n < 2 ^ k → OEISRosetta.A001317 n = ∏ j ∈ Finset.range k, if n.testBit j = true then OEISRosetta.fermat j else 1

OEISRosetta.A001317_strictMono : StrictMono OEISRosetta.A001317

OEISRosetta.A001317_strictMonoOn_lt_32 : ∀ (m n : ℕ), m < n → n < 32 → OEISRosetta.A001317 m < OEISRosetta.A001317 n

@OEISRosetta.A001317_dvd_two_pow_32_sub_one : ∀ {n : ℕ}, n < 32 → OEISRosetta.A001317 n ∣ 2 ^ 32 - 1

OEISRosetta.card_divisors_two_pow_32_sub_one : (2 ^ 32 - 1).divisors.card = 32

OEISRosetta.image_A001317_eq_divisors : Finset.image OEISRosetta.A001317 (Finset.range 32) = (2 ^ 32 - 1).divisors

OEISRosetta.A004729List_eq : OEISRosetta.A004729List = List.map OEISRosetta.A001317 (List.range 32)

OEISRosetta.A004729List_length : OEISRosetta.A004729List.length = 32

@OEISRosetta.A004729_eq_A001317 : ∀ {n : ℕ}, n < 32 → OEISRosetta.A004729 n = OEISRosetta.A001317 n

@OEISRosetta.A117998_eq_two_pow_mul_A004729 : ∀ {n : ℕ}, n < 32 → OEISRosetta.A117998 n = 2 ^ n * OEISRosetta.A004729 n

OEISRosetta.fermat_5_eq : OEISRosetta.fermat 5 = 641 * 6700417

OEISRosetta.not_prime_fermat_5 : ¬Nat.Prime (OEISRosetta.fermat 5)

OEISRosetta.A117998_32 : OEISRosetta.A117998 32 = 18446744078004518912

OEISRosetta.A117998_ne_two_pow_mul_A004729_at_32 : OEISRosetta.A117998 32 ≠ 2 ^ 32 * OEISRosetta.A004729 32

OEISRosetta.has26Divisors_iff : ∀ (N : ℕ),
  OEISRosetta.has26Divisors N ↔
    (∃ p, Nat.Prime p ∧ N = p ^ 25) ∨ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ N = p ^ 12 * q

OEISRosetta.has26Divisors_3_pow_12_mul_2 : OEISRosetta.has26Divisors (3 ^ 12 * 2)

OEISRosetta.has26Divisors_2_pow_12_mul_263 : OEISRosetta.has26Divisors (2 ^ 12 * 263)

OEISRosetta.three_pow_12_mul_2_lt_two_pow_12_mul_263 : 3 ^ 12 * 2 < 2 ^ 12 * 263

OEISRosetta.has26Divisors_lt_iff : ∀ (N : ℕ),
  OEISRosetta.has26Divisors N ∧ N < 3 ^ 12 * 2 ↔ ∃ q, Nat.Prime q ∧ 2 < q ∧ q ≤ 257 ∧ N = 2 ^ 12 * q

OEISRosetta.card_oddPrimesLe257 : OEISRosetta.oddPrimesLe257.card = 54

OEISRosetta.filter_has26Divisors_range_eq : {N ∈ Finset.range (3 ^ 12 * 2) | N.divisors.card = 26} =
  Finset.image (fun q => 2 ^ 12 * q) OEISRosetta.oddPrimesLe257

OEISRosetta.card_has26Divisors_lt : {N ∈ Finset.range (3 ^ 12 * 2) | N.divisors.card = 26}.card = 54

OEISRosetta.infinite_has26Divisors : {N | OEISRosetta.has26Divisors N}.Infinite

OEISRosetta.nth_prime_55 : Nat.nth Nat.Prime 55 = 263

@OEISRosetta.A137489_eq_two_pow_12_mul_prime : ∀ {j : ℕ},
  j < 54 → OEISRosetta.A137489 j = 2 ^ 12 * Nat.nth Nat.Prime (j + 1)

OEISRosetta.A137489_zero : OEISRosetta.A137489 0 = 12288

OEISRosetta.A137489_54 : OEISRosetta.A137489 54 = 3 ^ 12 * 2

@OEISRosetta.A137489_normBinom_eq_A379542_div_3 : ∀ {k : ℕ},
  k < 54 → OEISRosetta.A137489_normBinom k = OEISRosetta.A379542 k / 3

OEISRosetta.discrepancy_at_54_arith : (3 ^ 12 * 2 - 2 ^ 12 * 263) / 12288 = -7183 / 6144

OEISRosetta.A137489_normBinom_sub_A379542_at_54 : OEISRosetta.A137489_normBinom 54 - OEISRosetta.A379542 54 / 3 =
  -7183 / 6144
```

</details>

### TransformInvariance

| Source line and public theorem | Paper | Axioms from Lean | Fidelity | Exact scope |
|---|---|---|---|---|
| 47 `nttPrime_eq` | S3:8–18 | `[propext]` | Complete | Exact value and primality of 7·2²⁶+1. No implementation of an NTT is assumed or verified. |
| 51 `nttPrime_prime` | S3:8–18 | `[propext, Classical.choice, Quot.sound]` | Complete | Exact value and primality of 7·2²⁶+1. No implementation of an NTT is assumed or verified. |
| 69 `nttPrime_overflow_exact` | S3:15–38 | `[propext]` | Complete bound | Natural-number arithmetic bound for a sum of 16 products of reduced coefficients. Actual array layout, signed subtraction, row reductions and compiled NumPy remain external. |
| 73 `nttPrime_overflow_bound` | S3:15–38 | `[propext, Classical.choice, Quot.sound]` | Complete bound | Natural-number arithmetic bound for a sum of 16 products of reduced coefficients. Actual array layout, signed subtraction, row reductions and compiled NumPy remain external. |
| 78 `nttPrime_degree16_conv_bound` | S3:15–38 | `[propext, Classical.choice, Quot.sound]` | Complete bound | Natural-number arithmetic bound for a sum of 16 products of reduced coefficients. Actual array layout, signed subtraction, row reductions and compiled NumPy remain external. |
| 110 `constantCoeff_jfrac_succ` | S2:19–26,133 | `[propext, Classical.choice, Quot.sound]` | Complete | Tail-recursive exact fraction over a field, constant 1 at positive depth and its cleared-denominator recurrence. Moment extraction and congruence for arbitrary input series remain external. |
| 115 `jfrac_succ_mul` | S2:19–26,133 | `[propext, Classical.choice, Quot.sound]` | Complete | Tail-recursive exact fraction over a field, constant 1 at positive depth and its cleared-denominator recurrence. Moment extraction and congruence for arbitrary input series remain external. |
| 127 `eq_invertTransform_of_mul_eq` | S2:143–147 | `[propext, Classical.choice, Quot.sound]` | Complete | INVERT characterized and solved by a cleared equation with unit denominator. |
| 132 `invertTransform_mul_eq` | S2:143–147 | `[propext, Classical.choice, Quot.sound]` | Complete | INVERT characterized and solved by a cleared equation with unit denominator. |
| 145 `invertTransform_jfrac` | S2:143–147 | `[propext, Classical.choice, Quot.sound]` | Complete | Top diagonal shift for a positive-depth J-fraction, including the converse from the cleared INVERT equation. |
| 154 `jfrac_of_invert_rel` | S2:143–147 | `[propext, Classical.choice, Quot.sound]` | Complete | Top diagonal shift for a positive-depth J-fraction, including the converse from the cleared INVERT equation. |
| 188 `coeff_scaleTransform` | S2:135 | `[propext, Classical.choice, Quot.sound]` | Complete | Substitution by sX gives coefficient s^n and scales every α by s and β by s², also substituting into the tail. s=0 allowed for the forward identity. |
| 197 `scaleTransform_jfrac` | S2:135 | `[propext, Classical.choice, Quot.sound]` | Complete | Substitution by sX gives coefficient s^n and scales every α by s and β by s², also substituting into the tail. s=0 allowed for the forward identity. |
| 246 `coeff_binomTransform` | S2:136–142 | `[propext, Classical.choice, Quot.sound]` | Complete | Explicit coefficient binomial sum and translation of the diagonals, including arbitrary-tail and zero-tail cases. |
| 306 `binomTransform_jfrac` | S2:136–142 | `[propext, Classical.choice, Quot.sound]` | Complete | Explicit coefficient binomial sum and translation of the diagonals, including arbitrary-tail and zero-tail cases. |
| 323 `binomTransform_jfrac_zero` | S2:136–142 | `[propext, Classical.choice, Quot.sound]` | Complete | Explicit coefficient binomial sum and translation of the diagonals, including arbitrary-tail and zero-tail cases. |
| 339 `compositeTransform_jfrac` | S2:97–106 | `[propext, Classical.choice, Quot.sound]` | Complete action | Scale, binomial shift, then INVERT on an explicitly constructed fraction. A general tail is scaled/binomial-transformed; INVERT acts only at the top. The Chebyshev existence theorem is external. |
| 347 `compositeTransform_jfrac_zero` | S2:97–106 | `[propext, Classical.choice, Quot.sound]` | Complete action | Scale, binomial shift, then INVERT on an explicitly constructed fraction. A general tail is scaled/binomial-transformed; INVERT acts only at the top. The Chebyshev existence theorem is external. |
| 361 `primaryKey_alpha_diff_invariant` | S2:108–116 | `[propext, Classical.choice, Quot.sound]` | Complete coordinates | Affine action preserves interior differences and β for s=1. These are coordinate equations on arrays, not a hash implementation. |
| 366 `primaryKey_beta_invariant` | S2:108–116 | `[propext, Classical.choice, Quot.sound]` | Complete coordinates | Affine action preserves interior differences and β for s=1. These are coordinate equations on arrays, not a hash implementation. |
| 371 `primaryKey_recovery` | S2:108–117 | `[propext, Classical.choice, Quot.sound]` | Partial | Constructs the exact c and λ and the transformed J-fraction from equality of differences for every k≥1 and β for every k, including unused β₀. Finite-key equivalence and uniqueness by extraction are outside. |
| 399 `scaleKey_beta_ratio_invariant` | S2:119–128 | `[propext, Classical.choice, Quot.sound]` | Complete coordinates | Scale-invariant ratios with nonzero denominator and nonzero s where required. Does not formalize key construction, minimum pivot selection or square-class testing. |
| 406 `scaleKey_alpha_diff_sq_ratio_invariant` | S2:119–128 | `[propext, Classical.choice, Quot.sound]` | Complete coordinates | Scale-invariant ratios with nonzero denominator and nonzero s where required. Does not formalize key construction, minimum pivot selection or square-class testing. |
| 414 `scaleKey_delta_sq_ratio_invariant` | S2:119–128 | `[propext, Classical.choice, Quot.sound]` | Complete coordinates | Scale-invariant ratios with nonzero denominator and nonzero s where required. Does not formalize key construction, minimum pivot selection or square-class testing. |
| 422 `scaleKey_delta_ratio_invariant` | S2:119–128 | `[propext, Classical.choice, Quot.sound]` | Complete coordinates | Scale-invariant ratios with nonzero denominator and nonzero s where required. Does not formalize key construction, minimum pivot selection or square-class testing. |
| 432 `scaleKey_alpha_diff_div_u_invariant` | S2:119–128 | `[propext, Classical.choice, Quot.sound]` | Complete coordinates | Scale-invariant ratios with nonzero denominator and nonzero s where required. Does not formalize key construction, minimum pivot selection or square-class testing. |
| 442 `scaleKey_beta_div_u_sq_invariant` | S2:119–128 | `[propext, Classical.choice, Quot.sound]` | Complete coordinates | Scale-invariant ratios with nonzero denominator and nonzero s where required. Does not formalize key construction, minimum pivot selection or square-class testing. |
| 450 `scaleKey_generic_recovery` | S2:119–128 | `[propext, Classical.choice, Quot.sound]` | Partial | Generic recovery constructs s,c,λ from a nonzero common pivot and ratios over whole arrays. Hypotheses extend beyond the finite prefix. Constant-tail branch, algebraic-closure lifting and rational reconstruction remain outside. |
| 510 `constantCoeff_logDeriv` | S3:85–103 | `[propext, Classical.choice, Quot.sound]` | Complete | Formal X F′/F over ℚ: constant, rescaling, natural powers, reciprocal and injectivity on series of constant 1. No implication for arbitrary all-degree series in positive characteristic. |
| 514 `logDeriv_scaleTransform` | S3:85–103 | `[propext, Classical.choice, Quot.sound]` | Complete | Formal X F′/F over ℚ: constant, rescaling, natural powers, reciprocal and injectivity on series of constant 1. No implication for arbitrary all-degree series in positive characteristic. |
| 525 `logDeriv_pow` | S3:85–103 | `[propext, Classical.choice, Quot.sound]` | Complete | Formal X F′/F over ℚ: constant, rescaling, natural powers, reciprocal and injectivity on series of constant 1. No implication for arbitrary all-degree series in positive characteristic. |
| 542 `logDeriv_inv` | S3:85–103 | `[propext, Classical.choice, Quot.sound]` | Complete | Formal X F′/F over ℚ: constant, rescaling, natural powers, reciprocal and injectivity on series of constant 1. No implication for arbitrary all-degree series in positive characteristic. |
| 553 `eq_of_logDeriv_eq` | S3:85–103 | `[propext, Classical.choice, Quot.sound]` | Complete | Formal X F′/F over ℚ: constant, rescaling, natural powers, reciprocal and injectivity on series of constant 1. No implication for arbitrary all-degree series in positive characteristic. |
| 573 `logDeriv_eq_of_coeff_rel` | S3:98–103 | `[propext, Classical.choice, Quot.sound]` | Complete | Translates the index-n coefficient condition for every n≥1 with s≠0 into the scaled log-derivative identity. No inference from a finite hash. |
| 588 `conv_power_eq_subst_of_r_eq_s` | S3:98–103; S4:141 | `[propext, Classical.choice, Quot.sound]` | Complete cases | Normalized full-series coefficient relation implies exact substitution for r=s and inverse substitution for r=−s. |
| 597 `conv_power_inv_of_r_eq_neg_s` | S3:98–103; S4:141 | `[propext, Classical.choice, Quot.sound]` | Complete cases | Normalized full-series coefficient relation implies exact substitution for r=s and inverse substitution for r=−s. |
| 609 `conv_power_rat_exponent` | S3:98–103 | `[propext, Classical.choice, Quot.sound]` | Partial | For r/s=p/q with p,q natural and q>0 proves F_A^q=F_B(sX)^p. General negative rational exponents and a rational-power operator are outside this declaration. |

<details>
<summary>Lean statements including all hypotheses (TransformInvariance, 37 declarations)</summary>

```lean
OEISRosetta.nttPrime_eq : OEISRosetta.nttPrime = 469762049

OEISRosetta.nttPrime_prime : Nat.Prime OEISRosetta.nttPrime

OEISRosetta.nttPrime_overflow_exact : 16 * (OEISRosetta.nttPrime - 1) ^ 2 = 3530822107858468864

OEISRosetta.nttPrime_overflow_bound : 16 * (OEISRosetta.nttPrime - 1) ^ 2 < 2 ^ 63 - 1

OEISRosetta.nttPrime_degree16_conv_bound : ∀ (a b : ℕ → ℕ),
  (∀ i < 16, a i < OEISRosetta.nttPrime) →
    (∀ i < 16, b i < OEISRosetta.nttPrime) → ∑ i ∈ Finset.range 16, a i * b i < 2 ^ 63 - 1

@OEISRosetta.constantCoeff_jfrac_succ : ∀ {K : Type u_1} [inst : Field K] (α β : ℕ → K) (m : ℕ) (R : PowerSeries K),
  PowerSeries.constantCoeff (OEISRosetta.jfrac α β (m + 1) R) = 1

@OEISRosetta.jfrac_succ_mul : ∀ {K : Type u_1} [inst : Field K] (α β : ℕ → K) (m : ℕ) (R : PowerSeries K),
  OEISRosetta.jfrac α β (m + 1) R *
      (1 - PowerSeries.C (α 0) * PowerSeries.X -
        PowerSeries.C (β 1) * PowerSeries.X ^ 2 * OEISRosetta.jfrac (fun k => α (k + 1)) (fun k => β (k + 1)) m R) =
    1

@OEISRosetta.eq_invertTransform_of_mul_eq : ∀ {K : Type u_1} [inst : Field K] (lam : K) {F G : PowerSeries K},
  G * (1 - PowerSeries.C lam * PowerSeries.X * F) = F → G = OEISRosetta.invertTransform lam F

@OEISRosetta.invertTransform_mul_eq : ∀ {K : Type u_1} [inst : Field K] (lam : K) (F : PowerSeries K),
  OEISRosetta.invertTransform lam F * (1 - PowerSeries.C lam * PowerSeries.X * F) = F

@OEISRosetta.invertTransform_jfrac : ∀ {K : Type u_1} [inst : Field K] (lam : K) (α β : ℕ → K) (m : ℕ)
  (R : PowerSeries K),
  OEISRosetta.invertTransform lam (OEISRosetta.jfrac α β (m + 1) R) =
    OEISRosetta.jfrac (fun k => if k = 0 then α 0 + lam else α k) β (m + 1) R

@OEISRosetta.jfrac_of_invert_rel : ∀ {K : Type u_1} [inst : Field K] (lam : K) (α β : ℕ → K) (m : ℕ) (R : PowerSeries K)
  {G : PowerSeries K},
  G * (1 - PowerSeries.C lam * PowerSeries.X * OEISRosetta.jfrac α β (m + 1) R) = OEISRosetta.jfrac α β (m + 1) R →
    G = OEISRosetta.jfrac (fun k => if k = 0 then α 0 + lam else α k) β (m + 1) R

@OEISRosetta.coeff_scaleTransform : ∀ {K : Type u_1} [inst : Field K] (s : K) (F : PowerSeries K) (n : ℕ),
  (PowerSeries.coeff n) (OEISRosetta.scaleTransform s F) = s ^ n * (PowerSeries.coeff n) F

@OEISRosetta.scaleTransform_jfrac : ∀ {K : Type u_1} [inst : Field K] (s : K) (α β : ℕ → K) (m : ℕ) (R : PowerSeries K),
  OEISRosetta.scaleTransform s (OEISRosetta.jfrac α β m R) =
    OEISRosetta.jfrac (fun k => s * α k) (fun k => s ^ 2 * β k) m (OEISRosetta.scaleTransform s R)

@OEISRosetta.coeff_binomTransform : ∀ {K : Type u_1} [inst : Field K] (c : K) (F : PowerSeries K) (n : ℕ),
  (PowerSeries.coeff n) (OEISRosetta.binomTransform c F) =
    ∑ k ∈ Finset.range (n + 1), ↑(n.choose k) * c ^ (n - k) * (PowerSeries.coeff k) F

@OEISRosetta.binomTransform_jfrac : ∀ {K : Type u_1} [inst : Field K] (c : K) (α β : ℕ → K) (m : ℕ) (R : PowerSeries K),
  OEISRosetta.binomTransform c (OEISRosetta.jfrac α β m R) =
    OEISRosetta.jfrac (fun k => α k + c) β m (OEISRosetta.binomTransform c R)

@OEISRosetta.binomTransform_jfrac_zero : ∀ {K : Type u_1} [inst : Field K] (c : K) (α β : ℕ → K) (m : ℕ),
  OEISRosetta.binomTransform c (OEISRosetta.jfrac α β m 0) = OEISRosetta.jfrac (fun k => α k + c) β m 0

@OEISRosetta.compositeTransform_jfrac : ∀ {K : Type u_1} [inst : Field K] (s c lam : K) (α β : ℕ → K) (m : ℕ)
  (R : PowerSeries K),
  OEISRosetta.compositeTransform s c lam (OEISRosetta.jfrac α β (m + 1) R) =
    OEISRosetta.jfrac (OEISRosetta.jfracAlphaAct s c lam α) (OEISRosetta.jfracBetaAct s β) (m + 1)
      (OEISRosetta.binomTransform c (OEISRosetta.scaleTransform s R))

@OEISRosetta.compositeTransform_jfrac_zero : ∀ {K : Type u_1} [inst : Field K] (s c lam : K) (α β : ℕ → K) (m : ℕ),
  OEISRosetta.compositeTransform s c lam (OEISRosetta.jfrac α β (m + 1) 0) =
    OEISRosetta.jfrac (OEISRosetta.jfracAlphaAct s c lam α) (OEISRosetta.jfracBetaAct s β) (m + 1) 0

@OEISRosetta.primaryKey_alpha_diff_invariant : ∀ {K : Type u_1} [inst : Field K] (c lam : K) (α : ℕ → K) (k : ℕ),
  1 ≤ k → OEISRosetta.jfracAlphaAct 1 c lam α (k + 1) - OEISRosetta.jfracAlphaAct 1 c lam α k = α (k + 1) - α k

@OEISRosetta.primaryKey_beta_invariant : ∀ {K : Type u_1} [inst : Field K] (β : ℕ → K) (k : ℕ),
  OEISRosetta.jfracBetaAct 1 β k = β k

@OEISRosetta.primaryKey_recovery : ∀ {K : Type u_1} [inst : Field K] (α₁ α₂ β₁ β₂ : ℕ → K) (m : ℕ),
  (∀ (k : ℕ), 1 ≤ k → α₂ (k + 1) - α₂ k = α₁ (k + 1) - α₁ k) →
    (∀ (k : ℕ), β₂ k = β₁ k) →
      have c := α₂ 1 - α₁ 1;
      have lam := α₂ 0 - α₁ 0 - c;
      OEISRosetta.jfracAlphaAct 1 c lam α₁ = α₂ ∧
        OEISRosetta.jfracBetaAct 1 β₁ = β₂ ∧
          OEISRosetta.compositeTransform 1 c lam (OEISRosetta.jfrac α₁ β₁ (m + 1) 0) = OEISRosetta.jfrac α₂ β₂ (m + 1) 0

@OEISRosetta.scaleKey_beta_ratio_invariant : ∀ {K : Type u_1} [inst : Field K] (s : K) (β : ℕ → K) (k : ℕ),
  s ≠ 0 → β 1 ≠ 0 → OEISRosetta.jfracBetaAct s β k / OEISRosetta.jfracBetaAct s β 1 = β k / β 1

@OEISRosetta.scaleKey_alpha_diff_sq_ratio_invariant : ∀ {K : Type u_1} [inst : Field K] (s c lam : K) (α β : ℕ → K)
  (k : ℕ),
  s ≠ 0 →
    β 1 ≠ 0 →
      1 ≤ k →
        (OEISRosetta.jfracAlphaAct s c lam α (k + 1) - OEISRosetta.jfracAlphaAct s c lam α k) ^ 2 /
            OEISRosetta.jfracBetaAct s β 1 =
          (α (k + 1) - α k) ^ 2 / β 1

@OEISRosetta.scaleKey_delta_sq_ratio_invariant : ∀ {K : Type u_1} [inst : Field K] (s c lam : K) (α β : ℕ → K) (r : ℕ),
  s ≠ 0 →
    β 1 ≠ 0 →
      1 ≤ r →
        (OEISRosetta.jfracAlphaAct s c lam α r - OEISRosetta.jfracAlphaAct s c lam α 1) ^ 2 /
            OEISRosetta.jfracBetaAct s β 1 =
          (α r - α 1) ^ 2 / β 1

@OEISRosetta.scaleKey_delta_ratio_invariant : ∀ {K : Type u_1} [inst : Field K] (s c lam : K) (α : ℕ → K) (j r : ℕ),
  s ≠ 0 →
    1 ≤ j →
      1 ≤ r →
        α r - α 1 ≠ 0 →
          (OEISRosetta.jfracAlphaAct s c lam α j - OEISRosetta.jfracAlphaAct s c lam α 1) /
              (OEISRosetta.jfracAlphaAct s c lam α r - OEISRosetta.jfracAlphaAct s c lam α 1) =
            (α j - α 1) / (α r - α 1)

@OEISRosetta.scaleKey_alpha_diff_div_u_invariant : ∀ {K : Type u_1} [inst : Field K] (s c lam : K) (α : ℕ → K)
  (k r : ℕ),
  s ≠ 0 →
    1 ≤ k →
      1 ≤ r →
        α r - α 1 ≠ 0 →
          (OEISRosetta.jfracAlphaAct s c lam α (k + 1) - OEISRosetta.jfracAlphaAct s c lam α k) /
              (OEISRosetta.jfracAlphaAct s c lam α r - OEISRosetta.jfracAlphaAct s c lam α 1) =
            (α (k + 1) - α k) / (α r - α 1)

@OEISRosetta.scaleKey_beta_div_u_sq_invariant : ∀ {K : Type u_1} [inst : Field K] (s c lam : K) (α β : ℕ → K) (k r : ℕ),
  s ≠ 0 →
    1 ≤ r →
      α r - α 1 ≠ 0 →
        OEISRosetta.jfracBetaAct s β k /
            (OEISRosetta.jfracAlphaAct s c lam α r - OEISRosetta.jfracAlphaAct s c lam α 1) ^ 2 =
          β k / (α r - α 1) ^ 2

@OEISRosetta.scaleKey_generic_recovery : ∀ {K : Type u_1} [inst : Field K] (α₁ α₂ β₁ β₂ : ℕ → K) (r m : ℕ),
  α₁ r - α₁ 1 ≠ 0 →
    α₂ r - α₂ 1 ≠ 0 →
      β₁ 1 ≠ 0 →
        β₂ 1 ≠ 0 →
          (α₂ r - α₂ 1) ^ 2 / β₂ 1 = (α₁ r - α₁ 1) ^ 2 / β₁ 1 →
            (∀ (j : ℕ), 1 ≤ j → (α₂ j - α₂ 1) / (α₂ r - α₂ 1) = (α₁ j - α₁ 1) / (α₁ r - α₁ 1)) →
              (∀ (k : ℕ), β₂ k / β₂ 1 = β₁ k / β₁ 1) →
                have s := (α₂ r - α₂ 1) / (α₁ r - α₁ 1);
                have c := α₂ 1 - s * α₁ 1;
                have lam := α₂ 0 - s * α₁ 0 - c;
                s ≠ 0 ∧
                  OEISRosetta.jfracAlphaAct s c lam α₁ = α₂ ∧
                    OEISRosetta.jfracBetaAct s β₁ = β₂ ∧
                      OEISRosetta.compositeTransform s c lam (OEISRosetta.jfrac α₁ β₁ (m + 1) 0) =
                        OEISRosetta.jfrac α₂ β₂ (m + 1) 0

OEISRosetta.constantCoeff_logDeriv : ∀ (F : PowerSeries ℚ), PowerSeries.constantCoeff (OEISRosetta.logDeriv F) = 0

OEISRosetta.logDeriv_scaleTransform : ∀ (F : PowerSeries ℚ),
  PowerSeries.constantCoeff F = 1 →
    ∀ (s : ℚ),
      OEISRosetta.logDeriv (PowerSeries.subst (s • PowerSeries.X) F) =
        PowerSeries.subst (s • PowerSeries.X) (OEISRosetta.logDeriv F)

OEISRosetta.logDeriv_pow : ∀ (F : PowerSeries ℚ),
  PowerSeries.constantCoeff F = 1 → ∀ (n : ℕ), OEISRosetta.logDeriv (F ^ n) = ↑n • OEISRosetta.logDeriv F

OEISRosetta.logDeriv_inv : ∀ (F : PowerSeries ℚ),
  PowerSeries.constantCoeff F = 1 → OEISRosetta.logDeriv F⁻¹ = -OEISRosetta.logDeriv F

@OEISRosetta.eq_of_logDeriv_eq : ∀ {F G : PowerSeries ℚ},
  PowerSeries.constantCoeff F = 1 →
    PowerSeries.constantCoeff G = 1 → OEISRosetta.logDeriv F = OEISRosetta.logDeriv G → F = G

OEISRosetta.logDeriv_eq_of_coeff_rel : ∀ (F_A F_B : PowerSeries ℚ) (r s : ℚ),
  s ≠ 0 →
    (∀ (n : ℕ),
        1 ≤ n →
          (PowerSeries.coeff n) (OEISRosetta.logDeriv F_A) =
            r * s ^ (n - 1) * (PowerSeries.coeff n) (OEISRosetta.logDeriv F_B)) →
      OEISRosetta.logDeriv F_A = (r / s) • PowerSeries.subst (s • PowerSeries.X) (OEISRosetta.logDeriv F_B)

OEISRosetta.conv_power_eq_subst_of_r_eq_s : ∀ (F_A F_B : PowerSeries ℚ),
  PowerSeries.constantCoeff F_A = 1 →
    PowerSeries.constantCoeff F_B = 1 →
      ∀ (r s : ℚ),
        s ≠ 0 →
          (∀ (n : ℕ),
              1 ≤ n →
                (PowerSeries.coeff n) (OEISRosetta.logDeriv F_A) =
                  r * s ^ (n - 1) * (PowerSeries.coeff n) (OEISRosetta.logDeriv F_B)) →
            r = s → F_A = PowerSeries.subst (s • PowerSeries.X) F_B

OEISRosetta.conv_power_inv_of_r_eq_neg_s : ∀ (F_A F_B : PowerSeries ℚ),
  PowerSeries.constantCoeff F_A = 1 →
    PowerSeries.constantCoeff F_B = 1 →
      ∀ (r s : ℚ),
        s ≠ 0 →
          (∀ (n : ℕ),
              1 ≤ n →
                (PowerSeries.coeff n) (OEISRosetta.logDeriv F_A) =
                  r * s ^ (n - 1) * (PowerSeries.coeff n) (OEISRosetta.logDeriv F_B)) →
            r = -s → F_A = (PowerSeries.subst (s • PowerSeries.X) F_B)⁻¹

OEISRosetta.conv_power_rat_exponent : ∀ (F_A F_B : PowerSeries ℚ),
  PowerSeries.constantCoeff F_A = 1 →
    PowerSeries.constantCoeff F_B = 1 →
      ∀ (r s : ℚ),
        s ≠ 0 →
          (∀ (n : ℕ),
              1 ≤ n →
                (PowerSeries.coeff n) (OEISRosetta.logDeriv F_A) =
                  r * s ^ (n - 1) * (PowerSeries.coeff n) (OEISRosetta.logDeriv F_B)) →
            ∀ (p q : ℕ), q ≠ 0 → r / s = ↑p / ↑q → F_A ^ q = PowerSeries.subst (s • PowerSeries.X) F_B ^ p
```

</details>

### Conjectures

| Source line and public theorem | Paper | Axioms from Lean | Fidelity | Exact scope |
|---|---|---|---|---|
| 35 `contDiff_balaD` | S6:24–45 | `[propext, Classical.choice, Quot.sound]` | Complete | Smoothness of the real differential operator applied to a smooth test function. |
| 52 `bala_2025_iteratedDeriv` | S6:9–45 | `[propext, Classical.choice, Quot.sound]` | Conditional | Iterated real chain rule on an open set for a differentiable ODE solution, including evaluation at 0 and all n≥1. A is not constructed from labeled block graphs. |
| 81 `bala_2025_iteratedDeriv_zero` | S6:9–45 | `[propext, Classical.choice, Quot.sound]` | Conditional | Iterated real chain rule on an open set for a differentiable ODE solution, including evaluation at 0 and all n≥1. A is not constructed from labeled block graphs. |
| 89 `bala_2025_succ` | S6:9–45 | `[propext, Classical.choice, Quot.sound]` | Conditional | Iterated real chain rule on an open set for a differentiable ODE solution, including evaluation at 0 and all n≥1. A is not constructed from labeled block graphs. |
| 98 `bala_2025` | S6:9–45 | `[propext, Classical.choice, Quot.sound]` | Conditional | Iterated real chain rule on an open set for a differentiable ODE solution, including evaluation at 0 and all n≥1. A is not constructed from labeled block graphs. |
| 106 `bala_inverse_deriv` | S6:30–37 | `[propext, Classical.choice, Quot.sound]` | Conditional | Derivative of a differentiable local right inverse, under the ODE and inverse hypotheses. This does not produce a compositional inverse. |
| 117 `bala_local_solution` | S6:24–45 | `[propext, Classical.choice, Quot.sound]` | Complete local existence | Actually constructs a solution on an open neighborhood of zero, ruling out vacuity of the ODE hypothesis. Global existence or graph coefficients are outside. |
| 170 `bala_formal_inverse_deriv` | S6:12–18 | `[propext, Classical.choice, Quot.sound]` | Conditional | Formal inverse derivative for zero-constant A and B satisfying A.subst B=X and the species ODE. Does not prove existence of B or enumerate complementary Bell numbers. |
| 199 `summable_pow_div_factorial` | S6:71–79 | `[propext, Classical.choice, Quot.sound]` | Complete | Absolute/summability estimates for powers and the three factorial-weighted polynomial series underlying the Poisson argument. |
| 210 `summable_bala2012_rhs` | S6:71–79 | `[propext, Classical.choice, Quot.sound]` | Complete | Absolute/summability estimates for powers and the three factorial-weighted polynomial series underlying the Poisson argument. |
| 223 `summable_peirce_dobinski` | S6:71–79 | `[propext, Classical.choice, Quot.sound]` | Complete | Absolute/summability estimates for powers and the three factorial-weighted polynomial series underlying the Poisson argument. |
| 243 `summable_bala2012_lhs` | S6:71–79 | `[propext, Classical.choice, Quot.sound]` | Complete | Absolute/summability estimates for powers and the three factorial-weighted polynomial series underlying the Poisson argument. |
| 250 `bala_2012_dobinski` | S6:73–77 | `[propext, Classical.choice, Quot.sound]` | Complete analytic step | Equality of the two convergent weighted sums by shifting the factorial by two. The left sum has no graph type in its definition. |
| 264 `bala_2012_peirce_bridge` | S6:75–79 | `[propext, Classical.choice, Quot.sound]` | Complete analytic step | Finite binomial expansion of the shifted Poisson polynomial moments. Identification with graph and Peirce counts is external. |
| 293 `summable_dobinski_descFactorial` | S6:71–73 | `[propext, Classical.choice, Quot.sound]` | Complete analytic step | Summability and normalized expectation 1 for each descending factorial. No proof of the ladder chromatic polynomial or stable-partition expansion in Lean. |
| 301 `dobinski_descFactorial` | S6:71–73 | `[propext, Classical.choice, Quot.sound]` | Complete analytic step | Summability and normalized expectation 1 for each descending factorial. No proof of the ladder chromatic polynomial or stable-partition expansion in Lean. |
| 408 `coeff_central_binomial_egf` | S6:119–123 | `[propext, Classical.choice, Quot.sound]` | Complete coefficients | Coefficients of the two factorial Bessel series give the central binomial sequence. Analytic Bessel-function identification by its Taylor definition is external. |
| 508 `phillabaum_2011_egf` | S6:86–117 | `[propext, Classical.choice, Quot.sound]` | Conditional enumeration | Nontrivial coefficient proof for Hanna’s explicit walk formula at all n, using parity, factorials and binomial sums. A005558 is defined by this formula; reflection enumeration is external. |
| 550 `coeff_motzkin_egf` | S6:119–123 | `[propext, Classical.choice, Quot.sound]` | Complete coefficients | Formal Motzkin EGF from the Catalan-binomial definition of Motzkin numbers. |
| 561 `phillabaum_a145847_egf` | S6:119–123 | `[propext, Classical.choice, Quot.sound]` | Conditional enumeration | EGF and binomial identity between the two explicit combinatorial sums. A145847 is defined by Egge’s Motzkin convolution. Identification with involutions and Bala’s Kummer remark remain outside. |
| 569 `a145847_eq_binomial_a005558` | S6:119–123 | `[propext, Classical.choice, Quot.sound]` | Conditional enumeration | EGF and binomial identity between the two explicit combinatorial sums. A145847 is defined by Egge’s Motzkin convolution. Identification with involutions and Bala’s Kummer remark remain outside. |
| 586 `padicValNat_two_factorial_two_mul_add_one` | S7:68–81 | `[propext, Classical.choice, Quot.sound]` | Complete arithmetic | Factorial valuations, upper bound and rearrangements using natural subtraction. No analytic zeta or Hermite definitions. |
| 591 `padicValNat_two_succ_le` | S7:68–81 | `[propext, Classical.choice, Quot.sound]` | Complete arithmetic | Factorial valuations, upper bound and rearrangements using natural subtraction. No analytic zeta or Hermite definitions. |
| 598 `padicValNat_two_hermite_bridge_add` | S7:68–81 | `[propext, Classical.choice, Quot.sound]` | Complete arithmetic | Factorial valuations, upper bound and rearrangements using natural subtraction. No analytic zeta or Hermite definitions. |
| 606 `padicValNat_two_hermite_bridge_sub` | S7:68–81 | `[propext, Classical.choice, Quot.sound]` | Complete arithmetic | Factorial valuations, upper bound and rearrangements using natural subtraction. No analytic zeta or Hermite definitions. |
| 613 `padicValNat_two_hermite_bridge_eq` | S7:68–81 | `[propext, Classical.choice, Quot.sound]` | Complete arithmetic | Factorial valuations, upper bound and rearrangements using natural subtraction. No analytic zeta or Hermite definitions. |
| 691 `hermiteZRatio_den` | S7:68–81 | `[propext, Classical.choice, Quot.sound]` | Complete arithmetic | Reduced denominator of the rational factorial expression for every n. Hermite Sheffer-series derivation is external. |
| 698 `hermiteZRatio_den_eq_a037239_scale` | S7:68–81 | `[propext, Classical.choice, Quot.sound]` | Partial | Rewrites the computed denominator using A037239, defined as 8·2^v₂(m). The identification with the reduced zeta numerator is not a Lean theorem. |
| 704 `hermiteZRatio_num` | S7:76–81 | `[propext, Classical.choice, Quot.sound]` | Complete arithmetic | Reduced numerator of the factorial rational, in ℤ, using an actual odd-part cancellation. Identifying this rational with Lang’s Hermite z-ratio remains external. |

<details>
<summary>Lean statements including all hypotheses (Conjectures, 29 declarations)</summary>

```lean
@OEISRosetta.contDiff_balaD : ∀ {f : ℝ → ℝ}, ContDiff ℝ (↑⊤) f → ContDiff ℝ (↑⊤) (OEISRosetta.balaD f)

@OEISRosetta.bala_2025_iteratedDeriv : ∀ {s : Set ℝ},
  IsOpen s →
    ∀ {A : ℝ → ℝ},
      (∀ x ∈ s, DifferentiableAt ℝ A x) →
        (∀ x ∈ s, deriv A x = Real.exp (Real.exp (A x) - 1)) →
          ∀ (m : ℕ) {f : ℝ → ℝ},
            ContDiff ℝ (↑⊤) f →
              ∀ x ∈ s,
                iteratedDeriv m (f ∘ fun t => Real.exp (A t) - 1) x = OEISRosetta.balaD^[m] f (Real.exp (A x) - 1)

@OEISRosetta.bala_2025_iteratedDeriv_zero : ∀ {s : Set ℝ},
  IsOpen s →
    0 ∈ s →
      ∀ {A : ℝ → ℝ},
        (∀ x ∈ s, DifferentiableAt ℝ A x) →
          A 0 = 0 →
            (∀ x ∈ s, deriv A x = Real.exp (Real.exp (A x) - 1)) →
              ∀ (m : ℕ) {f : ℝ → ℝ},
                ContDiff ℝ (↑⊤) f → iteratedDeriv m (f ∘ fun t => Real.exp (A t) - 1) 0 = OEISRosetta.balaD^[m] f 0

@OEISRosetta.bala_2025_succ : ∀ {s : Set ℝ},
  IsOpen s →
    0 ∈ s →
      ∀ {A : ℝ → ℝ},
        (∀ x ∈ s, DifferentiableAt ℝ A x) →
          A 0 = 0 →
            (∀ x ∈ s, deriv A x = Real.exp (Real.exp (A x) - 1)) →
              ∀ (n : ℕ), iteratedDeriv (n + 1) A 0 = OEISRosetta.balaD^[n] Real.exp 0

@OEISRosetta.bala_2025 : ∀ {s : Set ℝ},
  IsOpen s →
    0 ∈ s →
      ∀ {A : ℝ → ℝ},
        (∀ x ∈ s, DifferentiableAt ℝ A x) →
          A 0 = 0 →
            (∀ x ∈ s, deriv A x = Real.exp (Real.exp (A x) - 1)) →
              ∀ (n : ℕ), 1 ≤ n → iteratedDeriv n A 0 = OEISRosetta.balaD^[n - 1] Real.exp 0

@OEISRosetta.bala_inverse_deriv : ∀ {A x : ℝ → ℝ} {y : ℝ},
  A ∘ x =ᶠ[nhds y] id →
    DifferentiableAt ℝ x y →
      HasDerivAt A (Real.exp (Real.exp (A (x y)) - 1)) (x y) → deriv x y = Real.exp (1 - Real.exp y)

OEISRosetta.bala_local_solution : ∃ s A,
  IsOpen s ∧ 0 ∈ s ∧ A 0 = 0 ∧ ∀ x ∈ s, HasDerivAt A (Real.exp (Real.exp (A x) - 1)) x

OEISRosetta.bala_formal_inverse_deriv : ∀ (A B : PowerSeries ℚ),
  PowerSeries.constantCoeff A = 0 →
    PowerSeries.constantCoeff B = 0 →
      PowerSeries.subst B A = PowerSeries.X →
        (PowerSeries.derivative ℚ) A =
            PowerSeries.subst (PowerSeries.subst A (PowerSeries.exp ℚ) - 1) (PowerSeries.exp ℚ) →
          (PowerSeries.derivative ℚ) B = PowerSeries.subst (1 - PowerSeries.exp ℚ) (PowerSeries.exp ℚ)

OEISRosetta.summable_pow_div_factorial : ∀ (d : ℕ), Summable fun k => ↑k ^ d / ↑k.factorial

OEISRosetta.summable_bala2012_rhs : ∀ (n : ℕ), Summable fun m => (1 + ↑m + ↑m ^ 2) ^ n / ↑m.factorial

OEISRosetta.summable_peirce_dobinski : ∀ (j : ℕ), Summable fun m => (↑m * (↑m + 1)) ^ j / ↑m.factorial

OEISRosetta.summable_bala2012_lhs : ∀ (n : ℕ),
  Summable fun k => ↑k * (↑k - 1) * (↑k ^ 2 - 3 * ↑k + 3) ^ n / ↑k.factorial

OEISRosetta.bala_2012_dobinski : ∀ (n : ℕ),
  (Real.exp 1)⁻¹ * ∑' (k : ℕ), ↑k * (↑k - 1) * (↑k ^ 2 - 3 * ↑k + 3) ^ n / ↑k.factorial =
    (Real.exp 1)⁻¹ * ∑' (m : ℕ), (1 + ↑m + ↑m ^ 2) ^ n / ↑m.factorial

OEISRosetta.bala_2012_peirce_bridge : ∀ (n : ℕ),
  (Real.exp 1)⁻¹ * ∑' (m : ℕ), (1 + ↑m + ↑m ^ 2) ^ n / ↑m.factorial =
    ∑ j ∈ Finset.range (n + 1), ↑(n.choose j) * ((Real.exp 1)⁻¹ * ∑' (m : ℕ), (↑m * (↑m + 1)) ^ j / ↑m.factorial)

OEISRosetta.summable_dobinski_descFactorial : ∀ (j : ℕ), Summable fun k => ↑(k.descFactorial j) / ↑k.factorial

OEISRosetta.dobinski_descFactorial : ∀ (j : ℕ), (Real.exp 1)⁻¹ * ∑' (k : ℕ), ↑(k.descFactorial j) / ↑k.factorial = 1

OEISRosetta.coeff_central_binomial_egf : ∀ (n : ℕ),
  (PowerSeries.coeff n) (OEISRosetta.I0_2t + OEISRosetta.I1_2t) = ↑(n.choose (n / 2)) / ↑n.factorial

OEISRosetta.phillabaum_2011_egf : ∀ (n : ℕ),
  (PowerSeries.coeff n) (OEISRosetta.I1_2t_div_t * (OEISRosetta.I0_2t + OEISRosetta.I1_2t)) =
    ↑(OEISRosetta.A005558 n) / ↑n.factorial

OEISRosetta.coeff_motzkin_egf : ∀ (n : ℕ),
  (PowerSeries.coeff n) (PowerSeries.exp ℚ * OEISRosetta.I1_2t_div_t) = ↑(OEISRosetta.motzkin n) / ↑n.factorial

OEISRosetta.phillabaum_a145847_egf : ∀ (n : ℕ),
  (PowerSeries.coeff n) (PowerSeries.exp ℚ * (OEISRosetta.I1_2t_div_t * (OEISRosetta.I0_2t + OEISRosetta.I1_2t))) =
    ↑(OEISRosetta.A145847 n) / ↑n.factorial

OEISRosetta.a145847_eq_binomial_a005558 : ∀ (n : ℕ),
  OEISRosetta.A145847 n = ∑ k ∈ Finset.range (n + 1), n.choose k * OEISRosetta.A005558 k

OEISRosetta.padicValNat_two_factorial_two_mul_add_one : ∀ (n : ℕ),
  padicValNat 2 (2 * n + 1).factorial = n + padicValNat 2 n.factorial

OEISRosetta.padicValNat_two_succ_le : ∀ (n : ℕ), padicValNat 2 (n + 1) ≤ n

OEISRosetta.padicValNat_two_hermite_bridge_add : ∀ (n : ℕ),
  padicValNat 2 (2 * n + 1).factorial + padicValNat 2 (n + 1) = padicValNat 2 (n + 1).factorial + n

OEISRosetta.padicValNat_two_hermite_bridge_sub : ∀ (n : ℕ),
  padicValNat 2 (2 * n + 1).factorial - padicValNat 2 (n + 1).factorial = n - padicValNat 2 (n + 1)

OEISRosetta.padicValNat_two_hermite_bridge_eq : ∀ (n : ℕ),
  padicValNat 2 (2 * n + 1).factorial = padicValNat 2 (n + 1).factorial + n - padicValNat 2 (n + 1)

OEISRosetta.hermiteZRatio_den : ∀ (n : ℕ), (OEISRosetta.hermiteZRatio n).den = 2 ^ (n + padicValNat 2 (n + 1))

OEISRosetta.hermiteZRatio_den_eq_a037239_scale : ∀ (n : ℕ),
  (OEISRosetta.hermiteZRatio n).den = 2 ^ n * (OEISRosetta.A037239 (n + 1) / 8)

OEISRosetta.hermiteZRatio_num : ∀ (n : ℕ),
  (OEISRosetta.hermiteZRatio n).num = ↑((2 * n + 1).doubleFactorial / ((n + 1) / 2 ^ padicValNat 2 (n + 1)))
```

</details>

### AlgebraicBridges

| Source line and public theorem | Paper | Axioms from Lean | Fidelity | Exact scope |
|---|---|---|---|---|
| 150 `a045743_a236339_quartic_iff` | S5:231–255 | `[propext, Classical.choice, Quot.sound]` | Conditional certificate | Assumes (1−C)F=1 and proves equivalence of the two quartics. It would be circular to cite this implication alone as proving (1−C)F=1 for OEIS sequences. |
| 175 `a236339_eq_unique` | S5:239–255 | `[propext, Classical.choice, Quot.sound]` | Complete uniqueness | Proves unique specified zero/unit branches if solutions exist. Catalog enumeration equations and packaging the transformed witness remain external. |
| 192 `a045743_eq_unique` | S5:239–255 | `[propext, Classical.choice, Quot.sound]` | Complete uniqueness | Proves unique specified zero/unit branches if solutions exist. Catalog enumeration equations and packaging the transformed witness remain external. |
| 228 `a005412_riccati_scale_iff` | S5:197–229 | `[propext, Classical.choice, Quot.sound]` | Complete | Change X↦2X conjugates the first Riccati residual with the correct derivative factor. |
| 245 `a005412_a274844_riccati_iff` | S5:197–229 | `[propext, Classical.choice, Quot.sound]` | Conditional certificate | Assumes H(1+2XF₂)=F₂, with H=F₁(2X) in the combined result. Proves residual equivalence. Does not infer that relation directly for two independently specified solutions. |
| 274 `a005412_a274844_bridge_iff` | S5:197–229 | `[propext, Classical.choice, Quot.sound]` | Conditional certificate | Assumes H(1+2XF₂)=F₂, with H=F₁(2X) in the combined result. Proves residual equivalence. Does not infer that relation directly for two independently specified solutions. |
| 281 `a274844_riccati_unique` | S5:197–229 | `[propext, Classical.choice, Quot.sound]` | Complete uniqueness | Uniqueness for the second normalized Riccati equation. QED diagram derivation, factorial logarithmic derivative and an end-to-end witness construction remain external. |
| 308 `schroder_op_injective` | S6:161–242 | `[propext, Classical.choice, Quot.sound]` | Complete uniqueness | Injectivity of the Schröder operator and uniqueness of Schröder and implicit Lagrange solutions in the zero-constant domain. No existence theorem here. |
| 321 `schroder_W_unique` | S6:161–242 | `[propext, Classical.choice, Quot.sound]` | Complete uniqueness | Injectivity of the Schröder operator and uniqueness of Schröder and implicit Lagrange solutions in the zero-constant domain. No existence theorem here. |
| 328 `lagrange_exp_sub_two_unique` | S6:161–242 | `[propext, Classical.choice, Quot.sound]` | Complete uniqueness | Injectivity of the Schröder operator and uniqueness of Schröder and implicit Lagrange solutions in the zero-constant domain. No existence theorem here. |
| 365 `a090347_constantCoeff_eq_zero` | S6:179–182 | `[propext, Classical.choice, Quot.sound]` | Complete | E has zero constant from its exp(y)−2y−1 equation and zero constant of y. |
| 379 `hayes_shifted_egf_exp_eq` | S6:174–177 | `[propext, Classical.choice, Quot.sound]` | Conditional | Differentiate W(2X)²/2 and prove both cleared shifted expressions under the normalized Schröder equation. Starting column EGF and its fanout-free interpretation are external. |
| 398 `hayes_shifted_egf_alg_eq` | S6:174–177 | `[propext, Classical.choice, Quot.sound]` | Conditional | Differentiate W(2X)²/2 and prove both cleared shifted expressions under the normalized Schröder equation. Starting column EGF and its fanout-free interpretation are external. |
| 418 `a090347_y_eq_subst_neg_E_W` | S6:230–237 | `[propext, Classical.choice, Quot.sound]` | Conditional | Derives y=W(−E) by formal substitution and uniqueness from W, y and E defining equations. No inverse-of-E assumption. |
| 430 `hayes_a090347_reversion_left` | S6:183–191 | `[propext, Classical.choice, Quot.sound]` | Conditional | Both unnormalized composition identities are genuine full formal-series theorems with factor −2, derived from implicit equations. No proof that the tree parity and Hayes series satisfy those input equations. |
| 475 `hayes_a090347_reversion_right` | S6:183–191 | `[propext, Classical.choice, Quot.sound]` | Conditional | Both unnormalized composition identities are genuine full formal-series theorems with factor −2, derived from implicit equations. No proof that the tree parity and Hayes series satisfy those input equations. |
| 516 `hayes_normalized_reversion_scaled` | S6:183–191 | `[propext, Classical.choice, Quot.sound]` | Conditional | With H=F/4 establishes scaled composition and both inverse directions. The Lambert W₀ branch, existence, Prüfer enumeration, labeled Boolean triangle and column 2 are external. |
| 530 `hayes_normalized_reversion_left` | S6:183–191 | `[propext, Classical.choice, Quot.sound]` | Conditional | With H=F/4 establishes scaled composition and both inverse directions. The Lambert W₀ branch, existence, Prüfer enumeration, labeled Boolean triangle and column 2 are external. |
| 544 `hayes_normalized_reversion_right` | S6:183–191 | `[propext, Classical.choice, Quot.sound]` | Conditional | With H=F/4 establishes scaled composition and both inverse directions. The Lambert W₀ branch, existence, Prüfer enumeration, labeled Boolean triangle and column 2 are external. |
| 591 `a159297_eq_binomial_transform_d3` | S7:40–49 | `[propext, Classical.choice, Quot.sound]` | Conditional enumeration | Groups a sum over finite positive triples by product to get the binomial transform of d₃. The Lean A159297 is already the shape-weighted composition sum. Shape-to-matrix and composition counting are external. |
| 637 `a032091_a054549_poly_cube` | S7:171 | `[propext, Classical.choice, Quot.sound]` | Conditional GFs | Integer-coefficient denominator identity in ℚ[X] and the normalized series cube from the two denominator equations. Raw 2X⁶ normalization and bead/matrix enumeration are external. |
| 643 `a032091_a054549_gf_cube` | S7:171 | `[propext, Classical.choice, Quot.sound]` | Conditional GFs | Integer-coefficient denominator identity in ℚ[X] and the normalized series cube from the two denominator equations. Raw 2X⁶ normalization and bead/matrix enumeration are external. |
| 657 `a126899_a296515_poly_cube` | S7:170 | `[propext, Classical.choice, Quot.sound]` | Conditional GFs | Polynomial identities and F₂³=X⁶F₁ from the rational-function equations. The lattice coordination sequence and planar-graph counts are external. |
| 664 `a126899_a296515_gf_cube` | S7:170 | `[propext, Classical.choice, Quot.sound]` | Conditional GFs | Polynomial identities and F₂³=X⁶F₁ from the rational-function equations. The lattice coordination sequence and planar-graph counts are external. |
| 679 `a078678_a301773_log_deriv_cleared` | S7:128–131,148–152 | `[propext, Classical.choice, Quot.sound]` | Conditional GFs | Differentiates the defining square equation and proves 2XF′=FG from it and the G denominator. Either sign of F works; F(0)=1 and formal integration/exponential conclusion are external. |
| 704 `a078678_a301773_log_deriv` | S7:128–131,148–152 | `[propext, Classical.choice, Quot.sound]` | Conditional GFs | Differentiates the defining square equation and proves 2XF′=FG from it and the G denominator. Either sign of F works; F(0)=1 and formal integration/exponential conclusion are external. |
| 717 `a151483_ode` | S6:138–155 | `[propext, Classical.choice, Quot.sound]` | Conditional | Derives first-order ODE, exact recurrence at n≥2 and uniqueness for the quadratic power-series equation. Does not derive that equation from the quarter-plane walks or prove the A069731 bridge. |
| 755 `a151483_mathar_recurrence` | S6:138–155 | `[propext, Classical.choice, Quot.sound]` | Conditional | Derives first-order ODE, exact recurrence at n≥2 and uniqueness for the quadratic power-series equation. Does not derive that equation from the quarter-plane walks or prove the A069731 bridge. |
| 775 `a151483_alg_unique` | S6:138–155 | `[propext, Classical.choice, Quot.sound]` | Conditional | Derives first-order ODE, exact recurrence at n≥2 and uniqueness for the quadratic power-series equation. Does not derive that equation from the quarter-plane walks or prove the A069731 bridge. |

<details>
<summary>Lean statements including all hypotheses (AlgebraicBridges, 29 declarations)</summary>

```lean
OEISRosetta.a045743_a236339_quartic_iff : ∀ (C F : PowerSeries ℚ),
  (1 - C) * F = 1 → (PowerSeries.X * F ^ 4 = (1 - F) * (1 - 3 * F + F ^ 2) ↔ C = PowerSeries.X + 2 * C ^ 2 - C ^ 4)

@OEISRosetta.a236339_eq_unique : ∀ {C₁ C₂ : PowerSeries ℚ},
  PowerSeries.constantCoeff C₁ = 0 →
    PowerSeries.constantCoeff C₂ = 0 →
      C₁ = PowerSeries.X + 2 * C₁ ^ 2 - C₁ ^ 4 → C₂ = PowerSeries.X + 2 * C₂ ^ 2 - C₂ ^ 4 → C₁ = C₂

@OEISRosetta.a045743_eq_unique : ∀ {F₁ F₂ : PowerSeries ℚ},
  PowerSeries.constantCoeff F₁ = 1 →
    PowerSeries.constantCoeff F₂ = 1 →
      PowerSeries.X * F₁ ^ 4 = (1 - F₁) * (1 - 3 * F₁ + F₁ ^ 2) →
        PowerSeries.X * F₂ ^ 4 = (1 - F₂) * (1 - 3 * F₂ + F₂ ^ 2) → F₁ = F₂

OEISRosetta.a005412_riccati_scale_iff : ∀ (F1 : PowerSeries ℚ),
  2 * PowerSeries.X ^ 2 * (PowerSeries.derivative ℚ) F1 + (2 * PowerSeries.X - 1) * F1 + PowerSeries.X * F1 ^ 2 + 1 =
      0 ↔
    have H := PowerSeries.subst (2 * PowerSeries.X) F1;
    4 * PowerSeries.X ^ 2 * (PowerSeries.derivative ℚ) H + (4 * PowerSeries.X - 1) * H + 2 * PowerSeries.X * H ^ 2 + 1 =
      0

OEISRosetta.a005412_a274844_riccati_iff : ∀ (H F2 : PowerSeries ℚ),
  H * (1 + 2 * PowerSeries.X * F2) = F2 →
    (4 * PowerSeries.X ^ 2 * (PowerSeries.derivative ℚ) H + (4 * PowerSeries.X - 1) * H + 2 * PowerSeries.X * H ^ 2 +
          1 =
        0 ↔
      4 * PowerSeries.X ^ 2 * ((PowerSeries.derivative ℚ) F2 + F2 ^ 2) + (8 * PowerSeries.X - 1) * F2 + 1 = 0)

OEISRosetta.a005412_a274844_bridge_iff : ∀ (F1 F2 : PowerSeries ℚ),
  PowerSeries.subst (2 * PowerSeries.X) F1 * (1 + 2 * PowerSeries.X * F2) = F2 →
    (2 * PowerSeries.X ^ 2 * (PowerSeries.derivative ℚ) F1 + (2 * PowerSeries.X - 1) * F1 + PowerSeries.X * F1 ^ 2 + 1 =
        0 ↔
      4 * PowerSeries.X ^ 2 * ((PowerSeries.derivative ℚ) F2 + F2 ^ 2) + (8 * PowerSeries.X - 1) * F2 + 1 = 0)

@OEISRosetta.a274844_riccati_unique : ∀ {F₂₁ F₂₂ : PowerSeries ℚ},
  PowerSeries.constantCoeff F₂₁ = 1 →
    PowerSeries.constantCoeff F₂₂ = 1 →
      4 * PowerSeries.X ^ 2 * ((PowerSeries.derivative ℚ) F₂₁ + F₂₁ ^ 2) + (8 * PowerSeries.X - 1) * F₂₁ + 1 = 0 →
        4 * PowerSeries.X ^ 2 * ((PowerSeries.derivative ℚ) F₂₂ + F₂₂ ^ 2) + (8 * PowerSeries.X - 1) * F₂₂ + 1 = 0 →
          F₂₁ = F₂₂

@OEISRosetta.schroder_op_injective : ∀ {f₁ f₂ : PowerSeries ℚ},
  PowerSeries.constantCoeff f₁ = 0 →
    PowerSeries.constantCoeff f₂ = 0 →
      2 * f₁ - (PowerSeries.subst f₁ (PowerSeries.exp ℚ) - 1) =
          2 * f₂ - (PowerSeries.subst f₂ (PowerSeries.exp ℚ) - 1) →
        f₁ = f₂

@OEISRosetta.schroder_W_unique : ∀ {W₁ W₂ : PowerSeries ℚ},
  PowerSeries.constantCoeff W₁ = 0 →
    PowerSeries.constantCoeff W₂ = 0 →
      2 * W₁ - (PowerSeries.subst W₁ (PowerSeries.exp ℚ) - 1) = PowerSeries.X →
        2 * W₂ - (PowerSeries.subst W₂ (PowerSeries.exp ℚ) - 1) = PowerSeries.X → W₁ = W₂

@OEISRosetta.lagrange_exp_sub_two_unique : ∀ {G f₁ f₂ : PowerSeries ℚ},
  PowerSeries.constantCoeff G = 0 →
    PowerSeries.constantCoeff f₁ = 0 →
      PowerSeries.constantCoeff f₂ = 0 →
        f₁ = G * (PowerSeries.subst f₁ (PowerSeries.exp ℚ) - 2) →
          f₂ = G * (PowerSeries.subst f₂ (PowerSeries.exp ℚ) - 2) → f₁ = f₂

OEISRosetta.a090347_constantCoeff_eq_zero : ∀ (y E : PowerSeries ℚ),
  PowerSeries.constantCoeff y = 0 →
    E = PowerSeries.subst y (PowerSeries.exp ℚ) - 2 * y - 1 → PowerSeries.constantCoeff E = 0

OEISRosetta.hayes_shifted_egf_exp_eq : ∀ (W : PowerSeries ℚ),
  PowerSeries.constantCoeff W = 0 →
    2 * W - (PowerSeries.subst W (PowerSeries.exp ℚ) - 1) = PowerSeries.X →
      have W2 := PowerSeries.subst (2 * PowerSeries.X) W;
      have U := (1 / 2) • W2 ^ 2;
      have F := (PowerSeries.derivative ℚ) U;
      F * (2 - PowerSeries.subst W2 (PowerSeries.exp ℚ)) = 2 * W2

OEISRosetta.hayes_shifted_egf_alg_eq : ∀ (W : PowerSeries ℚ),
  PowerSeries.constantCoeff W = 0 →
    2 * W - (PowerSeries.subst W (PowerSeries.exp ℚ) - 1) = PowerSeries.X →
      have W2 := PowerSeries.subst (2 * PowerSeries.X) W;
      have U := (1 / 2) • W2 ^ 2;
      have F := (PowerSeries.derivative ℚ) U;
      F * (1 + 2 * PowerSeries.X - 2 * W2) = 2 * W2

OEISRosetta.a090347_y_eq_subst_neg_E_W : ∀ (W : PowerSeries ℚ),
  PowerSeries.constantCoeff W = 0 →
    2 * W - (PowerSeries.subst W (PowerSeries.exp ℚ) - 1) = PowerSeries.X →
      ∀ (y E : PowerSeries ℚ),
        PowerSeries.constantCoeff y = 0 →
          E = PowerSeries.subst y (PowerSeries.exp ℚ) - 2 * y - 1 → y = PowerSeries.subst (-E) W

OEISRosetta.hayes_a090347_reversion_left : ∀ (W : PowerSeries ℚ),
  PowerSeries.constantCoeff W = 0 →
    2 * W - (PowerSeries.subst W (PowerSeries.exp ℚ) - 1) = PowerSeries.X →
      ∀ (y E : PowerSeries ℚ),
        PowerSeries.constantCoeff y = 0 →
          y = PowerSeries.X * (PowerSeries.subst y (PowerSeries.exp ℚ) - 2) →
            E = PowerSeries.subst y (PowerSeries.exp ℚ) - 2 * y - 1 →
              have W2 := PowerSeries.subst (2 * PowerSeries.X) W;
              have F := (PowerSeries.derivative ℚ) ((1 / 2) • W2 ^ 2);
              PowerSeries.subst (-(1 / 2) • F) E = -2 • PowerSeries.X

OEISRosetta.hayes_a090347_reversion_right : ∀ (W : PowerSeries ℚ),
  PowerSeries.constantCoeff W = 0 →
    2 * W - (PowerSeries.subst W (PowerSeries.exp ℚ) - 1) = PowerSeries.X →
      ∀ (y E : PowerSeries ℚ),
        PowerSeries.constantCoeff y = 0 →
          y = PowerSeries.X * (PowerSeries.subst y (PowerSeries.exp ℚ) - 2) →
            E = PowerSeries.subst y (PowerSeries.exp ℚ) - 2 * y - 1 →
              have W2 := PowerSeries.subst (2 * PowerSeries.X) W;
              have F := (PowerSeries.derivative ℚ) ((1 / 2) • W2 ^ 2);
              PowerSeries.subst (-(1 / 2) • E) F = -2 • PowerSeries.X

OEISRosetta.hayes_normalized_reversion_scaled : ∀ (W : PowerSeries ℚ),
  PowerSeries.constantCoeff W = 0 →
    2 * W - (PowerSeries.subst W (PowerSeries.exp ℚ) - 1) = PowerSeries.X →
      ∀ (y E : PowerSeries ℚ),
        PowerSeries.constantCoeff y = 0 →
          y = PowerSeries.X * (PowerSeries.subst y (PowerSeries.exp ℚ) - 2) →
            E = PowerSeries.subst y (PowerSeries.exp ℚ) - 2 * y - 1 →
              have W2 := PowerSeries.subst (2 * PowerSeries.X) W;
              have F := (PowerSeries.derivative ℚ) ((1 / 2) • W2 ^ 2);
              have H := (1 / 4) • F;
              PowerSeries.subst (-2 * H) E = -2 * PowerSeries.X

OEISRosetta.hayes_normalized_reversion_left : ∀ (W : PowerSeries ℚ),
  PowerSeries.constantCoeff W = 0 →
    2 * W - (PowerSeries.subst W (PowerSeries.exp ℚ) - 1) = PowerSeries.X →
      ∀ (y E : PowerSeries ℚ),
        PowerSeries.constantCoeff y = 0 →
          y = PowerSeries.X * (PowerSeries.subst y (PowerSeries.exp ℚ) - 2) →
            E = PowerSeries.subst y (PowerSeries.exp ℚ) - 2 * y - 1 →
              have W2 := PowerSeries.subst (2 * PowerSeries.X) W;
              have F := (PowerSeries.derivative ℚ) ((1 / 2) • W2 ^ 2);
              have H := (1 / 4) • F;
              -(1 / 2) • PowerSeries.subst (-2 • H) E = PowerSeries.X

OEISRosetta.hayes_normalized_reversion_right : ∀ (W : PowerSeries ℚ),
  PowerSeries.constantCoeff W = 0 →
    2 * W - (PowerSeries.subst W (PowerSeries.exp ℚ) - 1) = PowerSeries.X →
      ∀ (y E : PowerSeries ℚ),
        PowerSeries.constantCoeff y = 0 →
          y = PowerSeries.X * (PowerSeries.subst y (PowerSeries.exp ℚ) - 2) →
            E = PowerSeries.subst y (PowerSeries.exp ℚ) - 2 * y - 1 →
              have W2 := PowerSeries.subst (2 * PowerSeries.X) W;
              have F := (PowerSeries.derivative ℚ) ((1 / 2) • W2 ^ 2);
              have H := (1 / 4) • F;
              PowerSeries.subst (-(1 / 2) • PowerSeries.subst (-2 • PowerSeries.X) E) H = PowerSeries.X

OEISRosetta.a159297_eq_binomial_transform_d3 : ∀ (n : ℕ),
  OEISRosetta.A159297 n = ∑ m ∈ Finset.Icc 1 n, (n - 1).choose (m - 1) * OEISRosetta.d3 m

OEISRosetta.a032091_a054549_poly_cube : ((1 - Polynomial.X) ^ 5 * (1 + Polynomial.X) ^ 2) ^ 3 =
  (1 - Polynomial.X) ^ 9 * (1 - Polynomial.X ^ 2) ^ 6

OEISRosetta.a032091_a054549_gf_cube : ∀ (F1 F2 : PowerSeries ℚ),
  F1 * ((1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) ^ 2) = 1 →
    F2 * ((1 - PowerSeries.X) ^ 9 * (1 - PowerSeries.X ^ 2) ^ 6) = 1 → F2 = F1 ^ 3

OEISRosetta.a126899_a296515_poly_cube : (Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 + 3 * Polynomial.X ^ 3) ^ 3 =
    Polynomial.X ^ 6 * (1 + Polynomial.X + Polynomial.X ^ 2) ^ 3 ∧
  ((1 - Polynomial.X) ^ 2) ^ 3 = (1 - Polynomial.X) ^ 6

OEISRosetta.a126899_a296515_gf_cube : ∀ (F1 F2 : PowerSeries ℚ),
  F1 * (1 - PowerSeries.X) ^ 6 = (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 3 →
    F2 * (1 - PowerSeries.X) ^ 2 = PowerSeries.X ^ 2 * (1 - PowerSeries.X) ^ 2 + 3 * PowerSeries.X ^ 3 →
      F2 ^ 3 = PowerSeries.X ^ 6 * F1

@OEISRosetta.a078678_a301773_log_deriv_cleared : ∀ {F : PowerSeries ℚ},
  F ^ 2 * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) = 1 + PowerSeries.X + PowerSeries.X ^ 2 →
    2 * PowerSeries.X * (PowerSeries.derivative ℚ) F * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) =
      F * (4 * PowerSeries.X * (1 - PowerSeries.X ^ 2))

@OEISRosetta.a078678_a301773_log_deriv : ∀ {F G : PowerSeries ℚ},
  F ^ 2 * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) = 1 + PowerSeries.X + PowerSeries.X ^ 2 →
    G * ((1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
        4 * PowerSeries.X * (1 - PowerSeries.X ^ 2) →
      2 * PowerSeries.X * (PowerSeries.derivative ℚ) F = F * G

@OEISRosetta.a151483_ode : ∀ {F : PowerSeries ℚ},
  16 * PowerSeries.X ^ 3 * F ^ 2 + (4 * PowerSeries.X ^ 2 - 8 * PowerSeries.X + 1) * F = 1 - 7 * PowerSeries.X →
    PowerSeries.X * (1 - 4 * PowerSeries.X - 12 * PowerSeries.X ^ 2) * (PowerSeries.derivative ℚ) F +
          (3 - 4 * PowerSeries.X - 12 * PowerSeries.X ^ 2) * F -
        3 =
      0

@OEISRosetta.a151483_mathar_recurrence : ∀ {F : PowerSeries ℚ},
  16 * PowerSeries.X ^ 3 * F ^ 2 + (4 * PowerSeries.X ^ 2 - 8 * PowerSeries.X + 1) * F = 1 - 7 * PowerSeries.X →
    ∀ (n : ℕ),
      2 ≤ n →
        (↑n + 3) * (PowerSeries.coeff n) F - 4 * ↑n * (PowerSeries.coeff (n - 1)) F -
            12 * (↑n - 1) * (PowerSeries.coeff (n - 2)) F =
          0

@OEISRosetta.a151483_alg_unique : ∀ {F₁ F₂ : PowerSeries ℚ},
  16 * PowerSeries.X ^ 3 * F₁ ^ 2 + (4 * PowerSeries.X ^ 2 - 8 * PowerSeries.X + 1) * F₁ = 1 - 7 * PowerSeries.X →
    16 * PowerSeries.X ^ 3 * F₂ ^ 2 + (4 * PowerSeries.X ^ 2 - 8 * PowerSeries.X + 1) * F₂ = 1 - 7 * PowerSeries.X →
      F₁ = F₂
```

</details>

### Definitions and model boundaries

* **Impostors, lines 25–38,219–237.** `fermat` is the genuine formula. `A001317` is a product selected by binary digits, `A117998` is defined from that product, and `A004729List` sorts actual divisors. `A004729` totalizes indexing. `has26Divisors`, `oddPrimesLe257`, `A137489`, `A379542` and `A137489_normBinom` compute a divisor predicate, filtered prime set, nth satisfying integer and actual signed finite sums. The constants 257, 263 and 12,288 are justified in proofs. The 54-term result is structural and does not rely on a lookup table.
* **TransformInvariance, lines 44,99,123,184,212,328–336,506.** `nttPrime` is the numerical modulus. `jfrac α β 0 R=R` represents an arbitrary continuation. The first link uses β₁. `invertTransform`, `scaleTransform`, `binomTransform` and `compositeTransform` use genuine power-series operations. `jfracAlphaAct`, `jfracBetaAct` define parameter actions whose compatibility with those operations is proved. `logDeriv` is XF′F⁻¹ over ℚ. There is no kernel implementation of raw-data preprocessing, Hankel extraction, finite-key comparison, the sparse-key algorithm, NumPy, or rational reconstruction.
* **Conjectures, lines 31,320–345,620–626.** `balaD` uses real differentiation. `A005558` uses the binomial-difference formula with a separate zero case and natural subtraction, `motzkin` the Catalan sum, `A145847` a different convolution. The parity series `I0_2t`, `I1_2t_div_t`, and `I1_2t` encode the exact factorial Taylor series. `hermiteZRatio` uses a factorial ratio, `A037239` uses the valuation formula by definition, and private `oddPart` divides out the 2-part. These choices support real coefficient theorems while leaving the independent combinatorial and zeta identifications to the paper.
* **AlgebraicBridges, lines 150,245,274,351–365,581–591.** Most results quantify over FPS with explicit equations, rather than defining catalog sequences. The Hayes section variables and local abbreviations mean the short printed declarations depend on the enclosing hypotheses. Both composition directions are derived. The two definitions `d3` and `A159297` use bounded positive triples and, for the latter, binomial weights. No general existence theorem for every analytic or algebraic object in the manuscript is asserted. The root module simply imports the four modules.

## 7. Lean 4 Build, Hygiene & Craft Assessment

All commands below ran from `lean/` with an OS write-denial rule for the repository. Toolchain `leanprover/lean4:v4.28.0`, mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365` (`lean/lean-toolchain:1`, `lean/lake-manifest.json:8`). Using installed artifacts avoided changing Lean files, including the build cache.

| Command | Exit | Observed output |
|---|---:|---|
| `lake build` | 0 | `Build completed successfully (8031 jobs).` No warnings. Cached build. |
| `lake env lean OEISRosetta/AlgebraicBridges.lean` | 0 | No diagnostics |
| `lake env lean OEISRosetta/Conjectures.lean` | 0 | No diagnostics |
| `lake env lean OEISRosetta/Impostors.lean` | 0 | No diagnostics |
| `lake env lean OEISRosetta/TransformInvariance.lean` | 0 | No diagnostics |
| `lake env lean OEISRosetta.lean` | 0 | No diagnostics |
| `lake env lean --stdin` with `import OEISRosetta` and 132 `#print axioms OEISRosetta.…` queries | 0 | 132 dependency reports and no warnings or errors |
| `lake env lean --stdin` with 132 `#check @OEISRosetta.…` queries | 0 | 132 elaborated theorem types, reproduced in §6 |

The literal, case-insensitive substring search `rg -ni 'sorry|admit|axiom|native_decide|unsafe|implemented_by|partial' lean/OEISRosetta.lean lean/OEISRosetta/*.lean` from the root returned no matches, including in comments. The kernel dependency reports for the 132 declarations list no additional project axioms. Exactly four declarations have dependency list `[propext]`; the other 128 have `[propext, Classical.choice, Quot.sound]`. These are Lean's standard foundational dependencies. This inspection concerns the named project sources, not a textual hygiene claim about all of mathlib.

The formalization uses Mathlib's power series, differentiation, normalized rationals, valuations, infinite sums, finite sets, and `Nat.nth` effectively. In particular, the proof connecting a divisor-cardinality predicate to the nth listed value is appreciably stronger than a computation on 55 supplied terms. `decide +kernel` in Impostors:369 checks a finite calculation in the kernel. No trivial inconsistent hypothesis was required for the substantive identities. A relation assumed in the premises of a residual-equivalence theorem limits its use as a bridge proof, as detailed above. `TransformInvariance.lean:1` and `Conjectures.lean:1` import all of Mathlib, while the other two modules use focused imports. Smaller imports and a composite corollary constructing the reciprocal witness for the quartic/Riccati theorems would make dependencies easier to review. Use a finite index or option-valued accessor for the divisor entry to express its domain directly. Neither clean elaboration nor a standard axiom list enlarges a theorem's statement.

## 8. Python Verification Suite Results & Audit

| Command run from repository root | Exit | Observed result |
|---|---:|---|
| `.venv/bin/python verification/verify_all_theorems.py` | 0 | `ALL VERIFICATIONS PASSED WITH EXIT CODE 0 in 26.07s!` 10/10 Cycle 2, 17/18 Cycle 3 plus one finite-domain case, 14/14 Wave 2 plus one genuine mismatch, 10/10 new transforms. Summary reported 51 bridges and 3+1+2 conjectures. |
| `.venv/bin/python verification/check_hayes_a005756.py` | 0 | `PROVED_ALL_N_COMPLETELY_CLOSED`; six symbolic residuals displayed as 0. 45/45 entries in triangle rows 1–9, 20/20 Schröder terms, 18/18 Hayes main-entry terms, 19/19 tree terms, composition through degree 19. |

**Read-only execution.** V:1627 opens the protected `verification/verification_summary.json` for writing even during a successful test. I ran the original entry points, with bytecode writes disabled and a repository-wide OS write barrier. For the first command only, a temporary Python startup hook outside the repository redirected that one output-open to a temporary JSON file. Inputs, assertions, arithmetic, Lean source and executables were unmodified. The program still printed its conventional repository output path. Comparing the parsed temporary JSON with the protected original found exactly one differing field, `metadata.elapsed_seconds` (26.074 versus 23.935). The hook did not replace the Python proof logic or prepopulate the result.

**What was independently checked.** The auxiliary audit used the workspace virtual environment with Python 3.12.14, SymPy 1.14.0 and NumPy 2.5.5. In addition to both original method unit suites, it used elementary exact rational composition, Euler divisor sums, Newton's log-derivative identity, polynomial multiplication and normalized affine transforms on the complete cached overlap. It also independently reduced the Baxter Gauss pullback, checked primality and the overflow limit, enumerated endpoint links, and summed the first 55 prime differences. The affine rows are listed in §5. The non-affine counts below distinguish transformed coefficients, main-entry lengths and reported metadata.

| Non-affine pair | Bulk comparisons or reported length | Independent exact comparisons | Verification interpretation |
|---|---:|---:|---|
| A000587/A007549 | 21 | 21 | Composition of the two shifted EGFs through degree 21 |
| A005756/A090347 | 18 | 18 common | Normalized signed EGF composition on the two main strings. H reaches degree 19 using a *generated* Hayes term |
| A119915/A218185 | 23 | 23 | Signed reversion, offset 1 versus 2 |
| A078678/A301773 | 28 | 29 | One more log output available because the target is shorter |
| A291824/A167403 | 25 | 26 | Same source/target length distinction |
| A126899/A296515 | 34 | 34 | Normalized cube, including the constant |
| A032091/A054549 | 30 | 30 | Cube in the reverse order, initial factors 2x⁶ and 1 |
| A102866/A007179 | 29 | 29 exponent/output positions | VJ reports 30 including the constant of the product |
| A394948/A004113 | 26 | 26 exponent/output positions | VJ reports 27 including the constant |
| A003107/A192687 | 53 | 53 exponent/output positions | VJ's 54 input partition terms and 86 indicator terms have different meanings |

**What the scripts test.**

1. V:72–100 contains truncated OGF/EGF comparisons and the explicit normalized OGF action. V:192–450 and 451–847 mix genuine rational identities, unit-root Jacobians, differential-operator conjugations and source-prefix comparisons. A residual labeled “0” can refer to a polynomial in indeterminates, a fixed-order expansion, or a manually described proof method. Checking a symbolic identity supplied by independent enumeration formulas is meaningful. It cannot establish that each input formula enumerates the named object. The algebraic root at the origin matters whenever a radical is rationalized. V:103–110 factors radicands before simplification. Several callers use positive real symbols (V:197–201,461–464). Justify rationalization as an identity of local germs or on a sufficiently small interval with the selected square roots.
2. V:719–756 and 895–936 check general factorial expressions and Bessel reductions. V:566–648 checks three actual q-series identities, two differential residuals and two separately generated nome series. V:354–375 catches operator-conjugacy errors but misses the manuscript's bad b recurrence since it tests another indexing. V:399–420 only compares the Baxter equations on finite source coefficients after checking the *general* operator identity. Suggest testing extracted manuscript recurrences alongside the symbolic operators, and recording the distinction in VJ.
3. V:1151–1191 correctly uses the recognized factorizations of numbers with 26 divisors, sieves primes, sorts candidates and tests all indices below 54 as well as the first break. Its native normalization compares a/4096 with p, so the difference there is −7183/2048. Divide by 3 to compare a/12288 with p/3 as in S4. V:550–563 instead checks the finite Fermat-side length and the infinite-side next value. Both tests are meaningful and they answer different questions.
4. V:1238–1279 computes the increasing-graph series from its ODE and checks a real composition of formal polynomials. V:1291–1308 gives an actual polynomial remainder for reversion. V:1323–1348 checks finite tree coefficients against digit sums, while the universal Lagrange identity is a mathematical dependency. V:1391–1409 uses the Euler fixed-point recurrence implicitly; V:1413 onward checks the Hofstadter characterization over a finite range. The general theorem needs the external argument in §5. V:1543–1569 provides the genuine A302188 annihilator reduction but the Lang verdict uses the Hermite calculation earlier in the program. The two bonus results are independently identifiable despite the hardcoded category totals at V:1613–1615.
5. H:67–77 contains literal historical triangle rows, checked against a *separately generated* table at H:186–202. A225171 and A130187 are absent from the 204-entry cache. The stored fixtures and public record agree, but “reading exclusively from data/” at paper.tex:122 misses the embedded fixture. Row 9 ends at the 45th entry even though the public list and b-file extend further. H also independently reverts the Schröder series, differentiates and compares the Bell column, uses the finite Stirling sum/Lagrange series for leaf parity, and explicitly composes rational series at H:322–337. Of its six symbolic residuals, H:311–320 rewrites 2y−exp(y)+1=−(exp(y)−2y−1) and substitutes the already derived inverse expression. These three sign/scale checks are not independent derivations of the inverse. The general proof is the functional argument, reinforced by the separate full-series Lean implications.
6. Regression-test precision can improve. V:580,633,1260 and H's coefficient checks cast some rational values to `int`, which silently truncates a noninteger. Use rational equality or assert denominator 1 first. V:1351–1360 checks 12 coefficients of each supplied generating function yet reports the full input length. Similar distinctions occur at V:237–250 and V:991–998. The independent full-overlap computations above passed. Storing `degrees_tested`, `available_terms`, `source_theorems`, and the symbolic residual type for each row would make future reported coverage auditable. These runs used ordinary Python with assertions enabled.

The manuscript can retain its strongest mathematical conclusions with the corrections above. The remaining prerequisites for publication are precise source attributions, corrected proof statements, and claims of computational coverage that match the archived evidence.

## 9. Post-Revision Re-Audit & Final Sign-Off

**Updated executive referee verdict — NEEDS FIXES (7 December 2026).** I sign off on the corrected $G_2$ recurrence, the tangent-number proof, the Hayes Taylor expansion, the three new finite-domain theorems, and the reported Lean build and axiom census. I withhold publication sign-off on the present package. Section 8 attributes stronger results to Lean than the actual theorem types provide. The Python output still declares a numerical divergence at an undefined index. The aggregate mismatch counters do not establish the claimed first-divergence range, and the PDF, verification ledger and submission notes retain material inconsistencies. Four major and six minor issues are resolved. Six major and three minor issues are partially resolved.

### Resolution matrix

Pointers in this section refer to the **revised** files. S1–S7 are the same TeX paths defined in §1 of this report. L8 denotes `sections/07b_lean_formalization.tex`, D9 denotes `sections/08_discussion.tex`, V and H denote the two Python verifiers, and F denotes `verification/generate_figures.py`. J denotes `verification/verification_summary.json` and N denotes `verification/oeis_submission_notes.md`. NT and VF are the archived scan programs defined in §1. A partial rating identifies the remaining change required for closure.

| Original issue | Status | Revised evidence and disposition |
|---|---|---|
| Major 1. Displayed $G_2$ recurrence | RESOLVED | S5:303–310 and V:373–399. The multiplier is $7n^2+25n+10$. The two tests start at $n=3$ for $a$ and $n=2$ for $b$. V checks the shifts symbolically and tests every available displayed equation, 22 for $a$ and 24 for $b$. At $n=2$, both sides now give 112. The former multiplier gives 172. |
| Major 2. Historical priority | RESOLVED | S5:7,279,291–292,323–324 and N:95–102 credit the earlier $G_2$, A151366/Baxter and Mathar 2017 results, identify Giraudo's factor, and describe the composite bridge. S5:7 credits the earlier strong-Baxter walk construction for A151363/A281784. The two arXiv dates are 2021 and 2017 respectively. [Bostan et al.](https://arxiv.org/pdf/2110.13753) · [Bouvel et al.](https://arxiv.org/abs/1702.04529) |
| Major 3. Fermat domain | PARTIAL | Proposition 4.2, S4:81–102, the abstract at `paper.tex:101`, and the option-valued Lean result below correctly distinguish 32 defined values from a zero extension. V:575–589 still emits `FINITE_PREFIX_IMPOSTOR` and `DIVERGES AT n=32`. J:13–18,262–266 and V:1686 retain the old classification. The PDF's Fig. 1 and Fig. 3(a) retain the old labels (F:368,440,931). Give this record a domain-termination status, no numerical residual, and separate counters for the two types of control. |
| Major 4. Field and precision | PARTIAL | `paper.tex:94`, S2:99–128,156 and S4:9 now distinguish the generic base-field case, the constant-tail square root in the algebraic closure, and bounded rational reconstruction. S3:60 gives the correct sparse-key counterexample. S3:4 still calls the entire affine hash complete over the base field without the square-class qualification. The example in S2:156 refutes that reading. Qualify this opening sentence. |
| Major 5. 840/842 | PARTIAL | S3:147,151,167,178 and `README.md:21` correctly give a sum of family records, including reverse duplicates, and specify the operational scale-key comparison. In the delivered PDF, Fig. 1 still labels the hits “strictly new” and “unreachable,” Fig. 2 retains the old legend, and N:143 says “Strictly-New.” Regenerate the labels from the revised terminology (F:396–398,516 and PDF p. 17). |
| Major 6. Caps, attrition and totals | PARTIAL | S4:13,16 and S7:116–130 correctly distinguish the 120/40/60 input caps, shifted outputs, and the 17 unsplit scale exclusions. 120 + 6,956 = 7,076 exact mismatches, and 7,076 + 17 = 7,093 total exclusions. The two controls are reported separately at `paper.tex:101`. Adding them gives 7,095 dispositions of different kinds. S1:43, S3:179, S4:74,141 and D9:13 still assert a *late* mismatch for the entire count. VF:249–257 and NT:826–837,900–909 count mismatches without that index test. The archive retains only selected examples. Use “mismatches on exact checking” or provide the complete first-mismatch ledger. Fig. 1 still says “over all published terms” (F:348–349). |
| Major 7. Reduced zeta numerator | RESOLVED | S7:68–92 and N:131. The derivative polynomials of $\tan$ establish integrality of $T_{2m-1}$. The quotient is $2^{2m+1}/T_{2m-1}$, so odd factors cannot cancel the numerator. Von Staudt–Clausen yields $v_2(T)=2m-2-v_2(m)$, leaving exactly $2^{3+v_2(m)}$, including $m=1$. V:1101–1123 checks derivative-polynomial values against Bernoulli values for $1\le m\le30$. L8:57 correctly places the all-index zeta argument outside Lean. |
| Major 8. Meaning of 51 and the set-aside pair | PARTIAL | S5:3,7 records A187848/A233824's exclusion and distinguishes input formulas from their combinatorial derivations. The 51 records reconcile as 10+17+14+10. But `paper.tex:98,125`, S7:17,116, L8:3, `README.md:23` and N:3 still describe uniform symbolic certification. V:1468–1486 checks the Hofstadter characterization at 500 indices and writes residual “0”. V:1448–1461 combines a rearrangement with prefix checks. V:1019–1024 and 1406–1412 check 12 terms per input but report 29/29 and 34/34 (J:558,820). Give the actual coefficient range, symbolic identity, and external theorem separately for each row. The all-index arguments may still be credited to the paper and cited literature. |
| Major 9. Hayes expansion | RESOLVED | S6:179,228, `paper.md:1275,1343`, `README.md:26`, H:42–43 and N:60 agree. Substitution of $-x-x^2-x^3/2$ into $y-x(e^y-2)$ independently gives $O(x^4)$. |
| Major 10. Reproducibility | PARTIAL | `paper.tex:122–131` and `README.md:76–87` distinguish downstream replay from the unavailable dated bulk inputs. Both identify the 45-entry fixture. H:6,67–78 still leaves the fixture out of the opening source description. More importantly, “all resulting candidate pools” at `paper.tex:131` is false. NT:1153–1157 saves 20 mismatch examples and at most 15 selected survivors per family. The primary archive explicitly saves a top 200 at `data/cycle2/verified_full_candidates.json:1915`. Say “aggregates and selected records,” as appropriate, and qualify offline builds by their installed dependencies. |
| Minor 1. Polynomial basis and collision counts | RESOLVED | S2:51 expands $tP_k-P_{k+1}$ in degrees through $k$. S2:222 gives 14,997 participating sequences, 5,939 groups and 9,058 excess insertions. The subtraction agrees. |
| Minor 2. Complexity and timing | PARTIAL | S2:156 separates expected $O(N)$ total indexing at fixed depth, bucket-pair enumeration, and exact checking. `paper.tex:93` and `paper.md:14` still say “linear $O(N)$ time per sequence.” Write “expected $O(N)$ total for $N$ records at fixed depth.” The historical Track A scan timer includes prefix processing as well as insertion (`data/original_scripts/cycle2/oeis_jacobi_scan.py:446,546–547`). |
| Minor 3. Integer overflow and root guessing | PARTIAL | S3:32 supplies the valid global $14(P-1)^2$ EGF-log bound. S4:16 now discloses floating-point root proposals and exact acceptance. S3:38 still claims only one modular reduction per output degree for the inner convolution loops. NT:185–190 reduces the binomial-weighted factor **inside every iteration**, reduces the running sum periodically, and reduces the output. Restrict the optimization claim to the kernels that implement it. |
| Minor 4. Link auditing | RESOLVED | S4:36–42,66 specifies outgoing A-number mentions, the nine pilot fields, and the later `example` and `ext` additions. The pilot uses singular `reference` (`data/original_scripts/cycle2/check_oeis_links.py:57`). The later programs also probe the legacy plural spelling (`data/original_scripts/cycle3/oeis_harvest.py:242–245`, NT:589–592). The revised scope allows for incoming mentions and prior publications. |
| Minor 5. Examples and curated network | RESOLVED | S4:74–78 isolates the auxiliary coin example. S7:3,8,112,135 identifies the curated graph, separates the RNA prefix hit, and counts three classes among four examples. I cross-checked the 14 edges in F:661–676 against the cache and ledger. Twelve have no common outgoing mention. The other two share A000108 and A005411 respectively. |
| Minor 6. Nome normalization, counts, graph definition | RESOLVED | S5:126–130,146,231–239 gives $T_C=T_R\log(x/64)+O(x)$ and “no triangular faces.” V:595,614–625,644–645,672–674 checks 29 modular coefficients through $q^{28}$ and 28 transformed coefficients, including 12 beyond the cached 16. The weight-four, level-two bound is 1, so the constant and linear coefficients suffice mathematically. |
| Minor 7. Direction and remaining atlas formulas | RESOLVED | S7:127,187 gives the ordered exponent $1/3$ and the reverse cube. S7:188 defines the positive-degree part in $1+A$. S7:189 and N:157 credit Stoll. S7:97–100, N:122 and V:1592–1615 distinguish the order-four Mathar recurrence from the sixth-order differential check. |
| Minor 8. Prefix limitation | RESOLVED | D9:16 and `paper.md:1654` correctly quantify over arbitrary extensions of a fixed prefix. |
| Minor 9. Bibliography and attributions | PARTIAL | `references.bib:35,108–124,243–251,401–419`, S5:122,232 and S6:245–246 restore GFUN, Defant's preprint and Sankar's proof, Egge 2010, Au–Bagherzadeh–Bremner, and the Luschny/Howroyd triangle attribution. But the *new* journal citation for Defant at `references.bib:113` and `paper.md:1738` is demonstrably wrong. J. Combin. 11(4), 575–601 is Mariel Supina's paper. Retain the verified preprint and remove the erroneous journal note. The published Au–Bagherzadeh–Bremner article has 27 pages, while `references.bib:406` lists 29. [Defant](https://arxiv.org/abs/1904.10451) · [Publisher's first page for Supina](https://intlpress.com/site/pub/files/_fulltext/journals/joc/2020/0011/0004/JOC-2020-0011-0004-a001.pdf) · [Au et al., journal PDF](https://cs.uwaterloo.ca/journals/JIS/VOL23/Au/au3.pdf) |

### New Section 8 and the 135 Lean theorems

Table 8's counts, source lines, names and axiom census check out. In table order the four modules contain **40/530, 37/622, 29/713, 29/785** public theorems/source lines, totaling **135/2,650**. All named Lean declarations in L8 exist. The four single-axiom names at L8:34 match the kernel output exactly. The other 131 use `[propext, Classical.choice, Quot.sound]`. There are no project axioms in those dependency sets.

`lean/OEISRosetta/Impostors.lean:35–43,199–208` uses optional indexing into the **sorted list of actual divisors**. It proves the value at every defined index and absence at every larger index. The following are the three new `#check` types, with the common `OEISRosetta.` namespace elided. Each was separately queried with `#print axioms`.

| Declaration | Kernel statement | Exact axiom list |
|---|---|---|
| `A004729Option_eq_some` | `∀ {n : ℕ}, n < 32 → A004729Option n = some (A001317 n)` | `[propext, Classical.choice, Quot.sound]` |
| `A004729Option_eq_none` | `∀ {n : ℕ}, 32 ≤ n → A004729Option n = none` | `[propext, Classical.choice, Quot.sound]` |
| `A004729Option_32` | `A004729Option 32 = none` | `[propext, Classical.choice, Quot.sound]` |

**Remark 8.1 correctly identifies** the external OEIS enumerations, Haar integration, Sturm argument, zeta reduction and scan implementation. The following additional boundaries are necessary for an accurate description of what Lean proves. Module line numbers below refer to `lean/OEISRosetta/`.

- **Recovery and powers.** L8:21–22,44,56 and `paper.md:1609,1622` claim full recovery. `TransformInvariance.lean:371–377,450–460` assumes equalities over *entire parameter arrays* and the generic scale theorem requires nonzero pivots. It does not derive a key from $2m$ moments or prove the constant-tail square-root converse. The finite-fraction action itself is proved at arbitrary depth. At lines 609–614 the cleared power identity uses $p,q\in\mathbb N$, $q>0$. Exponent $-1$ has its own lemma at line 597. General negative rational exponents are outside that named theorem. The degree-16 bound at lines 73–89 is a bound on a sum of products, with the implementation-specific deductions in S3.
- **Bala.** L8:47 and `paper.md:1625` claim local analytic existence and formal reversion. `Conjectures.lean:117–123` proves existence of a local **differentiable** solution by inverting an integral. Its conclusion gives `HasDerivAt`, with no analyticity predicate. Lines 170–175 **assume** `A.subst B = X` and the ODE, and deduce the derivative of $B$. The real operator, summability, Peirce-moment and Bessel coefficient results are genuine. S1:46 and D9:34 should describe the formalized steps of the four conjecture proofs.
- **Algebraic bridges and domains.** L8:25–26,50,56–57 should state that `AlgebraicBridges.lean:150–151,274–277` assumes $(1-C)F=1$ or the cleared Riccati change of variables to prove equivalence of the residual equations. Branch uniqueness is separate. The Hayes two-sided identities at lines 430,475 genuinely derive the compositions from the Schröder and tree-series hypotheses. The underlying enumeration, column identification and existence of those catalog series with those specifications remain external. L8:41 should explicitly require *distinct primes* in $p^{12}q$, as `Impostors.lean:304–306` does. Taking $p=q=2$ would otherwise give $2^{13}$, which has 14 divisors. The source comment at `AlgebraicBridges.lean:273` still labels the Riccati result Theorem 5.3. Its current number is 5.4.

### Build, PDF and executable re-verification

| Command / check | Exit | Result |
|---|---:|---|
| `lake build` in `lean/` | 0 | Cached build, 8,031 jobs, no warnings. |
| `lake env lean <file>` in `lean/`, separately for `OEISRosetta/Impostors.lean`, `OEISRosetta/TransformInvariance.lean`, `OEISRosetta/Conjectures.lean`, `OEISRosetta/AlgebraicBridges.lean`, `OEISRosetta.lean` | 0 each | Five direct elaborations, all five diagnostic logs empty. |
| `lake env lean --stdin` with `import OEISRosetta` | 0 | Three new types and **all 135** axiom lists. |
| `rg -ni 'sorry\|admit\|axiom\|native_decide\|unsafe\|implemented_by\|partial' lean/OEISRosetta.lean lean/OEISRosetta/*.lean` | 1 | No matches, including comments. |
| `.venv/bin/python verification/verify_all_theorems.py` | 0 | 24.38 s. Reported 10 Stage I, 17 Stage II plus one finite case, 14 Wave 2 plus one numerical break, 10 non-affine, six conjecture targets. V:1680's output open alone was redirected by an external startup hook. Regenerated JSON equals the shipped JSON except for `metadata.elapsed_seconds` (24.384 vs. 24.666). |
| `.venv/bin/python verification/check_hayes_a005756.py` | 0 | Six displayed zero residuals, triangle 45/45, Schröder 20/20, Hayes 18/18, tree 19/19, composition through degree 19. Negative tests with both `Fraction(3,2)` and SymPy `Rational(3,2)` were rejected by V:72–88 and H:139–155. |
| `tectonic --keep-logs --keep-intermediates --outdir /tmp/astra-post.I34DrP paper.tex` | 0 | Fresh external build. All 49 bibliography keys cited and resolved. Final log has no LaTeX errors or undefined citations/references. It reports eight overfull horizontal boxes (maximum 9.45 pt) and 15 underfull boxes. |
| `pdfinfo paper.pdf` and `pdftotext -layout` on both PDFs | 0 | 50 US-letter pages. Metadata author **Gajesh Naik**, affiliation **Eigen Labs** printed on p. 50, consistent with `paper.tex:20,77–79`. Extracted layout text of supplied and rebuilt PDFs is byte-identical, with zero literal `??`. Section 8 opens on p. 43, Table 8 is on p. 44, Remark 8.1 on p. 45 and Section 9 on p. 46 (`paper.tex:106–114`). The title page, table and negative-control illustrations were also inspected as rendered pages. |
| `.venv/bin/python /tmp/astra-post.I34DrP/mirror/verification/generate_figures.py` | 0 | Unchanged script in an external mirror with read-only access to the archived data. All four regenerated PNGs are byte-identical to the supplied figures. Thus the old labels are reproducible in the current release. |

The individual commands exercise the build targets in `Makefile:9–32`. `make all` ordinarily writes the JSON, figures and PDF. Repository writes were denied at the OS level during the guarded runs, and Python bytecode writes were disabled. The original report prefix is 135,871 bytes with SHA-256 `a09e29d52d5df3acc9542bfb2fcb035e5f9ee70097132c9871cba044096b9981`.

### Remaining evidence and release corrections

1. **The late-mismatch adjective changes the empirical result.** I passed S3:60's two vectors, padded to 15 outputs, to the original `vec_rs_invariant_keys` and `match_rs_exact`. They have the same retained key and first mismatch at **zero-based 4**. With $r=s=1$, the two coefficients there are 3 and −3. This synthetic example disproves the inference from key equality to late divergence. Its occurrence in the historical scan is unknown. The recorded 20 Track B examples at `data/cycle4/new_transform_twins.json:79` are all OGF reversion. They cannot establish a lower bound on the first mismatch for all 6,956 records.
2. **Synchronize publication and submission artifacts.** Apply the matrix corrections to the figure source, both rendered formats, `paper.md:14,19,63,507,1622–1636,1650,1738`, the README and N:3,143. One additional formula explanation at N:139 omits the prefactor. The inverse binomial OGF is $F(x/(1+x))/(1+x)$. Mere substitution leaves the linear coefficient 3, whereas the shifted A127540 target has coefficient 2. The two finite-sum formulas on that line are correct. S4:13 also calls the A005756 b-file “200-term”. Its archived link at `data/cycle4/oeis_c4_cache.json:9814` specifies indices 2 through 200, **199** terms. At S7:97 use $\frac{d}{dt}I_\nu(2t)$ on the left of the Bessel derivative identities. A prime on $I_\nu$ itself differentiates its argument. At S7:189 and `paper.md:1572` write “female minus male.” The displayed $F-M$ and the implementation are correct. [OEIS definition of F](https://oeis.org/A005378)
3. **Sign-off condition.** State the actual Lean hypotheses, correct the classifications and verification-length claims in the generated outputs, and remove the erroneous Defant journal reference. The distinct mathematical and execution results accepted above can stand.

Two details complete the record. The four `[propext]` declarations are `fermat_5_eq`, `not_prime_fermat_5`, `nttPrime_eq`, `nttPrime_overflow_exact` (L8:34). The substitution at N:45 also needs the factor $1/(1-6x)$ multiplying the shifted A069731 series evaluated at $-x/(1-6x)$. S6:150 gives the correct transform.

## 10. Final Verification Sign-Off

**Final executive referee verdict — PASS WITH MINOR NOTES (7 December 2026).** I verified the Section 8 scope corrections and independently recomputed the full normalized cached overlap for **all 51 bridge records** with exact arithmetic. All 41 affine and 10 non-affine comparisons passed. The remaining corrections concern figure labels, one input-check count and descriptions of proof and implementation scope. The bridge identities and numerical totals stand.

### Closure of the Section 9 findings

| Finding | Final verification |
|---|---|
| Lean fidelity | **Closed in the manuscript.** Table 8 and Remark 8.1 distinguish whole-array recovery with nonzero generic pivots from finite-moment extraction and the constant-tail converse. The power theorem specifies natural $p,q$ with $q>0$, with a separate reciprocal theorem. Bala’s local result gives `HasDerivAt`, and the formal derivative assumes `A.subst B = X` and the ODE. The quartic and Riccati equivalences assume their cleared changes of variables, uniqueness is separate, and Hayes composition retains its defining hypotheses. The divisor criterion requires distinct primes. The Riccati source comment now says Theorem 5.4. See `sections/07b_lean_formalization.tex:19–26,41–57`, `paper.md:1606–1636`, `sections/01_introduction.tex:46`, `sections/08_discussion.tex:34` and `lean/OEISRosetta/AlgebraicBridges.lean:273–277`. |
| Controls and scan counts | **Closed for classification, counting units and mismatch timing.** The Fermat row at `verification/verification_summary.json:429–449` has status `DOMAIN_TERMINATION_AT_N32`, 32 defined values, last index 31, first undefined index 32, and a nonnumeric “N/A” residual. The numerical break at $k=54$ has its own counter. Figures 1–3 show the revised caps, operational 840/842 directed-family yield and distinct controls. The manuscript now reports 120 + 6,956 = 7,076 mismatches on exact checking, plus 17 scale exclusions = 7,093, without assigning a common first-divergence range. See `verification/verify_all_theorems.py:672–695,1900–1919`, `sections/01_introduction.tex:43`, `sections/03_methods_nonaffine.tex:147,178–179`, `sections/04_verification_impostors.tex:13,74,141`, `sections/08_discussion.tex:13` and `paper.md:63,1650`. |
| Verification evidence | **Earlier 29/29 and 34/34 examples closed.** The new rational-series checks verify 29 and 30 input terms for A130813/A001849, and 34 and 59 for A126899/A296515. The bridge overlaps are 29 and 34. All 51 rows carry the five requested fields and all available-length triples agree with the independently normalized cache. The Stoll row records 500 Hofstadter indices and 54 Euler-product terms. The Au–Bremner row identifies the algebraic rewrite and the 27-term Euler comparison. The manuscript, README and submission introduction now distinguish finite checks, symbolic steps and external inputs. See `verification/verify_all_theorems.py:1168–1179,1622–1638,1688–1741`, `paper.tex:98,125`, `sections/07_cross_domain_atlas.tex:116,188–189`, `sections/07b_lean_formalization.tex:3`, `README.md:23` and `verification/oeis_submission_notes.md:3`. The reporting exceptions are listed below. [Stoll](https://doi.org/10.1080/00150517.2008.12428190) · [Au and Bremner](https://arxiv.org/abs/2604.25731) |
| Precision, provenance and bibliography | **Closed apart from the inverse-Euler wording below.** The generic-field/square-root qualification and EGF-log inner reductions are explicit. The abstract gives expected total $O(N)$ hashing time at fixed depth. The reproducibility statement identifies selected archive records, installed dependencies and the absent historical bulk inputs. The Hayes program identifies its embedded 45-entry fixture. The b-file spans 199 indices, 2–200. The Bessel identities differentiate with respect to $t$, and the Hofstadter difference is female minus male. Both submission-note prefactors and the Track B heading are corrected. Defant’s erroneous journal citation is gone and the Au–Bagherzadeh–Bremner publication has 27 pages. See `paper.tex:93,122–131`, `README.md:80–87`, `sections/03_methods_nonaffine.tex:4,32,38`, `sections/04_verification_impostors.tex:13`, `sections/07_cross_domain_atlas.tex:97,189`, `verification/check_hayes_a005756.py:6–9`, `verification/oeis_submission_notes.md:45,139,143`, `references.bib:108–113,400–407` and `paper.md:14,1572,1706,1738`. [Defant](https://arxiv.org/abs/1904.10451) · [Published Au–Bagherzadeh–Bremner PDF](https://cs.uwaterloo.ca/journals/JIS/VOL23/Au/au3.pdf) |

### Remaining corrections

1. **One input-check count is off by one.** In `verification/verify_all_theorems.py:297–304,316`, the first cached term of each quartic series multiplies $x$, and truncation modulo $x^{12}$ tests only 11 cached terms per input. I added $x^{12}$ to each series separately. Both residuals still passed the shipped truncation and both gave $-x^{12}$ modulo $x^{13}$. The 21-term bridge check is genuine. Independently, the original quartic residuals vanish through degrees 21 and 23, respectively, using the entire two cached inputs. Test at order 13 or record 11/11 at `verification/verification_summary.json:44–48`.
2. **Proof descriptions.** The module docstring at `verification/verify_all_theorems.py:19–20` calls all ten non-affine checks symbolic all-index proofs, including the Stoll row whose own scope is finite plus external. At line 1342 and `verification/verification_summary.json:1154`, narrow “also formalized in Lean 4” to the Dobiński step. The ladder chromatic polynomial is an external input, as Remark 8.1 correctly states. At `verification/oeis_submission_notes.md:3`, describe the proposed cross-references as dated catalog observations. The all-index proofs apply to the sequence identities.
3. **Two figures still contain inaccurate mathematical labels.** On PDF p. 18, Figure 2 writes both reversion identities as composition “mod $s$”. The parameter $s$ rescales the argument. Use $P_A(P_B(sy)/s)=y$ and $E_A(E_B(sy)/s)=y$. The connected-EGF label also needs $E_A(x)=\exp((r/s)\widetilde E_B(sx))$. Section 3 already gives all three formulas correctly. On PDF p. 4, Figure 1 requires “16 nonzero terms” after stripping. The actual test requires 16 **remaining terms**, allowing internal zeros. The cached A192687 has 86 terms and only nine nonzero values. See `verification/generate_figures.py:379,487–490`, `sections/03_methods_nonaffine.tex:81,131–139` and `data/original_scripts/cycle4/oeis_new_transforms.py:631–640`.
4. **Inverse-Euler reductions.** `sections/03_methods_nonaffine.tex:38` correctly describes the special EGF-log loop. For inverse Euler, the archived implementation reduces twice after each divisor sum, once before multiplication by the modular inverse and once after it. Say that the divisor-sum loop has no per-summand reduction. The overflow bound is unaffected. See `data/original_scripts/cycle4/oeis_new_transforms.py:168–172` and `paper.md:355`.

### Build and artifact verification

- **Lean.** Both `cd lean && lake build` (8,031 jobs) and `lake env lean OEISRosetta/AlgebraicBridges.lean` exited 0 without warnings. A fresh `lake env lean --stdin` axiom audit covered 40 + 37 + 29 + 29 = 135 public theorems. Four use only `[propext]` and 131 use `[propext, Classical.choice, Quot.sound]`. The seven forbidden source patterns had zero matches.
- **Python.** Both `.venv/bin/python verification/verify_all_theorems.py` and `.venv/bin/python verification/check_hayes_a005756.py` exited 0. The main program’s JSON write was redirected externally. Its complete output matched the shipped JSON except for `metadata.elapsed_seconds` (25.880 versus 24.899). Hayes returned six zero residuals, 45/45 triangle entries, 20/20 Schröder terms, 18/18 Hayes terms, 19/19 tree terms and composition through degree 19.
- **Publication.** An external-output `tectonic --keep-logs --keep-intermediates --outdir <temporary-directory> paper.tex` build exited 0. Both PDFs have 52 pages and identical layout-extracted text. The supplied PDF names Gajesh Naik and prints Eigen Labs. There were zero unresolved references or citations, literal `??`, LaTeX/BibTeX errors or hyperref warnings. The final log reports eight overfull and thirteen underfull boxes. I inspected the four figures as rendered and on manuscript pp. 4, 18, 23 and 39. A separate figure regeneration reproduced all four PNGs byte-for-byte and all four figure PDFs in both extracted text and rendered pixels.
