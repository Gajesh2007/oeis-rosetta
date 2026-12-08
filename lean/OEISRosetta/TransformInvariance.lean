import Mathlib

/-!
# Transform invariance and convolution powers

Proposition 3.1 certifies the NTT modulus and bounds a sum of sixteen residue products
within the signed 64-bit range. Theorem 2.3 describes how scaling, binomial transforms,
and INVERT act on finite Jacobi continued fractions and which parameter keys they preserve.
Section 3, Eq. (3.8), and Example 4.5 recover convolution-power identities from relations
between logarithmic-derivative coefficients over the rationals.

## Main definitions

* `OEISRosetta.nttPrime` is the modulus used in Proposition 3.1.
* `OEISRosetta.jfrac` is a finite Jacobi continued fraction with a prescribed tail.
* `OEISRosetta.scaleTransform`, `OEISRosetta.binomTransform`, and `OEISRosetta.invertTransform`
  compose to give `OEISRosetta.compositeTransform`, with parameter actions
  `OEISRosetta.jfracAlphaAct` and `OEISRosetta.jfracBetaAct`.
* `OEISRosetta.logDeriv` is the logarithmic derivative multiplied by the series variable.

## Main results

* `OEISRosetta.nttPrime_prime` and `OEISRosetta.nttPrime_degree16_conv_bound` certify the modulus
  and the worst-case accumulation bound.
* `OEISRosetta.compositeTransform_jfrac` gives the parameter action on a fraction of positive
  depth. `OEISRosetta.primaryKey_recovery` and `OEISRosetta.scaleKey_generic_recovery` recover
  transforms from matching affine and scale-normalized keys.
* `OEISRosetta.logDeriv_eq_of_coeff_rel` lifts a coefficient relation to a series identity.
  `OEISRosetta.conv_power_rat_exponent` and `OEISRosetta.conv_power_inv_of_r_eq_neg_s` turn that
  identity into a relation between normalized series.
-/

namespace OEISRosetta

set_option autoImplicit false
set_option relaxedAutoImplicit false

open PowerSeries
open scoped BigOperators

/-! ## NTT prime and signed 64-bit bound -/

/-- The NTT modulus of Proposition 3.1. -/
def nttPrime : ℕ := 7 * 2 ^ 26 + 1

/-- The decimal value of the NTT modulus. -/
theorem nttPrime_eq : nttPrime = 469762049 := by
  norm_num [nttPrime]

/-- The NTT modulus is prime by the Lucas test with witness `3`. -/
theorem nttPrime_prime : Nat.Prime nttPrime := by
  rw [nttPrime_eq]
  apply lucas_primality 469762049 3
  · reduce_mod_char
  · intro q hq hdiv
    have hfactor : 469762049 - 1 = 7 * 2 ^ 26 := by norm_num
    rw [hfactor] at hdiv
    rcases hq.dvd_or_dvd hdiv with h7 | h2
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp h7
      subst q
      reduce_mod_char
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
      subst q
      reduce_mod_char
      decide

/-- The exact worst-case sum of sixteen products of reduced residues. -/
theorem nttPrime_overflow_exact : 16 * (nttPrime - 1) ^ 2 = 3530822107858468864 := by
  norm_num [nttPrime]

/-- The worst-case sum is strictly below the signed 64-bit maximum. -/
theorem nttPrime_overflow_bound : 16 * (nttPrime - 1) ^ 2 < 2 ^ 63 - 1 := by
  rw [nttPrime_overflow_exact]
  norm_num

/-- The sum of sixteen products of reduced residues fits in a signed 64-bit integer. -/
theorem nttPrime_degree16_conv_bound (a b : ℕ → ℕ)
    (ha : ∀ i < 16, a i < nttPrime) (hb : ∀ i < 16, b i < nttPrime) :
    ∑ i ∈ Finset.range 16, a i * b i < 2 ^ 63 - 1 := by
  calc
    ∑ i ∈ Finset.range 16, a i * b i ≤ ∑ _i ∈ Finset.range 16, (nttPrime - 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have ha' := ha i (Finset.mem_range.mp hi)
      have hb' := hb i (Finset.mem_range.mp hi)
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = 16 * (nttPrime - 1) ^ 2 := by simp
    _ < 2 ^ 63 - 1 := nttPrime_overflow_bound

/-! ## Transforms of finite Jacobi continued fractions -/

section Field

variable {K : Type*} [Field K]

/-- A finite Jacobi continued fraction whose depth counts the denominators above its tail. -/
noncomputable def jfrac (α β : ℕ → K) : ℕ → PowerSeries K → PowerSeries K
  | 0, R => R
  | m + 1, R =>
      (1 - C (α 0) * X - C (β 1) * X ^ 2 *
        jfrac (fun k => α (k + 1)) (fun k => β (k + 1)) m R)⁻¹

private theorem constantCoeff_head_denominator (a b : K) (R : PowerSeries K) :
    constantCoeff (1 - C a * X - C b * X ^ 2 * R) = 1 := by
  simp

/-- A Jacobi continued fraction of positive depth has constant coefficient one. -/
theorem constantCoeff_jfrac_succ (α β : ℕ → K) (m : ℕ) (R : PowerSeries K) :
    (jfrac α β (m + 1) R).constantCoeff = 1 := by
  rw [jfrac, constantCoeff_inv, constantCoeff_head_denominator, inv_one]

/-- A Jacobi continued fraction of positive depth is the inverse of its outer denominator. -/
theorem jfrac_succ_mul (α β : ℕ → K) (m : ℕ) (R : PowerSeries K) :
    jfrac α β (m + 1) R *
      (1 - C (α 0) * X - C (β 1) * X ^ 2 *
        jfrac (fun k => α (k + 1)) (fun k => β (k + 1)) m R) = 1 := by
  rw [jfrac]
  exact PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_head_denominator]; exact one_ne_zero)

/-- The `lam`-INVERT transform sends `F` to `F / (1 - lam * X * F)`. -/
noncomputable def invertTransform (lam : K) (F : PowerSeries K) : PowerSeries K :=
  F * (1 - C lam * X * F)⁻¹

/-- The defining multiplication identity uniquely determines the INVERT transform. -/
theorem eq_invertTransform_of_mul_eq (lam : K) {F G : PowerSeries K}
    (h : G * (1 - C lam * X * F) = F) : G = invertTransform lam F :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 h

/-- Multiplying the INVERT transform by its denominator recovers the input series. -/
theorem invertTransform_mul_eq (lam : K) (F : PowerSeries K) :
    invertTransform lam F * (1 - C lam * X * F) = F := by
  rw [invertTransform, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

private theorem invertTransform_inv (lam : K) (D : PowerSeries K) (hD : D.constantCoeff = 1) :
    invertTransform lam D⁻¹ = (D - C lam * X)⁻¹ := by
  have hunit := PowerSeries.inv_mul_cancel D (hD.trans_ne one_ne_zero)
  have hshift : D - C lam * X = (1 - C lam * X * D⁻¹) * D := by
    rw [sub_mul, one_mul, mul_assoc (C lam * X), hunit, mul_one]
  apply (eq_inv_iff_mul_eq_one (by simp [hD])).2
  rw [hshift, ← mul_assoc, invertTransform_mul_eq, hunit]

/-- The INVERT transform adds `lam` to the initial Jacobi parameter `α 0`. -/
theorem invertTransform_jfrac (lam : K) (α β : ℕ → K) (m : ℕ) (R : PowerSeries K) :
    invertTransform lam (jfrac α β (m + 1) R) =
      jfrac (fun k => if k = 0 then α 0 + lam else α k) β (m + 1) R := by
  simp only [jfrac, Nat.add_one_ne_zero, if_false, if_true]
  rw [invertTransform_inv lam _ (constantCoeff_head_denominator _ _ _), map_add]
  congr 1
  ring

/-- A series satisfying the INVERT relation for a Jacobi fraction has the shifted parameters. -/
theorem jfrac_of_invert_rel (lam : K) (α β : ℕ → K) (m : ℕ) (R : PowerSeries K)
    {G : PowerSeries K}
    (h : G * (1 - C lam * X * jfrac α β (m + 1) R) = jfrac α β (m + 1) R) :
    G = jfrac (fun k => if k = 0 then α 0 + lam else α k) β (m + 1) R :=
  (eq_invertTransform_of_mul_eq lam h).trans (invertTransform_jfrac lam α β m R)

private theorem constantCoeff_subst_of_zero {A : PowerSeries K}
    (hA : A.constantCoeff = 0) (F : PowerSeries K) :
    constantCoeff (PowerSeries.subst A F) = F.constantCoeff := by
  simp only [← coeff_zero_eq_constantCoeff]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hA), finsum_eq_single _ 0]
  · simp
  · intro k hk
    rw [coeff_zero_eq_constantCoeff, map_pow, hA, zero_pow hk, smul_zero]

private theorem subst_inv_of_constantCoeff_ne_zero {A F : PowerSeries K}
    (hA : A.constantCoeff = 0) (hF : F.constantCoeff ≠ 0) :
    PowerSeries.subst A F⁻¹ = (PowerSeries.subst A F)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by rwa [constantCoeff_subst_of_zero hA])).2
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' hA), ← map_mul,
    PowerSeries.inv_mul_cancel F hF, map_one]

private theorem subst_head_denominator {A : PowerSeries K} (hA : HasSubst A)
    (a b : K) (R : PowerSeries K) :
    PowerSeries.subst A (1 - C a * X - C b * X ^ 2 * R) =
      1 - C a * A - C b * A ^ 2 * PowerSeries.subst A R := by
  simp only [← coe_substAlgHom hA, map_sub, map_mul, map_pow, map_one, substAlgHom_X,
    C_eq_algebraMap, AlgHom.commutes]

/-- Scale the argument of a series by substituting `s • X` for `X`. -/
noncomputable def scaleTransform (s : K) (F : PowerSeries K) : PowerSeries K :=
  PowerSeries.subst (s • X) F

/-- Argument scaling multiplies coefficient `n` by `s ^ n`. -/
theorem coeff_scaleTransform (s : K) (F : PowerSeries K) (n : ℕ) :
    coeff n (scaleTransform s F) = s ^ n * coeff n F := by
  rw [scaleTransform, coeff_subst' (HasSubst.smul_X' s), finsum_eq_single _ n]
  · rw [smul_pow, coeff_smul, coeff_X_pow_self]
    simp [mul_comm]
  · intro k hk
    rw [smul_pow, coeff_smul, coeff_X_pow, if_neg (Ne.symm hk), smul_zero, smul_zero]

/-- Argument scaling multiplies the Jacobi parameters `α` by `s` and `β` by `s ^ 2`. -/
theorem scaleTransform_jfrac (s : K) (α β : ℕ → K) (m : ℕ) (R : PowerSeries K) :
    scaleTransform s (jfrac α β m R) =
      jfrac (fun k => s * α k) (fun k => s ^ 2 * β k) m (scaleTransform s R) := by
  induction m generalizing α β with
  | zero => rfl
  | succ m ih =>
    simp only [jfrac, scaleTransform] at ih ⊢
    rw [subst_inv_of_constantCoeff_ne_zero (by simp) (by simp [constantCoeff_head_denominator]),
      subst_head_denominator (HasSubst.smul_X' s), ih]
    congr 1
    simp only [smul_eq_C_mul, map_mul, mul_pow, map_pow]
    ring

/-- The weighted binomial transform substitutes `X / (1 - c * X)` and multiplies by
`1 / (1 - c * X)`. -/
noncomputable def binomTransform (c : K) (F : PowerSeries K) : PowerSeries K :=
  (1 - C c * X)⁻¹ * PowerSeries.subst (X * (1 - C c * X)⁻¹) F

private theorem one_sub_C_mul_X_mul_inv (c : K) :
    (1 - C c * X) * (1 - C c * X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

private theorem coeff_binom_kernel (c : K) (k j : ℕ) :
    coeff j ((1 - C c * X)⁻¹ ^ (k + 1)) = c ^ j * (Nat.choose (k + j) k : K) := by
  have hgeom : scaleTransform c (PowerSeries.mk 1) = (1 - C c * X)⁻¹ := by
    have hinv : (PowerSeries.mk 1 : PowerSeries K) = (1 - X)⁻¹ :=
      (eq_inv_iff_mul_eq_one (by simp)).2 (mk_one_mul_one_sub_eq_one K)
    rw [hinv, scaleTransform, subst_inv_of_constantCoeff_ne_zero (by simp) (by simp)]
    rw [← coe_substAlgHom (HasSubst.smul_X' c), map_sub, map_one, substAlgHom_X,
      smul_eq_C_mul]
  calc
    _ = coeff j (scaleTransform c ((PowerSeries.mk 1) ^ (k + 1))) := by
      rw [scaleTransform, subst_pow (HasSubst.smul_X' c), ← scaleTransform, hgeom]
    _ = _ := by rw [mk_one_pow_eq_mk_choose_add, coeff_scaleTransform, coeff_mk]

private theorem coeff_subst_X_mul_eq_sum (U F : PowerSeries K) {j n : ℕ} (hj : j ≤ n) :
    coeff j (PowerSeries.subst (X * U) F) =
      coeff j (∑ k ∈ Finset.range (n + 1), C (coeff k F) * (X * U) ^ k) := by
  have hXU : HasSubst (X * U) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hXU, finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · simp [coeff_C_mul, smul_eq_mul]
  · intro k hk
    apply Finset.mem_range.mpr
    by_contra hkn
    have hkj : ¬k ≤ j := by omega
    apply hk
    simp only [mul_pow, coeff_X_pow_mul', if_neg hkj, smul_zero]

/-- Coefficients of the weighted binomial transform are finite binomial sums. -/
theorem coeff_binomTransform (c : K) (F : PowerSeries K) (n : ℕ) :
    coeff n (binomTransform c F) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * c ^ (n - k) * coeff k F := by
  let U := (1 - C c * X)⁻¹
  let P := ∑ k ∈ Finset.range (n + 1), C (coeff k F) * (X * U) ^ k
  calc
    coeff n (binomTransform c F) = coeff n (U * PowerSeries.subst (X * U) F) := rfl
    _ = coeff n (U * P) := by
      rw [coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [coeff_subst_X_mul_eq_sum U F (Finset.antidiagonal.snd_le hij)]
    _ = ∑ k ∈ Finset.range (n + 1), coeff n (U * (C (coeff k F) * (X * U) ^ k)) := by
      simp [P, Finset.mul_sum, map_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hterm : U * (C (coeff k F) * (X * U) ^ k) =
          C (coeff k F) * (X ^ k * U ^ (k + 1)) := by
        rw [mul_pow, pow_succ]
        ring
      rw [hterm, coeff_C_mul, coeff_X_pow_mul', if_pos hkn, coeff_binom_kernel,
        Nat.add_sub_of_le hkn]
      ring

private theorem binomTransform_inv_head_denominator (c a b : K) (R : PowerSeries K) :
    binomTransform c (1 - C a * X - C b * X ^ 2 * R)⁻¹ =
      (1 - C (a + c) * X - C b * X ^ 2 * binomTransform c R)⁻¹ := by
  let D : PowerSeries K := 1 - C c * X
  let U := D⁻¹
  let A := X * U
  let Q : PowerSeries K := PowerSeries.subst A (1 - C a * X - C b * X ^ 2 * R)
  have hA : A.constantCoeff = 0 := by simp [A]
  have hDU : D * U = 1 := one_sub_C_mul_X_mul_inv c
  have hDA : D * A = X := by
    dsimp only [A]
    rw [mul_left_comm, hDU, mul_one]
  have hDA2 : D * A ^ 2 = X ^ 2 * U := by
    rw [pow_two, ← mul_assoc, hDA]
    dsimp only [A]
    rw [← mul_assoc, pow_two]
  have hden : D * Q = 1 - C (a + c) * X - C b * X ^ 2 * binomTransform c R := by
    calc
      D * Q = D - C a * (D * A) - C b * (D * A ^ 2) * PowerSeries.subst A R := by
        dsimp only [Q]
        rw [subst_head_denominator (HasSubst.of_constantCoeff_zero' hA)]
        ring
      _ = _ := by
        rw [hDA, hDA2, map_add]
        dsimp only [D, U, A, binomTransform]
        ring
  calc
    binomTransform c (1 - C a * X - C b * X ^ 2 * R)⁻¹ = U * Q⁻¹ := by
      unfold binomTransform
      exact congrArg (U * ·) (subst_inv_of_constantCoeff_ne_zero hA (by simp))
    _ = (D * Q)⁻¹ := (mul_comm U Q⁻¹).trans (PowerSeries.mul_inv_rev D Q).symm
    _ = _ := by rw [hden]

/-- The binomial transform adds `c` to every `α` and transforms the prescribed tail. -/
theorem binomTransform_jfrac (c : K) (α β : ℕ → K) (m : ℕ) (R : PowerSeries K) :
    binomTransform c (jfrac α β m R) =
      jfrac (fun k => α k + c) β m (binomTransform c R) := by
  induction m generalizing α β with
  | zero => rfl
  | succ m ih =>
    simp only [jfrac]
    rw [binomTransform_inv_head_denominator, ih]

private theorem binomTransform_zero (c : K) : binomTransform c (0 : PowerSeries K) = 0 := by
  have hA : HasSubst (X * (1 - C c * X)⁻¹) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [binomTransform, ← coe_substAlgHom hA, map_zero, mul_zero]

private theorem scaleTransform_zero (s : K) : scaleTransform s (0 : PowerSeries K) = 0 := by
  rw [scaleTransform, ← coe_substAlgHom (HasSubst.smul_X' s), map_zero]

/-- The binomial transform preserves the zero tail of a finite Jacobi fraction. -/
theorem binomTransform_jfrac_zero (c : K) (α β : ℕ → K) (m : ℕ) :
    binomTransform c (jfrac α β m 0) = jfrac (fun k => α k + c) β m 0 := by
  rw [binomTransform_jfrac, binomTransform_zero]

/-- Apply argument scaling, the weighted binomial transform, and INVERT in that order. -/
noncomputable def compositeTransform (s c lam : K) (F : PowerSeries K) : PowerSeries K :=
  invertTransform lam (binomTransform c (scaleTransform s F))

/-- The composite action on `α` scales by `s`, adds `c`, and adds `lam` at index zero. -/
def jfracAlphaAct (s c lam : K) (α : ℕ → K) : ℕ → K :=
  fun k => if k = 0 then s * α 0 + c + lam else s * α k + c

/-- The composite action on `β` multiplies the sequence by `s ^ 2`. -/
def jfracBetaAct (s : K) (β : ℕ → K) : ℕ → K := fun k => s ^ 2 * β k

/-- The composite transform induces the stated parameter actions at every positive depth. -/
theorem compositeTransform_jfrac (s c lam : K) (α β : ℕ → K) (m : ℕ) (R : PowerSeries K) :
    compositeTransform s c lam (jfrac α β (m + 1) R) =
      jfrac (jfracAlphaAct s c lam α) (jfracBetaAct s β) (m + 1)
        (binomTransform c (scaleTransform s R)) := by
  rw [compositeTransform, scaleTransform_jfrac, binomTransform_jfrac, invertTransform_jfrac]
  rfl

/-- The composite parameter action gives the transformed fraction with zero tail. -/
theorem compositeTransform_jfrac_zero (s c lam : K) (α β : ℕ → K) (m : ℕ) :
    compositeTransform s c lam (jfrac α β (m + 1) 0) =
      jfrac (jfracAlphaAct s c lam α) (jfracBetaAct s β) (m + 1) 0 := by
  rw [compositeTransform_jfrac, scaleTransform_zero, binomTransform_zero]

/-! ## Invariant keys and parameter recovery -/

private theorem jfracAlphaAct_sub (s c lam : K) (α : ℕ → K) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    jfracAlphaAct s c lam α i - jfracAlphaAct s c lam α j = s * (α i - α j) := by
  simp only [jfracAlphaAct, if_neg (show i ≠ 0 by omega), if_neg (show j ≠ 0 by omega)]
  ring

/-- With unit scale, consecutive differences of `α` at positive indices are invariant. -/
theorem primaryKey_alpha_diff_invariant (c lam : K) (α : ℕ → K) (k : ℕ) (hk : 1 ≤ k) :
    jfracAlphaAct 1 c lam α (k + 1) - jfracAlphaAct 1 c lam α k = α (k + 1) - α k := by
  rw [jfracAlphaAct_sub 1 c lam α (by omega) hk, one_mul]

/-- With unit scale, the composite action fixes every `β` parameter. -/
theorem primaryKey_beta_invariant (β : ℕ → K) (k : ℕ) :
    jfracBetaAct 1 β k = β k := by
  simp [jfracBetaAct]

/-- Matching primary keys recover a binomial shift and an INVERT shift at unit scale. -/
theorem primaryKey_recovery (α₁ α₂ β₁ β₂ : ℕ → K) (m : ℕ)
    (hα : ∀ k, 1 ≤ k → α₂ (k + 1) - α₂ k = α₁ (k + 1) - α₁ k)
    (hβ : ∀ k, β₂ k = β₁ k) :
    let c := α₂ 1 - α₁ 1
    let lam := α₂ 0 - α₁ 0 - c
    jfracAlphaAct 1 c lam α₁ = α₂ ∧ jfracBetaAct 1 β₁ = β₂ ∧
      compositeTransform 1 c lam (jfrac α₁ β₁ (m + 1) 0) = jfrac α₂ β₂ (m + 1) 0 := by
  intro c lam
  have hshift (k : ℕ) : α₂ (k + 1) - α₁ (k + 1) = c := by
    induction k with
    | zero => rfl
    | succ k ih => linear_combination hα (k + 1) (by omega) + ih
  have hαAct : jfracAlphaAct 1 c lam α₁ = α₂ := by
    funext k
    cases k with
    | zero =>
      simp only [jfracAlphaAct, one_mul]
      dsimp [lam]
      ring
    | succ k =>
      simp only [jfracAlphaAct, Nat.succ_ne_zero, if_false, one_mul]
      linear_combination -(hshift k)
  have hβAct : jfracBetaAct 1 β₁ = β₂ := by
    funext k
    exact (primaryKey_beta_invariant β₁ k).trans (hβ k).symm
  exact ⟨hαAct, hβAct, by rw [compositeTransform_jfrac_zero, hαAct, hβAct]⟩

/-- The ratios to the nonzero parameter `β 1` are invariant under nonzero scaling. -/
theorem scaleKey_beta_ratio_invariant (s : K) (β : ℕ → K) (k : ℕ)
    (hs : s ≠ 0) (hβ : β 1 ≠ 0) :
    jfracBetaAct s β k / jfracBetaAct s β 1 = β k / β 1 := by
  simp only [jfracBetaAct]
  field_simp

/-- Squared consecutive differences of `α` normalized by `β 1` are invariant. -/
theorem scaleKey_alpha_diff_sq_ratio_invariant (s c lam : K) (α β : ℕ → K) (k : ℕ)
    (hs : s ≠ 0) (hβ : β 1 ≠ 0) (hk : 1 ≤ k) :
    (jfracAlphaAct s c lam α (k + 1) - jfracAlphaAct s c lam α k) ^ 2 / jfracBetaAct s β 1 =
      (α (k + 1) - α k) ^ 2 / β 1 := by
  rw [jfracAlphaAct_sub s c lam α (by omega) hk, mul_pow, jfracBetaAct]
  field_simp

/-- The square of `α r - α 1` divided by `β 1` is invariant. -/
theorem scaleKey_delta_sq_ratio_invariant (s c lam : K) (α β : ℕ → K) (r : ℕ)
    (hs : s ≠ 0) (hβ : β 1 ≠ 0) (hr : 1 ≤ r) :
    (jfracAlphaAct s c lam α r - jfracAlphaAct s c lam α 1) ^ 2 / jfracBetaAct s β 1 =
      (α r - α 1) ^ 2 / β 1 := by
  rw [jfracAlphaAct_sub s c lam α hr le_rfl, mul_pow, jfracBetaAct]
  field_simp

/-- Ratios of differences from `α 1` are invariant when the reference difference is nonzero. -/
theorem scaleKey_delta_ratio_invariant (s c lam : K) (α : ℕ → K) (j r : ℕ)
    (hs : s ≠ 0) (hj : 1 ≤ j) (hr : 1 ≤ r) (hδ : α r - α 1 ≠ 0) :
    (jfracAlphaAct s c lam α j - jfracAlphaAct s c lam α 1) /
      (jfracAlphaAct s c lam α r - jfracAlphaAct s c lam α 1) =
        (α j - α 1) / (α r - α 1) := by
  rw [jfracAlphaAct_sub s c lam α hj le_rfl, jfracAlphaAct_sub s c lam α hr le_rfl]
  field_simp

/-- Consecutive differences of `α` divided by the reference difference `α r - α 1`
are invariant under the composite action. -/
theorem scaleKey_alpha_diff_div_u_invariant (s c lam : K) (α : ℕ → K) (k r : ℕ)
    (hs : s ≠ 0) (hk : 1 ≤ k) (hr : 1 ≤ r) (hu : α r - α 1 ≠ 0) :
    (jfracAlphaAct s c lam α (k + 1) - jfracAlphaAct s c lam α k) /
        (jfracAlphaAct s c lam α r - jfracAlphaAct s c lam α 1) =
      (α (k + 1) - α k) / (α r - α 1) := by
  rw [jfracAlphaAct_sub s c lam α (by omega) hk, jfracAlphaAct_sub s c lam α hr le_rfl]
  field_simp

/-- Each `β` parameter divided by the square of the reference difference
`α r - α 1` is invariant under the composite action. -/
theorem scaleKey_beta_div_u_sq_invariant (s c lam : K) (α β : ℕ → K) (k r : ℕ)
    (hs : s ≠ 0) (hr : 1 ≤ r) (hu : α r - α 1 ≠ 0) :
    jfracBetaAct s β k / (jfracAlphaAct s c lam α r - jfracAlphaAct s c lam α 1) ^ 2 =
      β k / (α r - α 1) ^ 2 := by
  rw [jfracAlphaAct_sub s c lam α hr le_rfl, mul_pow, jfracBetaAct]
  field_simp

/-- Matching scale-normalized keys recover the nonzero scale and both shifts. -/
theorem scaleKey_generic_recovery (α₁ α₂ β₁ β₂ : ℕ → K) (r m : ℕ)
    (hδ₁ : α₁ r - α₁ 1 ≠ 0) (hδ₂ : α₂ r - α₂ 1 ≠ 0)
    (hβ₁ : β₁ 1 ≠ 0) (hβ₂ : β₂ 1 ≠ 0)
    (hsq : (α₂ r - α₂ 1) ^ 2 / β₂ 1 = (α₁ r - α₁ 1) ^ 2 / β₁ 1)
    (hα : ∀ j, 1 ≤ j → (α₂ j - α₂ 1) / (α₂ r - α₂ 1) = (α₁ j - α₁ 1) / (α₁ r - α₁ 1))
    (hβ : ∀ k, β₂ k / β₂ 1 = β₁ k / β₁ 1) :
    let s := (α₂ r - α₂ 1) / (α₁ r - α₁ 1)
    let c := α₂ 1 - s * α₁ 1
    let lam := α₂ 0 - s * α₁ 0 - c
    s ≠ 0 ∧ jfracAlphaAct s c lam α₁ = α₂ ∧ jfracBetaAct s β₁ = β₂ ∧
      compositeTransform s c lam (jfrac α₁ β₁ (m + 1) 0) = jfrac α₂ β₂ (m + 1) 0 := by
  intro s c lam
  have hs : s ≠ 0 := div_ne_zero hδ₂ hδ₁
  have hbase : s ^ 2 * β₁ 1 = β₂ 1 := by
    calc
      s ^ 2 * β₁ 1 = (α₂ r - α₂ 1) ^ 2 * β₁ 1 / (α₁ r - α₁ 1) ^ 2 := by
        dsimp only [s]
        rw [div_pow, div_mul_eq_mul_div]
      _ = β₂ 1 := by
        apply (div_eq_iff (pow_ne_zero 2 hδ₁)).2
        rw [mul_comm (β₂ 1)]
        exact (div_eq_div_iff hβ₂ hβ₁).1 hsq
  have hαAct : jfracAlphaAct s c lam α₁ = α₂ := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp only [jfracAlphaAct]
      dsimp [lam]
      ring
    · have hdelta : α₂ j - α₂ 1 = s * (α₁ j - α₁ 1) := by
        calc
          α₂ j - α₂ 1 = (α₂ j - α₂ 1) / (α₂ r - α₂ 1) * (α₂ r - α₂ 1) :=
            (div_mul_cancel₀ _ hδ₂).symm
          _ = s * (α₁ j - α₁ 1) := by
            rw [hα j (by omega)]
            dsimp only [s]
            ring
      calc
        jfracAlphaAct s c lam α₁ j = s * (α₁ j - α₁ 1) + α₂ 1 := by
          simp only [jfracAlphaAct, if_neg hj, c]
          ring
        _ = α₂ j := by rw [← hdelta, sub_add_cancel]
  have hβAct : jfracBetaAct s β₁ = β₂ := by
    funext k
    calc
      jfracBetaAct s β₁ k = (β₁ k / β₁ 1) * (s ^ 2 * β₁ 1) := by
        rw [mul_left_comm, div_mul_cancel₀ _ hβ₁, jfracBetaAct]
      _ = (β₂ k / β₂ 1) * β₂ 1 := by rw [hbase, hβ]
      _ = β₂ k := div_mul_cancel₀ _ hβ₂
  exact ⟨hs, hαAct, hβAct, by rw [compositeTransform_jfrac_zero, hαAct, hβAct]⟩

end Field

/-! ## Convolution powers from logarithmic derivatives -/

/-- The logarithmic derivative `F' / F` multiplied by the series variable. -/
noncomputable def logDeriv (F : PowerSeries ℚ) : PowerSeries ℚ :=
  X * PowerSeries.derivative ℚ F * F⁻¹

/-- The factor `X` makes the constant coefficient of `logDeriv F` vanish. -/
theorem constantCoeff_logDeriv (F : PowerSeries ℚ) : (logDeriv F).constantCoeff = 0 := by
  simp [logDeriv]

/-- The logarithmic derivative multiplied by `X` commutes with argument scaling. -/
theorem logDeriv_scaleTransform (F : PowerSeries ℚ) (hF : F.constantCoeff = 1) (s : ℚ) :
    logDeriv (PowerSeries.subst (s • X) F) = PowerSeries.subst (s • X) (logDeriv F) := by
  have hA := HasSubst.smul_X' (R := ℚ) s
  have hderiv : derivative ℚ (s • X) = C s := by
    rw [(derivative ℚ).map_smul, derivative_X, smul_eq_C_mul, mul_one]
  simp only [logDeriv, subst_mul hA, subst_X hA, derivative_subst ℚ hA,
    subst_inv_of_constantCoeff_ne_zero (A := s • X) (by simp) (hF.trans_ne one_ne_zero)]
  rw [hderiv, smul_eq_C_mul]
  ring

/-- The logarithmic derivative of a natural power scales by its exponent. -/
theorem logDeriv_pow (F : PowerSeries ℚ) (hF : F.constantCoeff = 1) (n : ℕ) :
    logDeriv (F ^ n) = (n : ℚ) • logDeriv F := by
  cases n with
  | zero => simp [logDeriv]
  | succ n =>
    have hcancel : F ^ n * (F ^ (n + 1))⁻¹ = F⁻¹ := by
      apply (eq_inv_iff_mul_eq_one (hF.trans_ne one_ne_zero)).2
      calc
        _ = F ^ (n + 1) * (F ^ (n + 1))⁻¹ := by rw [pow_succ]; ring
        _ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hF])
    simp only [logDeriv, derivative_pow, Nat.add_sub_cancel, smul_eq_C_mul, map_natCast]
    calc
      _ = (↑(n + 1) : PowerSeries ℚ) * (X * derivative ℚ F) *
          (F ^ n * (F ^ (n + 1))⁻¹) := by ring
      _ = _ := by rw [hcancel]; ring

/-- Inverting a series of constant coefficient one negates its logarithmic derivative. -/
theorem logDeriv_inv (F : PowerSeries ℚ) (hF : F.constantCoeff = 1) :
    logDeriv F⁻¹ = -logDeriv F := by
  have hunit := PowerSeries.mul_inv_cancel F (hF.trans_ne one_ne_zero)
  have hinv : (F⁻¹)⁻¹ = F :=
    ((eq_inv_iff_mul_eq_one (by simp [constantCoeff_inv, hF])).2 hunit).symm
  rw [logDeriv, derivative_inv', hinv]
  calc
    _ = -logDeriv F * (F * F⁻¹) := by unfold logDeriv; ring
    _ = _ := by rw [hunit, mul_one]

/-- The logarithmic derivative determines a series of constant coefficient one. -/
theorem eq_of_logDeriv_eq {F G : PowerSeries ℚ} (hF : F.constantCoeff = 1)
    (hG : G.constantCoeff = 1) (h : logDeriv F = logDeriv G) : F = G := by
  have hlog : derivative ℚ F * F⁻¹ = derivative ℚ G * G⁻¹ := by
    apply X_mul_cancel
    simpa only [logDeriv, mul_assoc] using h
  have hderiv : derivative ℚ F = F * (derivative ℚ G * G⁻¹) := by
    rw [← hlog, mul_left_comm, PowerSeries.mul_inv_cancel F (hF.trans_ne one_ne_zero), mul_one]
  have hratio : F * G⁻¹ = 1 := by
    apply PowerSeries.derivative.ext
    · rw [(derivative ℚ).leibniz, derivative_inv', (derivative ℚ).map_one_eq_zero]
      simp only [smul_eq_mul]
      rw [hderiv]
      ring
    · simp [constantCoeff_inv, hF, hG]
  have hG' := PowerSeries.inv_mul_cancel G (hG.trans_ne one_ne_zero)
  calc
    F = (F * G⁻¹) * G := by rw [mul_assoc, hG', mul_one]
    _ = G := by rw [hratio, one_mul]

/-- The coefficient relation of Eq. (3.8) gives a scaled logarithmic-derivative identity. -/
theorem logDeriv_eq_of_coeff_rel (F_A F_B : PowerSeries ℚ) (r s : ℚ) (hs : s ≠ 0)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → coeff n (logDeriv F_A) = r * s ^ (n - 1) * coeff n (logDeriv F_B)) :
    logDeriv F_A = (r / s) • PowerSeries.subst (s • X) (logDeriv F_B) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [coeff_smul, ← scaleTransform, coeff_scaleTransform]
    simp [coeff_zero_eq_constantCoeff, constantCoeff_logDeriv]
  | succ n =>
    rw [coeff_smul, ← scaleTransform, coeff_scaleTransform, hcoeff (n + 1) (by omega)]
    simp only [Nat.add_sub_cancel, smul_eq_mul, pow_succ]
    field_simp

/-- When `r = s`, Eq. (3.8) identifies the normalized series after argument scaling. -/
theorem conv_power_eq_subst_of_r_eq_s (F_A F_B : PowerSeries ℚ)
    (hA : F_A.constantCoeff = 1) (hB : F_B.constantCoeff = 1) (r s : ℚ) (hs : s ≠ 0)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → coeff n (logDeriv F_A) = r * s ^ (n - 1) * coeff n (logDeriv F_B))
    (hrs : r = s) : F_A = PowerSeries.subst (s • X) F_B := by
  apply eq_of_logDeriv_eq hA (by rw [constantCoeff_subst_of_zero (by simp), hB])
  rw [logDeriv_scaleTransform F_B hB s, logDeriv_eq_of_coeff_rel F_A F_B r s hs hcoeff,
    hrs, div_self hs, one_smul]

/-- When `r = -s`, the first normalized series is the inverse of the scaled second series. -/
theorem conv_power_inv_of_r_eq_neg_s (F_A F_B : PowerSeries ℚ)
    (hA : F_A.constantCoeff = 1) (hB : F_B.constantCoeff = 1) (r s : ℚ) (hs : s ≠ 0)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → coeff n (logDeriv F_A) = r * s ^ (n - 1) * coeff n (logDeriv F_B))
    (hrs : r = -s) : F_A = (PowerSeries.subst (s • X) F_B)⁻¹ := by
  have hS : constantCoeff (R := ℚ) (PowerSeries.subst (s • X) F_B) = 1 := by
    rw [constantCoeff_subst_of_zero (by simp), hB]
  apply eq_of_logDeriv_eq hA (by simp [constantCoeff_inv, hS])
  rw [logDeriv_inv _ hS, logDeriv_scaleTransform F_B hB s,
    logDeriv_eq_of_coeff_rel F_A F_B r s hs hcoeff, hrs, neg_div, div_self hs, neg_one_smul]

/-- When `r / s = p / q`, raising the normalized series to powers `q` and `p` gives equality
after scaling the second series. -/
theorem conv_power_rat_exponent (F_A F_B : PowerSeries ℚ)
    (hA : F_A.constantCoeff = 1) (hB : F_B.constantCoeff = 1) (r s : ℚ) (hs : s ≠ 0)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → coeff n (logDeriv F_A) = r * s ^ (n - 1) * coeff n (logDeriv F_B))
    (p q : ℕ) (hq : q ≠ 0) (hpq : r / s = (p : ℚ) / (q : ℚ)) :
    F_A ^ q = (PowerSeries.subst (s • X) F_B) ^ p := by
  have hS : constantCoeff (R := ℚ) (PowerSeries.subst (s • X) F_B) = 1 := by
    rw [constantCoeff_subst_of_zero (by simp), hB]
  apply eq_of_logDeriv_eq (by simp [hA]) (by simp [hS])
  rw [logDeriv_pow F_A hA, logDeriv_pow _ hS, logDeriv_scaleTransform F_B hB s,
    logDeriv_eq_of_coeff_rel F_A F_B r s hs hcoeff, hpq, smul_smul]
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [← mul_div_assoc, mul_comm (q : ℚ), mul_div_cancel_right₀ _ hq']

end OEISRosetta
