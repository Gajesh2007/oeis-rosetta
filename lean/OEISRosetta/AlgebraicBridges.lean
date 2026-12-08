import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic bridges between OEIS generating functions

We formalize the quartic INVERT and Riccati bridges, Hayes's shifted EGF and its
two-sided reversion, and the divisor-triple binomial transform. We also prove two
convolution cube identities, a log-derivative identity, and Mathar's recurrence.

The generating-function arguments take place in the ring of formal power series
over the rationals. Coefficient uniqueness uses the filtration by powers of `X`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open PowerSeries

namespace OEISRosetta

local notation "X" => (PowerSeries.X : PowerSeries ℚ)
local notation "𝒟" => PowerSeries.derivative ℚ

/-! ## Coefficients and substitution -/

/-- A nonzero constant coefficient certifies a nonzero series. -/
private theorem ne_zero_of_constantCoeff_ne_zero {f : PowerSeries ℚ}
    (hf : f.constantCoeff ≠ 0) : f ≠ 0 :=
  fun h ↦ hf (by simp [h])

/-- Agreement below degree `n` is congruence modulo `X ^ n`. -/
private theorem X_pow_dvd_sub_iff {a b : PowerSeries ℚ} {n : ℕ} :
    X ^ n ∣ a - b ↔ ∀ j < n, coeff j a = coeff j b := by
  simp only [X_pow_dvd_iff, map_sub, sub_eq_zero]

/-- Taking powers preserves agreement below a fixed degree. -/
private theorem coeff_pow_congr_below {a b : PowerSeries ℚ} {n : ℕ}
    (h : ∀ j < n, coeff j a = coeff j b) (d : ℕ) :
    ∀ j < n, coeff j (a ^ d) = coeff j (b ^ d) :=
  X_pow_dvd_sub_iff.mp ((X_pow_dvd_sub_iff.mpr h).trans (sub_dvd_pow_sub_pow a b d))

/-- Multiplying by a series divisible by `X` shifts coefficient agreement up one degree. -/
private theorem coeff_mul_congr_of_constantCoeff_zero {g a b : PowerSeries ℚ} {n : ℕ}
    (hg : g.constantCoeff = 0) (h : ∀ j < n, coeff j a = coeff j b) :
    coeff n (g * a) = coeff n (g * b) := by
  have hd : X ^ (n + 1) ∣ g * a - g * b := by
    rw [pow_succ', ← mul_sub]
    exact mul_dvd_mul (X_dvd_iff.mpr hg) (X_pow_dvd_sub_iff.mpr h)
  exact X_pow_dvd_sub_iff.mp hd n (Nat.lt_succ_self n)

/-- From the square onward, only lower coefficients of a zero-constant series contribute. -/
private theorem coeff_pow_congr_of_constantCoeff_zero {a b : PowerSeries ℚ} {n d : ℕ}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) (hd : 2 ≤ d)
    (h : ∀ j < n, coeff j a = coeff j b) : coeff n (a ^ d) = coeff n (b ^ d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hbk : (b ^ k).constantCoeff = 0 := by
    rw [map_pow, hb, zero_pow (show k ≠ 0 by omega)]
  rw [pow_succ', pow_succ']
  calc
    coeff n (a * a ^ k) = coeff n (a * b ^ k) :=
      coeff_mul_congr_of_constantCoeff_zero ha (coeff_pow_congr_below h k)
    _ = coeff n (b * b ^ k) := by
      rw [mul_comm a, mul_comm b]
      exact coeff_mul_congr_of_constantCoeff_zero hbk h

/-- The `d`th power of a zero-constant series has no terms of degree below `d`. -/
private theorem coeff_pow_eq_zero_of_lt {a : PowerSeries ℚ} {n d : ℕ}
    (ha : a.constantCoeff = 0) (hn : n < d) : coeff n (a ^ d) = 0 :=
  coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hn)
    (le_order_pow_of_constantCoeff_eq_zero d ha))

/-- Substitution at a series with zero constant term preserves the outer constant term. -/
private theorem constantCoeff_subst_of_zero {a : PowerSeries ℚ}
    (ha : a.constantCoeff = 0) (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (PowerSeries.subst a f) = f.constantCoeff := by
  change MvPowerSeries.constantCoeff (PowerSeries.subst a f) = f.constantCoeff
  rw [PowerSeries.constantCoeff_subst (HasSubst.of_constantCoeff_zero' ha), finsum_eq_single _ 0]
  · simp
  · intro d hd
    have ha' : MvPowerSeries.constantCoeff a = 0 := ha
    simp [ha', hd]

/-- In positive degree, the substituted exponential has linear term `a` and a finite tail. -/
private theorem coeff_subst_exp {a : PowerSeries ℚ} {n : ℕ}
    (ha : a.constantCoeff = 0) (hn : 1 ≤ n) :
    coeff n (PowerSeries.subst a (PowerSeries.exp ℚ)) =
      coeff n a + ∑ d ∈ Icc 2 n, (1 / (d.factorial : ℚ)) * coeff n (a ^ d) := by
  have hsupport : (fun d : ℕ ↦ coeff d (PowerSeries.exp ℚ) • coeff n (a ^ d)).support ⊆
      ↑(range (n + 1)) := by
    intro d hd
    simp only [Finset.mem_coe, mem_range]
    by_contra! hnd
    exact hd (show coeff d (PowerSeries.exp ℚ) • coeff n (a ^ d) = 0 by
      rw [coeff_pow_eq_zero_of_lt ha (by omega), smul_zero])
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    finsum_eq_sum_of_support_subset _ hsupport,
    ← sum_range_add_sum_Ico _ (show 2 ≤ n + 1 by omega)]
  rw [sum_range_succ, sum_range_one]
  simp [coeff_one, show n ≠ 0 by omega, Ico_add_one_right_eq_Icc, smul_eq_mul]

/-- The exponential difference in degree `n` retains just the difference of degree `n`. -/
private theorem coeff_subst_exp_sub {a b : PowerSeries ℚ} {n : ℕ}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0)
    (h : ∀ j < n, coeff j a = coeff j b) :
    coeff n (PowerSeries.subst a (PowerSeries.exp ℚ)) -
      coeff n (PowerSeries.subst b (PowerSeries.exp ℚ)) = coeff n a - coeff n b := by
  rcases n with _ | n
  · simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_subst_of_zero ha,
      constantCoeff_subst_of_zero hb, ha, hb, sub_self]
  · rw [coeff_subst_exp ha (Nat.succ_pos n), coeff_subst_exp hb (Nat.succ_pos n)]
    have htail : ∑ d ∈ Icc 2 (n + 1), (1 / (d.factorial : ℚ)) * coeff (n + 1) (a ^ d) =
        ∑ d ∈ Icc 2 (n + 1), (1 / (d.factorial : ℚ)) * coeff (n + 1) (b ^ d) := by
      refine sum_congr rfl fun d hd ↦ ?_
      rw [coeff_pow_congr_of_constantCoeff_zero ha hb (mem_Icc.mp hd).1 h]
    rw [htail, add_sub_add_right_eq_sub]

/-- A natural scalar can be moved outside coefficient extraction. -/
private theorem coeff_ofNat_mul (n k : ℕ) [k.AtLeastTwo] (f : PowerSeries ℚ) :
    coeff n (ofNat(k) * f) = ofNat(k) * coeff n f := by
  rw [← Nat.ofNat_nsmul_eq_mul, map_nsmul, Nat.ofNat_nsmul_eq_mul]

/-- Natural scalars commute with formal differentiation. -/
private theorem derivative_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : PowerSeries ℚ) :
    𝒟 (ofNat(k) * f) = ofNat(k) * 𝒟 f := by
  rw [← Nat.ofNat_nsmul_eq_mul, map_nsmul, Nat.ofNat_nsmul_eq_mul]

/-- Differentiation of a square in the rational power-series ring. -/
private theorem derivative_sq (f : PowerSeries ℚ) : 𝒟 (f ^ 2) = 2 * f * 𝒟 f := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using derivative_pow ℚ f 2

/-- Multiplication by two agrees with rational scalar multiplication by two. -/
private theorem two_mul_eq_smul (f : PowerSeries ℚ) : 2 * f = (2 : ℚ) • f := by
  rw [two_mul, two_smul]

/-- Multiplying the derivative by `X` multiplies the degree-`n` coefficient by `n`. -/
private theorem coeff_X_mul_derivative (n : ℕ) (f : PowerSeries ℚ) :
    coeff n (X * 𝒟 f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-! ## The quartic INVERT bridge -/

/-- The INVERT relation transforms the A045743 quartic into the A236339 equation. -/
theorem a045743_a236339_quartic_iff (C F : PowerSeries ℚ) (hCF : (1 - C) * F = 1) :
    X * F ^ 4 = (1 - F) * (1 - 3 * F + F ^ 2) ↔ C = X + 2 * C ^ 2 - C ^ 4 := by
  let B := 1 - C
  change B * F = 1 at hCF
  have hB : B ≠ 0 := by
    intro h
    simp [h] at hCF
  have hclear :
      B ^ 4 * (X * F ^ 4 - (1 - F) * (1 - 3 * F + F ^ 2)) =
        X - C + 2 * C ^ 2 - C ^ 4 := by
    calc
      _ = X * (B * F) ^ 4 -
          B * (B - B * F) * (B ^ 2 - 3 * B * (B * F) + (B * F) ^ 2) := by ring
      _ = _ := by
        rw [hCF]
        dsimp only [B]
        ring
  calc
    _ ↔ B ^ 4 * (X * F ^ 4 - (1 - F) * (1 - 3 * F + F ^ 2)) = 0 := by
      simp only [mul_eq_zero, pow_ne_zero _ hB, false_or, sub_eq_zero]
    _ ↔ _ := by
      rw [hclear]
      constructor <;> intro h <;> linear_combination -h

/-- The zero-constant A236339 equation determines every coefficient uniquely. -/
theorem a236339_eq_unique {C₁ C₂ : PowerSeries ℚ}
    (h0₁ : C₁.constantCoeff = 0) (h0₂ : C₂.constantCoeff = 0)
    (h₁ : C₁ = X + 2 * C₁ ^ 2 - C₁ ^ 4) (h₂ : C₂ = X + 2 * C₂ ^ 2 - C₂ ^ 4) :
    C₁ = C₂ := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsq := coeff_pow_congr_of_constantCoeff_zero h0₁ h0₂ (by decide : 2 ≤ 2) ih
    have hfour := coeff_pow_congr_of_constantCoeff_zero h0₁ h0₂ (by decide : 2 ≤ 4) ih
    calc
      coeff n C₁ = coeff n (X + 2 * C₁ ^ 2 - C₁ ^ 4) := congrArg (coeff n) h₁
      _ = coeff n (X + 2 * C₂ ^ 2 - C₂ ^ 4) := by
        simp only [map_add, map_sub, coeff_ofNat_mul, hsq, hfour]
      _ = coeff n C₂ := (congrArg (coeff n) h₂).symm

/-- The A045743 quartic has at most one solution with constant term one. -/
theorem a045743_eq_unique {F₁ F₂ : PowerSeries ℚ}
    (h1₁ : F₁.constantCoeff = 1) (h1₂ : F₂.constantCoeff = 1)
    (h₁ : X * F₁ ^ 4 = (1 - F₁) * (1 - 3 * F₁ + F₁ ^ 2))
    (h₂ : X * F₂ ^ 4 = (1 - F₂) * (1 - 3 * F₂ + F₂ ^ 2)) : F₁ = F₂ := by
  have hinv {F : PowerSeries ℚ} (h : F.constantCoeff = 1) :
      (1 - (1 - F⁻¹)) * F = 1 := by
    rw [sub_sub_cancel, PowerSeries.inv_mul_cancel F (by simp [h])]
  have hzero {F : PowerSeries ℚ} (h : F.constantCoeff = 1) :
      (1 - F⁻¹).constantCoeff = 0 := by
    simp [PowerSeries.constantCoeff_inv, h]
  have hC := a236339_eq_unique (hzero h1₁) (hzero h1₂)
    ((a045743_a236339_quartic_iff _ _ (hinv h1₁)).mp h₁)
    ((a045743_a236339_quartic_iff _ _ (hinv h1₂)).mp h₂)
  have hne : (1 - (1 - F₁⁻¹)) ≠ 0 :=
    ne_zero_of_constantCoeff_ne_zero (by simp [PowerSeries.constantCoeff_inv, h1₁])
  apply mul_left_cancel₀ hne
  rw [hinv h1₁, hC, hinv h1₂]

/-! ## The Riccati bridge -/

/-- Substitution of `2X` has a left inverse given by substitution of `X/2`. -/
private theorem subst_two_X_injective :
    Function.Injective (fun f : PowerSeries ℚ ↦ PowerSeries.subst (2 * X) f) := by
  let a : PowerSeries ℚ := (1 / 2 : ℚ) • X
  have ha : HasSubst a := HasSubst.smul_X' _
  have hb : HasSubst (2 * X) := HasSubst.of_constantCoeff_zero' (by simp)
  refine Function.LeftInverse.injective
    (g := fun f : PowerSeries ℚ ↦ PowerSeries.subst a f) fun f ↦ ?_
  have hX : (PowerSeries.subst a (2 * X) : PowerSeries ℚ) = X := by
    rw [← coe_substAlgHom ha, map_mul, map_ofNat, substAlgHom_X, two_mul_eq_smul]
    norm_num [a, smul_smul]
  change PowerSeries.subst a (PowerSeries.subst (2 * X) f) = f
  rw [subst_comp_subst_apply hb ha, hX, ← map_algebraMap_eq_subst_X]
  simp

/-- Rescaling the argument of A005412 by two rescales its Riccati equation. -/
theorem a005412_riccati_scale_iff (F1 : PowerSeries ℚ) :
    2 * X ^ 2 * 𝒟 F1 + (2 * X - 1) * F1 + X * F1 ^ 2 + 1 = 0 ↔
      let H : PowerSeries ℚ := PowerSeries.subst (2 * X) F1
      4 * X ^ 2 * 𝒟 H + (4 * X - 1) * H + 2 * X * H ^ 2 + 1 = 0 := by
  have hX : HasSubst (2 * X) := HasSubst.of_constantCoeff_zero' (by simp)
  let S : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hX
  have hcoe : ⇑S = PowerSeries.subst (2 * X) := coe_substAlgHom hX
  have hS : Function.Injective S := hcoe ▸ subst_two_X_injective
  have hderiv : 𝒟 (S F1) = S (𝒟 F1) * 2 := by
    rw [hcoe, derivative_subst ℚ hX, derivative_ofNat_mul, derivative_X, mul_one]
  dsimp only
  rw [← hcoe, ← hS.eq_iff, map_zero]
  simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, map_one,
    show S X = 2 * X from substAlgHom_X hX, hderiv]
  ring_nf

/-- The fractional-linear change from the rescaled A005412 series yields the A274844 equation. -/
theorem a005412_a274844_riccati_iff (H F2 : PowerSeries ℚ)
    (hHF : H * (1 + 2 * X * F2) = F2) :
    4 * X ^ 2 * 𝒟 H + (4 * X - 1) * H + 2 * X * H ^ 2 + 1 = 0 ↔
      4 * X ^ 2 * (𝒟 F2 + F2 ^ 2) + (8 * X - 1) * F2 + 1 = 0 := by
  let B := 1 + 2 * X * F2
  change H * B = F2 at hHF
  have hB : B ≠ 0 := ne_zero_of_constantCoeff_ne_zero (by simp [B])
  have hd : H * (2 * F2 + 2 * X * 𝒟 F2) + B * 𝒟 H = 𝒟 F2 := by
    have h := congrArg 𝒟 hHF
    simp only [Derivation.leibniz, smul_eq_mul] at h
    have hdB : 𝒟 B = 2 * F2 + 2 * X * 𝒟 F2 := by
      dsimp only [B]
      rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, derivative_ofNat_mul, derivative_X, mul_one]
      ring
    rwa [hdB] at h
  have hderiv : 𝒟 H * B ^ 2 = 𝒟 F2 - 2 * F2 ^ 2 := by
    dsimp [B] at hd hHF ⊢
    linear_combination (1 + 2 * X * F2) * hd - (2 * F2 + 2 * X * 𝒟 F2) * hHF
  have hclear :
      (4 * X ^ 2 * 𝒟 H + (4 * X - 1) * H + 2 * X * H ^ 2 + 1) * B ^ 2 =
        4 * X ^ 2 * (𝒟 F2 + F2 ^ 2) + (8 * X - 1) * F2 + 1 := by
    dsimp [B] at hderiv hHF ⊢
    linear_combination 4 * X ^ 2 * hderiv + (4 * X - 1) * (1 + 2 * X * F2) * hHF +
      2 * X * (H * (1 + 2 * X * F2) + F2) * hHF
  rw [← hclear, mul_eq_zero]
  simp [pow_ne_zero _ hB]

/-- Theorem 5.4 combines rescaling and the fractional-linear change of series. -/
theorem a005412_a274844_bridge_iff (F1 F2 : PowerSeries ℚ)
    (hF : PowerSeries.subst (2 * X) F1 * (1 + 2 * X * F2) = F2) :
    2 * X ^ 2 * 𝒟 F1 + (2 * X - 1) * F1 + X * F1 ^ 2 + 1 = 0 ↔
      4 * X ^ 2 * (𝒟 F2 + F2 ^ 2) + (8 * X - 1) * F2 + 1 = 0 :=
  (a005412_riccati_scale_iff F1).trans (a005412_a274844_riccati_iff _ F2 hF)

/-- A274844's Riccati equation determines the coefficients of its normalized solution. -/
theorem a274844_riccati_unique {F₂₁ F₂₂ : PowerSeries ℚ}
    (h1₁ : F₂₁.constantCoeff = 1) (h1₂ : F₂₂.constantCoeff = 1)
    (h₁ : 4 * X ^ 2 * (𝒟 F₂₁ + F₂₁ ^ 2) + (8 * X - 1) * F₂₁ + 1 = 0)
    (h₂ : 4 * X ^ 2 * (𝒟 F₂₂ + F₂₂ ^ 2) + (8 * X - 1) * F₂₂ + 1 = 0) :
    F₂₁ = F₂₂ := by
  have step {F : PowerSeries ℚ}
      (h : 4 * X ^ 2 * (𝒟 F + F ^ 2) + (8 * X - 1) * F + 1 = 0) :
      F = 4 * (X ^ 2 * (𝒟 F + F ^ 2)) + 8 * (X * F) + 1 := by
    linear_combination -h
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e₁ := congrArg (coeff n) (step h₁)
    have e₂ := congrArg (coeff n) (step h₂)
    rcases n with _ | _ | m
    · simp [coeff_zero_eq_constantCoeff_apply, h1₁, h1₂]
    · simp only [map_add, coeff_ofNat_mul, coeff_X_pow_mul', coeff_succ_X_mul,
        show ¬ 2 ≤ 1 by decide, if_false] at e₁ e₂
      rw [e₁, e₂, ih 0 (by decide)]
    · simp only [map_add, coeff_ofNat_mul, coeff_X_pow_mul (n := 2) (d := m), coeff_succ_X_mul,
        coeff_derivative] at e₁ e₂
      rw [e₁, e₂, ih (m + 1) (by omega), coeff_pow_congr_below ih 2 m (by omega)]

/-! ## Hayes's shifted EGF and reversion -/

/-- The Schröder operator is injective on zero-constant series. -/
theorem schroder_op_injective {f₁ f₂ : PowerSeries ℚ}
    (h0₁ : f₁.constantCoeff = 0) (h0₂ : f₂.constantCoeff = 0)
    (heq : 2 * f₁ - (PowerSeries.subst f₁ (PowerSeries.exp ℚ) - 1) =
      2 * f₂ - (PowerSeries.subst f₂ (PowerSeries.exp ℚ) - 1)) : f₁ = f₂ := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := congrArg (coeff n) heq
    simp only [map_sub, coeff_ofNat_mul] at h
    linear_combination h + coeff_subst_exp_sub h0₁ h0₂ ih

/-- There is at most one zero-constant inverse of the Schröder operator at `X`. -/
theorem schroder_W_unique {W₁ W₂ : PowerSeries ℚ}
    (h0₁ : W₁.constantCoeff = 0) (h0₂ : W₂.constantCoeff = 0)
    (h₁ : 2 * W₁ - (PowerSeries.subst W₁ (PowerSeries.exp ℚ) - 1) = X)
    (h₂ : 2 * W₂ - (PowerSeries.subst W₂ (PowerSeries.exp ℚ) - 1) = X) : W₁ = W₂ :=
  schroder_op_injective h0₁ h0₂ (h₁.trans h₂.symm)

/-- The implicit equation `f = G * (exp(f) - 2)` has at most one zero-constant solution. -/
theorem lagrange_exp_sub_two_unique {G f₁ f₂ : PowerSeries ℚ}
    (hG0 : G.constantCoeff = 0) (h0₁ : f₁.constantCoeff = 0) (h0₂ : f₂.constantCoeff = 0)
    (h₁ : f₁ = G * (PowerSeries.subst f₁ (PowerSeries.exp ℚ) - 2))
    (h₂ : f₂ = G * (PowerSeries.subst f₂ (PowerSeries.exp ℚ) - 2)) : f₁ = f₂ := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have htail : ∀ j < n, coeff j (PowerSeries.subst f₁ (PowerSeries.exp ℚ) - 2) =
        coeff j (PowerSeries.subst f₂ (PowerSeries.exp ℚ) - 2) := by
      intro j hj
      have h := coeff_subst_exp_sub h0₁ h0₂ (fun k hk ↦ ih k (hk.trans hj))
      simp only [map_sub]
      rw [ih j hj, sub_self, sub_eq_zero] at h
      rw [h]
    exact (congrArg (coeff n) h₁).trans
      ((coeff_mul_congr_of_constantCoeff_zero hG0 htail).trans (congrArg (coeff n) h₂).symm)

/-- Substituting into the Schröder equation replaces its right-hand side by the argument. -/
private theorem subst_schroder_eq {a W : PowerSeries ℚ}
    (ha : a.constantCoeff = 0) (hW0 : W.constantCoeff = 0)
    (hW : 2 * W - (PowerSeries.subst W (PowerSeries.exp ℚ) - 1) = X) :
    let V : PowerSeries ℚ := PowerSeries.subst a W
    2 * V - (PowerSeries.subst V (PowerSeries.exp ℚ) - 1) = a := by
  have ha' := HasSubst.of_constantCoeff_zero' ha
  have hW' := HasSubst.of_constantCoeff_zero' hW0
  have h := congrArg (substAlgHom ha' : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ) hW
  simpa only [map_sub, map_mul, map_ofNat, map_one, substAlgHom_X, coe_substAlgHom,
    subst_comp_subst_apply hW' ha'] using h

/-- The derivative of the half-square is the ordinary product from the chain rule. -/
private theorem derivative_half_sq (V : PowerSeries ℚ) :
    𝒟 ((1 / 2 : ℚ) • V ^ 2) = V * 𝒟 V := by
  rw [Derivation.map_smul, derivative_sq, two_mul_eq_smul V, smul_mul_assoc, smul_smul]
  norm_num

/-- The leaf-parity EGF has zero constant term. -/
theorem a090347_constantCoeff_eq_zero (y E : PowerSeries ℚ) (hy0 : y.constantCoeff = 0)
    (hE : E = PowerSeries.subst y (PowerSeries.exp ℚ) - 2 * y - 1) : E.constantCoeff = 0 := by
  rw [hE]
  simp only [map_sub, map_mul, map_ofNat, map_one, constantCoeff_subst_of_zero hy0,
    constantCoeff_exp, hy0, mul_zero, sub_zero, sub_self]

section Hayes

variable (W : PowerSeries ℚ) (hW0 : W.constantCoeff = 0)
  (hW : 2 * W - (PowerSeries.subst W (PowerSeries.exp ℚ) - 1) = X)

include hW0 hW

/-- Clearing the exponential denominator gives Hayes's shifted EGF identity. -/
theorem hayes_shifted_egf_exp_eq :
    let W2 : PowerSeries ℚ := PowerSeries.subst (2 * X) W
    let U : PowerSeries ℚ := (1 / 2 : ℚ) • W2 ^ 2
    let F : PowerSeries ℚ := 𝒟 U
    F * (2 - PowerSeries.subst W2 (PowerSeries.exp ℚ)) = 2 * W2 := by
  intro W2 U F
  have hX0 : (2 * X).constantCoeff = 0 := by simp
  have hW20 : W2.constantCoeff = 0 := constantCoeff_subst_eq_zero hX0 W hW0
  have hscaled : 2 * W2 - (PowerSeries.subst W2 (PowerSeries.exp ℚ) - 1) = 2 * X :=
    subst_schroder_eq hX0 hW0 hW
  have hd := congrArg 𝒟 hscaled
  simp only [map_sub, derivative_ofNat_mul, Derivation.map_one_eq_zero, sub_zero,
    derivative_subst ℚ (HasSubst.of_constantCoeff_zero' hW20), derivative_exp,
    derivative_X, mul_one] at hd
  have hF : F = W2 * 𝒟 W2 := derivative_half_sq W2
  rw [hF]
  linear_combination W2 * hd

/-- The scaled Schröder equation rewrites Hayes's exponential denominator algebraically. -/
theorem hayes_shifted_egf_alg_eq :
    let W2 : PowerSeries ℚ := PowerSeries.subst (2 * X) W
    let U : PowerSeries ℚ := (1 / 2 : ℚ) • W2 ^ 2
    let F : PowerSeries ℚ := 𝒟 U
    F * (1 + 2 * X - 2 * W2) = 2 * W2 := by
  intro W2 U F
  have hscaled : 2 * W2 - (PowerSeries.subst W2 (PowerSeries.exp ℚ) - 1) = 2 * X :=
    subst_schroder_eq (by simp : (2 * X).constantCoeff = 0) hW0 hW
  have hden : 1 + 2 * X - 2 * W2 = 2 - PowerSeries.subst W2 (PowerSeries.exp ℚ) := by
    linear_combination -hscaled
  rw [hden]
  exact hayes_shifted_egf_exp_eq W hW0 hW

variable (y E : PowerSeries ℚ) (hy0 : y.constantCoeff = 0)
  (hy : y = X * (PowerSeries.subst y (PowerSeries.exp ℚ) - 2))
  (hE : E = PowerSeries.subst y (PowerSeries.exp ℚ) - 2 * y - 1)

include hy0 hE

/-- The auxiliary tree series is the Schröder series evaluated at the negated EGF. -/
theorem a090347_y_eq_subst_neg_E_W : y = PowerSeries.subst (-E) W := by
  have hE0 := a090347_constantCoeff_eq_zero y E hy0 hE
  have hneg : (-E).constantCoeff = 0 := by simp [hE0]
  apply schroder_op_injective hy0 (constantCoeff_subst_eq_zero hneg W hW0)
  rw [show 2 * (PowerSeries.subst (-E) W : PowerSeries ℚ) -
      (PowerSeries.subst (PowerSeries.subst (-E) W) (PowerSeries.exp ℚ) - 1) = -E
    from subst_schroder_eq hneg hW0 hW]
  linear_combination hE

include hy

/-- Substituting minus half of Hayes's shifted EGF into the leaf-parity EGF gives `-2X`. -/
theorem hayes_a090347_reversion_left :
    let W2 : PowerSeries ℚ := PowerSeries.subst (2 * X) W
    let F : PowerSeries ℚ := 𝒟 ((1 / 2 : ℚ) • W2 ^ 2)
    PowerSeries.subst (-(1 / 2 : ℚ) • F) E = -(2 : ℚ) • X := by
  intro W2 F
  let G : PowerSeries ℚ := -(1 / 2 : ℚ) • F
  change PowerSeries.subst G E = _
  have hX0 : (2 * X).constantCoeff = 0 := by simp
  have hW20 : W2.constantCoeff = 0 := constantCoeff_subst_eq_zero hX0 W hW0
  have hG0 : G.constantCoeff = 0 := by
    change (-(1 / 2 : ℚ) • 𝒟 ((1 / 2 : ℚ) • W2 ^ 2)).constantCoeff = 0
    rw [derivative_half_sq]
    simp [hW20]
  have hG := HasSubst.of_constantCoeff_zero' hG0
  have hy' := HasSubst.of_constantCoeff_zero' hy0
  have hW2 : W2 = G * (PowerSeries.subst W2 (PowerSeries.exp ℚ) - 2) := by
    have h : F * (2 - PowerSeries.subst W2 (PowerSeries.exp ℚ)) = 2 * W2 :=
      hayes_shifted_egf_exp_eq W hW0 hW
    calc
      W2 = (1 / 2 : ℚ) • (2 * W2) := by
        rw [two_mul_eq_smul, smul_smul]
        norm_num
      _ = _ := by
        dsimp only [G]
        rw [← h, smul_mul_assoc, neg_smul, ← smul_neg, ← mul_neg, neg_sub]
  let Y : PowerSeries ℚ := PowerSeries.subst G y
  have hY : Y = G * (PowerSeries.subst Y (PowerSeries.exp ℚ) - 2) := by
    have h := congrArg (substAlgHom hG : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ) hy
    simpa only [map_mul, map_sub, map_ofNat, substAlgHom_X, coe_substAlgHom,
      subst_comp_subst_apply hy' hG] using h
  have hYW : Y = W2 :=
    lagrange_exp_sub_two_unique hG0 (constantCoeff_subst_eq_zero hG0 y hy0) hW20 hY hW2
  calc
    PowerSeries.subst G E = PowerSeries.subst Y (PowerSeries.exp ℚ) - 2 * Y - 1 := by
      have h := congrArg (substAlgHom hG : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ) hE
      simpa only [map_sub, map_mul, map_ofNat, map_one, coe_substAlgHom,
        subst_comp_subst_apply hy' hG] using h
    _ = -(2 : ℚ) • X := by
      rw [hYW, neg_smul, ← two_mul_eq_smul]
      have hscaled :
          2 * W2 - (PowerSeries.subst W2 (PowerSeries.exp ℚ) - 1) = 2 * X :=
        subst_schroder_eq hX0 hW0 hW
      linear_combination -hscaled

/-- Substituting minus half of the leaf-parity EGF into Hayes's shifted EGF gives `-2X`. -/
theorem hayes_a090347_reversion_right :
    let W2 : PowerSeries ℚ := PowerSeries.subst (2 * X) W
    let F : PowerSeries ℚ := 𝒟 ((1 / 2 : ℚ) • W2 ^ 2)
    PowerSeries.subst (-(1 / 2 : ℚ) • E) F = -(2 : ℚ) • X := by
  intro W2 F
  let a : PowerSeries ℚ := -(1 / 2 : ℚ) • E
  change PowerSeries.subst a F = _
  have hE0 := a090347_constantCoeff_eq_zero y E hy0 hE
  have ha0 : a.constantCoeff = 0 := by simp [a, hE0]
  have hX0 : (2 * X).constantCoeff = 0 := by simp
  have ha := HasSubst.of_constantCoeff_zero' ha0
  have hX := HasSubst.of_constantCoeff_zero' hX0
  have hW2 := HasSubst.of_constantCoeff_zero'
    (show W2.constantCoeff = 0 from constantCoeff_subst_eq_zero hX0 W hW0)
  have harg : (PowerSeries.subst a (2 * X) : PowerSeries ℚ) = -E := by
    rw [← coe_substAlgHom ha, map_mul, map_ofNat, substAlgHom_X, two_mul_eq_smul]
    change (2 : ℚ) • (-(1 / 2 : ℚ) • E) = -E
    rw [smul_smul]
    norm_num
  have hsubst : (PowerSeries.subst a W2 : PowerSeries ℚ) = y := by
    change PowerSeries.subst a (PowerSeries.subst (2 * X) W) = y
    rw [subst_comp_subst_apply hX ha, harg]
    exact (a090347_y_eq_subst_neg_E_W W hW0 hW y E hy0 hE).symm
  have h : F * (2 - PowerSeries.subst W2 (PowerSeries.exp ℚ)) = 2 * W2 :=
    hayes_shifted_egf_exp_eq W hW0 hW
  have hden : (2 - PowerSeries.subst y (PowerSeries.exp ℚ) : PowerSeries ℚ) ≠ 0 :=
    ne_zero_of_constantCoeff_ne_zero (by
      rw [map_sub, map_ofNat, constantCoeff_subst_of_zero hy0, constantCoeff_exp]
      norm_num)
  apply mul_right_cancel₀ hden
  calc
    _ = 2 * y := by
      have hs := congrArg (substAlgHom ha : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ) h
      simpa only [map_mul, map_sub, map_ofNat, coe_substAlgHom,
        subst_comp_subst_apply hW2 ha, hsubst] using hs
    _ = 2 * (X * (PowerSeries.subst y (PowerSeries.exp ℚ) - 2)) := congrArg (2 * ·) hy
    _ = _ := by
      rw [neg_smul, ← two_mul_eq_smul]
      ring

/-- The leaf-parity EGF evaluated at `-2 * H` equals `-2 * X` for normalized Hayes EGF `H`. -/
theorem hayes_normalized_reversion_scaled :
    let W2 : PowerSeries ℚ := PowerSeries.subst (2 * X) W
    let F : PowerSeries ℚ := 𝒟 ((1 / 2 : ℚ) • W2 ^ 2)
    let H : PowerSeries ℚ := (1 / 4 : ℚ) • F
    PowerSeries.subst (-2 * H) E = -2 * X := by
  intro W2 F H
  have harg : -2 * H = -(1 / 2 : ℚ) • F := by
    change -2 * ((1 / 4 : ℚ) • F) = _
    rw [neg_mul, two_mul_eq_smul, ← neg_smul, smul_smul]
    norm_num
  rw [harg, neg_mul, two_mul_eq_smul, ← neg_smul]
  exact hayes_a090347_reversion_left W hW0 hW y E hy0 hy hE

/-- The normalized leaf-parity EGF is a left compositional inverse of the normalized Hayes EGF. -/
theorem hayes_normalized_reversion_left :
    let W2 : PowerSeries ℚ := PowerSeries.subst (2 * X) W
    let F : PowerSeries ℚ := 𝒟 ((1 / 2 : ℚ) • W2 ^ 2)
    let H : PowerSeries ℚ := (1 / 4 : ℚ) • F
    (-(1 / 2 : ℚ) • PowerSeries.subst (-(2 : ℚ) • H) E = X) := by
  intro W2 F H
  have hscaled : PowerSeries.subst (-2 * H) E = -2 * X :=
    hayes_normalized_reversion_scaled W hW0 hW y E hy0 hy hE
  have h : PowerSeries.subst (-(2 : ℚ) • H) E = -(2 : ℚ) • X := by
    simpa only [neg_mul, two_mul_eq_smul, neg_smul] using hscaled
  rw [h, smul_smul]
  norm_num

/-- The normalized leaf-parity EGF is a right compositional inverse of the normalized Hayes EGF. -/
theorem hayes_normalized_reversion_right :
    let W2 : PowerSeries ℚ := PowerSeries.subst (2 * X) W
    let F : PowerSeries ℚ := 𝒟 ((1 / 2 : ℚ) • W2 ^ 2)
    let H : PowerSeries ℚ := (1 / 4 : ℚ) • F
    PowerSeries.subst (-(1 / 2 : ℚ) • PowerSeries.subst (-(2 : ℚ) • X) E) H = X := by
  intro W2 F H
  let a : PowerSeries ℚ := -(1 / 2 : ℚ) • E
  let b : PowerSeries ℚ := -(2 : ℚ) • X
  let c : PowerSeries ℚ := -(1 / 2 : ℚ) • PowerSeries.subst b E
  have hE0 := a090347_constantCoeff_eq_zero y E hy0 hE
  have ha : HasSubst a := HasSubst.of_constantCoeff_zero' (by simp [a, hE0])
  have hb : HasSubst b := HasSubst.smul_X' _
  have harg : PowerSeries.subst b a = c := subst_smul hb _ E
  have hc : HasSubst c := by
    have h := ha.comp hb
    rwa [coe_substAlgHom, harg] at h
  have h : PowerSeries.subst a F = b :=
    hayes_a090347_reversion_right W hW0 hW y E hy0 hy hE
  have hs := congrArg (PowerSeries.subst b (R := ℚ)) h
  change PowerSeries.subst b (PowerSeries.subst a F) = PowerSeries.subst b b at hs
  rw [subst_comp_subst_apply ha hb, harg] at hs
  have hscale : PowerSeries.subst b b = (4 : ℚ) • X := by
    change PowerSeries.subst b (-(2 : ℚ) • X) = _
    rw [subst_smul hb, subst_X hb]
    change -(2 : ℚ) • (-(2 : ℚ) • X) = _
    rw [smul_smul]
    norm_num
  rw [hscale] at hs
  change PowerSeries.subst c ((1 / 4 : ℚ) • F) = X
  rw [subst_smul hc, hs, smul_smul]
  norm_num

end Hayes

/-! ## The divisor-triple binomial transform -/

/-- The ternary divisor function A007425 counts ordered positive factorizations of `m`. -/
def d3 (m : ℕ) : ℕ :=
  ((Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter
    (fun t ↦ t.1 * t.2.1 * t.2.2 = m)).card

/-- A159297 in its binomial sum over ordered triples of positive integers. -/
def A159297 (n : ℕ) : ℕ :=
  ∑ t ∈ (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter (fun t ↦ t.1 * t.2.1 * t.2.2 ≤ n),
    Nat.choose (n - 1) (t.1 * t.2.1 * t.2.2 - 1)

/-- Grouping the triples by their product gives the binomial transform of `d3`. -/
theorem a159297_eq_binomial_transform_d3 (n : ℕ) :
    A159297 n = ∑ m ∈ Icc 1 n, Nat.choose (n - 1) (m - 1) * d3 m := by
  let p (t : ℕ × ℕ × ℕ) := t.1 * t.2.1 * t.2.2
  let T := (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter (fun t ↦ p t ≤ n)
  have hp (t : ℕ × ℕ × ℕ) (ht : t ∈ T) : p t ∈ Icc 1 n := by
    simp only [T, mem_filter, mem_product, mem_Icc] at ht
    rcases ht with ⟨⟨⟨ha, _⟩, ⟨hb, _⟩, ⟨hc, _⟩⟩, hprod⟩
    exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos ha hb) hc, hprod⟩
  have hfiber (m : ℕ) (hm : m ∈ Icc 1 n) :
      T.filter (fun t ↦ p t = m) = (Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter
        (fun t ↦ p t = m) := by
    ext ⟨a, b, c⟩
    simp only [T, p, mem_filter, mem_product, mem_Icc] at hm ⊢
    constructor
    · rintro ⟨⟨⟨⟨ha, _⟩, ⟨hb, _⟩, ⟨hc, _⟩⟩, _⟩, rfl⟩
      have hab : 0 < a * b := Nat.mul_pos ha hb
      have hproduct := Nat.le_mul_of_pos_right (a * b) hc
      exact ⟨⟨⟨ha, (Nat.le_mul_of_pos_right a hb).trans hproduct⟩,
        ⟨hb, (Nat.le_mul_of_pos_left b ha).trans hproduct⟩,
        ⟨hc, Nat.le_mul_of_pos_left c hab⟩⟩, rfl⟩
    · rintro ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩⟩, hprod⟩
      exact ⟨⟨⟨⟨ha, ha'.trans hm.2⟩, ⟨hb, hb'.trans hm.2⟩, ⟨hc, hc'.trans hm.2⟩⟩,
          hprod.le.trans hm.2⟩,
        hprod⟩
  change ∑ t ∈ T, (n - 1).choose (p t - 1) = _
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ t ∈ T with p t = m, (n - 1).choose (p t - 1) :=
      (sum_fiberwise_of_maps_to hp _).symm
    _ = _ := by
      refine sum_congr rfl fun m hm ↦ ?_
      calc
        _ = ∑ t ∈ T with p t = m, (n - 1).choose (m - 1) := by
          refine sum_congr rfl fun t ht ↦ ?_
          rw [(mem_filter.mp ht).2]
        _ = _ := by
          rw [sum_const, nsmul_eq_mul', hfiber m hm]
          rfl

/-! ## Convolution cubes -/

/-- The factorization underlying the A032091–A054549 convolution cube. -/
private theorem denominator_cube {R : Type*} [CommRing R] (x : R) :
    ((1 - x) ^ 5 * (1 + x) ^ 2) ^ 3 = (1 - x) ^ 9 * (1 - x ^ 2) ^ 6 := by
  ring

/-- The denominator identity for the A032091–A054549 convolution cube. -/
theorem a032091_a054549_poly_cube :
    (((1 - Polynomial.X) ^ 5 * (1 + Polynomial.X) ^ 2 : Polynomial ℚ)) ^ 3 =
      (1 - Polynomial.X) ^ 9 * (1 - Polynomial.X ^ 2) ^ 6 :=
  denominator_cube (Polynomial.X : Polynomial ℚ)

/-- The A054549 generating function is the cube of the A032091 generating function. -/
theorem a032091_a054549_gf_cube (F1 F2 : PowerSeries ℚ)
    (h₁ : F1 * ((1 - X) ^ 5 * (1 + X) ^ 2) = 1)
    (h₂ : F2 * ((1 - X) ^ 9 * (1 - X ^ 2) ^ 6) = 1) : F2 = F1 ^ 3 := by
  have hne : ((1 - X) ^ 9 * (1 - X ^ 2) ^ 6) ≠ 0 :=
    ne_zero_of_constantCoeff_ne_zero (by simp)
  apply mul_right_cancel₀ hne
  rw [h₂, ← denominator_cube X, ← mul_pow, h₁, one_pow]

/-- The numerator identity underlying the A126899–A296515 convolution cube. -/
private theorem numerator_cube {R : Type*} [CommRing R] (x : R) :
    (x ^ 2 * (1 - x) ^ 2 + 3 * x ^ 3) ^ 3 = x ^ 6 * (1 + x + x ^ 2) ^ 3 := by
  ring

/-- The numerator and denominator identities for the A126899–A296515 cube. -/
theorem a126899_a296515_poly_cube :
    ((Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 + 3 * Polynomial.X ^ 3 : Polynomial ℚ)) ^ 3 =
      Polynomial.X ^ 6 * (1 + Polynomial.X + Polynomial.X ^ 2) ^ 3 ∧
      ((1 - Polynomial.X) ^ 2 : Polynomial ℚ) ^ 3 = (1 - Polynomial.X) ^ 6 :=
  ⟨numerator_cube (Polynomial.X : Polynomial ℚ), (pow_mul _ 2 3).symm⟩

/-- Cubing the A296515 generating function produces A126899 with a shift of six degrees. -/
theorem a126899_a296515_gf_cube (F1 F2 : PowerSeries ℚ)
    (h₁ : F1 * (1 - X) ^ 6 = (1 + X + X ^ 2) ^ 3)
    (h₂ : F2 * (1 - X) ^ 2 = X ^ 2 * (1 - X) ^ 2 + 3 * X ^ 3) :
    F2 ^ 3 = X ^ 6 * F1 := by
  have hne : (1 - X) ^ 6 ≠ 0 := ne_zero_of_constantCoeff_ne_zero (by simp)
  apply mul_right_cancel₀ hne
  calc
    F2 ^ 3 * (1 - X) ^ 6 = (F2 * (1 - X) ^ 2) ^ 3 := by
      rw [mul_pow, ← pow_mul]
    _ = X ^ 6 * (1 + X + X ^ 2) ^ 3 := by rw [h₂, numerator_cube]
    _ = (X ^ 6 * F1) * (1 - X) ^ 6 := by rw [mul_assoc, h₁]

/-! ## Logarithmic differentiation -/

/-- The A078678 algebraic equation gives the cleared logarithmic derivative for A301773. -/
theorem a078678_a301773_log_deriv_cleared {F : PowerSeries ℚ}
    (hF : F ^ 2 * (1 - 3 * X + X ^ 2) = 1 + X + X ^ 2) :
    2 * X * 𝒟 F * (1 - 3 * X + X ^ 2) * (1 + X + X ^ 2) =
      F * (4 * X * (1 - X ^ 2)) := by
  let A : PowerSeries ℚ := 1 - 3 * X + X ^ 2
  let B : PowerSeries ℚ := 1 + X + X ^ 2
  change F ^ 2 * A = B at hF
  change 2 * X * 𝒟 F * A * B = F * (4 * X * (1 - X ^ 2))
  have hFne : F ≠ 0 := by
    intro h
    have hB : B ≠ 0 := ne_zero_of_constantCoeff_ne_zero (by simp [B])
    apply hB
    rw [← hF, h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
  have ha : 𝒟 A = 2 * X - 3 := by
    simp only [A, map_add, map_sub, Derivation.map_one_eq_zero, derivative_ofNat_mul,
      derivative_sq, derivative_X, mul_one]
    ring
  have hb : 𝒟 B = 1 + 2 * X := by simp [B]
  have hd := congrArg 𝒟 hF
  simp only [Derivation.leibniz, smul_eq_mul, derivative_sq, ha, hb] at hd
  apply mul_left_cancel₀ hFne
  dsimp only [A, B] at hF hd ⊢
  linear_combination X * (1 + X + X ^ 2) * hd - X * (1 + 2 * X) * hF

/-- The rational series for A301773 is twice the logarithmic derivative of A078678 times `X`. -/
theorem a078678_a301773_log_deriv {F G : PowerSeries ℚ}
    (hF : F ^ 2 * (1 - 3 * X + X ^ 2) = 1 + X + X ^ 2)
    (hG : G * ((1 - 3 * X + X ^ 2) * (1 + X + X ^ 2)) = 4 * X * (1 - X ^ 2)) :
    2 * X * 𝒟 F = F * G := by
  have hne : ((1 - 3 * X + X ^ 2) * (1 + X + X ^ 2)) ≠ 0 :=
    ne_zero_of_constantCoeff_ne_zero (by simp)
  apply mul_right_cancel₀ hne
  rw [mul_assoc F G, hG, ← mul_assoc]
  exact a078678_a301773_log_deriv_cleared hF

/-! ## Mathar's A151483 recurrence -/

/-- The quadratic equation of A151483 implies its first-order linear ODE. -/
theorem a151483_ode {F : PowerSeries ℚ}
    (hF : 16 * X ^ 3 * F ^ 2 + (4 * X ^ 2 - 8 * X + 1) * F = 1 - 7 * X) :
    X * (1 - 4 * X - 12 * X ^ 2) * 𝒟 F + (3 - 4 * X - 12 * X ^ 2) * F - 3 = 0 := by
  let A : PowerSeries ℚ := 1 - 4 * X - 12 * X ^ 2
  let Q : PowerSeries ℚ := 32 * X ^ 3 * F + 4 * X ^ 2 - 8 * X + 1
  have hQ : Q ≠ 0 := ne_zero_of_constantCoeff_ne_zero (by simp [Q])
  have hdisc : Q ^ 2 = (1 - 6 * X) ^ 2 * A := by
    dsimp only [Q, A]
    linear_combination 64 * X ^ 3 * hF
  have hd : 2 * Q * 𝒟 Q = -16 * (1 - 6 * X) ^ 2 * (1 + 3 * X) := by
    have h := congrArg 𝒟 hdisc
    have hright : 𝒟 ((1 - 6 * X) ^ 2 * A) = -16 * (1 - 6 * X) ^ 2 * (1 + 3 * X) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      simp only [A, map_sub, Derivation.map_one_eq_zero, derivative_ofNat_mul,
        derivative_sq, derivative_X, mul_one]
      ring
    rwa [derivative_sq, hright] at h
  have hlin : 𝒟 Q * A + 8 * (1 + 3 * X) * Q = 0 := by
    have h : (2 * Q) * (𝒟 Q * A + 8 * (1 + 3 * X) * Q) = 0 := by
      linear_combination A * hd + 16 * (1 + 3 * X) * hdisc
    have htwo : (2 : PowerSeries ℚ) ≠ 0 :=
      ne_zero_of_constantCoeff_ne_zero (by norm_num [map_ofNat])
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero htwo hQ)
  have hdQ : 𝒟 Q = 96 * X ^ 2 * F + 32 * X ^ 3 * 𝒟 F + 8 * X - 8 := by
    simp only [Q, map_add, map_sub, Derivation.map_one_eq_zero,
      Derivation.leibniz 𝒟 (32 * X ^ 3) F, smul_eq_mul, derivative_ofNat_mul, derivative_pow,
      derivative_X, mul_one, add_zero]
    ring
  have h32 : (32 : PowerSeries ℚ) ≠ 0 :=
    ne_zero_of_constantCoeff_ne_zero (by norm_num [map_ofNat])
  have hne : (32 * X ^ 2) ≠ 0 := mul_ne_zero h32 (pow_ne_zero _ X_ne_zero)
  apply (mul_eq_zero.mp _).resolve_left hne
  change (32 * X ^ 2) * (X * A * 𝒟 F + (3 - 4 * X - 12 * X ^ 2) * F - 3) = 0
  rw [hdQ] at hlin
  dsimp only [A, Q] at hlin ⊢
  linear_combination hlin

/-- The coefficient of degree `n ≥ 2` in the ODE is Mathar's 2016 recurrence. -/
theorem a151483_mathar_recurrence {F : PowerSeries ℚ}
    (hF : 16 * X ^ 3 * F ^ 2 + (4 * X ^ 2 - 8 * X + 1) * F = 1 - 7 * X)
    (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℚ) + 3) * coeff n F - 4 * (n : ℚ) * coeff (n - 1) F -
      12 * ((n : ℚ) - 1) * coeff (n - 2) F = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hODE : X * 𝒟 F + 3 * F - 4 * (X * (X * 𝒟 F + F)) -
      12 * (X ^ 2 * (X * 𝒟 F + F)) - 3 = 0 := by
    linear_combination a151483_ode hF
  have h := congrArg (coeff (m + 2)) hODE
  simp only [map_sub, map_add, coeff_ofNat_mul, coeff_X_pow_mul (n := 2) (d := m),
    coeff_succ_X_mul (m + 1) (X * 𝒟 F + F), coeff_X_mul_derivative, map_zero] at h
  have hconst : coeff (m + 2) (3 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ℚ)) 3, coeff_C, if_neg (by omega)]
  rw [hconst, sub_zero] at h
  rw [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  push_cast at h ⊢
  linear_combination h

/-- The A151483 quadratic has at most one formal power-series solution. -/
theorem a151483_alg_unique {F₁ F₂ : PowerSeries ℚ}
    (h₁ : 16 * X ^ 3 * F₁ ^ 2 + (4 * X ^ 2 - 8 * X + 1) * F₁ = 1 - 7 * X)
    (h₂ : 16 * X ^ 3 * F₂ ^ 2 + (4 * X ^ 2 - 8 * X + 1) * F₂ = 1 - 7 * X) : F₁ = F₂ := by
  let B : PowerSeries ℚ := 16 * X ^ 3 * (F₁ + F₂) + (4 * X ^ 2 - 8 * X + 1)
  have hne : B ≠ 0 := ne_zero_of_constantCoeff_ne_zero (by simp [B])
  have h : (F₁ - F₂) * B = 0 := by
    dsimp only [B]
    linear_combination h₁ - h₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)

end OEISRosetta
