import Mathlib

/-!
# OEIS conjectures and sequence identities

## Main results

* **Theorem 6.1 (Bala, 2025, A007549 ↔ A000587).**
  `bala_2025` proves the differential-operator formula for the local ODE solution.
  `bala_inverse_deriv` and `bala_formal_inverse_deriv` give the real and formal
  inverse derivatives in terms of the complementary Bell exponential generating function.
* **Theorem 6.2 (Bala, 2012, A207864 ↔ A094577).**
  `bala_2012_dobinski` proves the Dobiński identity for every index, and
  `bala_2012_peirce_bridge` gives the binomial transform of the central Peirce numbers.
* **Theorem 6.3 (Phillabaum, 2011, A005558 ↔ A145847).**
  `phillabaum_2011_egf` proves the Bessel product formula for the octant-walk numbers.
  `a145847_eq_binomial_a005558` identifies Egge's sequence as their binomial transform.
* **Proposition 7.3 (A037239 ↔ A130188 and Lang, 2013, A130187).**
  `hermiteZRatio_den_eq_a037239_scale` gives the 2-adic denominator bridge, and
  `hermiteZRatio_num` gives Lang's formula for the reduced Hermite numerator.
-/

open Filter Finset
open scoped ContDiff Topology

namespace OEISRosetta

/-! ## Bala's 2025 conjecture and the inverse ODE -/

/-- Differentiation in the coordinate `u = exp A - 1` of Bala's ODE. -/
noncomputable def balaD (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp u * (1 + u) * deriv f u

/-- Bala's differential operator preserves smoothness. -/
theorem contDiff_balaD {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (balaD f) := by
  exact (Real.contDiff_exp.mul (contDiff_const.add contDiff_id)).mul
    (contDiff_infty_iff_deriv.mp hf).2

private theorem iteratedDeriv_eqOn {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (h : Set.EqOn f g s) (m : ℕ) : Set.EqOn (iteratedDeriv m f) (iteratedDeriv m g) s := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hEq : iteratedDeriv m f =ᶠ[𝓝 x] iteratedDeriv m g :=
      eventually_of_mem (hs.mem_nhds hx) ih
    exact hEq.deriv_eq

/-- On an open ODE domain, each derivative in the original variable applies `balaD` once. -/
theorem bala_2025_iteratedDeriv {s : Set ℝ} (hs : IsOpen s) {A : ℝ → ℝ}
    (hAdiff : ∀ x ∈ s, DifferentiableAt ℝ A x)
    (hODE : ∀ x ∈ s, deriv A x = Real.exp (Real.exp (A x) - 1))
    (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ x ∈ s, iteratedDeriv m (f ∘ fun t => Real.exp (A t) - 1) x =
      (balaD^[m] f) (Real.exp (A x) - 1) := by
  let u : ℝ → ℝ := fun t => Real.exp (A t) - 1
  change ∀ x ∈ s, iteratedDeriv m (f ∘ u) x = (balaD^[m] f) (u x)
  have hu (x : ℝ) (hx : x ∈ s) :
      HasDerivAt u (Real.exp (u x) * (1 + u x)) x := by
    have hA := (hAdiff x hx).hasDerivAt
    rw [hODE x hx] at hA
    have h := ((Real.hasDerivAt_exp (A x)).comp x hA).sub_const 1
    convert h using 1
    dsimp [u]
    ring
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hstep : Set.EqOn (deriv (f ∘ u)) (balaD f ∘ u) s := by
      intro x hx
      have h := ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).comp x (hu x hx)
      rw [h.deriv]
      exact mul_comm _ _
    intro x hx
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    exact (iteratedDeriv_eqOn hs hstep m hx).trans (ih (contDiff_balaD hf) x hx)

/-- At the normalized initial point, the iterated chain rule evaluates the operator iterate at zero. -/
theorem bala_2025_iteratedDeriv_zero {s : Set ℝ} (hs : IsOpen s) (h0 : (0 : ℝ) ∈ s)
    {A : ℝ → ℝ} (hAdiff : ∀ x ∈ s, DifferentiableAt ℝ A x) (hA0 : A 0 = 0)
    (hODE : ∀ x ∈ s, deriv A x = Real.exp (Real.exp (A x) - 1))
    (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv m (f ∘ fun t => Real.exp (A t) - 1) 0 = (balaD^[m] f) 0 := by
  simpa [hA0] using bala_2025_iteratedDeriv hs hAdiff hODE m hf 0 h0

/-- The derivative of order `n + 1` at zero is the `n`th iterate of `balaD` on the exponential. -/
theorem bala_2025_succ {s : Set ℝ} (hs : IsOpen s) (h0 : (0 : ℝ) ∈ s)
    {A : ℝ → ℝ} (hAdiff : ∀ x ∈ s, DifferentiableAt ℝ A x) (hA0 : A 0 = 0)
    (hODE : ∀ x ∈ s, deriv A x = Real.exp (Real.exp (A x) - 1)) (n : ℕ) :
    iteratedDeriv (n + 1) A 0 = (balaD^[n] Real.exp) 0 := by
  rw [iteratedDeriv_succ']
  exact (iteratedDeriv_eqOn hs hODE n h0).trans
    (bala_2025_iteratedDeriv_zero hs h0 hAdiff hA0 hODE n Real.contDiff_exp)

/-- Bala's 2025 formula for each positive-order derivative of the normalized ODE solution. -/
theorem bala_2025 {s : Set ℝ} (hs : IsOpen s) (h0 : (0 : ℝ) ∈ s)
    {A : ℝ → ℝ} (hAdiff : ∀ x ∈ s, DifferentiableAt ℝ A x) (hA0 : A 0 = 0)
    (hODE : ∀ x ∈ s, deriv A x = Real.exp (Real.exp (A x) - 1))
    (n : ℕ) (hn : 1 ≤ n) :
    iteratedDeriv n A 0 = (balaD^[n - 1] Real.exp) 0 := by
  simpa only [Nat.sub_add_cancel hn] using bala_2025_succ hs h0 hAdiff hA0 hODE (n - 1)

/-- The derivative of a local right inverse of Bala's ODE solution. -/
theorem bala_inverse_deriv {A x : ℝ → ℝ} {y : ℝ} (hInv : A ∘ x =ᶠ[𝓝 y] id)
    (hx : DifferentiableAt ℝ x y)
    (hA : HasDerivAt A (Real.exp (Real.exp (A (x y)) - 1)) (x y)) :
    deriv x y = Real.exp (1 - Real.exp y) := by
  have hy : A (x y) = y := hInv.eq_of_nhds
  have h := (hA.comp y hx.hasDerivAt).deriv
  rw [hInv.deriv_eq, deriv_id, hy] at h
  rw [← neg_sub, Real.exp_neg, ← one_div, eq_div_iff (Real.exp_ne_zero _)]
  simpa only [mul_comm] using h.symm

/-- Integrating the reciprocal of the ODE's right-hand side gives a local inverse. -/
theorem bala_local_solution :
    ∃ (s : Set ℝ) (A : ℝ → ℝ), IsOpen s ∧ (0 : ℝ) ∈ s ∧ A 0 = 0 ∧
      ∀ x ∈ s, HasDerivAt A (Real.exp (Real.exp (A x) - 1)) x := by
  let g : ℝ → ℝ := fun y => Real.exp (1 - Real.exp y)
  let B : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, g t
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hB (y : ℝ) : HasStrictDerivAt B (g y) y := hg.integral_hasStrictDerivAt 0 y
  have hB0 : B 0 = 0 := intervalIntegral.integral_same
  have hMono : StrictMono B := strictMono_of_deriv_pos fun y => by
    rw [(hB y).hasDerivAt.deriv]
    exact Real.exp_pos _
  have hOpen : IsOpenMap B :=
    isOpenMap_of_hasStrictDerivAt hB (fun _ => Real.exp_ne_zero _)
  let A := Function.invFun B
  have hLeft : Function.LeftInverse A B := Function.leftInverse_invFun hMono.injective
  refine ⟨Set.range B, A, ?_, ⟨0, hB0⟩, ?_, ?_⟩
  · simpa only [Set.image_univ] using hOpen Set.univ isOpen_univ
  · simpa only [hB0] using hLeft 0
  · rintro _ ⟨y, rfl⟩
    rw [hLeft y]
    have h := (hB y).to_local_left_inverse (Real.exp_ne_zero _) (Eventually.of_forall hLeft)
    simpa only [g, ← Real.exp_neg, neg_sub] using h.hasDerivAt

section Reversion

open PowerSeries

private theorem constantCoeff_subst_of_zero {g : PowerSeries ℚ}
    (hg : g.constantCoeff = 0) (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (f.subst g) = f.constantCoeff := by
  rw [PowerSeries.constantCoeff, constantCoeff_subst (HasSubst.of_constantCoeff_zero' hg),
    finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff]
  · intro d hd
    have hg' : MvPowerSeries.constantCoeff g = 0 := hg
    simp [hg', zero_pow hd]

private theorem subst_exp_mul_subst_exp_neg (g : PowerSeries ℚ)
    (hg : g.constantCoeff = 0) :
    (exp ℚ).subst g * (exp ℚ).subst (-g) = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' hg
  have hgNeg : (-g).constantCoeff = 0 := by simp [hg]
  have hNeg := HasSubst.of_constantCoeff_zero' hgNeg
  apply derivative.ext
  · rw [(derivative ℚ).leibniz, derivative_subst ℚ hs, derivative_subst ℚ hNeg, derivative_exp]
    rw [(derivative ℚ).map_one_eq_zero, map_neg]
    simp only [smul_eq_mul]
    ring
  · rw [map_mul, constantCoeff_subst_of_zero hg (exp ℚ),
      constantCoeff_subst_of_zero hgNeg (exp ℚ)]
    simp

/-- Differentiating the reversion identity gives the formal inverse ODE. -/
theorem bala_formal_inverse_deriv (A B : PowerSeries ℚ)
    (hA : A.constantCoeff = 0) (hB : B.constantCoeff = 0)
    (hInv : A.subst B = X)
    (hODE : derivative ℚ A = (exp ℚ).subst ((exp ℚ).subst A - 1)) :
    derivative ℚ B = (exp ℚ).subst (1 - exp ℚ) := by
  have hsA := HasSubst.of_constantCoeff_zero' hA
  have hsB := HasSubst.of_constantCoeff_zero' hB
  have hs : HasSubst ((exp ℚ).subst A - 1) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_sub, constantCoeff_subst_of_zero hA (exp ℚ)]; simp)
  have h := congrArg (derivative ℚ) hInv
  rw [derivative_subst ℚ hsB, derivative_X, hODE, subst_comp_subst_apply hs hsB] at h
  have hInner : PowerSeries.subst B ((exp ℚ).subst A - 1) = exp ℚ - 1 := by
    rw [← coe_substAlgHom hsB, map_sub, map_one, coe_substAlgHom hsB,
      subst_comp_subst_apply hsA hsB, hInv, ← map_algebraMap_eq_subst_X, map_exp]
  rw [hInner] at h
  have hUnit := subst_exp_mul_subst_exp_neg (exp ℚ - 1) (by simp)
  rw [neg_sub] at hUnit
  calc
    derivative ℚ B = ((exp ℚ).subst (exp ℚ - 1) * (exp ℚ).subst (1 - exp ℚ)) *
        derivative ℚ B := by rw [hUnit, one_mul]
    _ = ((exp ℚ).subst (exp ℚ - 1) * derivative ℚ B) *
        (exp ℚ).subst (1 - exp ℚ) := by ring
    _ = (exp ℚ).subst (1 - exp ℚ) := by rw [h, one_mul]

end Reversion

/-! ## Bala's 2012 Dobiński identity and the Peirce transform -/

/-- Every fixed power of the index is summable against reciprocal factorials. -/
theorem summable_pow_div_factorial (d : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ d / (k.factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ d))
  intro k
  have hk : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← pow_mul, mul_comm d k, pow_mul]
  gcongr

/-- The shifted series in Bala's 2012 Dobiński identity is summable. -/
theorem summable_bala2012_rhs (n : ℕ) :
    Summable (fun m : ℕ => (1 + (m : ℝ) + (m : ℝ) ^ 2) ^ n / (m.factorial : ℝ)) := by
  refine Summable.of_norm_bounded_eventually
    ((summable_pow_div_factorial (2 * n)).mul_left ((3 : ℝ) ^ n)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_div_assoc, pow_mul, ← mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) n

/-- The Dobiński series for the central Peirce number of index `j` is summable. -/
theorem summable_peirce_dobinski (j : ℕ) :
    Summable (fun m : ℕ => ((m : ℝ) * ((m : ℝ) + 1)) ^ j / (m.factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (summable_bala2012_rhs j)
  intro m
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) j

private theorem bala2012_shift (n m : ℕ) :
    (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) *
      ((((m + 2 : ℕ) : ℝ) ^ 2 - 3 * ((m + 2 : ℕ) : ℝ) + 3) ^ n)) /
        ((m + 2).factorial : ℝ) =
      (1 + (m : ℝ) + (m : ℝ) ^ 2) ^ n / (m.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  rw [show ((m : ℝ) + 2) - 1 = (m : ℝ) + 1 by ring,
    show ((m : ℝ) + 2) ^ 2 - 3 * ((m : ℝ) + 2) + 3 = 1 + (m : ℝ) + (m : ℝ) ^ 2 by ring]
  field_simp
  ring

/-- The series with a falling factorial in Bala's 2012 Dobiński identity is summable. -/
theorem summable_bala2012_lhs (n : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ) * ((k : ℝ) - 1) *
      ((k : ℝ) ^ 2 - 3 * (k : ℝ) + 3) ^ n) / (k.factorial : ℝ)) := by
  apply (summable_nat_add_iff 2).1
  exact (summable_bala2012_rhs n).congr (fun m => (bala2012_shift n m).symm)

/-- Shifting the Dobiński sum by two absorbs the falling factorial into the denominator. -/
theorem bala_2012_dobinski (n : ℕ) :
    (Real.exp 1)⁻¹ * (∑' k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) *
      ((k : ℝ) ^ 2 - 3 * (k : ℝ) + 3) ^ n) / (k.factorial : ℝ)) =
    (Real.exp 1)⁻¹ * (∑' m : ℕ, (1 + (m : ℝ) + (m : ℝ) ^ 2) ^ n / (m.factorial : ℝ)) := by
  let term (k : ℕ) : ℝ :=
    (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) ^ 2 - 3 * (k : ℝ) + 3) ^ n / (k.factorial : ℝ)
  have hZero : ∑ k ∈ range 2, term k = 0 := by simp [term, Finset.sum_range_succ]
  calc
    _ = (Real.exp 1)⁻¹ * ((∑ k ∈ range 2, term k) + ∑' m : ℕ, term (m + 2)) :=
      congrArg ((Real.exp 1)⁻¹ * ·) ((summable_bala2012_lhs n).sum_add_tsum_nat_add 2).symm
    _ = (Real.exp 1)⁻¹ * (∑' m : ℕ, term (m + 2)) := by rw [hZero, zero_add]
    _ = _ := congrArg ((Real.exp 1)⁻¹ * ·) (tsum_congr (bala2012_shift n))

/-- Bala's Dobiński sequence is the binomial transform of the central Peirce numbers. -/
theorem bala_2012_peirce_bridge (n : ℕ) :
    (Real.exp 1)⁻¹ * (∑' m : ℕ, (1 + (m : ℝ) + (m : ℝ) ^ 2) ^ n / (m.factorial : ℝ))
    = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) *
        ((Real.exp 1)⁻¹ * (∑' m : ℕ, ((m : ℝ) * ((m : ℝ) + 1)) ^ j / (m.factorial : ℝ))) := by
  let term (j m : ℕ) : ℝ := ((m : ℝ) * ((m : ℝ) + 1)) ^ j / (m.factorial : ℝ)
  have hBinomial (m : ℕ) :
      (1 + (m : ℝ) + (m : ℝ) ^ 2) ^ n / (m.factorial : ℝ) =
        ∑ j ∈ range (n + 1), (n.choose j : ℝ) * term j m := by
    rw [show 1 + (m : ℝ) + (m : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) + 1 by ring,
      add_pow, Finset.sum_div]
    simp only [term, one_pow, one_mul, ← mul_div_assoc, mul_comm]
  calc
    _ = (Real.exp 1)⁻¹ * (∑' m : ℕ, ∑ j ∈ range (n + 1), (n.choose j : ℝ) * term j m) :=
      congrArg ((Real.exp 1)⁻¹ * ·) (tsum_congr hBinomial)
    _ = (Real.exp 1)⁻¹ * (∑ j ∈ range (n + 1), ∑' m : ℕ, (n.choose j : ℝ) * term j m) := by
      rw [Summable.tsum_finsetSum (fun j _ => (summable_peirce_dobinski j).mul_left _)]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tsum_mul_left, mul_left_comm]

private theorem dobinski_descFactorial_shift (j m : ℕ) :
    (Nat.descFactorial (m + j) j : ℝ) / ((m + j).factorial : ℝ) = 1 / (m.factorial : ℝ) := by
  have h := Nat.factorial_mul_descFactorial (n := m + j) (k := j) (by omega)
  rw [Nat.add_sub_cancel] at h
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast h

/-- Each falling factorial is summable against reciprocal factorials. -/
theorem summable_dobinski_descFactorial (j : ℕ) :
    Summable (fun k : ℕ => (Nat.descFactorial k j : ℝ) / (k.factorial : ℝ)) := by
  apply (summable_nat_add_iff j).1
  have h := Real.summable_pow_div_factorial 1
  simp only [one_pow] at h
  exact h.congr (fun m => (dobinski_descFactorial_shift j m).symm)

/-- Every falling-factorial moment of the Poisson distribution of mean one equals one. -/
theorem dobinski_descFactorial (j : ℕ) :
    (Real.exp 1)⁻¹ * (∑' k : ℕ, (Nat.descFactorial k j : ℝ) / (k.factorial : ℝ)) = 1 := by
  rw [← (summable_dobinski_descFactorial j).sum_add_tsum_nat_add j]
  have hZero : ∑ k ∈ range j, (Nat.descFactorial k j : ℝ) / (k.factorial : ℝ) = 0 :=
    Finset.sum_eq_zero (fun k hk => by simp [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hk)])
  rw [hZero, zero_add]
  simp_rw [dobinski_descFactorial_shift]
  have hExp : Real.exp 1 = ∑' m : ℕ, 1 / (m.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp
  rw [← hExp, inv_mul_cancel₀ (Real.exp_ne_zero 1)]

/-! ## Phillabaum's conjecture and the binomial transform of the octant-walk numbers -/

section Phillabaum

open PowerSeries

/-- Hanna and Guy's formula for the octant-walk numbers. -/
def A005558 : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    Nat.choose (n + 2) ((n + 2) / 2) * Nat.choose (n + 1) ((n + 1) / 2)
      - Nat.choose (n + 2) ((n + 1) / 2) * Nat.choose (n + 1) (n / 2)

/-- Motzkin numbers as the sum over choices of the steps of a Dyck path. -/
def motzkin (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * catalan k

/-- Egge's convolution of Motzkin and central binomial numbers. -/
def A145847 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), Nat.choose n j * motzkin j * Nat.choose (n - j) ((n - j) / 2)

/-- The formal Bessel series for `I₀(2t)`. -/
def I0_2t : PowerSeries ℚ :=
  PowerSeries.mk (fun n =>
    if n % 2 = 0 then (1 : ℚ) / (((n / 2).factorial : ℚ) ^ 2) else 0)

/-- The formal Bessel series for `I₁(2t)/t`. -/
def I1_2t_div_t : PowerSeries ℚ :=
  PowerSeries.mk (fun n =>
    if n % 2 = 0 then (1 : ℚ) / (((n / 2).factorial : ℚ) * (((n / 2) + 1).factorial : ℚ)) else 0)

/-- The formal Bessel series for `I₁(2t)`. -/
noncomputable def I1_2t : PowerSeries ℚ :=
  PowerSeries.X * I1_2t_div_t

private theorem choose_div_factorial (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℚ) / (n.factorial : ℚ) =
      1 / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private theorem egf_binomial_term {n k : ℕ} (hk : k ≤ n) (a b : ℚ) :
    (a / (k.factorial : ℚ)) * (b / ((n - k).factorial : ℚ)) =
      (n.choose k : ℚ) * a * b / (n.factorial : ℚ) := by
  calc
    _ = (a * b) * (1 / ((k.factorial : ℚ) * ((n - k).factorial : ℚ))) := by
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    _ = _ := by rw [← choose_div_factorial n k hk]; ring

private theorem coeff_egf_mul (F G : PowerSeries ℚ) (a b : ℕ → ℕ)
    (hF : ∀ k, coeff k F = (a k : ℚ) / (k.factorial : ℚ))
    (hG : ∀ k, coeff k G = (b k : ℚ) / (k.factorial : ℚ)) (n : ℕ) :
    coeff n (F * G) =
      ((∑ k ∈ range (n + 1), n.choose k * a k * b (n - k) : ℕ) : ℚ) /
        (n.factorial : ℚ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [hF, hG]
  exact egf_binomial_term (Finset.mem_range_succ_iff.mp hk) _ _

private theorem coeff_I0 (n : ℕ) :
    coeff n I0_2t = if n % 2 = 0 then 1 / (((n / 2).factorial : ℚ) ^ 2) else 0 :=
  coeff_mk _ _

private theorem coeff_I1_div (n : ℕ) :
    coeff n I1_2t_div_t =
      if n % 2 = 0 then 1 / (((n / 2).factorial : ℚ) * (((n / 2) + 1).factorial : ℚ))
      else 0 :=
  coeff_mk _ _

private theorem coeff_I1_div_even (k : ℕ) :
    coeff (2 * k) I1_2t_div_t = 1 / ((k.factorial : ℚ) * ((k + 1).factorial : ℚ)) := by
  rw [coeff_I1_div, if_pos (by omega), show (2 * k) / 2 = k by omega]

private theorem coeff_I1_succ (n : ℕ) : coeff (n + 1) I1_2t = coeff n I1_2t_div_t := by
  simpa only [pow_one] using coeff_X_pow_mul I1_2t_div_t 1 n

private theorem coeff_bessel_add (m r : ℕ) (hr : r ≤ 1) :
    coeff (2 * m + r) (I0_2t + I1_2t) = 1 / ((m.factorial : ℚ) * ((m + r).factorial : ℚ)) := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [add_zero, map_add, coeff_I0, if_pos (show 2 * m % 2 = 0 by omega),
      show 2 * m / 2 = m by omega, pow_two]
    have h : coeff (2 * m) I1_2t = 0 := by
      cases m with
      | zero => simp [I1_2t, coeff_zero_eq_constantCoeff_apply]
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_I1_succ, coeff_I1_div,
          if_neg (by omega)]
    rw [h, add_zero]
  · rw [map_add, coeff_I0, if_neg (by omega), coeff_I1_succ, coeff_I1_div_even, zero_add]

/-- The sum of the two Bessel series is the EGF of the middle binomial coefficients. -/
theorem coeff_central_binomial_egf (n : ℕ) :
    coeff n (I0_2t + I1_2t) = (n.choose (n / 2) : ℚ) / (n.factorial : ℚ) := by
  have h := coeff_bessel_add (n / 2) (n % 2) (by omega)
  rw [show 2 * (n / 2) + n % 2 = n by omega] at h
  rw [h, choose_div_factorial n (n / 2) (by omega),
    show n - n / 2 = n / 2 + n % 2 by omega]

/-- Reindex a sum supported at the even degrees by half the degree. -/
private theorem sum_even_degrees (n : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range (n + 1), if i % 2 = 0 then f i else 0) =
      ∑ k ∈ range (n / 2 + 1), f (2 * k) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (2 * ·) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have hk' := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (show 2 * k < n + 1 by omega),
      show 2 * k % 2 = 0 by omega⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hij
  · intro i hi
    obtain ⟨hiRange, hiEven⟩ := mem_filter.mp (mem_coe.mp hi)
    have hiBound := mem_range.mp hiRange
    exact ⟨i / 2, mem_coe.mpr (mem_range.mpr (by omega)), show 2 * (i / 2) = i by omega⟩

private theorem coeff_I1_div_mul (G : PowerSeries ℚ) (n : ℕ) :
    coeff n (I1_2t_div_t * G) =
      ∑ k ∈ range (n / 2 + 1),
        (1 / ((k.factorial : ℚ) * ((k + 1).factorial : ℚ))) * coeff (n - 2 * k) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_I1_div, ite_mul, zero_mul]
  rw [sum_even_degrees]
  simp only [show ∀ k : ℕ, 2 * k / 2 = k from fun k => by omega]

private theorem choose_vandermonde_rat (a b m : ℕ) :
    (∑ k ∈ range (m + 1), (a.choose k : ℚ) * (b.choose (m - k) : ℚ)) =
      ((a + b).choose m : ℚ) := by
  have h := Nat.add_choose_eq a b m
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact_mod_cast h.symm

/-- Watson's coefficient identity in degrees `2m` and `2m+1`. -/
private theorem coeff_watson (m r : ℕ) (hr : r ≤ 1) :
    coeff (2 * m + r) (I1_2t_div_t * (I0_2t + I1_2t)) =
      ((m + r + (m + 1)).choose m : ℚ) / (((m + r).factorial : ℚ) * ((m + 1).factorial : ℚ)) := by
  rw [coeff_I1_div_mul, show (2 * m + r) / 2 = m by omega,
    ← choose_vandermonde_rat (m + r) (m + 1) m, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkm := Finset.mem_range_succ_iff.mp hk
  rw [show 2 * m + r - 2 * k = 2 * (m - k) + r by omega, coeff_bessel_add _ _ hr]
  have ha := choose_div_factorial (m + r) k (by omega)
  have hb := choose_div_factorial (m + 1) (m - k) (by omega)
  rw [show m + r - k = m - k + r by omega] at ha
  rw [show m + 1 - (m - k) = k + 1 by omega] at hb
  rw [← div_mul_div_comm, ha, hb]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

private theorem choose_middle_difference (k : ℕ) :
    let a := (2 * (k + 1)).choose (k + 1)
    let b := (2 * (k + 1)).choose k
    (a - b) * (k + 1) = b ∧ (a - b) * (k + 2) = a := by
  intro a b
  have hStep : a * (k + 1) = b * (k + 2) := by
    simpa only [show 2 * (k + 1) - k = k + 2 by omega]
      using Nat.choose_succ_right_eq (2 * (k + 1)) k
  have hDiff : (a - b) * (k + 1) = b := by
    rw [Nat.sub_mul, hStep, show k + 2 = (k + 1) + 1 by rfl, Nat.mul_add, Nat.mul_one,
      Nat.add_sub_cancel_left]
  have hLe : b ≤ a := by
    simpa only [show 2 * (k + 1) / 2 = k + 1 by omega]
      using Nat.choose_le_middle k (2 * (k + 1))
  refine ⟨hDiff, ?_⟩
  calc
    (a - b) * (k + 2) = (a - b) * (k + 1) + (a - b) := Nat.mul_succ _ _
    _ = a := by rw [hDiff, add_comm b, Nat.sub_add_cancel hLe]

private theorem a005558_mul_succ (m r : ℕ) (hr : r ≤ 1) :
    A005558 (2 * m + r) * (m + 1) = (2 * m + r).choose m * (m + r + (m + 1)).choose m := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · cases m with
    | zero => decide
    | succ k =>
      have hForm : A005558 (2 * (k + 1)) =
          (2 * (k + 1) + 1).choose (k + 1) *
            ((2 * (k + 1)).choose (k + 1) - (2 * (k + 1)).choose k) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, A005558, Nat.mul_sub_left_distrib]
        simp only [show (2 * k + 1 + 2) / 2 = k + 1 by omega,
          show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
      simp only [add_zero, hForm, mul_assoc, (choose_middle_difference k).2]
      rw [show (k + 1) + (k + 1 + 1) = 2 * (k + 1) + 1 by omega, mul_comm]
  · have hForm : A005558 (2 * m + 1) =
        ((2 * (m + 1)).choose (m + 1) - (2 * (m + 1)).choose m) * (2 * m + 1).choose m := by
      rw [A005558, Nat.sub_mul, show 2 * (m + 1) = 2 * m + 2 by omega]
      simp only [show (2 * m + 2) / 2 = m + 1 by omega,
        show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]
    rw [hForm, show m + 1 + (m + 1) = 2 * (m + 1) by omega]
    rw [mul_right_comm, (choose_middle_difference m).1, mul_comm]

/-- Phillabaum's exponential generating function for the octant-walk numbers. -/
theorem phillabaum_2011_egf (n : ℕ) :
    PowerSeries.coeff n (I1_2t_div_t * (I0_2t + I1_2t)) =
      (A005558 n : ℚ) / (n.factorial : ℚ) := by
  let m := n / 2
  let r := n % 2
  let c : ℚ := ((m + r + (m + 1)).choose m : ℚ)
  have hn : 2 * m + r = n := by dsimp [m, r]; omega
  have hr : r ≤ 1 := by dsimp [r]; omega
  have hWatson := coeff_watson m r hr
  rw [hn] at hWatson
  have hCount : (A005558 n : ℚ) * ((m : ℚ) + 1) = (n.choose m : ℚ) * c := by
    have hNat := a005558_mul_succ m r hr
    rw [hn] at hNat
    dsimp only [c]
    exact_mod_cast hNat
  have hChoose := choose_div_factorial n m (by omega)
  rw [show n - m = m + r by omega] at hChoose
  calc
    _ = c / (((m + r).factorial : ℚ) * ((m + 1).factorial : ℚ)) := hWatson
    _ = (c / ((m : ℚ) + 1)) * (1 / ((m.factorial : ℚ) * ((m + r).factorial : ℚ))) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    _ = ((n.choose m : ℚ) * c / ((m : ℚ) + 1)) / (n.factorial : ℚ) := by
      rw [← hChoose]
      ring
    _ = _ := by rw [← hCount, mul_div_cancel_right₀ _ (by positivity)]

private theorem catalan_div_factorial (k : ℕ) :
    (catalan k : ℚ) / ((2 * k).factorial : ℚ) =
      1 / ((k.factorial : ℚ) * ((k + 1).factorial : ℚ)) := by
  have hc : (catalan k : ℚ) = ((2 * k).choose k : ℚ) / ((k : ℚ) + 1) := by
    apply (eq_div_iff (by positivity)).2
    rw [mul_comm]
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have h := choose_div_factorial (2 * k) k (by omega)
  rw [show 2 * k - k = k by omega] at h
  rw [hc, div_right_comm, h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

/-- Multiplying the divided Bessel series by the exponential gives the Motzkin EGF. -/
theorem coeff_motzkin_egf (n : ℕ) :
    coeff n (PowerSeries.exp ℚ * I1_2t_div_t) = (motzkin n : ℚ) / (n.factorial : ℚ) := by
  rw [mul_comm, coeff_I1_div_mul, motzkin]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_range_succ_iff.mp hk
  rw [← catalan_div_factorial, coeff_exp, Algebra.algebraMap_self_apply]
  simpa only [mul_one] using egf_binomial_term (n := n) (k := 2 * k) (by omega) (catalan k) 1

/-- The Bessel product multiplied by the exponential gives Egge's EGF. -/
theorem phillabaum_a145847_egf (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.exp ℚ * (I1_2t_div_t * (I0_2t + I1_2t))) =
      (A145847 n : ℚ) / (n.factorial : ℚ) := by
  rw [← mul_assoc]
  exact coeff_egf_mul _ _ motzkin (fun k => k.choose (k / 2))
    coeff_motzkin_egf coeff_central_binomial_egf n

/-- Egge's sequence is the binomial transform of the octant-walk numbers. -/
theorem a145847_eq_binomial_a005558 (n : ℕ) :
    A145847 n = ∑ k ∈ Finset.range (n + 1), Nat.choose n k * A005558 k := by
  have h := phillabaum_a145847_egf n
  rw [mul_comm (exp ℚ), coeff_egf_mul _ _ A005558 (fun _ => 1) phillabaum_2011_egf
    (fun k => by simp) n] at h
  simp only [mul_one] at h
  exact_mod_cast ((div_left_inj' (by positivity)).1 h).symm

end Phillabaum

/-! ## The 2-adic valuation and reduced Hermite ratio -/

section Hermite

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The 2-adic valuation of `(2 * n + 1)!` exceeds that of `n!` by `n`. -/
theorem padicValNat_two_factorial_two_mul_add_one (n : ℕ) :
    padicValNat 2 ((2 * n + 1).factorial) = n + padicValNat 2 (n.factorial) := by
  rw [padicValNat_factorial_mul_add n (by decide : 1 < 2), padicValNat_factorial_mul, add_comm]

/-- The 2-adic valuation of `n + 1` is at most `n`. -/
theorem padicValNat_two_succ_le (n : ℕ) : padicValNat 2 (n + 1) ≤ n := by
  have hd : 2 ^ padicValNat 2 (n + 1) ∣ n + 1 := pow_padicValNat_dvd
  have hl := Nat.le_of_dvd (Nat.succ_pos n) hd
  have hp := Nat.lt_two_pow_self (n := padicValNat 2 (n + 1))
  omega

/-- The additive form of the valuation identity for the two Hermite factorials. -/
theorem padicValNat_two_hermite_bridge_add (n : ℕ) :
    padicValNat 2 ((2 * n + 1).factorial) + padicValNat 2 (n + 1) =
      padicValNat 2 ((n + 1).factorial) + n := by
  rw [padicValNat_two_factorial_two_mul_add_one, Nat.factorial_succ,
    padicValNat.mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n), Nat.succ_eq_add_one]
  ac_rfl

/-- The factorial quotient has 2-adic valuation `n - padicValNat 2 (n + 1)`. -/
theorem padicValNat_two_hermite_bridge_sub (n : ℕ) :
    padicValNat 2 ((2 * n + 1).factorial) - padicValNat 2 ((n + 1).factorial) =
      n - padicValNat 2 (n + 1) := by
  have h := padicValNat_two_hermite_bridge_add n
  omega

/-- The odd-index factorial valuation in terms of the valuation of `(n + 1)!`. -/
theorem padicValNat_two_hermite_bridge_eq (n : ℕ) :
    padicValNat 2 ((2 * n + 1).factorial) =
      padicValNat 2 ((n + 1).factorial) + n - padicValNat 2 (n + 1) := by
  have h := padicValNat_two_hermite_bridge_add n
  omega

/-- The normalized Hermite ratio whose reduced numerator and denominator are A130187 and A130188. -/
def hermiteZRatio (n : ℕ) : ℚ :=
  ((2 * n + 1).factorial : ℚ) / ((2 : ℚ) ^ (2 * n) * ((n + 1).factorial : ℚ))

/-- The 2-adic formula for A037239 at positive indices, extended to `ℕ`. -/
def A037239 (m : ℕ) : ℕ := 8 * 2 ^ padicValNat 2 m

private def oddPart (m : ℕ) : ℕ := m / 2 ^ padicValNat 2 m

private theorem two_pow_padicValNat_mul_oddPart (m : ℕ) :
    2 ^ padicValNat 2 m * oddPart m = m :=
  Nat.mul_div_cancel' pow_padicValNat_dvd

private theorem oddPart_pos {m : ℕ} (hm : 0 < m) : 0 < oddPart m :=
  Nat.div_pos (Nat.le_of_dvd hm pow_padicValNat_dvd) (by positivity)

private theorem coprime_oddPart_two {m : ℕ} (hm : m ≠ 0) : Nat.Coprime (oddPart m) 2 := by
  rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
  intro h
  apply pow_succ_padicValNat_not_dvd (p := 2) hm
  rw [pow_succ]
  exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq (two_pow_padicValNat_mul_oddPart m))

private theorem factorial_eq_odd_doubleFactorial_mul (n : ℕ) :
    (2 * n + 1).factorial = (2 * n + 1).doubleFactorial * (2 ^ n * n.factorial) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

private theorem oddPart_succ_dvd_doubleFactorial (n : ℕ) :
    oddPart (n + 1) ∣ (2 * n + 1).doubleFactorial := by
  have h := Nat.factorial_dvd_factorial (show n + 1 ≤ 2 * n + 1 by omega)
  rw [factorial_eq_odd_doubleFactorial_mul, Nat.factorial_succ n, ← mul_assoc] at h
  have hCancel := Nat.dvd_of_mul_dvd_mul_right (Nat.factorial_pos n) h
  have hPart : oddPart (n + 1) ∣ n + 1 := Nat.div_dvd_of_dvd pow_padicValNat_dvd
  exact ((coprime_oddPart_two (Nat.succ_ne_zero n)).pow_right n).dvd_of_dvd_mul_right
    (hPart.trans hCancel)

private theorem coprime_odd_doubleFactorial_two (n : ℕ) :
    Nat.Coprime (2 * n + 1).doubleFactorial 2 := by
  rw [Nat.doubleFactorial_eq_prod_odd]
  exact Nat.Coprime.prod_left fun i _ => Nat.coprime_two_right.mpr ⟨i + 1, rfl⟩

private theorem hermiteZRatio_reduced (n : ℕ) :
    let v := padicValNat 2 (n + 1)
    let d := oddPart (n + 1)
    let a := Nat.doubleFactorial (2 * n + 1) / d
    hermiteZRatio n = (a : ℚ) / ((2 ^ (n + v) : ℕ) : ℚ) ∧
      Nat.Coprime a (2 ^ (n + v)) := by
  intro v d a
  have hd := oddPart_succ_dvd_doubleFactorial n
  have hCoprime : Nat.Coprime a 2 :=
    (coprime_odd_doubleFactorial_two n).of_dvd_left (Nat.div_dvd_of_dvd hd)
  refine ⟨?_, hCoprime.pow_right _⟩
  have hdPos : 0 < d := oddPart_pos (Nat.succ_pos n)
  have hOddQ : ((2 * n + 1).doubleFactorial : ℚ) = (d : ℚ) * (a : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  have hSuccQ : (n : ℚ) + 1 = 2 ^ v * (d : ℚ) := by
    exact_mod_cast (two_pow_padicValNat_mul_oddPart (n + 1)).symm
  rw [hermiteZRatio, factorial_eq_odd_doubleFactorial_mul, Nat.factorial_succ n]
  push_cast
  rw [hOddQ, hSuccQ, two_mul n, pow_add, pow_add]
  field_simp

private theorem rat_nat_div_reduced {a b : ℕ} (hb : 0 < b) (hc : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).den = b ∧ ((a : ℚ) / (b : ℚ)).num = (a : ℤ) := by
  have hb' : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hc' : Nat.Coprime (a : ℤ).natAbs (b : ℤ).natAbs := by simpa using hc
  constructor
  · apply Int.ofNat_injective
    simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime hb' hc'
  · simpa only [Int.cast_natCast] using Rat.num_div_eq_of_coprime hb' hc'

/-- The reduced denominator of the normalized Hermite ratio is a power of two. -/
theorem hermiteZRatio_den (n : ℕ) :
    (hermiteZRatio n).den = 2 ^ (n + padicValNat 2 (n + 1)) := by
  obtain ⟨hr, hc⟩ := hermiteZRatio_reduced n
  rw [hr]
  exact (rat_nat_div_reduced (by positivity) hc).1

/-- The reduced denominator is `2 ^ n` times one eighth of A037239 at `n + 1`. -/
theorem hermiteZRatio_den_eq_a037239_scale (n : ℕ) :
    (hermiteZRatio n).den = 2 ^ n * (A037239 (n + 1) / 8) := by
  rw [hermiteZRatio_den, A037239, pow_add,
    Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

/-- Lang's formula for the reduced numerator, obtained by dividing by the odd part of `n + 1`. -/
theorem hermiteZRatio_num (n : ℕ) :
    (hermiteZRatio n).num =
      ((Nat.doubleFactorial (2 * n + 1) / ((n + 1) / 2 ^ padicValNat 2 (n + 1)) : ℕ) : ℤ) := by
  obtain ⟨hr, hc⟩ := hermiteZRatio_reduced n
  rw [hr]
  exact (rat_nat_div_reduced (by positivity) hc).2

end Hermite

end OEISRosetta
