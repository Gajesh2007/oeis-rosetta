import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
# Finite-prefix impostors

Proposition 4.2 identifies the 32 sorted divisors of `2 ^ 32 - 1` with the first 32
binary products of Fermat numbers and locates the break with A117998 at index 32.

Proposition 4.3 classifies the numbers with 26 divisors. Their normalized signed
binomial transform agrees with A379542 divided by three through index 53 and has
discrepancy `-7183 / 6144` at index 54.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace OEISRosetta

/-! ### Proposition 4.2: The Fermat-number impostor -/

/-- The Fermat number with index `j`. -/
def fermat (j : ℕ) : ℕ := 2 ^ (2 ^ j) + 1

/-- The product of the Fermat numbers indexed by the set bits of `n`. -/
def A001317 (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (Nat.log 2 n + 1), if n.testBit j then fermat j else 1

/-- A117998 in its Fermat-product form. -/
def A117998 (n : ℕ) : ℕ := 2 ^ n * A001317 n

/-- The divisors of `2 ^ 32 - 1` in increasing order. -/
def A004729List : List ℕ := (2 ^ 32 - 1).divisors.sort (· ≤ ·)

/-- The zero-indexed, zero-extended accessor for A004729, returning `0` for `n ≥ 32`.
`A004729Option` captures the exact finite 32-element domain directly. -/
def A004729 (n : ℕ) : ℕ := A004729List.getD n 0

/-- The option-valued accessor captures the exact finite 32-element domain of A004729 directly,
returning `none` for `n ≥ 32`. -/
def A004729Option (n : ℕ) : Option ℕ := A004729List[n]?

theorem fermat_prime_0 : Nat.Prime (fermat 0) := by norm_num [fermat]
theorem fermat_prime_1 : Nat.Prime (fermat 1) := by norm_num [fermat]
theorem fermat_prime_2 : Nat.Prime (fermat 2) := by norm_num [fermat]
theorem fermat_prime_3 : Nat.Prime (fermat 3) := by norm_num [fermat]
theorem fermat_prime_4 : Nat.Prime (fermat 4) := by norm_num [fermat]

/-- The product of the first `k` Fermat numbers is two less than the next one. -/
theorem prod_fermat_range (k : ℕ) :
    ∏ j ∈ Finset.range k, fermat j = 2 ^ (2 ^ k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, ih, fermat, pow_succ (2 : ℕ) k, pow_mul]
      generalize (2 : ℕ) ^ (2 ^ k) = x
      rw [tsub_one_mul, mul_add, mul_one, pow_two]
      omega

theorem prod_fermat_range_5 : ∏ j ∈ Finset.range 5, fermat j = 2 ^ 32 - 1 := by
  simpa only [show (2 : ℕ) ^ 5 = 32 by norm_num] using prod_fermat_range 5

/-- Any range containing all the set bits gives the same Fermat product. -/
theorem A001317_eq_prod_range {n k : ℕ} (hn : n < 2 ^ k) :
    A001317 n = ∏ j ∈ Finset.range k, if n.testBit j then fermat j else 1 := by
  have extend {a b : ℕ} (hab : a ≤ b) (ha : n < 2 ^ a) :
      (∏ j ∈ Finset.range a, if n.testBit j then fermat j else 1) =
        ∏ j ∈ Finset.range b, if n.testBit j then fermat j else 1 := by
    refine Finset.prod_subset (Finset.range_mono hab) fun j _ hj => ?_
    have haj : a ≤ j := Nat.le_of_not_lt (fun h => hj (Finset.mem_range.mpr h))
    simp [Nat.testBit_lt_two_pow (ha.trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) haj))]
  unfold A001317
  have hlog : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  rcases le_total (Nat.log 2 n + 1) k with h | h
  · exact extend h hlog
  · exact (extend h hn).symm

private theorem fermat_pos (j : ℕ) : 0 < fermat j := Nat.succ_pos _

private theorem A001317_pos (n : ℕ) : 0 < A001317 n := by
  apply Finset.prod_pos
  intro j _
  split
  · exact fermat_pos j
  · exact Nat.one_pos

private theorem A001317_lt_fermat {n k : ℕ} (hn : n < 2 ^ k) : A001317 n < fermat k := by
  calc
    A001317 n ≤ ∏ j ∈ Finset.range k, fermat j := by
      rw [A001317_eq_prod_range hn]
      apply Finset.prod_le_prod'
      intro j _
      split
      · exact le_rfl
      · exact fermat_pos j
    _ = 2 ^ (2 ^ k) - 1 := prod_fermat_range k
    _ < fermat k := Nat.lt_succ_of_le (Nat.sub_le _ _)

private theorem A001317_eq_mod_mul_fermat {n k : ℕ}
    (hle : 2 ^ k ≤ n) (hlt : n < 2 ^ (k + 1)) :
    A001317 n = A001317 (n % 2 ^ k) * fermat k := by
  rw [A001317_eq_prod_range hlt, Finset.prod_range_succ,
    if_pos (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hle hlt),
    A001317_eq_prod_range (Nat.mod_lt _ (Nat.two_pow_pos k))]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hj]

private theorem mod_two_pow_eq_sub {n k : ℕ} (hle : 2 ^ k ≤ n) (hlt : n < 2 ^ (k + 1)) :
    n % 2 ^ k = n - 2 ^ k := by
  rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt]
  rw [pow_succ] at hlt
  omega

private theorem A001317_lt_of_lt_of_lt_two_pow (k : ℕ) {m n : ℕ}
    (hmn : m < n) (hn : n < 2 ^ k) : A001317 m < A001317 n := by
  induction k generalizing m n with
  | zero => simp only [pow_zero] at hn; omega
  | succ k ih =>
      by_cases hn' : n < 2 ^ k
      · exact ih hmn hn'
      have hn' := Nat.le_of_not_gt hn'
      rw [A001317_eq_mod_mul_fermat hn' hn]
      by_cases hm : m < 2 ^ k
      · have hpos : 1 ≤ A001317 (n % 2 ^ k) := A001317_pos _
        exact (A001317_lt_fermat hm).trans_le (by
          simpa only [one_mul] using Nat.mul_le_mul_right (fermat k) hpos)
      have hm' := Nat.le_of_not_gt hm
      have hmk := hmn.trans hn
      rw [A001317_eq_mod_mul_fermat hm' hmk]
      refine Nat.mul_lt_mul_of_pos_right (ih ?_ (Nat.mod_lt _ (Nat.two_pow_pos k))) (fermat_pos k)
      rw [mod_two_pow_eq_sub hm' hmk, mod_two_pow_eq_sub hn' hn]
      omega

/-- Binary order agrees with the order of the Fermat products. -/
theorem A001317_strictMono : StrictMono A001317 := by
  intro m n hmn
  exact A001317_lt_of_lt_of_lt_two_pow _ hmn (Nat.lt_pow_succ_log_self Nat.one_lt_two n)

theorem A001317_strictMonoOn_lt_32 :
    ∀ m n, m < n → n < 32 → A001317 m < A001317 n :=
  fun _ _ hmn _ => A001317_strictMono hmn

theorem A001317_dvd_two_pow_32_sub_one {n : ℕ} (hn : n < 32) :
    A001317 n ∣ 2 ^ 32 - 1 := by
  rw [A001317_eq_prod_range (k := 5) (show n < 2 ^ 5 from hn), ← prod_fermat_range_5]
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  split
  · exact dvd_rfl
  · exact one_dvd _

/-- The five distinct Fermat prime factors give exactly 32 divisors. -/
theorem card_divisors_two_pow_32_sub_one : (2 ^ 32 - 1).divisors.card = 32 := by
  have h3 : Nat.Coprime 3 (5 * (17 * (257 * 65537))) := by decide
  have h5 : Nat.Coprime 5 (17 * (257 * 65537)) := by decide
  have h17 : Nat.Coprime 17 (257 * 65537) := by decide
  have h257 : Nat.Coprime 257 65537 := by decide
  have factor : 2 ^ 32 - 1 = (3 * (5 * (17 * (257 * 65537))) : ℕ) := by norm_num
  rw [factor, h3.card_divisors_mul, h5.card_divisors_mul, h17.card_divisors_mul,
    h257.card_divisors_mul]
  have primeCard {p : ℕ} (hp : Nat.Prime p) : p.divisors.card = 2 := by
    rw [hp.divisors]
    simp [hp.ne_one.symm]
  rw [primeCard (show Nat.Prime 3 from fermat_prime_0),
    primeCard (show Nat.Prime 5 from fermat_prime_1),
    primeCard (show Nat.Prime 17 from fermat_prime_2),
    primeCard (show Nat.Prime 257 from fermat_prime_3),
    primeCard (show Nat.Prime 65537 from fermat_prime_4)]

theorem image_A001317_eq_divisors :
    (Finset.range 32).image A001317 = (2 ^ 32 - 1).divisors := by
  apply Finset.eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr
      ⟨A001317_dvd_two_pow_32_sub_one (Finset.mem_range.mp hn), by norm_num⟩
  · rw [Finset.card_image_of_injective _ A001317_strictMono.injective,
      Finset.card_range, card_divisors_two_pow_32_sub_one]

/-- The binary Fermat products enumerate the entire sorted divisor list. -/
theorem A004729List_eq : A004729List = (List.range 32).map A001317 := by
  rw [A004729List, ← image_A001317_eq_divisors]
  let f : ℕ ↪ ℕ := ⟨A001317, A001317_strictMono.injective⟩
  change ((Finset.range 32).image f).sort = (List.range 32).map f
  have hf : StrictMonoOn f (↑(Finset.range 32) : Set ℕ) := A001317_strictMono.strictMonoOn _
  rw [← Finset.map_eq_image, ← hf.map_finsetSort, Finset.sort_range]

theorem A004729List_length : A004729List.length = 32 := by simp [A004729List_eq]

theorem A004729_eq_A001317 {n : ℕ} (hn : n < 32) : A004729 n = A001317 n := by
  rw [A004729, A004729List_eq, List.getD_eq_getElem _ _ (by simpa using hn)]
  simp

theorem A004729Option_eq_some {n : ℕ} (hn : n < 32) :
    A004729Option n = some (A001317 n) := by
  simp only [A004729Option, A004729List_eq, List.getElem?_map, List.getElem?_range hn,
    Option.map_some]

theorem A004729Option_eq_none {n : ℕ} (hn : 32 ≤ n) : A004729Option n = none :=
  List.getElem?_eq_none (A004729List_length.trans_le hn)

theorem A004729Option_32 : A004729Option 32 = none :=
  A004729Option_eq_none le_rfl

/-- The scaled divisor sequence agrees with A117998 at every index in its domain. -/
theorem A117998_eq_two_pow_mul_A004729 {n : ℕ} (hn : n < 32) :
    A117998 n = 2 ^ n * A004729 n := by
  rw [A117998, A004729_eq_A001317 hn]

theorem fermat_5_eq : fermat 5 = 641 * 6700417 := by norm_num [fermat]

theorem not_prime_fermat_5 : ¬ Nat.Prime (fermat 5) := by
  rw [fermat_5_eq]
  exact Nat.not_prime_mul (by decide) (by decide)

theorem A117998_32 : A117998 32 = 18446744078004518912 := by
  have h : A001317 32 = fermat 5 := by
    rw [A001317_eq_prod_range (k := 6) (by decide)]
    decide
  norm_num [A117998, h, fermat]

/-- `A004729` is zero-extended past its finite 32-element domain, returning `0` for `n ≥ 32`.
`A004729Option` captures that domain directly, so `A004729Option 32 = none`.
The term `A117998 32` is positive. -/
theorem A117998_ne_two_pow_mul_A004729_at_32 : A117998 32 ≠ 2 ^ 32 * A004729 32 := by
  rw [A117998_32, A004729, List.getD_eq_default _ _ A004729List_length.le, mul_zero]
  decide

/-! ### Proposition 4.3: The 54-term prime-difference impostor -/

/-- The predicate defining A137489. -/
def has26Divisors (N : ℕ) : Prop := N.divisors.card = 26

private instance : DecidablePred has26Divisors := fun N =>
  inferInstanceAs (Decidable (N.divisors.card = 26))

/-- The odd primes up to and including 257. -/
def oddPrimesLe257 : Finset ℕ := (Finset.Icc 3 257).filter Nat.Prime

/-- The zero-indexed increasing sequence of natural numbers with 26 divisors. -/
noncomputable def A137489 (j : ℕ) : ℕ := Nat.nth has26Divisors j

/-- The signed binomial transform of the odd primes. -/
noncomputable def A379542 (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) *
    (Nat.nth Nat.Prime (j + 1) : ℚ)

/-- The signed binomial transform of A137489 after division by its first term. -/
noncomputable def A137489_normBinom (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) *
    ((A137489 j : ℚ) / (A137489 0 : ℚ))

private theorem factors_of_26 {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * b = 26) :
    (a = 2 ∧ b = 13) ∨ (a = 13 ∧ b = 2) := by
  have hdivisors : (26 : ℕ).divisors = {1, 2, 13, 26} := by decide
  have hd : a ∈ (26 : ℕ).divisors := Nat.mem_divisors.mpr ⟨⟨b, h.symm⟩, by decide⟩
  rw [hdivisors] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> omega

private theorem not_three_factors_of_26 {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ¬ a * (b * c) ∣ 26 := by
  rintro ⟨d, hd⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by
    intro h
    subst d
    simp at hd)
  have hcd : 2 ≤ c * d := hc.trans (Nat.le_mul_of_pos_right c hdpos)
  have hbcd : 2 ≤ b * (c * d) :=
    hb.trans (Nat.le_mul_of_pos_right b (by omega))
  rw [mul_assoc a, mul_assoc b] at hd
  have hprime : Nat.Prime (b * (c * d)) := by
    rcases factors_of_26 ha hbcd hd.symm with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]; norm_num
    · rw [h]; norm_num
  exact Nat.not_prime_mul (by omega) (by omega) hprime

private theorem card_le_two_of_prod_eq_26 {s : Finset ℕ} {f : ℕ → ℕ}
    (hmin : ∀ p ∈ s, 2 ≤ f p) (hprod : ∏ p ∈ s, f p = 26) : s.card ≤ 2 := by
  by_contra! hcard
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp hcard
  have hsub : {p, q, r} ⊆ s := by
    simp [Finset.insert_subset_iff, hp, hq, hr]
  have hd := Finset.prod_dvd_prod_of_subset {p, q, r} s f hsub
  rw [hprod] at hd
  exact not_three_factors_of_26 (hmin p hp) (hmin q hq) (hmin r hr) (by
    simpa [Finset.prod_insert, hpq, hpr, hqr] using hd)

private theorem has26Divisors_prime_pow_mul {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    has26Divisors (p ^ 12 * q) := by
  have hcoprime : (p ^ 12).Coprime q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left _
  unfold has26Divisors
  rw [hcoprime.card_divisors_mul, Nat.divisors_prime_pow hp, hq.divisors]
  simp [hq.ne_one.symm]

/-- A natural number has 26 divisors exactly when it is a prime to the 25th power
or a prime to the 12th power times a different prime. -/
theorem has26Divisors_iff (N : ℕ) : has26Divisors N ↔
    (∃ p, Nat.Prime p ∧ N = p ^ 25) ∨
    (∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ N = p ^ 12 * q) := by
  constructor
  · intro h
    have hN : N ≠ 0 := by
      rintro rfl
      simp [has26Divisors, Nat.divisors_zero] at h
    have hcount : ∏ p ∈ N.primeFactors, (N.factorization p + 1) = 26 :=
      (Nat.card_divisors hN).symm.trans h
    have hmin (p : ℕ) (hp : p ∈ N.primeFactors) : 2 ≤ N.factorization p + 1 := by
      have hp' : p ∈ N.factorization.support := hp
      have hne := Finsupp.mem_support_iff.mp hp'
      omega
    have hprod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
      (Nat.factorization_prod_pow_eq_self hN).symm
    have hpos : 0 < N.primeFactors.card := by
      by_contra! h
      have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      simp [hempty] at hcount
    have hbound := card_le_two_of_prod_eq_26 hmin hcount
    rcases (show N.primeFactors.card = 1 ∨ N.primeFactors.card = 2 by omega) with h | h
    · obtain ⟨p, hs⟩ := Finset.card_eq_one.mp h
      have hp := Nat.prime_of_mem_primeFactors (show p ∈ N.primeFactors by simp [hs])
      rw [hs, Finset.prod_singleton] at hcount hprod
      exact Or.inl ⟨p, hp, hprod.trans (congrArg (p ^ ·) (by omega))⟩
    · obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp h
      have hp : p ∈ N.primeFactors := by simp [hs]
      have hq : q ∈ N.primeFactors := by simp [hs]
      simp only [hs, Finset.prod_insert, Finset.mem_singleton, hpq, not_false_eq_true,
        Finset.prod_singleton] at hcount hprod
      have hpair := factors_of_26 (hmin p hp) (hmin q hq) hcount
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hqp := Nat.prime_of_mem_primeFactors hq
      right
      rcases hpair with ⟨ep, eq⟩ | ⟨ep, eq⟩
      · refine ⟨q, p, hqp, hpp, hpq.symm, ?_⟩
        rw [hprod, show N.factorization p = 1 by omega, show N.factorization q = 12 by omega,
          pow_one, mul_comm]
      · refine ⟨p, q, hpp, hqp, hpq, ?_⟩
        rw [hprod, show N.factorization p = 12 by omega, show N.factorization q = 1 by omega,
          pow_one]
  · rintro (⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, hpq, rfl⟩)
    · unfold has26Divisors
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    · exact has26Divisors_prime_pow_mul hp hq hpq

theorem has26Divisors_3_pow_12_mul_2 : has26Divisors (3 ^ 12 * 2) :=
  has26Divisors_prime_pow_mul Nat.prime_three Nat.prime_two (by decide)

theorem has26Divisors_2_pow_12_mul_263 : has26Divisors (2 ^ 12 * 263) :=
  has26Divisors_prime_pow_mul Nat.prime_two (by norm_num) (by decide)

theorem three_pow_12_mul_2_lt_two_pow_12_mul_263 : 3 ^ 12 * 2 < (2 ^ 12 * 263 : ℕ) := by
  norm_num

private theorem prime_le_257_of_lt_263 {q : ℕ} (hp : Nat.Prime q) (hq : q < 263) : q ≤ 257 := by
  by_contra! h
  rcases (show q = 258 ∨ q = 259 ∨ q = 260 ∨ q = 261 ∨ q = 262 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

/-- The numbers with 26 divisors below `3 ^ 12 * 2` are the scaled odd primes up to 257. -/
theorem has26Divisors_lt_iff (N : ℕ) :
    (has26Divisors N ∧ N < 3 ^ 12 * 2) ↔
      ∃ q, Nat.Prime q ∧ 2 < q ∧ q ≤ 257 ∧ N = 2 ^ 12 * q := by
  constructor
  · rintro ⟨h, hN⟩
    rcases (has26Divisors_iff N).mp h with ⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, hpq, rfl⟩
    · exact (hN.not_ge ((show 3 ^ 12 * 2 ≤ (2 : ℕ) ^ 25 by norm_num).trans
        (Nat.pow_le_pow_left hp.two_le _))).elim
    · have hp2 : p = 2 := by
        by_contra hne
        have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hne)
        exact hN.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_left hp3 _) hq.two_le)
      subst p
      have hq263 : q < 263 := by
        norm_num at hN
        omega
      exact ⟨q, hq, lt_of_le_of_ne hq.two_le hpq, prime_le_257_of_lt_263 hq hq263, rfl⟩
  · rintro ⟨q, hq, hq2, hq257, rfl⟩
    exact ⟨has26Divisors_prime_pow_mul Nat.prime_two hq hq2.ne,
      (Nat.mul_le_mul_left (2 ^ 12) hq257).trans_lt (by norm_num)⟩

theorem card_oddPrimesLe257 : oddPrimesLe257.card = 54 := by decide +kernel

theorem filter_has26Divisors_range_eq :
    (Finset.range (3 ^ 12 * 2)).filter (fun N => N.divisors.card = 26) =
      oddPrimesLe257.image (fun q => 2 ^ 12 * q) := by
  ext N
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, oddPrimesLe257, Finset.mem_Icc]
  change (_ ∧ has26Divisors N) ↔ _
  rw [and_comm, has26Divisors_lt_iff]
  constructor
  · rintro ⟨q, hq, hlo, hhi, rfl⟩
    exact ⟨q, ⟨⟨hlo, hhi⟩, hq⟩, rfl⟩
  · rintro ⟨q, ⟨⟨hlo, hhi⟩, hq⟩, rfl⟩
    exact ⟨q, hq, hlo, hhi, rfl⟩

private theorem two_pow_12_mul_injective : Function.Injective (fun q : ℕ => 2 ^ 12 * q) :=
  mul_right_injective₀ (by norm_num)

theorem card_has26Divisors_lt :
    ((Finset.range (3 ^ 12 * 2)).filter (fun N => N.divisors.card = 26)).card = 54 := by
  rw [filter_has26Divisors_range_eq,
    Finset.card_image_of_injective _ two_pow_12_mul_injective, card_oddPrimesLe257]

theorem infinite_has26Divisors : Set.Infinite {N : ℕ | has26Divisors N} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max 3 (N + 1))
  have hq2 : 2 < q := (le_max_left 3 (N + 1)).trans hq
  refine ⟨2 ^ 12 * q, has26Divisors_prime_pow_mul Nat.prime_two hprime hq2.ne, ?_⟩
  calc
    N < q := (le_max_right 3 (N + 1)).trans hq
    _ ≤ 2 ^ 12 * q := by
      simpa only [one_mul] using Nat.mul_le_mul_right q (by norm_num : 1 ≤ (2 : ℕ) ^ 12)

private theorem filter_primes_range_eq_insert {q : ℕ} (hlo : 2 < q) (hhi : q ≤ 263) :
    (Finset.range q).filter Nat.Prime =
      insert 2 (oddPrimesLe257.filter (· < q)) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, oddPrimesLe257, Finset.mem_Icc]
  constructor
  · rintro ⟨hpq, hp⟩
    rcases eq_or_lt_of_le hp.two_le with rfl | hp2
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨⟨hp2, prime_le_257_of_lt_263 hp (hpq.trans_le hhi)⟩, hp⟩, hpq⟩
  · rintro (rfl | ⟨⟨_, hp⟩, hpq⟩)
    · exact ⟨hlo, Nat.prime_two⟩
    · exact ⟨hpq, hp⟩

private theorem count_primes_eq_card_odd_filter_add_one {q : ℕ} (hlo : 2 < q) (hhi : q ≤ 263) :
    Nat.count Nat.Prime q = (oddPrimesLe257.filter (· < q)).card + 1 := by
  rw [Nat.count_eq_card_filter_range, filter_primes_range_eq_insert hlo hhi,
    Finset.card_insert_of_notMem]
  simp [oddPrimesLe257]

/-- The first prime after the 54 odd primes up to 257 is 263. -/
theorem nth_prime_55 : Nat.nth Nat.Prime 55 = 263 := by
  have hall : oddPrimesLe257.filter (· < 263) = oddPrimesLe257 := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans_lt (by decide)
  have hcount := count_primes_eq_card_odd_filter_add_one (q := 263) (by decide) le_rfl
  rw [hall, card_oddPrimesLe257] at hcount
  rw [← (show Nat.count Nat.Prime 263 = 55 from hcount)]
  exact Nat.nth_count (by norm_num)

private theorem count_has26Divisors_at_scaled_prime {q : ℕ} (hq : q ≤ 257) :
    Nat.count has26Divisors (2 ^ 12 * q) = (oddPrimesLe257.filter (· < q)).card := by
  have hbound : 2 ^ 12 * q < (3 ^ 12 * 2 : ℕ) :=
    (Nat.mul_le_mul_left (2 ^ 12) hq).trans_lt (by norm_num)
  have hfilter : (Finset.range (2 ^ 12 * q)).filter has26Divisors =
      ((Finset.range (3 ^ 12 * 2)).filter (fun N => N.divisors.card = 26)).filter
        (· < 2 ^ 12 * q) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hlt, h⟩ => ⟨⟨hlt.trans hbound, h⟩, hlt⟩,
      fun ⟨⟨_, h⟩, hlt⟩ => ⟨hlt, h⟩⟩
  rw [Nat.count_eq_card_filter_range, hfilter, filter_has26Divisors_range_eq,
    Finset.filter_image, Finset.card_image_of_injective _ two_pow_12_mul_injective]
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.mul_lt_mul_left (Nat.two_pow_pos 12)]

/-- The first 54 terms of A137489 are the odd primes multiplied by `2 ^ 12`. -/
theorem A137489_eq_two_pow_12_mul_prime {j : ℕ} (hj : j < 54) :
    A137489 j = 2 ^ 12 * Nat.nth Nat.Prime (j + 1) := by
  let q := Nat.nth Nat.Prime (j + 1)
  change A137489 j = 2 ^ 12 * q
  have hmono := Nat.nth_strictMono Nat.infinite_setOf_prime
  have hp : Nat.Prime q := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
  have hq2 : 2 < q := by simpa only [Nat.nth_prime_zero_eq_two] using hmono (Nat.zero_lt_succ j)
  have hq263 : q < 263 := by rw [← nth_prime_55]; exact hmono (by omega)
  have hq257 := prime_le_257_of_lt_263 hp hq263
  have hcount := count_primes_eq_card_odd_filter_add_one hq2 hq263.le
  rw [show Nat.count Nat.Prime q = j + 1 from Nat.count_nth_of_infinite Nat.infinite_setOf_prime _]
    at hcount
  have hindex : Nat.count has26Divisors (2 ^ 12 * q) = j := by
    rw [count_has26Divisors_at_scaled_prime hq257]
    omega
  rw [A137489, ← hindex]
  exact Nat.nth_count (has26Divisors_prime_pow_mul Nat.prime_two hp hq2.ne)

theorem A137489_zero : A137489 0 = 12288 := by
  rw [A137489_eq_two_pow_12_mul_prime (by decide), Nat.nth_prime_one_eq_three]
  norm_num

/-- The first term outside the scaled-prime prefix is `3 ^ 12 * 2`. -/
theorem A137489_54 : A137489 54 = 3 ^ 12 * 2 := by
  have hcount : Nat.count has26Divisors (3 ^ 12 * 2) = 54 := by
    rw [Nat.count_eq_card_filter_range]
    exact card_has26Divisors_lt
  rw [A137489, ← hcount]
  exact Nat.nth_count has26Divisors_3_pow_12_mul_2

private theorem A137489_normalized_term {j : ℕ} (hj : j < 54) :
    (A137489 j : ℚ) / (A137489 0 : ℚ) = (Nat.nth Nat.Prime (j + 1) : ℚ) / 3 := by
  rw [A137489_eq_two_pow_12_mul_prime hj, A137489_zero, Nat.cast_mul, Nat.cast_pow]
  ring

/-- The normalized transform agrees with one third of A379542 through index 53. -/
theorem A137489_normBinom_eq_A379542_div_3 {k : ℕ} (hk : k < 54) :
    A137489_normBinom k = A379542 k / 3 := by
  unfold A137489_normBinom A379542
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [A137489_normalized_term ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hk),
    mul_div_assoc]

theorem discrepancy_at_54_arith :
    ((3 ^ 12 * 2 : ℚ) - (2 ^ 12 * 263 : ℚ)) / 12288 = -7183 / 6144 := by
  norm_num

/-- At index 54 all earlier summands cancel and the last term gives the discrepancy. -/
theorem A137489_normBinom_sub_A379542_at_54 :
    A137489_normBinom 54 - A379542 54 / 3 = -7183 / 6144 := by
  unfold A137489_normBinom A379542
  rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero, zero_add, A137489_54, A137489_zero, nth_prime_55]
  · convert discrepancy_at_54_arith using 1
    norm_num
  · intro j hj
    rw [A137489_normalized_term (Finset.mem_range.mp hj), mul_div_assoc, sub_self]

end OEISRosetta
