import PaperA.Universal
import PaperA.Integer2

/-!
# The analytic expansion (Theorem 5.1, analyticity and first four coefficients; Corollary 5.10, parts (1) and (3))

`k ≥ 1` is an integer, `g` the extremal function of order `k`, and `W` its polynomial (Theorem 4.2).
-/

open Filter Topology Asymptotics

namespace DiscreteSmoothing.Limit

/-! ## Polynomials with positive roots -/

section
open Polynomial

lemma prod_one_add_coeff {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (j : ℕ) : 0 ≤ (∏ i, (1 + C (c i) * X)).coeff j := by
  suffices h : ∀ s : Finset (Fin n), ∀ j, 0 ≤ (∏ i ∈ s, (1 + C (c i) * X)).coeff j from h Finset.univ j
  intro s
  induction s using Finset.induction_on with
  | empty => intro j; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
  | insert a s ha ih =>
    intro j
    rw [Finset.prod_insert ha, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul]
    refine add_nonneg (ih j) (mul_nonneg (hc a) ?_)
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul]; exact ih j

/-- A polynomial with nonnegative coefficients: one term is at most the value. -/
lemma term_le_eval {R : ℝ[X]} (h : ∀ j, 0 ≤ R.coeff j) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : R.coeff j * x ^ j ≤ R.eval x := by
  rw [eval_eq_sum_range]
  by_cases hj : j ∈ Finset.range (R.natDegree + 1)
  · exact Finset.single_le_sum (f := fun j => R.coeff j * x ^ j) (fun i _ => mul_nonneg (h i) (pow_nonneg hx i)) hj
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj), zero_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (pow_nonneg hx i)

lemma eval_mono {R : ℝ[X]} (h : ∀ j, 0 ≤ R.coeff j) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : R.eval x ≤ R.eval y := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (h i)

/-- For `P` with `P(0) = 1` and `n = deg P` positive roots, `P(-x)` has nonnegative coefficients. -/
lemma flipped {n : ℕ} {P : ℝ[X]} (hd : P.natDegree = n) {y : Fin n → ℝ} (hy : Function.Injective y) (hy0 : ∀ i, 0 < y i)
    (hz : ∀ i, P.eval (y i) = 0) (h1 : P.eval 0 = 1) :
    ∃ R : ℝ[X], (∀ j, 0 ≤ R.coeff j) ∧ (∀ j, |P.coeff j| = R.coeff j) ∧ ∀ x, R.eval x = P.eval (-x) := by
  have h2 := SmoothProof.poly_eq_C_mul_prod_of_roots hd hy hz
  have h3 : P.leadingCoeff * ∏ i, (-(y i)) = 1 := by
    rw [← h1]; conv_rhs => rw [h2]
    simp [eval_prod]
  have hR : ∀ x, (∏ i, (1 + C ((y i)⁻¹) * X)).eval x = P.eval (-x) := by
    intro x
    conv_rhs => rw [h2]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_add, eval_one]
    calc _ = (P.leadingCoeff * ∏ i, (-(y i))) * ∏ i, (1 + (y i)⁻¹ * x) := by rw [h3, one_mul]
      _ = _ := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have := (hy0 i).ne'
        field_simp; ring
  have hc := prod_one_add_coeff (fun i => (y i)⁻¹) fun i => (inv_pos.mpr (hy0 i)).le
  refine ⟨_, hc, fun j => ?_, hR⟩
  have h4 : (∏ i, (1 + C ((y i)⁻¹) * X)) = P.comp (C (-1) * X) := by
    refine Polynomial.funext fun x => ?_
    rw [hR, eval_comp]; simp
  rw [← abs_of_nonneg (hc j), h4, comp_C_mul_X_coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]

lemma ser_poly (p : ℝ[X]) : ser (fun j => p.coeff j) = ((p.map Complex.ofRealHom : ℂ[X]) : PowerSeries ℂ) := by
  ext j; rw [coeff_ser, Polynomial.coeff_coe, coeff_map]; rfl

/-- The finite identity, for the coefficient sequences. -/
lemma solves_finite {k : ℕ} (hk : 1 ≤ k) {ε E : ℝ} {P W : ℝ[X]} (hW : W.Monic) (hWd : W.natDegree = k - 1) (h1 : P.eval 0 = 1)
    (hid : ∀ z : ℝ, E ^ 2 - (z ^ k * P.eval (ε * z ^ 2)) ^ 2 =
      (2 * (critPoly ((k : ℝ) / 2) P).eval (ε * z ^ 2)) ^ 2 * (1 - ε * z ^ 2) * W.eval (z ^ 2)) :
    Solves (k - 1) ε (E ^ 2) (fun i => W.coeff i) (fun j => P.coeff j * ε ^ j) := by
  have hkq : k - 1 + 1 = k := by omega
  have hkr : (((k - 1 : ℕ) : ℝ) + 1) = k := by exact_mod_cast hkq
  refine ⟨by rw [← hWd]; exact hW, fun i hi => coeff_eq_zero_of_natDegree_lt (by omega), ?_, ?_⟩
  · rw [pow_zero, mul_one, coeff_zero_eq_eval_zero, h1]
  · have hP' : (fun j => P.coeff j * ε ^ j) = fun j => (P.comp (C ε * X)).coeff j := by
      funext j; rw [comp_C_mul_X_coeff]
    have hD' : (fun j : ℕ => (((k - 1 : ℕ) : ℝ) + 1 + 2 * j) * (P.coeff j * ε ^ j)) =
        fun j => (C 2 * (critPoly ((k : ℝ) / 2) P).comp (C ε * X)).coeff j := by
      funext j; rw [coeff_C_mul, comp_C_mul_X_coeff, critPoly_coeff, hkr]; ring
    have hpoly : C (E ^ 2) - X ^ k * (P.comp (C ε * X)) ^ 2 =
        (C 2 * (critPoly ((k : ℝ) / 2) P).comp (C ε * X)) ^ 2 * ((1 - C ε * X) * W) := by
      refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℝ)) ^ 2) (fun a b hab => ?_)
        fun n => ?_)
      · have := (sq_eq_sq₀ (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg b)).mp hab; exact_mod_cast this
      · have := hid n
        simp only [Set.mem_setOf_eq, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_comp, eval_one]
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul] at this
        linear_combination this
    rw [hD', hP', ser_poly, ser_poly, ser_poly, hkq]
    have h2 := congrArg (fun p : ℝ[X] => ((p.map Complex.ofRealHom : ℂ[X]) : PowerSeries ℂ)) hpoly
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, map_C, map_X, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, Complex.ofRealHom_eq_coe] at h2 ⊢
    exact h2

end

lemma eps_tendsto (k : ℕ) : Tendsto (fun n : ℕ => ((2 * n + k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (2 * n + k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hN)

/-- The coefficients of the finite extremal polynomials decay faster than every geometric sequence, uniformly in `n`. -/
lemma finite_decay {k : ℕ} (hk : 1 ≤ k) {P : ℕ → Polynomial ℝ} (hP : ∀ n, IsPolyMin ((k : ℝ) / 2) n (P n)) {S : ℝ} (hS : 0 < S) :
    ∃ B : ℝ, ∀ n j, |(P n).coeff j * (((2 * n + k : ℝ) ^ 2)⁻¹) ^ j| * S ^ j ≤ B := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨B, _, hB0, _, hB, _⟩ := uniform_bounds hk0
  refine ⟨B * Real.exp (2 * Real.sqrt S), fun n j => ?_⟩
  obtain ⟨y, t, hd⟩ := exists_minData hk0 n (hP n)
  obtain ⟨R, hR0, hRc, hRe⟩ := flipped hd.deg hd.ymono.injective (fun i => (hd.ypos i).1) (fun i => (hd.zeros _).mpr ⟨i, rfl⟩) (hP n).one
  set ε : ℝ := ((2 * n + k : ℝ) ^ 2)⁻¹ with hε
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hM0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set M : ℝ := (n : ℝ) + 1 with hM
  set s : ℝ := (2 * M)⁻¹ * (2 * Real.sqrt S) with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : ε * S ≤ Real.sinh s ^ 2 := by
    have h2 : s ^ 2 = (M ^ 2)⁻¹ * S := by
      rw [hs, mul_pow, mul_pow 2 (Real.sqrt S), Real.sq_sqrt hS.le]; field_simp
    have h3 : s ≤ Real.sinh s := Real.self_le_sinh_iff.mpr hs0
    have h4 : ε ≤ (M ^ 2)⁻¹ := by
      rw [hε]
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hM0.le ?_ 2)
      rw [hM]; linarith
    calc ε * S ≤ (M ^ 2)⁻¹ * S := by gcongr
      _ = s ^ 2 := h2.symm
      _ ≤ _ := pow_le_pow_left₀ hs0 h3 2
  have h5 : (P n).eval (-Real.sinh s ^ 2) ≤ B * Real.exp (2 * Real.sqrt S) := by
    have hty : ExpTypeLE 1 (gfun (P n) M) := gfun_type (hP n).deg hM0 (by rw [hM]; linarith)
    have h6 := ExpTypeLE.norm_le zero_le_one hty (hB n (P n) (hP n)) ((2 * Real.sqrt S : ℝ) * Complex.I)
    rw [gfun_imag, Complex.norm_real] at h6
    have h7 : (((2 * Real.sqrt S : ℝ) : ℂ) * Complex.I).im = 2 * Real.sqrt S := by simp
    rw [h7, one_mul, abs_of_nonneg (by positivity)] at h6
    exact (le_abs_self _).trans h6
  calc |(P n).coeff j * ε ^ j| * S ^ j = R.coeff j * (ε * S) ^ j := by
        rw [abs_mul, hRc, abs_of_pos (pow_pos hε0 j), mul_pow]; ring
    _ ≤ R.eval (ε * S) := term_le_eval hR0 (by positivity) j
    _ ≤ R.eval (Real.sinh s ^ 2) := eval_mono hR0 (by positivity) h1
    _ = (P n).eval (-Real.sinh s ^ 2) := by rw [hRe]
    _ ≤ _ := h5

/-- The finite problems of the first class form an admissible sequence. -/
lemma class1_admissible {k : ℕ} (hk : 1 ≤ k) {g : ℂ → ℂ} (hg : IsExtremal k .class1 g) {W : Polynomial ℝ}
    (hW : ∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2))
    {P Wn : ℕ → Polynomial ℝ} (hP : ∀ n, IsPolyMin ((k : ℝ) / 2) n (P n)) (hWm : ∀ n, (Wn n).Monic) (hWd : ∀ n, (Wn n).natDegree = k - 1)
    (hid : ∀ (n : ℕ) (z : ℝ), (((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) ^ 2 - (phiPoly k n (P n)).eval z ^ 2 =
      (2 * (critPoly ((k : ℝ) / 2) (P n)).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2)) ^ 2 *
        (1 - ((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) * (Wn n).eval (z ^ 2)) :
    Admissible (k - 1) (fun i => W.coeff i) (fun n => ((2 * n + k : ℝ) ^ 2)⁻¹) (fun n => (((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) ^ 2)
      (fun n i => (Wn n).coeff i) (fun n j => (P n).coeff j * (((2 * n + k : ℝ) ^ 2)⁻¹) ^ j) := by
  obtain ⟨W', _, _, _, huniq, _, _, hconv⟩ := integer_order hk hg
  obtain rfl : W = W' := huniq W hW
  refine ⟨Eventually.of_forall fun n => solves_finite hk (hWm n) (hWd n) (hP n).one fun z => ?_, eps_tendsto k,
    hconv P Wn hP hWm hWd hid, fun S hS => ?_⟩
  · have := hid n z
    rwa [phiPoly_eval] at this
  · obtain ⟨B, hB⟩ := finite_decay hk hP hS
    exact ⟨B, Eventually.of_forall hB⟩

/-- Theorem 5.1 together with the statement for every admissible sequence, which is used for Theorem 6.1. -/
theorem expansion_core {k : ℕ} (hk : 1 ≤ k) {g : ℂ → ℂ} (hg : IsExtremal k .class1 g) {W : Polynomial ℝ}
    (hW : ∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2)) :
    ∃ (Ω : ℕ → ℝ → ℝ) (𝓔 : ℝ → ℝ), (∀ i, AnalyticAt ℝ (Ω i) 0) ∧ (∀ i, Ω i 0 = W.coeff i) ∧
      (∀ i, deriv (Ω i) 0 = ((k : ℝ) - i) * ((if k = 1 then 0 else W.coeff (k - 2)) * W.coeff i -
        (if i = 0 then 0 else W.coeff (i - 1))) / 3) ∧
      (∀ (P Wn : ℕ → Polynomial ℝ), (∀ n, IsPolyMin ((k : ℝ) / 2) n (P n)) → (∀ n, (Wn n).Monic) → (∀ n, (Wn n).natDegree = k - 1) →
        (∀ (n : ℕ) (z : ℝ), (((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) ^ 2 - (phiPoly k n (P n)).eval z ^ 2 =
          (2 * (critPoly ((k : ℝ) / 2) (P n)).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2)) ^ 2 *
            (1 - ((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) * (Wn n).eval (z ^ 2)) →
        ∀ᶠ n : ℕ in atTop, ∀ i, (Wn n).coeff i = Ω i (((2 * n + k : ℝ) ^ 2)⁻¹)) ∧
      (∀ (ε' E2' : ℕ → ℝ) (w' g' : ℕ → ℕ → ℝ), Admissible (k - 1) (fun i => W.coeff i) ε' E2' w' g' →
        ∀ᶠ n in atTop, ∀ i, w' n i = Ω i (ε' n)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), 𝓔 ε = k * Real.sqrt (Ω 0 ε)) ∧
      AnalyticAt ℝ 𝓔 0 ∧ 𝓔 0 = limitConst k .class1 ∧
      (∀ᶠ n : ℕ in atTop, ((n : ℝ) + k / 2) ^ k * finiteConst k n .class1 = 𝓔 (((2 * n + k : ℝ) ^ 2)⁻¹)) ∧
      deriv 𝓔 0 / 𝓔 0 = k * (if k = 1 then 0 else W.coeff (k - 2)) / 6 ∧
      (fun ε => Real.log (𝓔 ε / 𝓔 0) - k * logSeries (wt (k - 1) W.coeff 1) (wt (k - 1) W.coeff 2) (wt (k - 1) W.coeff 3)
        (wt (k - 1) W.coeff 4) ε) =O[𝓝 0] (fun ε : ℝ => ε ^ 5) ∧
      ∀ (a : ℕ → ℕ → ℝ) (V : ℕ → PowerSeries ℝ), V 0 = PowerSeries.mk (fun i => W.coeff i) → Flows (k - 1) a V → (∀ μ, Shapes (k - 1) μ V) →
        ∀ μ, (∀ i, (fun ε => Ω i ε - ∑ r ∈ Finset.range (μ + 1), ε ^ r * PowerSeries.coeff i (wr V r)) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1)) ∧
          (fun ε => Real.log (𝓔 ε / 𝓔 0) + k * ∑ r ∈ Finset.range μ, a r 0 / (r + 1) * ε ^ (r + 1))
            =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkr : (((k - 1 : ℕ) : ℝ) + 1) = k := by exact_mod_cast (by omega : k - 1 + 1 = k)
  obtain ⟨W', hW'm, hW'd, _, huniq, hpos, hE, _⟩ := integer_order hk hg
  obtain rfl : W = W' := huniq W hW
  have hW0 : 0 < W.coeff 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hpos 0 le_rfl
  choose P hP using exists_polyMin (half_pos hk0)
  choose Wn hW1 hW2 _ hW4 hW5 _ _ _ _ _ _ using fun n => finite_shape hk (hP n)
  obtain ⟨Ω, hΩa, hΩ0, hΩ, hΩd, hΩl, hΩall⟩ := universal hW0.ne' (class1_admissible hk hg hW hP hW1 hW2 hW4)
  have hwif : (if k - 1 = 0 then (0 : ℝ) else W.coeff (k - 1 - 1)) = if k = 1 then 0 else W.coeff (k - 2) := by
    by_cases h : k = 1
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (by omega)]; congr 1
  have hs : AnalyticAt ℝ Real.sqrt (Ω 0 0) := by rw [hΩ0]; exact (Real.contDiffAt_sqrt hW0.ne').analyticAt
  have hd0 : deriv (Ω 0) 0 = k * (if k = 1 then 0 else W.coeff (k - 2)) / 3 * W.coeff 0 := by
    rw [hΩd 0, hwif, hkr, Nat.cast_zero, ite_eq_left (rfl : 0 = 0)]; ring
  refine ⟨Ω, fun ε => k * Real.sqrt (Ω 0 ε), hΩa, hΩ0, fun i => by rw [hΩd i, hwif, hkr], fun P Wn hP h1 h2 h3 =>
    hΩ _ _ _ _ (class1_admissible hk hg hW hP h1 h2 h3), hΩ, Eventually.of_forall fun _ => rfl,
    analyticAt_const.mul (AnalyticAt.comp (g := Real.sqrt) (f := Ω 0) hs (hΩa 0)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hΩ0]; rw [Polynomial.coeff_zero_eq_eval_zero, hE]
  · filter_upwards [hΩ _ _ _ _ (class1_admissible hk hg hW hP hW1 hW2 hW4)] with n hn
    rw [hW5 n, ← hn 0, Polynomial.coeff_zero_eq_eval_zero]
  · have h1 : HasDerivAt (fun ε => k * Real.sqrt (Ω 0 ε)) (k * (deriv (Ω 0) 0 / (2 * Real.sqrt (Ω 0 0)))) 0 :=
      ((hΩa 0).differentiableAt.hasDerivAt.sqrt (by rw [hΩ0]; exact hW0.ne')).const_mul _
    rw [h1.deriv]
    beta_reduce
    rw [hd0, hΩ0]
    have h2 : 0 < Real.sqrt (W.coeff 0) := Real.sqrt_pos.mpr hW0
    have h3 : W.coeff 0 = Real.sqrt (W.coeff 0) ^ 2 := (Real.sq_sqrt hW0.le).symm
    have key : ∀ w S Y : ℝ, 0 < S → Y = S ^ 2 → k * (k * w / 3 * Y / (2 * S)) = k * w / 6 * (k * S) := by
      intro w S Y hS hY
      subst hY; field_simp; try ring
    rw [div_eq_iff (mul_pos hk0 h2).ne']
    exact key _ _ _ h2 h3
  · have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < Ω 0 ε := by
      refine (hΩa 0).continuousAt.eventually (lt_mem_nhds ?_)
      rw [hΩ0]; exact hW0
    refine (hΩl.const_mul_left (1 / 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [h1] with ε hε
    have h2 : 0 < Real.sqrt (W.coeff 0) := Real.sqrt_pos.mpr hW0
    have h3 : k * Real.sqrt (Ω 0 ε) / (k * Real.sqrt (Ω 0 0)) = Real.sqrt (Ω 0 ε / W.coeff 0) := by
      rw [hΩ0, Real.sqrt_div hε.le, mul_div_mul_left _ _ hk0.ne']
    rw [h3, Real.log_sqrt (div_pos hε hW0).le, hkr]; ring
  · intro a V hV0 hV hs μ
    obtain ⟨hc, hl⟩ := hΩall a V hV0 hV hs μ
    refine ⟨hc, ?_⟩
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < Ω 0 ε := by
      refine (hΩa 0).continuousAt.eventually (lt_mem_nhds ?_)
      rw [hΩ0]; exact hW0
    refine (hl.const_mul_left (1 / 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [h1] with ε hε
    have h2 : 0 < Real.sqrt (W.coeff 0) := Real.sqrt_pos.mpr hW0
    have h3 : k * Real.sqrt (Ω 0 ε) / (k * Real.sqrt (Ω 0 0)) = Real.sqrt (Ω 0 ε / W.coeff 0) := by
      rw [hΩ0, Real.sqrt_div hε.le, mul_div_mul_left _ _ hk0.ne']
    rw [h3, Real.log_sqrt (div_pos hε hW0).le, hkr]; ring

/-- **Theorem 5.1 (analytic expansion), analyticity and the first four coefficients, with Corollary 5.10(1).** Let `k ≥ 1`, `g` the extremal
function of order `k`, and `W` the polynomial of Theorem 4.2. There are functions `Ω i`, analytic at `0`, with `Ω i 0 = W_i`, such that
for all large `n` the polynomial `W_ν` of every finite extremal polynomial (Lemma 5.2) has the coefficients `Ω i ((2n + k)^{-2})`, and
`(n + k/2)^k C_{k,n,1} = 𝓔((2n + k)^{-2})` with `𝓔 = k √(Ω 0)`, `𝓔(0) = E₁(k)` and `𝓔'(0)/𝓔(0) = k w/6`, where `w = w_{k-2}`
(`0` for `k = 1`). The last but one statement is the expansion of `log (𝓔(ε)/𝓔(0))` up to the
fourth order; the last one gives, with the unique `a` of `flow_recursion` (Proposition 5.8), the expansion of every `Ω i` and of
`log (𝓔(ε)/𝓔(0)) = -k ∑ P_r(0)/(r+1) ε^{r+1}` to every order; `wt (k - 1) W.coeff s` is the
coefficient `w_{k-1-s}` of `W`, and `0` for `s ≥ k`. The first-order term of `W_ν` is `W₁ = (X (X - w) W' - ((k - 1) X - k w) W)/3`: its coefficients are
`(k - i) (w W_i - W_{i-1})/3`. -/
theorem analytic_expansion {k : ℕ} (hk : 1 ≤ k) {g : ℂ → ℂ} (hg : IsExtremal k .class1 g) {W : Polynomial ℝ}
    (hW : ∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2)) :
    ∃ (Ω : ℕ → ℝ → ℝ) (𝓔 : ℝ → ℝ), (∀ i, AnalyticAt ℝ (Ω i) 0) ∧ (∀ i, Ω i 0 = W.coeff i) ∧
      (∀ i, deriv (Ω i) 0 = ((k : ℝ) - i) * ((if k = 1 then 0 else W.coeff (k - 2)) * W.coeff i -
        (if i = 0 then 0 else W.coeff (i - 1))) / 3) ∧
      (∀ (P Wn : ℕ → Polynomial ℝ), (∀ n, IsPolyMin ((k : ℝ) / 2) n (P n)) → (∀ n, (Wn n).Monic) → (∀ n, (Wn n).natDegree = k - 1) →
        (∀ (n : ℕ) (z : ℝ), (((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) ^ 2 - (phiPoly k n (P n)).eval z ^ 2 =
          (2 * (critPoly ((k : ℝ) / 2) (P n)).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2)) ^ 2 *
            (1 - ((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) * (Wn n).eval (z ^ 2)) →
        ∀ᶠ n : ℕ in atTop, ∀ i, (Wn n).coeff i = Ω i (((2 * n + k : ℝ) ^ 2)⁻¹)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), 𝓔 ε = k * Real.sqrt (Ω 0 ε)) ∧
      AnalyticAt ℝ 𝓔 0 ∧ 𝓔 0 = limitConst k .class1 ∧
      (∀ᶠ n : ℕ in atTop, ((n : ℝ) + k / 2) ^ k * finiteConst k n .class1 = 𝓔 (((2 * n + k : ℝ) ^ 2)⁻¹)) ∧
      deriv 𝓔 0 / 𝓔 0 = k * (if k = 1 then 0 else W.coeff (k - 2)) / 6 ∧
      (fun ε => Real.log (𝓔 ε / 𝓔 0) - k * logSeries (wt (k - 1) W.coeff 1) (wt (k - 1) W.coeff 2) (wt (k - 1) W.coeff 3)
        (wt (k - 1) W.coeff 4) ε) =O[𝓝 0] (fun ε : ℝ => ε ^ 5) ∧
      ∀ (a : ℕ → ℕ → ℝ) (V : ℕ → PowerSeries ℝ), V 0 = PowerSeries.mk (fun i => W.coeff i) → Flows (k - 1) a V → (∀ μ, Shapes (k - 1) μ V) →
        ∀ μ, (∀ i, (fun ε => Ω i ε - ∑ r ∈ Finset.range (μ + 1), ε ^ r * PowerSeries.coeff i (wr V r)) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1)) ∧
          (fun ε => Real.log (𝓔 ε / 𝓔 0) + k * ∑ r ∈ Finset.range μ, a r 0 / (r + 1) * ε ^ (r + 1))
            =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by
  obtain ⟨Ω, 𝓔, h1, h2, h3, h4, _, h5⟩ := expansion_core hk hg hW
  exact ⟨Ω, 𝓔, h1, h2, h3, h4, h5⟩

/-- **Corollary 5.10(3).** `w_{k-2} ≥ 0` for `k ≥ 2`. -/
theorem w_nonneg {k : ℕ} (hk : 2 ≤ k) {g : ℂ → ℂ} (hg : IsExtremal k .class1 g) {W : Polynomial ℝ}
    (hW : ∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2)) :
    0 ≤ W.coeff (k - 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨_, 𝓔, _, _, _, _, _, ha, h0, hn, hd, _⟩ := analytic_expansion (by omega) hg hW
  have hE := limitConst_pos hk0 .class1
  have h1 : 0 ≤ deriv 𝓔 0 := by
    have h2 := ha.differentiableAt.hasDerivAt.tendsto_slope
    have h3 : Tendsto (fun n : ℕ => ((2 * n + k : ℝ) ^ 2)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨eps_tendsto k, Eventually.of_forall fun n => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
    refine ge_of_tendsto (h2.comp h3) ?_
    filter_upwards [hn] with n hn
    simp only [Function.comp, slope_def_field, sub_zero]
    refine div_nonneg ?_ (by positivity)
    have h4 := theoremA_part1_integer k (by omega) n
    rw [Real.rpow_natCast, hn] at h4
    rw [h0]; linarith
  rw [ite_eq_right (by omega), div_eq_iff (by rw [h0]; exact hE.ne'), h0] at hd
  rw [hd] at h1
  by_contra hneg
  push Not at hneg
  have : (k : ℝ) * W.coeff (k - 2) / 6 * limitConst k .class1 < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) hE
  linarith

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.analytic_expansion
#print axioms DiscreteSmoothing.Limit.w_nonneg
