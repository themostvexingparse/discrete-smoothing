import PaperA.Stability
import PaperA.Montel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The finite extremal polynomials as entire functions, and the uniqueness argument

`gfun P M z = P(sin²(z/2M))`. For the minimizers of Lemma 3.4 these functions are uniformly bounded on the real line, and
`unique_of_stability` shows that a subsequential limit is the only extremal function of the limit problem.
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- `P(sin²(z/2M))`. -/
noncomputable def gfun (P : ℝ[X]) (M : ℝ) (z : ℂ) : ℂ := evalC P (Complex.sin (((2 * M)⁻¹ : ℝ) * z) ^ 2)

lemma gfun_ofReal (P : ℝ[X]) (M x : ℝ) : gfun P M (x : ℂ) = ((P.eval (Real.sin ((2 * M)⁻¹ * x) ^ 2) : ℝ) : ℂ) := by
  unfold gfun
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_pow, evalC_ofReal]

lemma gfun_neg (P : ℝ[X]) (M : ℝ) (z : ℂ) : gfun P M (-z) = gfun P M z := by
  unfold gfun; rw [mul_neg, Complex.sin_neg, neg_sq]

lemma gfun_zero (P : ℝ[X]) (M : ℝ) (h : P.eval 0 = 1) : gfun P M 0 = 1 := by
  have := gfun_ofReal P M 0
  simp only [Complex.ofReal_zero, mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, h,
    Complex.ofReal_one] at this
  exact this

lemma sin_sq_type {M : ℝ} (hM : 0 < M) : ExpTypeLE M⁻¹ (fun z : ℂ => Complex.sin (((2 * M)⁻¹ : ℝ) * z) ^ 2) := by
  have h1 := (cos_type M⁻¹).const_mul (-(1 / 2))
  rw [abs_of_pos (inv_pos.mpr hM)] at h1
  have h2 := ((ExpTypeLE.const (1 / 2)).mono (inv_pos.mpr hM).le).add h1
  have e : (fun z : ℂ => Complex.sin (((2 * M)⁻¹ : ℝ) * z) ^ 2) =
      fun z : ℂ => 1 / 2 + -(1 / 2) * Complex.cos ((M⁻¹ : ℝ) * z) := by
    funext z
    have h3 : ((M⁻¹ : ℝ) : ℂ) * z = 2 * (((2 * M)⁻¹ : ℝ) * z) := by
      push_cast
      have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp
    rw [h3, Complex.cos_two_mul, Complex.cos_sq']; ring
  rw [e]; exact h2

lemma gfun_type {P : ℝ[X]} {n : ℕ} (hd : P.natDegree ≤ n) {M : ℝ} (hM : 0 < M) (hn : (n : ℝ) ≤ M) :
    ExpTypeLE 1 (gfun P M) := by
  have e : gfun P M = fun z => ∑ i ∈ Finset.range (P.natDegree + 1),
      (P.coeff i : ℂ) * (Complex.sin (((2 * M)⁻¹ : ℝ) * z) ^ 2) ^ i := by
    funext z
    unfold gfun evalC
    rw [aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]
  rw [e]
  refine ExpTypeLE.sum _ _ zero_le_one fun i hi => ?_
  refine (((sin_sq_type hM).pow i).const_mul _).mono ?_
  have h1 : (i : ℝ) ≤ n := by
    have := Finset.mem_range.mp hi
    exact_mod_cast (by omega : i ≤ n)
  rw [← div_eq_mul_inv, div_le_one hM]; linarith

lemma sin_sq_mem (y : ℝ) : Real.sin y ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one y⟩

/-- The weighted bound in the variable `x`. -/
lemma gfun_weight {P : ℝ[X]} {n : ℕ} {a L M : ℝ} (hM : 0 < M) (h : PolyBound (a / 2) n P L) (x : ℝ) :
    |2 * M * Real.sin ((2 * M)⁻¹ * x)| ^ a * ‖gfun P M x‖ ≤ (2 * M) ^ a * L := by
  have h1 := h.le _ (sin_sq_mem ((2 * M)⁻¹ * x))
  have h2 : (Real.sin ((2 * M)⁻¹ * x) ^ 2) ^ (a / 2) = |Real.sin ((2 * M)⁻¹ * x)| ^ a := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have h0 : (0 : ℝ) < 2 * M := by linarith
  rw [h2] at h1
  rw [gfun_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h0, Real.mul_rpow h0.le (abs_nonneg _), mul_assoc]
  gcongr

/-- If every real point has a point at distance at most `1/(4e)` where `|g| ≤ A`, then `|g| ≤ 2A` on the real line. -/
lemma bound_from_near {g : ℂ → ℂ} (hg : ExpTypeLE 1 g) (hb : ∃ M₀ : ℝ, ∀ x : ℝ, ‖g x‖ ≤ M₀) {A : ℝ}
    (hA : ∀ x : ℝ, ∃ y : ℝ, |x - y| ≤ 2 * (1 / (8 * Real.exp 1)) ∧ ‖g y‖ ≤ A) (x : ℝ) : ‖g x‖ ≤ 2 * A := by
  obtain ⟨M₀, hM₀⟩ := hb
  have hbdd : BddAbove (Set.range fun x : ℝ => ‖g x‖) := ⟨M₀, by rintro _ ⟨x, rfl⟩; exact hM₀ x⟩
  set M : ℝ := ⨆ x : ℝ, ‖g x‖ with hM
  have hMle : ∀ x : ℝ, ‖g x‖ ≤ M := fun x => le_ciSup hbdd x
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMle 0)
  have hder := fun x : ℝ => hg.norm_deriv_le zero_le_one hMle x
  have hnear : ∀ x : ℝ, ‖g x‖ ≤ A + M / 4 := by
    intro x
    obtain ⟨y, hxy, hy⟩ := hA x
    have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ => g t) (deriv g y) y := fun y => (hg.diff y).hasDerivAt.comp_ofReal
    have h1 := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => g t) (f' := fun t : ℝ => deriv g t) (C := M * Real.exp 1)
      (fun y _ => (hd y).hasDerivWithinAt) (fun y _ => hder y) (Set.mem_univ y) (Set.mem_univ x)
    have h3 : M * Real.exp 1 * ‖x - y‖ ≤ M / 4 := by
      rw [Real.norm_eq_abs]
      calc M * Real.exp 1 * |x - y| ≤ M * Real.exp 1 * (2 * (1 / (8 * Real.exp 1))) := by gcongr
        _ = M / 4 := by field_simp; ring
    have h4 : ‖g x‖ ≤ ‖g x - g y‖ + ‖g y‖ := by simpa using norm_add_le (g x - g y) (g y)
    linarith
  have : M ≤ A + M / 4 := ciSup_le hnear
  linarith [hMle x]

lemma gfun_periodic (P : ℝ[X]) {M : ℝ} (hM : 0 < M) (y : ℝ) (m : ℤ) :
    gfun P M ((y - m * (2 * Real.pi * M) : ℝ) : ℂ) = gfun P M (y : ℂ) := by
  rw [gfun_ofReal, gfun_ofReal]
  have h1 : (2 * M)⁻¹ * (y - m * (2 * Real.pi * M)) = (2 * M)⁻¹ * y - m * Real.pi := by field_simp
  have h2 : Real.sin ((2 * M)⁻¹ * (y - m * (2 * Real.pi * M))) ^ 2 = Real.sin ((2 * M)⁻¹ * y) ^ 2 := by
    rw [h1, Real.sin_sub_int_mul_pi, mul_pow, ← sq_abs ((-1 : ℝ) ^ m)]; simp
  rw [h2]

/-- `|2M sin(y/2M)| ≥ 2|y|/π` for `|y| ≤ π M`. -/
lemma scaled_sin_lower {M y : ℝ} (hM : 0 < M) (hy : |y| ≤ Real.pi * M) :
    2 / Real.pi * |y| ≤ |2 * M * Real.sin ((2 * M)⁻¹ * y)| := by
  have hπ := Real.pi_pos
  have h2 : |(2 * M)⁻¹ * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  have h3 := Real.mul_abs_le_abs_sin h2
  rw [abs_mul (2 * M), abs_of_pos (by positivity : 0 < 2 * M)]
  calc 2 / Real.pi * |y| = 2 * M * (2 / Real.pi * |(2 * M)⁻¹ * y|) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * M)⁻¹)]; field_simp
    _ ≤ _ := by gcongr

/-- The constant of the uniform bound. -/
noncomputable def bigB (a S : ℝ) : ℝ := 2 * (S * (4 * Real.pi * Real.exp 1) ^ a)

/-- **The uniform bound on the real line.** -/
lemma gfun_bounded {a S : ℝ} (ha : 0 < a) {P : ℝ[X]} {n : ℕ} {L M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (h : PolyBound (a / 2) n P L) (hL : (2 * M) ^ a * L ≤ S) (x : ℝ) : ‖gfun P M x‖ ≤ bigB a S := by
  have hM0 : 0 < M := by linarith
  have hπ := Real.pi_pos
  have hδ : 0 < 1 / (8 * Real.exp 1) := by positivity
  have hδ1 : 1 / (8 * Real.exp 1) ≤ Real.pi * M := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : 1 / (8 * Real.exp 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h3 := Real.two_le_pi
    nlinarith
  have key : ∀ y : ℝ, |y| ≤ Real.pi * M → 1 / (8 * Real.exp 1) ≤ |y| → ‖gfun P M y‖ ≤ S * (4 * Real.pi * Real.exp 1) ^ a := by
    intro y hy1 hy2
    have h1 := (gfun_weight hM0 h y).trans hL
    have h4 : (4 * Real.pi * Real.exp 1)⁻¹ ≤ |2 * M * Real.sin ((2 * M)⁻¹ * y)| := by
      refine le_trans ?_ (scaled_sin_lower hM0 hy1)
      calc (4 * Real.pi * Real.exp 1)⁻¹ = 2 / Real.pi * (1 / (8 * Real.exp 1)) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have h5 : ((4 * Real.pi * Real.exp 1) ^ a)⁻¹ ≤ |2 * M * Real.sin ((2 * M)⁻¹ * y)| ^ a := by
      rw [← Real.inv_rpow (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h4 ha.le
    have h6 : ((4 * Real.pi * Real.exp 1) ^ a)⁻¹ * ‖gfun P M y‖ ≤ S :=
      (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans h1
    rwa [inv_mul_le_iff₀ (by positivity), mul_comm] at h6
  refine bound_from_near (gfun_type h.deg hM0 hn) ?_ (fun y => ?_) x
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) (SmoothProof.poly_continuous P).continuousOn
    exact ⟨C, fun y => by rw [gfun_ofReal, Complex.norm_real]; exact hC _ (sin_sq_mem _)⟩
  · set m : ℤ := round (y / (2 * Real.pi * M)) with hm
    set y' : ℝ := y - m * (2 * Real.pi * M) with hy'
    have hy1 : |y'| ≤ Real.pi * M := by
      have h1 := abs_sub_round (y / (2 * Real.pi * M))
      have h2 : y' = (y / (2 * Real.pi * M) - m) * (2 * Real.pi * M) := by rw [hy']; field_simp
      rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * M)]
      calc _ ≤ 1 / 2 * (2 * Real.pi * M) := by gcongr
        _ = _ := by ring
    rcases le_total (1 / (8 * Real.exp 1)) |y'| with h1 | h1
    · refine ⟨y, by rw [sub_self, abs_zero]; positivity, ?_⟩
      rw [← gfun_periodic P hM0 y m]; exact key y' hy1 h1
    · refine ⟨y - y' + 1 / (8 * Real.exp 1), ?_, ?_⟩
      · rw [show y - (y - y' + 1 / (8 * Real.exp 1)) = y' - 1 / (8 * Real.exp 1) by ring]
        have := abs_le.mp h1
        rw [abs_le]; constructor <;> linarith
      · rw [← gfun_periodic P hM0 _ m,
          show y - y' + 1 / (8 * Real.exp 1) - m * (2 * Real.pi * M) = 1 / (8 * Real.exp 1) by rw [hy']; ring]
        exact key _ (by rw [abs_of_pos hδ]; exact hδ1) (le_abs_self _)

/-! ## The product over the nodes -/

lemma norm_sin_le_sinh (w : ℂ) : ‖Complex.sin w‖ ≤ Real.sinh ‖w‖ := by
  have h1 := Complex.hasSum_sin w
  have h2 := Real.hasSum_sinh ‖w‖
  rw [← h1.tsum_eq]
  refine tsum_of_norm_bounded h2 fun j => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_natCast]

/-- On the imaginary axis: `gfun P M (i y) = P(-sinh²(y/2M))`. -/
lemma gfun_imag (P : ℝ[X]) (M y : ℝ) : gfun P M (y * I) = ((P.eval (-Real.sinh ((2 * M)⁻¹ * y) ^ 2) : ℝ) : ℂ) := by
  unfold gfun
  have : Complex.sin (((2 * M)⁻¹ : ℝ) * (y * I)) ^ 2 = ((-Real.sinh ((2 * M)⁻¹ * y) ^ 2 : ℝ) : ℂ) := by
    rw [← mul_assoc, Complex.sin_mul_I, mul_pow, I_sq, ← Complex.ofReal_mul, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [this, evalC_ofReal]

lemma sinh_sq_le {s : ℝ} (hs : 0 ≤ s) : Real.sinh s ^ 2 ≤ s ^ 2 * Real.exp (2 * s) := by
  have h1 : Real.sinh s ≤ s * Real.exp s := by
    have h2 := Real.add_one_le_exp (-(2 * s))
    have h3 : Real.exp (-s) = Real.exp s * Real.exp (-(2 * s)) := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.sinh_eq, h3]
    nlinarith [Real.exp_pos s]
  have h0 : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs
  calc _ ≤ (s * Real.exp s) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num

/-- The product of `1 + σ/t_j` over the nodes, `σ = |sin²(z/2M)|`, for the minimizer: the nodes after the first are beyond
the zeros of `P`, so the product is at most `(1 + σ/t_0) P(-sinh²)`. -/
lemma product_bound {n : ℕ} {P : ℝ[X]} (hP1 : P.eval 0 = 1) (hdeg : P.natDegree = n) {y : Fin n → ℝ}
    {t : Fin (n + 1) → ℝ} (hy : StrictMono y) (hy0 : ∀ i, 0 < y i) (hz : ∀ i, P.eval (y i) = 0) (ht0 : 0 < t 0)
    (hty : ∀ i : Fin n, y i < t i.succ) {M B : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hB : ∀ x : ℝ, ‖gfun P M x‖ ≤ B) (z : ℂ) :
    ∏ j, (1 + ‖Complex.sin (((2 * M)⁻¹ : ℝ) * z) ^ 2‖ / t j) ≤
      (1 + ‖z‖ ^ 2 * Real.exp ‖z‖ / ((2 * M) ^ 2 * t 0)) * (B * Real.exp ‖z‖) := by
  have hM0 : 0 < M := by linarith
  set s : ℝ := (2 * M)⁻¹ * ‖z‖ with hs
  have hs0 : 0 ≤ s := by positivity
  set σ : ℝ := ‖Complex.sin (((2 * M)⁻¹ : ℝ) * z) ^ 2‖ with hσ
  have hσ0 : 0 ≤ σ := norm_nonneg _
  have hσs : σ ≤ Real.sinh s ^ 2 := by
    rw [hσ, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sin_le_sinh _).trans (le_of_eq ?_)) 2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hσz : σ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ / (2 * M) ^ 2 := by
    refine hσs.trans ((sinh_sq_le hs0).trans ?_)
    have h1 : Real.exp (2 * s) ≤ Real.exp ‖z‖ := by
      apply Real.exp_le_exp.mpr
      rw [hs]
      have : 2 * ((2 * M)⁻¹ * ‖z‖) = M⁻¹ * ‖z‖ := by field_simp
      rw [this]
      exact mul_le_of_le_one_left (norm_nonneg z) (inv_le_one_of_one_le₀ hM)
    calc _ ≤ s ^ 2 * Real.exp ‖z‖ := by gcongr
      _ = _ := by rw [hs, mul_pow, inv_pow]; field_simp
  -- `P(-σ')` as a product
  have hprod : ∀ σ' : ℝ, P.eval (-σ') = ∏ i, (1 + σ' / y i) := by
    intro σ'
    have h1 := SmoothProof.poly_eq_C_mul_prod_of_roots hdeg hy.injective hz
    have h2 : ∀ x : ℝ, P.eval x = P.leadingCoeff * ∏ i, (x - y i) := fun x => by
      conv_lhs => rw [h1]
      simp [eval_prod]
    have h3 := h2 0
    rw [hP1] at h3
    have h4 : ∏ i, (-σ' - y i) = (∏ i, (0 - y i)) * ∏ i, (1 + σ' / y i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := (hy0 i).ne'
      field_simp; ring
    rw [h2, h4, ← mul_assoc, ← h3, one_mul]
  have himag : ∏ i, (1 + Real.sinh s ^ 2 / y i) ≤ B * Real.exp ‖z‖ := by
    rw [← hprod]
    have h1 := (gfun_type hdeg.le hM0 hn).norm_le zero_le_one hB (‖z‖ * I)
    rw [gfun_imag, Complex.norm_real] at h1
    have h2 : ((‖z‖ : ℂ) * I).im = ‖z‖ := by simp
    rw [h2, one_mul, abs_of_nonneg (norm_nonneg z)] at h1
    exact (le_abs_self _).trans h1
  rw [Fin.prod_univ_succ]
  have h1 : 1 + σ / t 0 ≤ 1 + ‖z‖ ^ 2 * Real.exp ‖z‖ / ((2 * M) ^ 2 * t 0) := by
    rw [← div_div]; gcongr
  have h2 : ∏ i : Fin n, (1 + σ / t i.succ) ≤ ∏ i, (1 + Real.sinh s ^ 2 / y i) := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have := (hy0 i).trans (hty i); positivity
    · have h3 := hy0 i
      have h4 := (hty i).le
      gcongr
  have h3 : 0 ≤ ∏ i : Fin n, (1 + σ / t i.succ) := Finset.prod_nonneg fun i _ => by
    have := (hy0 i).trans (hty i); positivity
  exact mul_le_mul h1 (h2.trans himag) h3 (by positivity)

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.gfun_bounded
#print axioms DiscreteSmoothing.Limit.product_bound
