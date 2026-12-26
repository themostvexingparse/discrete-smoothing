import PaperA.Integer1
import PaperA.OddDeriv
import DiscreteSmoothing.Ruleset

/-!
# The odd widths of the second class have the shape of the first class (Lemma 6.2)
-/

open Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- `√L - t^a (1 - t) Q² = D² V` with `deg V = a - 1` and leading coefficient `(2a + 4m + 2)^{-2}`. -/
lemma odd_division {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) {Q H : ℝ[X]} {L : ℝ} (hroots : HasAllRootsInOpenUnitInterval m Q)
    (hL : 0 < L) (heq : X ^ (2 * a) * (X - 1) ^ 2 * Q ^ 4 = SmoothProof.Dpoly (2 * a) 1 4 Q ^ 2 * H + C L) :
    ∃ V : ℝ[X], C (Real.sqrt L) - X ^ a * (1 - X) * Q ^ 2 = SmoothProof.Dpoly (2 * a) 1 4 Q ^ 2 * V ∧
      V.natDegree = a - 1 ∧ V.leadingCoeff = ((2 * a + 4 * m + 2 : ℝ) ^ 2)⁻¹ := by
  classical
  obtain ⟨y, hy, hy01, hQ⟩ := hroots
  have hQm : Q.Monic := by rw [hQ]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hQd : Q.natDegree = m := by rw [hQ, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]; simp
  obtain ⟨p, hp, hp01, _, _, hD, _⟩ := SmoothProof.rolle_peak_structure (k := 2 * a) (e := 1) (h := 4) (by omega) hm
    (Or.inr rfl) (Or.inr rfl) hy hy01
  simp only [← hQ] at hD
  set D := SmoothProof.Dpoly (2 * a) 1 4 Q with hDdef
  set N0 : ℕ := 2 * a + 4 * m + 2 * 1 with hN0
  have hN0r : ((N0 : ℕ) : ℝ) ≠ 0 := by rw [hN0]; positivity
  have hDz : ∀ j, D.eval (p j) = 0 := fun j => by
    rw [hD, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
  obtain ⟨hDd, hDl⟩ := SmoothProof.Dpoly_natDegree_leadingCoeff (k := 2 * a) (e := 1) (h := 4) (by omega) (Or.inr rfl) hQm hQd
  have hD0 : D ≠ 0 := by intro h; rw [← hDdef, h] at hDd; simp at hDd
  set A : ℝ[X] := X ^ a * (1 - X) * Q ^ 2 with hA
  have h1X : (1 - X : ℝ[X]) = -(X - C 1) := by rw [C_1]; ring
  have h1X0 : (1 - X : ℝ[X]) ≠ 0 := by rw [h1X]; exact neg_ne_zero.mpr (X_sub_C_ne_zero 1)
  have hAd : A.natDegree = a + 1 + 2 * m := by
    rw [hA, natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) h1X0) (pow_ne_zero _ hQm.ne_zero),
      natDegree_mul (pow_ne_zero _ X_ne_zero) h1X0, natDegree_X_pow, natDegree_pow, hQd, h1X, natDegree_neg, natDegree_X_sub_C]
  have hAl : A.leadingCoeff = -1 := by
    rw [hA, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_X, leadingCoeff_pow, hQm.leadingCoeff, h1X,
      leadingCoeff_neg, leadingCoeff_X_sub_C]; simp
  set N : ℝ[X] := C (Real.sqrt L) - A with hN
  have hNd : N.natDegree = a + 1 + 2 * m := by
    rw [hN, natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_C, hAd]; omega), hAd]
  have hNne : N ≠ 0 := by intro h; rw [h, natDegree_zero] at hNd; omega
  have hNl : N.leadingCoeff = 1 := by
    have hA0 : A ≠ 0 := by intro h; rw [h, natDegree_zero] at hAd; omega
    rw [hN, leadingCoeff_sub_of_degree_lt' (by
      rw [degree_eq_natDegree hA0, hAd]
      exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < a + 1 + 2 * m))), hAl]; norm_num
  -- `A = √L` at the zeros of `D`
  have hAp : ∀ j, A.eval (p j) = Real.sqrt L := fun j => by
    have h1 := congrArg (eval (p j)) heq
    simp only [eval_add, eval_mul, eval_pow, hDz, eval_C, eval_X, eval_sub, eval_one] at h1
    have h2 : A.eval (p j) ^ 2 = L := by
      rw [hA]; simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
      linear_combination h1
    have h3 : 0 ≤ A.eval (p j) := by
      rw [hA]; simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
      have := hp01 j
      exact mul_nonneg (mul_nonneg (pow_nonneg this.1.le _) (by linarith)) (sq_nonneg _)
    rw [← h2, Real.sqrt_sq h3]
  have hder : C 2 * derivative N = X ^ (a - 1) * Q * D := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [hN, hA, hDdef]
    unfold SmoothProof.Dpoly
    simp only [one_ne_zero, ite_false, derivative_sub, derivative_C, derivative_mul, derivative_X_pow, derivative_pow,
      derivative_one, derivative_X, Nat.add_sub_cancel, map_natCast, map_ofNat]
    push_cast
    ring
  have hinj : Function.Injective p := hp.injective
  have hdvd : D ^ 2 ∣ N := by
    have h1 : (∏ j, (X - C (p j)) ^ 2) ∣ N := by
      refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun j _ => ?_
      · exact (isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h2 => hij (hinj h2)))).pow
      · refine sq_dvd hNne (by rw [hN, eval_sub, eval_C, hAp, sub_self]) ?_
        have h2 := congrArg (eval (p j)) hder
        rw [eval_mul, eval_mul, hDz, mul_zero, eval_C] at h2
        linarith
    rw [Finset.prod_pow] at h1
    have h2 : D ^ 2 = C (((N0 : ℕ) : ℝ) ^ 2) * (∏ j, (X - C (p j))) ^ 2 := by
      conv_lhs => rw [hD]
      rw [mul_pow, C_pow]
    rw [h2]
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hN0r))).mul_left_dvd.mpr h1
  obtain ⟨V, hV⟩ := hdvd
  have hV0 : V ≠ 0 := by rintro rfl; rw [mul_zero] at hV; exact hNne hV
  refine ⟨V, hV, ?_, ?_⟩
  · have h1 := congrArg natDegree hV
    rw [hNd, natDegree_mul (pow_ne_zero 2 hD0) hV0, natDegree_pow, hDd] at h1
    omega
  · have h1 := congrArg leadingCoeff hV
    rw [hNl, leadingCoeff_mul, leadingCoeff_pow, hDl] at h1
    refine eq_inv_of_mul_eq_one_left ?_
    rw [h1]; push_cast; ring

/-- **Lemma 6.2.** Let `k = 2a`, `n = 2m + 1` with `a, m ≥ 1`, `ν = (n + a)/2`, `ε = 1/(4ν²)`; let `Q` be the polynomial of
Theorem 2.1 for `(2a, n, 2)`: monic of degree `m`, roots distinct and in `(0,1)`, and `t^k (t-1)² Q⁴ = D_Q² H + L`. With
`Ψ(z) = z^a √(1 - ε z²) Q(ε z²)/Q(0)` for `|z| < 2ν` and `E' = ν^a √C_{2a,n,2}` there is a real monic polynomial `W` of degree
`a - 1` with `z^{2a-2} (E'² - Ψ(z)²) = Ψ'(z)² (1 - ε z²) W(z²)` and `E' = a √W(0)`. -/
theorem odd_shape {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) {Q H : ℝ[X]} {L : ℝ} (hroots : HasAllRootsInOpenUnitInterval m Q)
    (heq : X ^ (2 * a) * (X - 1) ^ 2 * Q ^ 4 =
      ((C ((2 * a + 2 : ℕ) : ℝ) * X - C ((2 * a : ℕ) : ℝ)) * Q + C 4 * X * (X - 1) * derivative Q) ^ 2 * H + C L) :
    let ν : ℝ := (((2 * m + 1 : ℕ) : ℝ) + a) / 2
    let ε : ℝ := 1 / (4 * ν ^ 2)
    let E' : ℝ := ν ^ a * Real.sqrt (finiteConst ((2 * a : ℕ) : ℝ) (2 * m + 1) .class2)
    ∃ W : ℝ[X], W.Monic ∧ W.natDegree = a - 1 ∧ E' = a * Real.sqrt (W.eval 0) ∧
      ∀ z : ℝ, |z| < 2 * ν → DifferentiableAt ℝ (psiFun a ε Q) z ∧
        z ^ (2 * a - 2) * (E' ^ 2 - psiFun a ε Q z ^ 2) = deriv (psiFun a ε Q) z ^ 2 * (1 - ε * z ^ 2) * W.eval (z ^ 2) := by
  intro ν ε E'
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hν : 0 < ν := by simp only [ν]; positivity
  have hε : 0 < ε := by simp only [ε]; positivity
  have hQmd : Q.Monic ∧ Q.natDegree = m := by
    obtain ⟨y, _, _, hQ⟩ := hroots
    rw [hQ]
    exact ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i), by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]; simp⟩
  have hQ0 : Q.eval 0 ≠ 0 := by
    obtain ⟨y, _, hy, hQ⟩ := hroots
    rw [hQ, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [(hy i).1.ne']
  -- the constant
  obtain ⟨hL, hin, hlb, hiff⟩ := (ruleset_class2_odd (2 * a) (by omega) m hm).2 Q H L hQmd.1 hQmd.2 hroots heq
  have hconst : finiteConst ((2 * a : ℕ) : ℝ) (2 * m + 1) .class2 = (2 : ℝ) ^ (2 * a) * Real.sqrt L / |Q.eval 0| ^ 2 := by
    rw [finiteConst_eq_smoothing (2 * a) (by omega)]
    have hbdd : BddBelow {r : ℝ | ∃ u : ℤ → ℝ, InKernelClass (2 * m + 1) .class2 u ∧ r = smoothingRatio (2 * a) (2 * m + 1) u} := by
      refine ⟨(2 : ℝ) ^ (2 * a) * Real.sqrt L / |Q.eval 0| ^ 2, ?_⟩
      rintro r ⟨u, hu, rfl⟩; exact hlb u hu
    refine le_antisymm (csInf_le hbdd ⟨_, hin, ((hiff _ hin).mpr rfl).symm⟩)
      (le_csInf ⟨smoothingRatio (2 * a) (2 * m + 1) _, _, hin, rfl⟩ ?_)
    rintro r ⟨u, hu, rfl⟩; exact hlb u hu
  have hDe : ((C ((2 * a + 2 : ℕ) : ℝ) * X - C ((2 * a : ℕ) : ℝ)) * Q + C 4 * X * (X - 1) * derivative Q) =
      SmoothProof.Dpoly (2 * a) 1 4 Q := by
    unfold SmoothProof.Dpoly; simp
  rw [hDe] at heq
  obtain ⟨V, hV, hVd, hVl⟩ := odd_division ha hm hroots hL heq
  set D := SmoothProof.Dpoly (2 * a) 1 4 Q with hDdef
  have hE2 : E' ^ 2 = (2 * ν) ^ (2 * a) * Real.sqrt L / Q.eval 0 ^ 2 := by
    simp only [E']
    rw [hconst, mul_pow, Real.sq_sqrt (by positivity), sq_abs, mul_pow, ← pow_mul, mul_comm a 2]; ring
  have hlin : (C ε * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X _ hε.ne'
  let s : ℝ := 4 * (2 * ν) ^ (2 * a)
  have hs0 : s ≠ 0 := by simp only [s]; positivity
  let W : ℝ[X] := C s * V.comp (C ε * X)
  have hWe : ∀ x, W.eval x = s * V.eval (ε * x) := fun x => by simp [W, eval_comp]
  have hWd : W.natDegree = a - 1 := by rw [natDegree_C_mul hs0, natDegree_comp, hlin, mul_one, hVd]
  have hWm : W.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hlin]; exact one_ne_zero), hVd, hVl]
    have h1 : (C ε * X : ℝ[X]).leadingCoeff = ε := by simp
    have h2 : (2 * a + 4 * m + 2 : ℝ) = 4 * ν := by simp only [ν]; push_cast; ring
    have h3 : (2 * ν) ^ (2 * a) = ((2 * ν) ^ 2) ^ (a - 1) * (2 * ν) ^ 2 := by rw [← pow_mul, ← pow_add]; congr 1; omega
    have h4 : ε = ((2 * ν) ^ 2)⁻¹ := by simp only [ε]; rw [one_div]; congr 1; ring
    rw [h1, h2, h4, inv_pow]
    simp only [s]
    rw [h3]
    field_simp
    norm_num
  have hDeval : ∀ t, D.eval t = ((2 * a + 2) * t - 2 * a) * Q.eval t + 4 * t * (t - 1) * (derivative Q).eval t := fun t => by
    rw [hDdef]; unfold SmoothProof.Dpoly; simp
  -- the difference
  have hdiff : ∀ z : ℝ, 0 ≤ 1 - ε * z ^ 2 → E' ^ 2 - psiFun a ε Q z ^ 2 = D.eval (ε * z ^ 2) ^ 2 * W.eval (z ^ 2) / (4 * Q.eval 0 ^ 2) := by
    intro z hz
    have h1 := congrArg (eval (ε * z ^ 2)) hV
    simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X, eval_one] at h1
    have h2 : z ^ (2 * a) = (2 * ν) ^ (2 * a) * (ε * z ^ 2) ^ a := by
      rw [pow_mul, pow_mul, ← mul_pow]; congr 1
      simp only [ε]; field_simp; ring
    unfold psiFun
    have h3 : (z ^ a * Real.sqrt (1 - ε * z ^ 2) * (Q.eval (ε * z ^ 2) / Q.eval 0)) ^ 2 =
        z ^ (2 * a) * (1 - ε * z ^ 2) * (Q.eval (ε * z ^ 2) ^ 2 / Q.eval 0 ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hz, ← pow_mul, mul_comm a 2, div_pow]
    rw [hE2, hWe, h3, h2]
    exact psi_diff _ _ _ _ _ _ _ _ h1
  refine ⟨W, hWm, hWd, ?_, fun z hz => ?_⟩
  · have h1 := hdiff 0 (by simp)
    rw [hDeval] at h1
    have h2 : psiFun a ε Q 0 = 0 := by unfold psiFun; rw [zero_pow (by omega), zero_mul, zero_mul]
    rw [h2] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_sub, zero_mul, add_zero] at h1
    have h3 : E' ^ 2 = (a : ℝ) ^ 2 * W.eval 0 := by rw [h1]; field_simp; ring
    have h4 : 0 ≤ E' := by simp only [E']; positivity
    rw [← Real.sqrt_sq h4, h3, Real.sqrt_mul (by positivity), Real.sqrt_sq ha0.le]
  · have hz2 : 0 < 1 - ε * z ^ 2 := by
      have h1 : z ^ 2 < (2 * ν) ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hz (abs_nonneg z) two_ne_zero
      have h2 : ε * (2 * ν) ^ 2 = 1 := by simp only [ε]; field_simp; norm_num
      nlinarith
    have h0 := hdiff z hz2.le
    rw [hDeval] at h0
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    obtain ⟨h1, h2⟩ := psi_deriv (b := b) hz2 hQ0
    refine ⟨h1, ?_⟩
    rw [h2, h0]
    exact psi_final (b + 1) z _ _ _

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.odd_shape
