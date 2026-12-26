import PaperA.LowOrders
import PaperA.Integer3

/-!
# Order two in the first class: Richardson's formula and `E₁(2) = π`

`C_{2,n,1} = (4/(n+1)) tan(π/(4(n+1)))` for every `n ≥ 0`; hence `E₁(2) = π`, `E₂(4) = 16π²`, and the polynomial `W` of
Theorem 4.2 for `k = 2` is `X + π²/4` (Section 4.4).
-/

open Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- An equioscillating polynomial has the least constant. -/
lemma polyConst_of_equi {b L : ℝ} {n : ℕ} {P : ℝ[X]} (hP : PolyBound b n P L) (hL : 0 < L) {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hequi : ∀ i : Fin (n + 1), t i ^ b * P.eval (t i) = (-1 : ℝ) ^ (i : ℕ) * L) : polyConst b n = L := by
  apply le_antisymm
  · exact csInf_le (polySet_bddBelow b n) ⟨P, hP⟩
  · refine le_csInf ⟨L, P, hP⟩ ?_
    rintro S ⟨R, hR⟩
    by_contra hlt
    push Not at hlt
    have hw : ∀ i, 0 < t i ^ b := fun i => Real.rpow_pos_of_pos (ht0 i) b
    have h1 := SmoothProof.class1_sharp_bound_and_uniqueness hR.deg hP.deg hR.one hP.one ht0 ht hw hequi (fun i => by
      rw [abs_mul, abs_of_pos (hw i)]; exact (hR.le _ ⟨(ht0 i).le, ht1 i⟩).trans hlt.le)
    have h2 := hR.le _ ⟨(ht0 0).le, ht1 0⟩
    have h3 := hequi 0
    rw [h1, ← abs_of_pos (hw 0), ← abs_mul, h3] at h2
    simp [abs_of_pos hL] at h2
    linarith

/-- **`C_{2,n,1} = (4/(n+1)) tan(π/(4(n+1)))`** for every `n ≥ 0`. -/
theorem order_two_class1 (n : ℕ) : finiteConst 2 n .class1 = 4 / ((n : ℝ) + 1) * Real.tan (Real.pi / (4 * ((n : ℝ) + 1))) := by
  have hπ := Real.pi_pos
  set b : ℝ := (n : ℝ) + 1 with hb
  have hb1 : 1 ≤ b := by rw [hb]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb0 : 0 < b := by linarith
  set θ : ℝ := Real.pi / (2 * b) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ Real.pi / 2 := by rw [hθ]; gcongr; linarith
  have hbθ : b * θ = Real.pi / 2 := by rw [hθ]; field_simp
  set c : ℝ := Real.cos θ with hc
  have hc0 : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hs0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc1 : 0 < 1 + c := by linarith
  have hcs : c ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  -- the Chebyshev polynomial of degree `n + 1` in `x = c - (1 + c) t`
  let T : ℝ[X] := Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)
  let F : ℝ[X] := T.comp (C c - C (1 + c) * X)
  have hTcos : ∀ φ : ℝ, T.eval (Real.cos φ) = Real.cos (b * φ) := fun φ => by
    simp only [T]; rw [Polynomial.Chebyshev.T_real_cos]; congr 1; rw [hb]; push_cast; ring
  have hFe : ∀ t, F.eval t = T.eval (c - (1 + c) * t) := fun t => by simp [F, eval_comp]
  have hlin : (C c - C (1 + c) * X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hFd : F.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have : T.natDegree = n + 1 := by simp only [T]; rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    rw [this]; nlinarith
  have hF0 : F.eval 0 = 0 := by rw [hFe, mul_zero, sub_zero, hc, hTcos, hbθ, Real.cos_pi_div_two]
  have hF1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F.eval t| ≤ 1 := fun t ht => by
    have h1 : -1 ≤ c - (1 + c) * t := by nlinarith [ht.2]
    have h2 : c - (1 + c) * t ≤ 1 := by nlinarith [ht.1, Real.cos_le_one θ]
    rw [hFe, ← Real.cos_arccos h1 h2, hTcos]; exact Real.abs_cos_le_one _
  -- the derivative at `t = 0`
  have hd : (derivative F).eval 0 = -(1 + c) * (b / Real.sin θ) := by
    have h1 : HasDerivAt (fun φ : ℝ => T.eval (Real.cos φ)) ((derivative T).eval (Real.cos θ) * -Real.sin θ) θ :=
      (T.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have h2 : HasDerivAt (fun φ : ℝ => Real.cos (b * φ)) (-Real.sin (b * θ) * b) θ := by
      have h3 : HasDerivAt (fun φ : ℝ => b * φ) b θ := by simpa using (hasDerivAt_id θ).const_mul b
      exact h3.cos
    have h3 : (fun φ : ℝ => T.eval (Real.cos φ)) = fun φ => Real.cos (b * φ) := funext hTcos
    rw [h3] at h1
    have h4 := h1.unique h2
    rw [hbθ, Real.sin_pi_div_two] at h4
    have h5 : (derivative T).eval c = b / Real.sin θ := by rw [hc]; field_simp; linarith
    simp only [F, derivative_comp, eval_mul, eval_comp, eval_sub, eval_C, eval_X, mul_zero, sub_zero, h5]
    simp
  set d : ℝ := (1 + c) * (b / Real.sin θ) with hddef
  have hd0 : 0 < d := by positivity
  obtain ⟨Q, hQ⟩ : X ∣ F := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero, hF0])
  have hQ0 : Q.eval 0 = -d := by
    have h1 := congrArg (fun p => (derivative p).eval 0) hQ
    simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero] at h1
    rw [← h1, hd, hddef]; ring
  let P : ℝ[X] := C (-d)⁻¹ * Q
  have hQne : Q ≠ 0 := by rintro rfl; simp at hQ0; linarith
  have hPd : P.natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    have h1 : F.natDegree = 1 + Q.natDegree := by rw [hQ, natDegree_mul X_ne_zero hQne, natDegree_X]
    omega
  have hPt : ∀ t : ℝ, t * P.eval t = -(d⁻¹ * F.eval t) := fun t => by
    have h1 : F.eval t = t * Q.eval t := by rw [hQ]; simp
    simp only [P, eval_mul, eval_C]
    rw [h1, inv_neg]; ring
  have hbound : PolyBound (2 / 2) n P d⁻¹ := by
    refine ⟨hPd, ?_, fun t ht => ?_⟩
    · simp only [P, eval_mul, eval_C, hQ0]; exact inv_mul_cancel₀ (by linarith)
    · rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      have h1 : t * |P.eval t| = |t * P.eval t| := by rw [abs_mul, abs_of_nonneg ht.1]
      rw [h1, hPt, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hd0)]
      exact mul_le_of_le_one_right (by positivity) (hF1 t ht)
  -- the nodes `cos((i+1)π/b)`
  let ξ : Fin (n + 1) → ℝ := fun i => (((i : ℕ) : ℝ) + 1) * Real.pi / b
  let t : Fin (n + 1) → ℝ := fun i => (c - Real.cos (ξ i)) / (1 + c)
  have hin : ∀ i : Fin (n + 1), ((i : ℕ) : ℝ) + 1 ≤ b := fun i => by
    rw [hb]; have : (i : ℕ) ≤ n := by have := i.2; omega
    have : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    linarith
  have hξθ : ∀ i, θ < ξ i := fun i => by
    simp only [ξ, hθ]
    rw [div_lt_div_iff₀ (by positivity) hb0]
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_pos hπ hb0, mul_nonneg this (mul_pos hπ hb0).le]
  have hξπ : ∀ i, ξ i ≤ Real.pi := fun i => by
    simp only [ξ]; rw [div_le_iff₀ hb0]; nlinarith [hin i]
  have hξm : StrictMono ξ := fun i j hij => by
    simp only [ξ]
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    gcongr
  have hmem : ∀ i, ξ i ∈ Set.Icc 0 Real.pi := fun i => ⟨(hθ0.trans (hξθ i)).le, hξπ i⟩
  have htm : StrictMono t := fun i j hij => by
    have := Real.strictAntiOn_cos (hmem i) (hmem j) (hξm hij)
    simp only [t]; gcongr
  have ht0 : ∀ i, 0 < t i := fun i => by
    have := Real.strictAntiOn_cos ⟨hθ0.le, by linarith⟩ (hmem i) (hξθ i)
    simp only [t]; exact div_pos (by linarith) hc1
  have ht1 : ∀ i, t i ≤ 1 := fun i => by
    simp only [t]; rw [div_le_one hc1]; linarith [Real.neg_one_le_cos (ξ i)]
  have hPC := polyConst_of_equi hbound (inv_pos.mpr hd0) htm ht0 ht1 (fun i => by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, hPt, hFe]
    have e1 : c - (1 + c) * t i = Real.cos (ξ i) := by simp only [t]; field_simp; ring
    have e2 : b * ξ i = ((i : ℕ) + 1 : ℕ) * Real.pi := by simp only [ξ]; push_cast; field_simp
    rw [e1, hTcos, e2, Real.cos_nat_mul_pi, pow_succ]; ring)
  rw [finiteConst_class1 two_pos, hPC]
  have htan : Real.tan (Real.pi / (4 * b)) = Real.sin θ / (1 + c) := by
    have e : θ = 2 * (Real.pi / (4 * b)) := by rw [hθ]; field_simp; norm_num
    set φ := Real.pi / (4 * b) with hφ
    have hφ0 : 0 < φ := by positivity
    have hφ1 : φ < Real.pi / 2 := by linarith
    have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
    rw [hc, e, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
    field_simp; ring
  rw [htan, hddef, Real.rpow_two]
  field_simp
  norm_num

/-- **`E₁(2) = π`**, the limit of Richardson's formula. -/
theorem limit_two_class1 : limitConst 2 .class1 = Real.pi := by
  have hπ := Real.pi_pos
  have h1 := limit_shift two_pos .class1
  refine tendsto_nhds_unique h1 ?_
  have hM : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.pi / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hM.const_mul_atTop (by norm_num))
  have h3 : Tendsto (fun n : ℕ => Real.pi * (Real.sinc (Real.pi / (4 * ((n : ℝ) + 1))) / Real.cos (Real.pi / (4 * ((n : ℝ) + 1)))))
      atTop (𝓝 (Real.pi * (1 / 1))) := by
    have h4 := (Real.continuous_sinc.tendsto 0).comp h2
    have h5 := (Real.continuous_cos.tendsto 0).comp h2
    rw [Real.sinc_zero] at h4
    rw [Real.cos_zero] at h5
    exact (h4.div h5 one_ne_zero).const_mul _
  rw [div_one, mul_one] at h3
  refine h3.congr fun n => ?_
  have h4 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [order_two_class1, Real.rpow_two, Real.sinc_of_ne_zero (by positivity), Real.tan_eq_sin_div_cos]
  field_simp

/-- **`E₂(4) = 16π²`**. -/
theorem limit_four_class2 : limitConst 4 .class2 = 16 * Real.pi ^ 2 := by
  rw [theoremB_limit (by norm_num : (0 : ℝ) < 4), show (4 : ℝ) / 2 = 2 by norm_num, limit_two_class1]
  norm_num

/-- **`C_{4,n,2} = (64/(n+2)²) tan²(π/(2n+4))` for even `n = 2m`**, by the identity of Theorem 3.3. -/
theorem order_four_class2_even (m : ℕ) : finiteConst 4 (2 * m) .class2 =
    64 / (((2 * m : ℕ) : ℝ) + 2) ^ 2 * Real.tan (Real.pi / (2 * ((2 * m : ℕ) : ℝ) + 4)) ^ 2 := by
  rw [theoremB_finite (by norm_num : (0 : ℝ) < 4), show (4 : ℝ) / 2 = 2 by norm_num, order_two_class1]
  have h1 : 2 * ((2 * m : ℕ) : ℝ) + 4 = 4 * ((m : ℝ) + 1) := by push_cast; ring
  have h2 : ((2 * m : ℕ) : ℝ) + 2 = 2 * ((m : ℝ) + 1) := by push_cast; ring
  rw [h1, h2]
  field_simp
  ring

/-- **Section 4.4, `k = 2`: `W = X + π²/4`.** -/
theorem W_order_two {g : ℂ → ℂ} (hg : IsExtremal ((2 : ℕ) : ℝ) .class1 g) :
    ∀ z : ℂ, (Real.pi : ℂ) ^ 2 - z ^ 4 * g z ^ 2 = (2 * g z + z * deriv g z) ^ 2 * (z ^ 2 + Real.pi ^ 2 / 4) := by
  obtain ⟨W, hm, hd, hid, _, hpos, hE, _⟩ := integer_order (k := 2) (by norm_num) hg
  have hE2 : limitConst ((2 : ℕ) : ℝ) .class1 = Real.pi := by rw [Nat.cast_ofNat]; exact limit_two_class1
  rw [hE2] at hid hE
  have hW : W = X + C (W.eval 0) := by
    have h1 := hm.eq_X_add_C (by rw [hd])
    rw [← coeff_zero_eq_eval_zero]; exact h1
  have h0 : W.eval 0 = Real.pi ^ 2 / 4 := by
    have h1 := Real.sq_sqrt (hpos 0 le_rfl).le
    rw [hE]; push_cast; rw [mul_pow, h1]; ring
  intro z
  have h1 := hid z
  have h2 : evalC W (z ^ 2) = z ^ 2 + Real.pi ^ 2 / 4 := by
    rw [hW, h0]; simp [evalC]
  rw [h2] at h1
  simpa using h1

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.order_two_class1
#print axioms DiscreteSmoothing.Limit.limit_two_class1
#print axioms DiscreteSmoothing.Limit.limit_four_class2
#print axioms DiscreteSmoothing.Limit.order_four_class2_even
#print axioms DiscreteSmoothing.Limit.W_order_two
