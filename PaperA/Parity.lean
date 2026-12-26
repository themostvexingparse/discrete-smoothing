import PaperA.OddAlgebra
import PaperA.Class2Limit

/-!
# Even orders in the second class: one function for both parities (Theorem 6.1)
-/

open Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

lemma partial_sum_le {R : ℝ[X]} (h : ∀ j, 0 ≤ R.coeff j) {x : ℝ} (hx : 0 ≤ x) (J : ℕ) :
    ∑ j ∈ Finset.range J, R.coeff j * x ^ j ≤ R.eval x := by
  rw [eval_eq_sum_range' (n := max J (R.natDegree + 1)) (by omega)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => mul_nonneg (h i) (pow_nonneg hx i)
  simp only [Finset.mem_range] at hi ⊢; omega

lemma sum_snd (F : ℕ → ℝ) (j : ℕ) : ∑ p ∈ Finset.antidiagonal j, F p.2 = ∑ l ∈ Finset.range (j + 1), F l := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l _ => F l) j

/-- The coefficients of `√(1 - ε X) q(ε X)`. -/
lemma conv_decay {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) (h1 : ε * S ≤ 1) {q R : ℝ[X]} (hR0 : ∀ j, 0 ≤ R.coeff j)
    (hRc : ∀ j, |q.coeff j| = R.coeff j) (j : ℕ) :
    |conv (fun j => sq j * ε ^ j) (fun j => (q.comp (C ε * X)).coeff j) j| * S ^ j ≤ R.eval (ε * S) := by
  have hx : 0 ≤ ε * S := by positivity
  rw [← abs_of_pos (pow_pos hS j), ← abs_mul, conv, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (partial_sum_le hR0 hx (j + 1)))
  rw [← sum_snd (fun l => R.coeff l * (ε * S) ^ l) j]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, comp_C_mul_X_coeff]
  have e : sq p.1 * ε ^ p.1 * (q.coeff p.2 * ε ^ p.2) * S ^ (p.1 + p.2) = (sq p.1 * (ε * S) ^ p.1) * (q.coeff p.2 * (ε * S) ^ p.2) := by
    rw [mul_pow, mul_pow, pow_add]; ring
  rw [e, abs_mul, abs_mul (q.coeff p.2), hRc, abs_of_nonneg (pow_nonneg hx p.2)]
  refine mul_le_of_le_one_left (mul_nonneg (hR0 _) (pow_nonneg hx _)) ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx p.1)]
  exact mul_le_one₀ (sq_le _) (pow_nonneg hx _) (pow_le_one₀ hx h1)

/-- The scaled constants of the odd widths. -/
lemma odd_const_tendsto {a : ℕ} (ha : 1 ≤ a) :
    Tendsto (fun m : ℕ => ((2 * ((m + 1 : ℕ) : ℝ) + 1 + a) / 2) ^ (2 * a) * finiteConst ((2 * a : ℕ) : ℝ) (2 * (m + 1) + 1) .class2) atTop
      (𝓝 (limitConst a .class1 ^ 2)) := by
  have h2a : (0 : ℝ) < ((2 * a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * a)
  have hn : Tendsto (fun m : ℕ => 2 * (m + 1) + 1) atTop atTop := tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have h1 := (limit_shift h2a .class2).comp hn
  rw [theoremB_limit h2a, show ((2 * a : ℕ) : ℝ) / 2 = a by push_cast; ring] at h1
  have hM : Tendsto (fun m : ℕ => 2 * (m : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have h2 : Tendsto (fun m : ℕ => 1 / 2 + ((a : ℝ) - 1) / 2 / (2 * (m : ℝ) + 4)) atTop (𝓝 (1 / 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hM)
  have h3 := (h2.pow (2 * a)).mul h1
  have h4 : (1 / 2 + 0 : ℝ) ^ (2 * a) * (2 ^ ((2 * a : ℕ) : ℝ) * limitConst a .class1 ^ 2) = limitConst a .class1 ^ 2 := by
    rw [Real.rpow_natCast, add_zero, ← mul_assoc, ← mul_pow]; norm_num
  rw [h4] at h3
  refine h3.congr fun m => ?_
  simp only [Function.comp]
  rw [Real.rpow_natCast, ← mul_assoc, ← mul_pow]
  congr 2
  push_cast; field_simp; ring

/-- The algebra behind the limit of `W`. -/
lemma odd_values {a : ℕ} {ε E2 z : ℝ} {q W : ℝ[X]} (hid : C E2 - X ^ a * (1 - C ε * X) * (q.comp (C ε * X)) ^ 2 =
      ((C (a : ℝ) * (1 - C ε * X) - C ε * X) * q.comp (C ε * X) + 2 * X * (1 - C ε * X) * derivative (q.comp (C ε * X))) ^ 2 * W) :
    4 * ((1 - X) * q ^ 2).eval (ε * z ^ 2) * (E2 - z ^ (2 * a) * ((1 - X) * q ^ 2).eval (ε * z ^ 2)) =
      ((2 * (critPoly (((2 * a : ℕ) : ℝ) / 2) ((1 - X) * q ^ 2)).eval (ε * z ^ 2)) ^ 2 * (1 - ε * z ^ 2)) * W.eval (z ^ 2) := by
  have h1 := congrArg (eval (z ^ 2)) hid
  have h4 : ∀ x : ℝ, (2 : ℝ[X]).eval x = 2 := fun x => by simp
  simp only [derivative_comp, derivative_mul, derivative_C, derivative_X, eval_sub, eval_C, eval_mul, eval_pow, eval_X, eval_one,
    eval_add, eval_comp, h4, eval_zero] at h1
  rw [critPoly_eval]
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, derivative_pow, eval_sub, eval_C, eval_mul, eval_pow, eval_X,
    eval_one, eval_add, h4, eval_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, eval_ofNat]
  rw [pow_mul z 2 a]
  push_cast
  linear_combination (4 * (1 - ε * z ^ 2) * (q.eval (ε * z ^ 2)) ^ 2) * h1

theorem odd_admissible {a : ℕ} (ha : 1 ≤ a) {g : ℂ → ℂ} (hg : IsExtremal a .class1 g) {W : ℝ[X]}
    (hW : ∀ z : ℂ, (limitConst a .class1 : ℂ) ^ 2 - z ^ (2 * a) * g z ^ 2 = (a * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2))
    (hWm : W.Monic) (hWd : W.natDegree = a - 1) :
    ∃ (w' g' : ℕ → ℕ → ℝ), Admissible (a - 1) (fun i => W.coeff i) (fun m => ((2 * ((m + 1 : ℕ) : ℝ) + 1 + a) ^ 2)⁻¹)
      (fun m => ((2 * ((m + 1 : ℕ) : ℝ) + 1 + a) / 2) ^ (2 * a) * finiteConst ((2 * a : ℕ) : ℝ) (2 * (m + 1) + 1) .class2) w' g' ∧
      ∀ m, ((2 * ((m + 1 : ℕ) : ℝ) + 1 + a) / 2) ^ (2 * a) * finiteConst ((2 * a : ℕ) : ℝ) (2 * (m + 1) + 1) .class2 =
        (a : ℝ) ^ 2 * w' m 0 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2a : (0 : ℝ) < ((2 * a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * a)
  have hhalf : ((2 * a : ℕ) : ℝ) / 2 = a := by push_cast; ring
  choose q Wn y hyi hy0 hyz hqd hq1 hWnm hWnd hPB hid using fun m : ℕ => odd_data ha (Nat.succ_le_succ (Nat.zero_le m) : 1 ≤ m + 1)
  set N : ℕ → ℝ := fun m => 2 * ((m + 1 : ℕ) : ℝ) + 1 + a with hN
  set P : ℕ → ℝ[X] := fun m => (1 - X) * q m ^ 2 with hP
  let n : ℕ → ℕ := fun m => 2 * (m + 1) + 1
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono (fun m => by simp only [n, id]; omega) tendsto_id
  have hN0 : ∀ m, 0 < N m := fun m => by simp only [hN]; positivity
  have hnN : ∀ m, (n m : ℝ) + 1 ≤ N m := fun m => by simp only [n, hN]; push_cast; linarith
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono (fun m => (by linarith [hnN m] : (n m : ℝ) ≤ N m)) (tendsto_natCast_atTop_atTop.comp hnt)
  have hεt : Tendsto (fun m => (N m ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hNt)
  have hg' : IsExtremal (((2 * a : ℕ) : ℝ) / 2) .class1 g := by rw [hhalf]; exact hg
  have hPB' : ∀ m, PolyBound (((2 * a : ℕ) : ℝ) / 2) (n m) (P m) (finiteConst ((2 * a : ℕ) : ℝ) (n m) .class2 / 2 ^ (2 * a)) := fun m => by
    rw [hhalf]; exact hPB m
  obtain ⟨⟨B, hB⟩, hlim⟩ := class2_tlu h2a hnt hPB' (fun m t ht => by
      simp only [hP, eval_mul, eval_sub, eval_one, eval_X, eval_pow]
      exact mul_nonneg (by linarith [ht.2]) (sq_nonneg _)) (fun m => by
      rw [Real.rpow_natCast]; field_simp) hg'
  refine ⟨fun m i => (Wn m).coeff i, fun m => conv (fun j => sq j * ((N m ^ 2)⁻¹) ^ j) fun j => ((q m).comp (C ((N m ^ 2)⁻¹) * X)).coeff j,
    ⟨Eventually.of_forall fun m => solves_odd ha (hWnm m) (hWnd m) (by simp [eval_comp, hq1 m]) (hid m), hεt, ?_, fun S hS => ?_⟩, fun m => ?_⟩
  · -- convergence of the coefficients
    obtain ⟨p, x, hp0, hpx, _, hgz, _, hcrit, _⟩ := extremal_structure ha0 hg
    have hcrit' : ∀ z : ℂ, (a : ℂ) * g z + z * deriv g z = 0 ↔ ∃ i, z = p i ∨ z = -(p i : ℂ) := by simpa using hcrit
    have hgd := hg.1.type.diff
    have hpm : ∀ i, p 0 ≤ p i := fun i =>
      (strictMono_nat_of_lt_succ fun i => (hpx i).1.trans (hpx i).2).monotone (Nat.zero_le i)
    have hgr : ∀ t : ℝ, g t = (((g t).re : ℝ) : ℂ) := fun t => by apply Complex.ext <;> simp [hg.1.real t]
    have hgr' : ∀ t : ℝ, deriv g t = (((deriv g t).re : ℝ) : ℂ) := fun t => by apply Complex.ext <;> simp [deriv_im_zero hgd hg.1.real t]
    have hval : ∀ z : ℝ, 0 < z → z < p 0 → Tendsto (fun m => (Wn m).eval (z ^ 2)) atTop (𝓝 (W.eval (z ^ 2))) := by
      intro z hz0 hz1
      set γ : ℝ := (g z).re with hγ
      set δ : ℝ := (deriv g z).re with hδ
      have hγ0 : γ ≠ 0 := by
        intro h
        have h1 : g z = 0 := by rw [hgr, ← hγ, h, Complex.ofReal_zero]
        obtain ⟨i, hi | hi⟩ := (hgz z).mp h1
        · have : z = x i := by exact_mod_cast hi
          linarith [hpm i, (hpx i).1]
        · have : z = -x i := by exact_mod_cast hi
          linarith [hpm i, (hpx i).1]
      have hD0 : (a : ℝ) * γ + z * δ ≠ 0 := by
        intro h
        have h1 : (a : ℂ) * g z + z * deriv g z = 0 := by
          rw [hgr, hgr', ← hγ, ← hδ]; exact_mod_cast h
        obtain ⟨i, hi | hi⟩ := (hcrit' z).mp h1
        · have : z = p i := by exact_mod_cast hi
          linarith [hpm i]
        · have : z = -p i := by exact_mod_cast hi
          linarith [hpm i]
      have hx0 : Tendsto (fun m => 2 * ((n m : ℝ) + 1) * Real.arcsin (z / N m)) atTop (𝓝 (2 * z)) := by
        refine (((arcsin_scaled (a + 1) z).comp (tendsto_add_atTop_nat 1)).const_mul 2).congr fun m => ?_
        simp only [Function.comp, n, hN]
        have : (2 * ((m + 1 : ℕ) : ℝ) + ((a + 1 : ℕ) : ℝ)) = 2 * ((m + 1 : ℕ) : ℝ) + 1 + a := by push_cast; ring
        rw [this]; push_cast; ring
      have hGd : Differentiable ℂ (fun w : ℂ => g ((2⁻¹ : ℝ) * w) ^ 2) := (hgd.comp (differentiable_id.const_mul _)).pow 2
      obtain ⟨h1, h2⟩ := values_general (G := fun w : ℂ => g ((2⁻¹ : ℝ) * w) ^ 2) (b := ((2 * a : ℕ) : ℝ)) (M := fun m => (n m : ℝ) + 1) (fun m => by positivity)
        (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hnt)) hNt
        (fun m => (gfun_type (hPB' m).deg (by positivity) (by linarith)).diff)
        hGd hlim hx0
      have harg : ((2⁻¹ : ℝ) : ℂ) * ((2 * z : ℝ) : ℂ) = z := by push_cast; ring
      have hG : HasDerivAt (fun w : ℂ => g ((2⁻¹ : ℝ) * w) ^ 2) (g z * deriv g z) ((2 * z : ℝ) : ℂ) := by
        have e1 : HasDerivAt (fun w : ℂ => ((2⁻¹ : ℝ) : ℂ) * w) ((2⁻¹ : ℝ) : ℂ) ((2 * z : ℝ) : ℂ) := by
          simpa using (hasDerivAt_id ((2 * z : ℝ) : ℂ)).const_mul ((2⁻¹ : ℝ) : ℂ)
        have e2 : HasDerivAt g (deriv g z) (((2⁻¹ : ℝ) : ℂ) * ((2 * z : ℝ) : ℂ)) := by rw [harg]; exact (hgd z).hasDerivAt
        have e3 := (HasDerivAt.comp (h₂ := g) (h := fun w : ℂ => ((2⁻¹ : ℝ) : ℂ) * w) _ e2 e1).pow 2
        refine e3.congr_deriv ?_
        simp only [Function.comp, harg]; push_cast; ring
      have e1 : (fun w : ℂ => g ((2⁻¹ : ℝ) * w) ^ 2) ((2 * z : ℝ) : ℂ) = ((γ ^ 2 : ℝ) : ℂ) := by
        beta_reduce; rw [harg, hgr, ← hγ]; push_cast; rfl
      have e2 : ((((2 * a : ℕ) : ℝ) : ℂ) * (fun w : ℂ => g ((2⁻¹ : ℝ) * w) ^ 2) ((2 * z : ℝ) : ℂ) +
          ((2 * z : ℝ) : ℂ) * deriv (fun w : ℂ => g ((2⁻¹ : ℝ) * w) ^ 2) ((2 * z : ℝ) : ℂ)) = ((2 * γ * (a * γ + z * δ) : ℝ) : ℂ) := by
        rw [e1, hG.deriv, hgr, hgr', ← hγ, ← hδ]; push_cast; ring
      beta_reduce at e1 e2 h1 h2
      rw [e1, Complex.ofReal_re] at h1
      rw [e2, Complex.ofReal_re] at h2
      have h3 : Tendsto (fun m => 1 - (N m ^ 2)⁻¹ * z ^ 2) atTop (𝓝 1) := by
        have := (hεt.mul_const (z ^ 2)).const_sub 1
        rwa [zero_mul, sub_zero] at this
      have h4 := (h2.pow 2).mul h3
      have h5 := (h1.const_mul 4).mul ((odd_const_tendsto ha).sub (h1.const_mul (z ^ (2 * a))))
      have h6 : (2 * γ * (a * γ + z * δ)) ^ 2 * 1 ≠ 0 := by
        rw [mul_one]; exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero hγ0) hD0)
      have h7 : 4 * γ ^ 2 * (limitConst a .class1 ^ 2 - z ^ (2 * a) * γ ^ 2) / ((2 * γ * (a * γ + z * δ)) ^ 2 * 1) = W.eval (z ^ 2) := by
        have h8 := hW z
        rw [← Complex.ofReal_pow z 2, evalC_ofReal, hgr, hgr', ← hγ, ← hδ] at h8
        have h9 : limitConst a .class1 ^ 2 - z ^ (2 * a) * γ ^ 2 = (a * γ + z * δ) ^ 2 * W.eval (z ^ 2) := by exact_mod_cast h8
        rw [div_eq_iff h6, h9]; ring
      rw [← h7]
      refine (h5.div h4 h6).congr' ?_
      filter_upwards [h4.eventually_ne h6] with m hm
      simp only [Pi.div_apply]
      rw [div_eq_iff hm, mul_comm ((Wn m).eval _)]
      have := odd_values (z := z) (hid m)
      simp only [hP, hN]
      exact this
    -- nodes in `(0, p 0)`
    let z : Fin (a - 1 + 1) → ℝ := fun i => p 0 * (((i : ℕ) : ℝ) + 1) / ((a : ℝ) + 1)
    have hz0 : ∀ i, 0 < z i := fun i => by simp only [z]; positivity
    have hz1 : ∀ i, z i < p 0 := fun i => by
      simp only [z]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : ((i : ℕ) : ℝ) + 1 ≤ a := by have := i.2; exact_mod_cast (by omega : (i : ℕ) + 1 ≤ a)
      exact mul_lt_mul_of_pos_left (by linarith) hp0
    have hzinj : Function.Injective fun i => z i ^ 2 := by
      intro i j hij
      have h1 : z i = z j := (sq_eq_sq₀ (hz0 i).le (hz0 j).le).mp hij
      simp only [z] at h1
      have h2 : ((i : ℕ) : ℝ) = (j : ℕ) := by
        field_simp at h1; linarith
      exact Fin.ext (by exact_mod_cast h2)
    obtain ⟨W', hW'm, hW'd, hc, he⟩ := monic_limit hWnm hWnd hzinj fun i => hval (z i) (hz0 i) (hz1 i)
    have hWW : W' = W := by
      refine sub_eq_zero.mp (SmoothProof.poly_eq_zero_of_roots (n := a - 1) ?_ hzinj fun i => ?_)
      · exact (natDegree_sub_le _ _).trans (by rw [hW'd, hWd, max_self])
      · rw [eval_sub, tendsto_nhds_unique (he (z i ^ 2)) (hval (z i) (hz0 i) (hz1 i)), sub_self]
    rw [hWW] at hc
    exact hc
  · -- decay
    refine ⟨1 + B * Real.exp (2 * Real.sqrt S), ?_⟩
    have h1 : ∀ᶠ m in atTop, (N m ^ 2)⁻¹ * S ≤ 1 := by
      have := hεt.mul_const S
      rw [zero_mul] at this
      exact this.eventually_le_const one_pos
    filter_upwards [h1] with m hm j
    obtain ⟨R, hR0, hRc, hRe⟩ := flipped (hqd m) (hyi m) (hy0 m) (hyz m) (hq1 m)
    set ε : ℝ := (N m ^ 2)⁻¹ with hε
    have hε0 : 0 < ε := by have := hN0 m; positivity
    refine (conv_decay hε0 hS hm hR0 hRc j).trans ?_
    set M : ℝ := (n m : ℝ) + 1 with hM
    have hM0 : 0 < M := by positivity
    set s : ℝ := (2 * M)⁻¹ * (2 * Real.sqrt S) with hs
    have hs0 : 0 ≤ s := by positivity
    have h2 : ε * S ≤ Real.sinh s ^ 2 := by
      have h2 : s ^ 2 = (M ^ 2)⁻¹ * S := by
        rw [hs, mul_pow, mul_pow 2 (Real.sqrt S), Real.sq_sqrt hS.le]; field_simp
      have h4 : ε ≤ (M ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hM0.le (hnN m) 2)
      calc ε * S ≤ (M ^ 2)⁻¹ * S := by gcongr
        _ = s ^ 2 := h2.symm
        _ ≤ _ := pow_le_pow_left₀ hs0 (Real.self_le_sinh_iff.mpr hs0) 2
    have h5 : (P m).eval (-Real.sinh s ^ 2) ≤ B * Real.exp (2 * Real.sqrt S) := by
      have hty : ExpTypeLE 1 (gfun (P m) M) := gfun_type (hPB' m).deg hM0 (by rw [hM]; linarith)
      have h6 := ExpTypeLE.norm_le zero_le_one hty (hB m) ((2 * Real.sqrt S : ℝ) * Complex.I)
      rw [gfun_imag, Complex.norm_real] at h6
      have h7 : (((2 * Real.sqrt S : ℝ) : ℂ) * Complex.I).im = 2 * Real.sqrt S := by simp
      rw [h7, one_mul, abs_of_nonneg (by positivity)] at h6
      exact (le_abs_self _).trans h6
    have h6 : R.eval (ε * S) ≤ R.eval (Real.sinh s ^ 2) := eval_mono hR0 (by positivity) h2
    have h7 : (P m).eval (-Real.sinh s ^ 2) = (1 + Real.sinh s ^ 2) * R.eval (Real.sinh s ^ 2) ^ 2 := by
      simp only [hP, eval_mul, eval_sub, eval_one, eval_X, eval_pow]
      rw [hRe]; ring
    rw [h7] at h5
    set r := R.eval (Real.sinh s ^ 2)
    nlinarith [sq_nonneg (r - 1), sq_nonneg (Real.sinh s * r), sq_nonneg r]
  · -- the value at `0`
    have h1 := congrArg (eval 0) (hid m)
    simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X, eval_one, eval_add, eval_comp, mul_zero, zero_pow (by omega : a ≠ 0),
      zero_mul, sub_zero, mul_one, hq1 m, add_zero] at h1
    change _ = (a : ℝ) ^ 2 * (Wn m).coeff 0
    rw [coeff_zero_eq_eval_zero]
    exact h1

/-- **Theorem 6.1 (both parities).** Let `a ≥ 1` and let `𝓔` be the function of Theorem 5.1 for the order `a`: analytic at `0`,
`𝓔(0) = E₁(a)`, `𝓔'(0)/𝓔(0) = a w/6`, and `(n + a/2)^a C_{a,n,1} = 𝓔((2n + a)^{-2})` for large `n`. Then for all large `n`, even and
odd, `((n + a)/2)^{2a} C_{2a,n,2} = 𝓔((n + a)^{-2})²`. -/
theorem parity {a : ℕ} (ha : 1 ≤ a) {g : ℂ → ℂ} (hg : IsExtremal a .class1 g) {W : ℝ[X]}
    (hW : ∀ z : ℂ, (limitConst a .class1 : ℂ) ^ 2 - z ^ (2 * a) * g z ^ 2 = (a * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2)) :
    ∃ 𝓔 : ℝ → ℝ, AnalyticAt ℝ 𝓔 0 ∧ 𝓔 0 = limitConst a .class1 ∧ deriv 𝓔 0 / 𝓔 0 = a * (if a = 1 then 0 else W.coeff (a - 2)) / 6 ∧
      (∀ᶠ n : ℕ in atTop, ((n : ℝ) + a / 2) ^ a * finiteConst a n .class1 = 𝓔 (((2 * n + a : ℝ) ^ 2)⁻¹)) ∧
      ∀ᶠ n : ℕ in atTop, (((n : ℝ) + a) / 2) ^ (2 * a) * finiteConst ((2 * a : ℕ) : ℝ) n .class2 = 𝓔 (((n + a : ℝ) ^ 2)⁻¹) ^ 2 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h2a : (0 : ℝ) < ((2 * a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * a)
  obtain ⟨W', hW'm, hW'd, _, huniq, hpos, _, _⟩ := integer_order ha hg
  obtain rfl : W = W' := huniq W hW
  obtain ⟨Ω, 𝓔, hΩa, hΩ0, _, _, hΩ, h𝓔, h1, h2, h3, h4, _⟩ := expansion_core ha hg hW
  refine ⟨𝓔, h1, h2, h4, h3, ?_⟩
  obtain ⟨w', g', hadm, hval⟩ := odd_admissible ha hg hW hW'm hW'd
  have hΩp : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < Ω 0 ε := by
    refine (hΩa 0).continuousAt.eventually (lt_mem_nhds ?_)
    rw [hΩ0, coeff_zero_eq_eval_zero]; exact hpos 0 le_rfl
  have hodd : ∀ᶠ m : ℕ in atTop, ((2 * ((m + 1 : ℕ) : ℝ) + 1 + a) / 2) ^ (2 * a) * finiteConst ((2 * a : ℕ) : ℝ) (2 * (m + 1) + 1) .class2 =
      𝓔 (((2 * ((m + 1 : ℕ) : ℝ) + 1 + a) ^ 2)⁻¹) ^ 2 := by
    filter_upwards [hΩ _ _ _ _ hadm, hadm.eps.eventually h𝓔, hadm.eps.eventually hΩp] with m e1 e2 e3
    rw [hval m, e1 0, e2, mul_pow, Real.sq_sqrt e3.le]
  obtain ⟨K1, hK1⟩ := hodd.exists_forall_of_atTop
  obtain ⟨K2, hK2⟩ := h3.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (2 * K1 + 2 * K2 + 3)] with n hn
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have e1 := hK2 m (by omega)
    rw [theoremB_finite h2a, show ((2 * a : ℕ) : ℝ) / 2 = a by push_cast; ring]
    have e2 : (((2 * m : ℕ) : ℝ) + a) = 2 * m + a := by push_cast; ring
    rw [e2, ← e1, mul_pow, ← pow_mul, mul_comm a 2]
    congr 2; ring
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    have e1 := hK1 l (by omega)
    have e2 : (((2 * (l + 1) + 1 : ℕ) : ℝ) + a) = 2 * ((l + 1 : ℕ) : ℝ) + 1 + a := by push_cast; ring
    rw [e2]; exact e1

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.odd_admissible
#print axioms DiscreteSmoothing.Limit.parity
