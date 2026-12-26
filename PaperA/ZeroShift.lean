import PaperA.PhaseRoot2
import PaperA.Integer3

/-!
# The displacement of zeros and peaks (Corollary 5.10(2))

For the finite extremal polynomial `Φ_ν(z) = E_ν sin F(z)` as long as `(1 - ε z²) W_ν(z²) > 0`, with the phase `F` of
`PhaseRoot.lean`. The zeros are the points where `F` is a multiple of `π`, the peaks those where it is an odd multiple of `π/2`; since
`F` is increasing, this also numbers them.
-/

open Filter Topology Asymptotics Set MeasureTheory

namespace DiscreteSmoothing.Limit

/-! ## Numbering -/

/-- If the points `y 0 < y 1 < ...` are exactly the positive points where `F` has one of the values `c 0 < c 1 < ...`, then
`F (y j) = c j`. -/
lemma numbering {F : ℝ → ℝ} {Z : ℝ} (hZ : 0 < Z) (hF : StrictMonoOn F (Icc 0 Z)) (hFc : ContinuousOn F (Icc 0 Z)) (hF0 : F 0 = 0)
    {c : ℕ → ℝ} (hc : StrictMono c) (hc0 : 0 < c 0) {n : ℕ} {y : Fin n → ℝ} (hy : StrictMono y) (hy0 : ∀ i, 0 < y i)
    (hval : ∀ z, 0 < z → z ≤ Z → ((∃ i, z = y i) ↔ ∃ m, F z = c m)) {j : ℕ} (hj : c j < F Z) :
    ∃ h : j < n, y ⟨j, h⟩ ∈ Icc 0 Z ∧ F (y ⟨j, h⟩) = c j := by
  have hcm : ∀ m ≤ j, c m < F Z := fun m hm => (hc.monotone hm).trans_lt hj
  have hcp : ∀ m, 0 < c m := fun m => hc0.trans_le (hc.monotone (Nat.zero_le m))
  -- the points with the values `c m`
  have hex : ∀ m ≤ j, ∃ ζ, 0 < ζ ∧ ζ ≤ Z ∧ F ζ = c m := fun m hm => by
    obtain ⟨ζ, hζ, h1⟩ := intermediate_value_Icc hZ.le hFc (show c m ∈ Icc (F 0) (F Z) by rw [hF0]; exact ⟨(hcp m).le, (hcm m hm).le⟩)
    refine ⟨ζ, lt_of_le_of_ne hζ.1 fun h => ?_, hζ.2, h1⟩
    rw [← h, hF0] at h1; exact (hcp m).ne h1
  -- by induction: `y m` exists and `y m ≤ ζ` whenever `F ζ = c m`
  have key : ∀ m ≤ j, ∃ h : m < n, ∀ ζ, 0 < ζ → ζ ≤ Z → F ζ = c m → y ⟨m, h⟩ ≤ ζ := by
    intro m
    induction m with
    | zero =>
      intro hm
      obtain ⟨ζ, h1, h2, h3⟩ := hex 0 hm
      obtain ⟨i, hi⟩ := (hval ζ h1 h2).mpr ⟨0, h3⟩
      have hn : 0 < n := (Nat.zero_le _).trans_lt i.2
      refine ⟨hn, fun ζ h1 h2 h3 => ?_⟩
      obtain ⟨i, hi⟩ := (hval ζ h1 h2).mpr ⟨0, h3⟩
      rw [hi]; exact hy.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
    | succ m ih =>
      intro hm
      obtain ⟨hn, hle⟩ := ih (by omega)
      have hstep : ∀ ζ, 0 < ζ → ζ ≤ Z → F ζ = c (m + 1) → ∃ i : Fin n, ζ = y i ∧ m < i := by
        intro ζ h1 h2 h3
        obtain ⟨i, hi⟩ := (hval ζ h1 h2).mpr ⟨m + 1, h3⟩
        refine ⟨i, hi, ?_⟩
        obtain ⟨ζ', h1', h2', h3'⟩ := hex m (by omega)
        have h4 : ζ' < ζ := (hF.lt_iff_lt ⟨h1'.le, h2'⟩ ⟨h1.le, h2⟩).mp (by rw [h3, h3']; exact hc (Nat.lt_succ_self m))
        have h5 : y ⟨m, hn⟩ < y i := (hle ζ' h1' h2' h3').trans_lt (hi ▸ h4)
        exact hy.lt_iff_lt.mp h5
      obtain ⟨ζ, h1, h2, h3⟩ := hex (m + 1) hm
      obtain ⟨i, _, hi⟩ := hstep ζ h1 h2 h3
      refine ⟨by have := i.2; omega, fun ζ h1 h2 h3 => ?_⟩
      obtain ⟨i, hi, him⟩ := hstep ζ h1 h2 h3
      rw [hi]; exact hy.monotone (Fin.mk_le_of_le_val him)
  have hin : ∀ m ≤ j, ∀ h : m < n, y ⟨m, h⟩ ∈ Icc 0 Z := fun m hm h => by
    obtain ⟨ζ, h1, h2, h3⟩ := hex m hm
    obtain ⟨h', hle⟩ := key m hm
    exact ⟨(hy0 _).le, (hle ζ h1 h2 h3).trans h2⟩
  -- the values
  have hvals : ∀ m ≤ j, ∀ h : m < n, F (y ⟨m, h⟩) = c m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm h
      obtain ⟨l, hl⟩ := (hval _ (hy0 ⟨m, h⟩) (hin m hm h).2).mp ⟨_, rfl⟩
      obtain ⟨ζ, h1, h2, h3⟩ := hex m hm
      obtain ⟨h', hle⟩ := key m hm
      have h4 : c l ≤ c m := by
        rw [← hl, ← h3]; exact hF.monotoneOn (hin m hm h) ⟨h1.le, h2⟩ (hle ζ h1 h2 h3)
      have h5 : l ≤ m := hc.le_iff_le.mp h4
      rcases h5.lt_or_eq with h6 | h6
      · exfalso
        have h7 := ih l h6 (by omega) (by omega)
        rw [← hl] at h7
        have h8 := hF.injOn (hin l (by omega) (by omega)) (hin m hm h) h7
        have h9 := congrArg Fin.val (hy.injective h8)
        simp only at h9; omega
      · rw [hl, h6]
  obtain ⟨h, _⟩ := key j le_rfl
  exact ⟨h, hin j le_rfl h, hvals j le_rfl h⟩

/-! ## The sine formula for the finite problem -/

lemma sine_on {A B f : ℝ → ℝ} {Z : ℝ} (hZ : 0 ≤ Z) {θ : ℝ → ℝ} (hθ0 : θ 0 = 0) (hA0 : A 0 = 0) (hB0 : B 0 = 1)
    (hAc : ContinuousOn A (Icc 0 Z)) (hBc : ContinuousOn B (Icc 0 Z)) (hθc : ContinuousOn θ (Icc 0 Z))
    (hA : ∀ x ∈ Ioo 0 Z, HasDerivAt A (f x * B x) x) (hB : ∀ x ∈ Ioo 0 Z, HasDerivAt B (-(f x * A x)) x)
    (hθ : ∀ x ∈ Ioo 0 Z, HasDerivAt θ (f x) x) (x : ℝ) (hx : x ∈ Icc 0 Z) : A x = Real.sin (θ x) := by
  have hconst : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 Z) → (∀ y ∈ Ioo 0 Z, HasDerivAt g 0 y) → g x = g 0 := fun g hg hd => by
    refine constant_of_has_deriv_right_zero hg (fun y hy => ?_) x hx
    rcases hy.1.eq_or_lt with h | h
    · subst h
      -- the right derivative at `0`
      have hZ0 : 0 < Z := hy.2
      refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 Z) (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
        ((hg 0 ⟨le_rfl, hZ⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hZ0) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hZ0] with z hz
      exact (hd z hz).deriv.symm
    · exact (hd y ⟨h, hy.2⟩).hasDerivWithinAt
  have hs := Real.continuous_sin.comp_continuousOn hθc
  have hco := Real.continuous_cos.comp_continuousOn hθc
  have h1 := hconst (fun x => A x * Real.cos (θ x) - B x * Real.sin (θ x)) ((hAc.mul hco).sub (hBc.mul hs)) fun y hy => by
    refine (((hA y hy).mul (hθ y hy).cos).sub ((hB y hy).mul (hθ y hy).sin)).congr_deriv ?_
    ring
  have h2 := hconst (fun x => A x * Real.sin (θ x) + B x * Real.cos (θ x)) ((hAc.mul hs).add (hBc.mul hco)) fun y hy => by
    refine (((hA y hy).mul (hθ y hy).sin).add ((hB y hy).mul (hθ y hy).cos)).congr_deriv ?_
    ring
  simp only [hθ0, hA0, hB0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_add] at h1 h2
  linear_combination Real.cos (θ x) * h1 + Real.sin (θ x) * h2 - A x * Real.sin_sq_add_cos_sq (θ x)

open Polynomial in
/-- `Φ_ν = E_ν sin F` on every interval `[0, Z]` on which `(1 - ε z²) W(z²) > 0`. -/
lemma finite_sine {k : ℕ} (hk : 1 ≤ k) {P W : ℝ[X]} (h1 : P.eval 0 = 1) {E ε : ℝ} (hE : 0 < E)
    (hid : ∀ z : ℝ, E ^ 2 - (z ^ k * P.eval (ε * z ^ 2)) ^ 2 =
      (2 * (critPoly ((k : ℝ) / 2) P).eval (ε * z ^ 2)) ^ 2 * (1 - ε * z ^ 2) * W.eval (z ^ 2)) (hE2 : E = k * Real.sqrt (W.eval 0))
    {v : ℝ → ℝ} (hv : ∀ u, v u = (1 - ε * u ^ 2) * W.eval (u ^ 2)) {Z : ℝ} (hZ : 0 < Z) (hvp : ∀ u ∈ Icc 0 Z, 0 < v u) (z : ℝ)
    (hz : z ∈ Icc 0 Z) : z ^ k * P.eval (ε * z ^ 2) = E * Real.sin (∫ u in (0 : ℝ)..z, u ^ (k - 1) / Real.sqrt (v u)) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  let G : ℝ[X] := P.comp (C ε * X ^ 2)
  let Dp : ℝ[X] := C 2 * (critPoly ((k : ℝ) / 2) P).comp (C ε * X ^ 2)
  let Vp : ℝ[X] := (1 - C ε * X ^ 2) * W.comp (X ^ 2)
  have hG : ∀ x, G.eval x = P.eval (ε * x ^ 2) := fun x => by simp [G, eval_comp]
  have hDp : ∀ x, Dp.eval x = 2 * (critPoly ((k : ℝ) / 2) P).eval (ε * x ^ 2) := fun x => by simp [Dp, eval_comp]
  have hVp : ∀ x, Vp.eval x = v x := fun x => by simp [Vp, eval_comp, hv]
  have hpid : C (E ^ 2) - (X ^ k * G) ^ 2 = Dp ^ 2 * Vp := Polynomial.funext fun x => by
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, hG, hDp, hVp, hv]
    rw [hid x]; ring
  have hpk : (X : ℝ[X]) ^ k = X ^ (k - 1) * X := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hder : derivative (X ^ k * G) = X ^ (k - 1) * Dp := Polynomial.funext fun x => by
    have e1 : x ^ k = x ^ (k - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hk]
    simp only [derivative_mul, derivative_X_pow, G, Dp, derivative_comp, eval_add, eval_mul, eval_comp, eval_C, eval_pow,
      eval_X, critPoly_eval, derivative_mul, derivative_C, zero_mul, zero_add, e1, eval_natCast, map_natCast]
    push_cast; ring
  have hDp0 : Dp ≠ 0 := fun h => by
    have h2 := hDp 0
    rw [h, eval_zero] at h2
    simp [critPoly_eval, h1] at h2
    omega
  -- the first-order equation
  have hode : 2 * derivative Dp * Vp + Dp * derivative Vp = -(2 * (X ^ (k - 1) * (X ^ k * G))) := by
    have h2 := congrArg derivative hpid
    rw [derivative_sub, derivative_C, zero_sub, pow_two, derivative_mul, hder, derivative_mul, pow_two, derivative_mul] at h2
    refine mul_left_cancel₀ hDp0 ?_
    linear_combination -h2
  set r : ℝ → ℝ := fun x => Real.sqrt (v x) with hr
  have hvc : Continuous v := by
    have : v = fun x => Vp.eval x := funext fun x => (hVp x).symm
    rw [this]; exact Vp.continuous
  have hrc : Continuous r := Real.continuous_sqrt.comp hvc
  let f : ℝ → ℝ := fun u => u ^ (k - 1) / r u
  have hfc : ContinuousOn f (Icc 0 Z) := (continuous_pow _).continuousOn.div hrc.continuousOn fun u hu => (Real.sqrt_pos.mpr (hvp u hu)).ne'
  let A : ℝ → ℝ := fun x => (X ^ k * G).eval x / E
  let B : ℝ → ℝ := fun x => r x * Dp.eval x / E
  have hθd : ∀ x ∈ Ioo 0 Z, HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, f u) (f x) x := fun x hx => by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hfc.continuousAt (Icc_mem_nhds hx.1 hx.2))
    · refine ContinuousOn.intervalIntegrable (hfc.mono ?_)
      rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc le_rfl hx.2.le
    · exact (hfc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hθc : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, f u) (Icc 0 Z) := by
    have h2 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := Z) (f := f)
      (by rw [uIcc_of_le hZ.le]; exact hfc.integrableOn_Icc)
    rwa [uIcc_of_le hZ.le] at h2
  have hA0 : A 0 = 0 := by simp only [A, eval_mul, eval_pow, eval_X]; rw [zero_pow (by omega)]; simp
  have hv0 : v 0 = W.eval 0 := by rw [hv]; simp
  have hB0 : B 0 = 1 := by
    have h2 : Dp.eval 0 = k := by rw [hDp]; simp [critPoly_eval, h1]; ring
    simp only [B, hr]
    rw [hv0, h2, div_eq_one_iff_eq hE.ne', hE2]; ring
  have h3 := sine_on (A := A) (B := B) (f := f) hZ.le (θ := fun x => ∫ u in (0 : ℝ)..x, f u) (by simp) hA0 hB0
    ((X ^ k * G).continuous.div_const E).continuousOn ((hrc.mul Dp.continuous).div_const E).continuousOn hθc
    (fun x hx => by
      have hrx := (Real.sqrt_pos.mpr (hvp x ⟨hx.1.le, hx.2.le⟩)).ne'
      have h4 := ((X ^ k * G).hasDerivAt x).div_const E
      refine h4.congr_deriv ?_
      rw [hder]
      simp only [f, B, eval_mul, eval_pow, eval_X, hr]
      field_simp)
    (fun x hx => by
      have hvx := hvp x ⟨hx.1.le, hx.2.le⟩
      have hrx := (Real.sqrt_pos.mpr hvx).ne'
      have h4 : HasDerivAt v ((derivative Vp).eval x) x := (Vp.hasDerivAt x).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (hVp y).symm)
      have h5 := (((h4.sqrt hvx.ne').mul (Dp.hasDerivAt x))).div_const E
      refine h5.congr_deriv ?_
      have h6 := congrArg (eval x) hode
      simp only [eval_add, eval_mul, eval_neg, eval_ofNat, hVp, eval_pow, eval_X] at h6
      simp only [f, A, hr, eval_mul, eval_pow, eval_X]
      have h7 : v x = Real.sqrt (v x) ^ 2 := (Real.sq_sqrt hvx.le).symm
      set s := Real.sqrt (v x) with hs
      rw [h7] at h6
      field_simp
      linear_combination h6)
    hθd z hz
  have h4 : z ^ k * P.eval (ε * z ^ 2) = A z * E := by simp only [A, eval_mul, eval_pow, eval_X, hG]; field_simp
  rw [h4, h3]; ring

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.numbering
#print axioms DiscreteSmoothing.Limit.finite_sine
