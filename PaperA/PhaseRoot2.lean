import PaperA.PhaseRoot

/-!
# Roots of the phase to first order (Corollary 5.10(2), the displacement)
-/

open Filter Topology Asymptotics Set MeasureTheory

namespace DiscreteSmoothing.Limit

section
variable {q : ℕ} {W : Polynomial ℝ}

/-- `w = w_{k-2}`. -/
noncomputable def ww (q : ℕ) (W : Polynomial ℝ) : ℝ := if q = 0 then 0 else W.coeff (q - 1)

/-- The first-order coefficients of Theorem 5.1. -/
noncomputable def omc (q : ℕ) (W : Polynomial ℝ) (i : ℕ) : ℝ :=
  ((q : ℝ) + 1 - i) * (ww q W * W.coeff i - (if i = 0 then 0 else W.coeff (i - 1))) / 3

open Polynomial in
lemma omc_eval (hWd : W.natDegree = q) (s : ℝ) : ∑ i ∈ Finset.range (q + 1), omc q W i * s ^ i =
    (s * (s - ww q W) * (derivative W).eval s - ((q : ℝ) * s - (q + 1) * ww q W) * W.eval s) / 3 := by
  set w := ww q W with hw
  have h : ∑ i ∈ Finset.range (q + 1), C (omc q W i) * X ^ i =
      C (1 / 3) * (X * (X * derivative W) - C w * (X * derivative W) - C (q : ℝ) * (X * W) + C (((q : ℝ) + 1) * w) * W) := by
    have hX : ∀ (P : ℝ[X]) (n : ℕ), (X * P).coeff n = if n = 0 then 0 else P.coeff (n - 1) := fun P n => by
      cases n with
      | zero => simp
      | succ n => rw [coeff_X_mul]; simp
    have hXd : ∀ n : ℕ, (X * derivative W).coeff n = n * W.coeff n := fun n => by
      cases n with
      | zero => simp
      | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
    have hz : ∀ n, q < n → W.coeff n = 0 := fun n hn => coeff_eq_zero_of_natDegree_lt (by omega)
    ext n
    rw [finsetSum_coeff, coeff_C_mul, coeff_add, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, hX (X * derivative W), hX W,
      hXd (n - 1), hXd n]
    have hom : 1 / 3 * ((if n = 0 then 0 else ((n - 1 : ℕ) : ℝ) * W.coeff (n - 1)) - w * (n * W.coeff n) -
        q * (if n = 0 then 0 else W.coeff (n - 1)) + (q + 1) * w * W.coeff n) = omc q W n := by
      unfold omc
      rw [← hw]
      rcases n with _ | n
      · simp; ring
      · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; push_cast; ring
    rw [hom]
    rcases Nat.lt_or_ge n (q + 1) with h | h
    · rw [Finset.sum_eq_single n (fun i _ hi => by rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hi)])
        (fun h' => absurd (Finset.mem_range.mpr h) h'), coeff_C_mul_X_pow, ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun i hi => by
        rw [coeff_C_mul_X_pow, ite_eq_right (by have := Finset.mem_range.mp hi; omega)]]
      symm
      unfold omc
      rw [hz n (by omega), ite_eq_right (by omega)]
      rcases Nat.lt_or_ge (q + 1) n with h' | h'
      · rw [hz (n - 1) (by omega)]; ring
      · have : n = q + 1 := by omega
        subst this; push_cast; ring
  have h2 := congrArg (eval s) h
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_sub] at h2
  rw [h2]; ring

variable (hWp : ∀ s : ℝ, 0 ≤ s → 0 < W.eval s)
include hWp

lemma W_sq_deriv (u : ℝ) : HasDerivAt (fun u : ℝ => W.eval (u ^ 2)) ((Polynomial.derivative W).eval (u ^ 2) * (2 * u)) u := by
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  exact (Polynomial.hasDerivAt W (u ^ 2)).comp u h2

lemma sqrt_deriv (u : ℝ) : HasDerivAt (fun u : ℝ => Real.sqrt (W.eval (u ^ 2)))
    ((Polynomial.derivative W).eval (u ^ 2) * (2 * u) / (2 * Real.sqrt (W.eval (u ^ 2)))) u :=
  (W_sq_deriv hWp u).sqrt (hWp _ (sq_nonneg u)).ne'

/-- The first-order term of the phase in closed form. -/
lemma theta_one (hWd : W.natDegree = q) (z : ℝ) :
    (∫ u in (0 : ℝ)..z, -(u ^ q * v1 q W (omc q W) u / (2 * W.eval (u ^ 2) * Real.sqrt (W.eval (u ^ 2))))) =
      (z ^ (q + 3) - ww q W * z ^ (q + 1)) / (6 * Real.sqrt (W.eval (z ^ 2))) := by
  have hs : ∀ u : ℝ, 0 < W.eval (u ^ 2) := fun u => hWp _ (sq_nonneg u)
  have hr : ∀ u : ℝ, 0 < Real.sqrt (W.eval (u ^ 2)) := fun u => Real.sqrt_pos.mpr (hs u)
  have hder : ∀ u : ℝ, HasDerivAt (fun z : ℝ => (z ^ (q + 3) - ww q W * z ^ (q + 1)) / (6 * Real.sqrt (W.eval (z ^ 2))))
      (-(u ^ q * v1 q W (omc q W) u / (2 * W.eval (u ^ 2) * Real.sqrt (W.eval (u ^ 2))))) u := fun u => by
    have h1 := ((hasDerivAt_pow (q + 3) u).sub ((hasDerivAt_pow (q + 1) u).const_mul (ww q W))).div ((sqrt_deriv hWp u).const_mul 6)
      (mul_ne_zero (by norm_num) (hr u).ne')
    refine h1.congr_deriv ?_
    have h2 : v1 q W (omc q W) u = (u ^ 2 * (u ^ 2 - ww q W) * (Polynomial.derivative W).eval (u ^ 2) -
        ((q + 3) * u ^ 2 - (q + 1) * ww q W) * W.eval (u ^ 2)) / 3 := by
      unfold v1
      have h3 := omc_eval hWd (u ^ 2)
      simp only [← pow_mul] at h3
      rw [h3]; ring
    have h4 : W.eval (u ^ 2) = Real.sqrt (W.eval (u ^ 2)) ^ 2 := (Real.sq_sqrt (hs u).le).symm
    have hrp := (hr u).ne'
    rw [h2]
    generalize (Polynomial.derivative W).eval (u ^ 2) = d
    generalize ww q W = w
    set r := Real.sqrt (W.eval (u ^ 2)) with hrdef
    rw [h4]
    simp only [Pi.sub_apply, Nat.add_sub_cancel, show q + 3 - 1 = q + 2 by omega, pow_add]
    push_cast
    field_simp
    ring
  have hWc : Continuous fun u : ℝ => W.eval (u ^ 2) := W.continuous.comp (continuous_pow 2)
  have hv1c : Continuous (v1 q W (omc q W)) := by
    unfold v1; exact (by fun_prop : Continuous fun u : ℝ => ∑ i ∈ Finset.range (q + 1), omc q W i * u ^ (2 * i)).sub ((continuous_pow 2).mul hWc)
  have hc : Continuous fun u : ℝ => -(u ^ q * v1 q W (omc q W) u / (2 * W.eval (u ^ 2) * Real.sqrt (W.eval (u ^ 2)))) :=
    (((continuous_pow q).mul hv1c).div ((continuous_const.mul hWc).mul (Real.continuous_sqrt.comp hWc)) fun u =>
      mul_ne_zero (mul_ne_zero two_ne_zero (hs u).ne') (hr u).ne').neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u) (hc.intervalIntegrable _ _)]
  simp

omit hWp in
/-- A function whose derivative is `O(ε)` changes by `O(ε²)`. -/
lemma sq_of_deriv {f f' : ℝ → ℝ} (h : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt f (f' x) x) (h' : f' =O[𝓝 0] fun x : ℝ => x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 (0 : ℝ), |f x - f 0| ≤ C * x ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := h'.exists_nonneg
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h.and hC.bound)
  refine ⟨C, hC0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
  have hx' : |x| < δ := by simpa using hx
  have h1 := (convex_closedBall (0 : ℝ) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := C * |x|)
    (fun y hy => (hb (by
      have : |y| ≤ |x| := by simpa using hy
      simpa using this.trans_lt hx')).1.hasDerivWithinAt)
    (fun y hy => by
      have h2 : |y| ≤ |x| := by simpa using hy
      refine (hb (by simpa using h2.trans_lt hx')).2.trans ?_
      rw [Real.norm_eq_abs]; gcongr)
    (Metric.mem_closedBall_self (abs_nonneg _)) (show x ∈ Metric.closedBall (0 : ℝ) |x| by simp)
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← sq_abs x]; ring

/-- **The displacement of the roots of the phase.** -/
theorem phase_root {Ω : ℕ → ℝ → ℝ} (hWd : W.natDegree = q)
    (hΩ : ∀ i, (fun ε => Ω i ε - W.coeff i - ε * omc q W i) =O[𝓝 0] fun ε : ℝ => ε ^ 2) {x Z : ℝ} (hx : 0 < x) (hxZ : x < Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝 0, (∀ u ∈ Icc 0 Z, 0 < vv q Ω ε u) ∧
      ∀ ζ ∈ Icc 0 Z, ph q Ω ε ζ = (∫ u in (0 : ℝ)..x, u ^ q / Real.sqrt (W.eval (u ^ 2))) →
        |ζ - x - ε * ((ww q W * x - x ^ 3) / 6)| ≤ C * ε ^ 2 := by
  have hZ : 0 < Z := hx.trans hxZ
  have hs : ∀ u : ℝ, 0 < W.eval (u ^ 2) := fun u => hWp _ (sq_nonneg u)
  have hr : ∀ u : ℝ, 0 < Real.sqrt (W.eval (u ^ 2)) := fun u => Real.sqrt_pos.mpr (hs u)
  have hWc : Continuous fun u : ℝ => W.eval (u ^ 2) := W.continuous.comp (continuous_pow 2)
  have hrc : Continuous fun u : ℝ => Real.sqrt (W.eval (u ^ 2)) := Real.continuous_sqrt.comp hWc
  obtain ⟨C1, hC10, hC1⟩ := ph_expand hWd hWp hΩ hZ
  set w := ww q W with hw
  let f0 : ℝ → ℝ := fun u => u ^ q / Real.sqrt (W.eval (u ^ 2))
  let f1 : ℝ → ℝ := fun u => -(u ^ q * v1 q W (omc q W) u / (2 * W.eval (u ^ 2) * Real.sqrt (W.eval (u ^ 2))))
  let t1 : ℝ → ℝ := fun z => (z ^ (q + 3) - w * z ^ (q + 1)) / (6 * Real.sqrt (W.eval (z ^ 2)))
  let θ : ℝ → ℝ := fun z => ∫ u in (0 : ℝ)..z, f0 u
  have hf0c : Continuous f0 := (continuous_pow q).div hrc fun u => (hr u).ne'
  have hv1c : Continuous (v1 q W (omc q W)) := by
    unfold v1; exact (by fun_prop : Continuous fun u : ℝ => ∑ i ∈ Finset.range (q + 1), omc q W i * u ^ (2 * i)).sub ((continuous_pow 2).mul hWc)
  have hf1c : Continuous f1 := (((continuous_pow q).mul hv1c).div ((continuous_const.mul hWc).mul hrc) fun u =>
      mul_ne_zero (mul_ne_zero two_ne_zero (hs u).ne') (hr u).ne').neg
  have hθd : ∀ z, HasDerivAt θ (f0 z) z := fun z => (hf0c.integral_hasStrictDerivAt 0 z).hasDerivAt
  have ht1 : ∀ z, (∫ u in (0 : ℝ)..z, f1 u) = t1 z := fun z => theta_one hWp hWd z
  have ht1d : ∀ z, HasDerivAt t1 (f1 z) z := fun z => by
    have h1 : HasDerivAt (fun z => ∫ u in (0 : ℝ)..z, f1 u) (f1 z) z := (hf1c.integral_hasStrictDerivAt 0 z).hasDerivAt
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y => (ht1 y).symm)
  set δ : ℝ := (w * x - x ^ 3) / 6 with hδ
  have hzero : f0 x * δ + t1 x = 0 := by
    simp only [f0, t1, hδ, pow_add]
    have := (hr x).ne'
    field_simp; ring
  let H : ℝ → ℝ → ℝ := fun ε z => θ z + ε * t1 z
  have hHd : ∀ ε z, HasDerivAt (H ε) (f0 z + ε * f1 z) z := fun ε z => (hθd z).add ((ht1d z).const_mul ε)
  -- `H ε (x + ε δ) = θ x + O(ε²)`
  obtain ⟨C2, hC20, hC2⟩ := sq_of_deriv (f := fun ε => H ε (x + ε * δ))
    (f' := fun ε => f0 (x + ε * δ) * δ + (t1 (x + ε * δ) + ε * (f1 (x + ε * δ) * δ))) (Eventually.of_forall fun ε => by
      have h0 : HasDerivAt (fun ε : ℝ => x + ε * δ) δ ε := by simpa using ((hasDerivAt_id ε).mul_const δ).const_add x
      have h1 : HasDerivAt (fun ε => θ (x + ε * δ)) (f0 (x + ε * δ) * δ) ε := HasDerivAt.comp ε (hθd _) h0
      have h2 : HasDerivAt (fun ε => t1 (x + ε * δ)) (f1 (x + ε * δ) * δ) ε := HasDerivAt.comp ε (ht1d _) h0
      refine (h1.add ((hasDerivAt_id ε).mul h2)).congr_deriv ?_
      simp only [id]; ring) (by
      have h0 : HasDerivAt (fun ε : ℝ => x + ε * δ) δ 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δ).const_add x
      have hx0 : x + 0 * δ = x := by ring
      have hf0d : DifferentiableAt ℝ f0 x := ((hasDerivAt_pow q x).div (sqrt_deriv hWp x) (hr x).ne').differentiableAt
      have h1 : DifferentiableAt ℝ (fun ε : ℝ => f0 (x + ε * δ) * δ + t1 (x + ε * δ)) 0 := by
        have a1 : DifferentiableAt ℝ (fun ε : ℝ => f0 (x + ε * δ)) 0 :=
          DifferentiableAt.comp (0 : ℝ) (g := f0) (f := fun ε : ℝ => x + ε * δ) (by rw [hx0]; exact hf0d) h0.differentiableAt
        have a2 : DifferentiableAt ℝ (fun ε : ℝ => t1 (x + ε * δ)) 0 :=
          DifferentiableAt.comp (0 : ℝ) (g := t1) (f := fun ε : ℝ => x + ε * δ) (ht1d _).differentiableAt h0.differentiableAt
        exact (a1.mul_const δ).add a2
      have h2 := h1.isBigO_sub
      simp only [sub_zero, zero_mul, add_zero, hzero] at h2
      have h3 : (fun ε : ℝ => ε * (f1 (x + ε * δ) * δ)) =O[𝓝 0] fun ε : ℝ => ε := by
        have h4 : (fun ε : ℝ => f1 (x + ε * δ) * δ) =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
          have : Continuous fun ε : ℝ => f1 (x + ε * δ) * δ := (hf1c.comp (by fun_prop)).mul_const δ
          exact (this.tendsto 0).isBigO_one ℝ
        simpa using (isBigO_refl (fun ε : ℝ => ε) (𝓝 0)).mul h4
      refine (h2.add h3).congr_left fun ε => ?_
      ring)
  -- monotonicity on `[x/2, Z]`
  have ha : 0 < x / 2 := by positivity
  have haZ : x / 2 ≤ Z := by linarith
  obtain ⟨u0, hu0m, hu0⟩ := isCompact_Icc.exists_isMinOn (s := Icc (x / 2) Z) ⟨x / 2, le_rfl, haZ⟩ hf0c.continuousOn
  set m0 := f0 u0 with hm0
  have hm0p : 0 < m0 := div_pos (pow_pos (ha.trans_le hu0m.1) q) (hr u0)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (x / 2) Z) hf1c.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (x / 2) ⟨le_rfl, haZ⟩)
  have hθa : θ (x / 2) < θ x := by
    have h1 : StrictMonoOn θ (Icc 0 Z) := strictMonoOn_of_deriv_pos (convex_Icc 0 Z)
      (fun z _ => (hθd z).continuousAt.continuousWithinAt) fun z hz => by
        rw [interior_Icc] at hz; rw [(hθd z).deriv]; exact div_pos (pow_pos hz.1 q) (hr z)
    exact h1 ⟨ha.le, haZ⟩ ⟨hx.le, hxZ.le⟩ (by linarith)
  have t0 : Tendsto (fun ε : ℝ => |ε|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, |ε| * K ≤ m0 / 2 := by
    have := t0.mul_const K
    rw [zero_mul] at this
    exact this.eventually_le_const (by positivity)
  have e2 : ∀ᶠ ε : ℝ in 𝓝 0, x + ε * δ ∈ Icc (x / 2) Z := by
    have : Tendsto (fun ε : ℝ => x + ε * δ) (𝓝 0) (𝓝 x) := by
      have h : Continuous fun ε : ℝ => x + ε * δ := by fun_prop
      have h2 := h.tendsto 0; simpa using h2
    exact this.eventually (Icc_mem_nhds (by linarith) hxZ)
  have e3 : ∀ᶠ ε : ℝ in 𝓝 0, θ (x / 2) + ε * t1 (x / 2) + C1 * ε ^ 2 < θ x := by
    have h : Continuous fun ε : ℝ => θ (x / 2) + ε * t1 (x / 2) + C1 * ε ^ 2 := by fun_prop
    have h2 := h.tendsto 0
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h2
    exact h2.eventually_lt_const hθa
  refine ⟨2 / m0 * (C1 + C2), by positivity, ?_⟩
  filter_upwards [hC1, hC2, e1, e2, e3] with ε h1 h2 h3 h4 h5
  obtain ⟨hpos, h1⟩ := h1
  refine ⟨hpos, fun ζ hζ hc => ?_⟩
  have hexp : ∀ z ∈ Icc 0 Z, |ph q Ω ε z - H ε z| ≤ C1 * ε ^ 2 := fun z hz => by
    have h6 := h1 z hz
    change |ph q Ω ε z - θ z - ε * ∫ u in (0 : ℝ)..z, f1 u| ≤ _ at h6
    rw [ht1] at h6
    have : ph q Ω ε z - H ε z = ph q Ω ε z - θ z - ε * t1 z := by simp only [H]; ring
    rw [this]; exact h6
  change ph q Ω ε ζ = θ x at hc
  have hζa : x / 2 ≤ ζ := by
    by_contra hlt
    push Not at hlt
    have h6 := (ph_strictMono hpos hZ.le) hζ ⟨ha.le, haZ⟩ hlt
    have h7 := (abs_le.mp (hexp (x / 2) ⟨ha.le, haZ⟩)).2
    simp only [H] at h7
    rw [hc] at h6; linarith
  have hζ' : ζ ∈ Icc (x / 2) Z := ⟨hζa, hζ.2⟩
  have hd : ∀ z ∈ Icc (x / 2) Z, m0 / 2 ≤ f0 z + ε * f1 z := fun z hz => by
    have h6 : m0 ≤ f0 z := hu0 hz
    have h7 : |ε * f1 z| ≤ |ε| * K := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK z hz) (abs_nonneg _)
    have := (abs_le.mp h7).1; linarith
  have hmono : ∀ y ∈ Icc (x / 2) Z, ∀ z ∈ Icc (x / 2) Z, y ≤ z → m0 / 2 * (z - y) ≤ H ε z - H ε y :=
    (convex_Icc (x / 2) Z).mul_sub_le_image_sub_of_le_deriv (fun z _ => (hHd ε z).continuousAt.continuousWithinAt)
      (fun z _ => (hHd ε z).differentiableAt.differentiableWithinAt) fun z hz => by
        rw [(hHd ε z).deriv]; exact hd z (interior_subset hz)
  have hdist : m0 / 2 * |ζ - (x + ε * δ)| ≤ |H ε ζ - H ε (x + ε * δ)| := by
    rcases le_total (x + ε * δ) ζ with h6 | h6
    · rw [abs_of_nonneg (by linarith)]; exact (hmono _ h4 _ hζ' h6).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm (H ε ζ)]; exact (hmono _ hζ' _ h4 h6).trans (le_abs_self _)
  have hH0 : H 0 (x + 0 * δ) = θ x := by simp only [H]; rw [zero_mul, zero_mul, add_zero, add_zero]
  rw [hH0] at h2
  have h8 : |H ε ζ - H ε (x + ε * δ)| ≤ (C1 + C2) * ε ^ 2 := by
    have h9 := hexp ζ hζ
    rw [hc] at h9
    have : H ε ζ - H ε (x + ε * δ) = -(θ x - H ε ζ) - (H ε (x + ε * δ) - θ x) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]; linarith
  have h10 : ζ - x - ε * δ = ζ - (x + ε * δ) := by ring
  rw [h10]
  have h11 := hdist.trans h8
  have : |ζ - (x + ε * δ)| = 2 / m0 * (m0 / 2 * |ζ - (x + ε * δ)|) := by field_simp
  rw [this, mul_assoc]
  exact mul_le_mul_of_nonneg_left h11 (by positivity)

end

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.phase_root
