import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic

/-!
# Entire functions of exponential type

An entire function `g` has exponential type at most `σ` if for every `ε > 0` there is a `C` with
`|g(z)| ≤ C e^{(σ + ε)|z|}`. This file has the closure properties used in Paper A, the bound
`|g(z)| ≤ M e^{σ |Im z|}` for functions bounded by `M` on the real line (Phragmén–Lindelöf), and the entire function
`sin z / z`.
-/

open Complex Filter Topology

namespace DiscreteSmoothing.Limit

/-- `g` is entire and of exponential type at most `σ`. -/
structure ExpTypeLE (σ : ℝ) (g : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ g
  growth : ∀ ε > 0, ∃ C : ℝ, ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp ((σ + ε) * ‖z‖)

namespace ExpTypeLE

variable {σ τ : ℝ} {f g : ℂ → ℂ}

lemma growth_nonneg (h : ExpTypeLE σ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp ((σ + ε) * ‖z‖) := by
  obtain ⟨C, hC⟩ := h.growth ε hε
  refine ⟨C, ?_, hC⟩
  have := hC 0
  simp at this
  exact (norm_nonneg _).trans this

lemma mono (h : ExpTypeLE σ g) (hst : σ ≤ τ) : ExpTypeLE τ g := by
  refine ⟨h.diff, fun ε hε => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h.growth_nonneg hε
  refine ⟨C, fun z => (hC z).trans ?_⟩
  gcongr

lemma mul (hf : ExpTypeLE σ f) (hg : ExpTypeLE τ g) : ExpTypeLE (σ + τ) (fun z => f z * g z) := by
  refine ⟨hf.diff.mul hg.diff, fun ε hε => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.growth_nonneg (half_pos hε)
  obtain ⟨D, hD0, hD⟩ := hg.growth_nonneg (half_pos hε)
  refine ⟨C * D, fun z => ?_⟩
  rw [norm_mul]
  calc ‖f z‖ * ‖g z‖ ≤ (C * Real.exp ((σ + ε / 2) * ‖z‖)) * (D * Real.exp ((τ + ε / 2) * ‖z‖)) := by
        gcongr
        · exact hC z
        · exact hD z
    _ = C * D * (Real.exp ((σ + ε / 2) * ‖z‖) * Real.exp ((τ + ε / 2) * ‖z‖)) := by ring
    _ = C * D * Real.exp ((σ + τ + ε) * ‖z‖) := by
        rw [← Real.exp_add]; congr 2; ring

lemma const (c : ℂ) : ExpTypeLE 0 (fun _ => c) := by
  refine ⟨differentiable_const c, fun ε hε => ⟨‖c‖, fun z => ?_⟩⟩
  have : 1 ≤ Real.exp ((0 + ε) * ‖z‖) := Real.one_le_exp (by positivity)
  nlinarith [norm_nonneg c]

lemma pow (hf : ExpTypeLE σ f) (n : ℕ) : ExpTypeLE (n * σ) (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih =>
    have := ih.mul hf
    simp only [pow_succ]
    refine this.mono (le_of_eq ?_)
    push_cast; ring

lemma add (hf : ExpTypeLE σ f) (hg : ExpTypeLE σ g) : ExpTypeLE σ (fun z => f z + g z) := by
  refine ⟨hf.diff.add hg.diff, fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hf.growth ε hε
  obtain ⟨D, hD⟩ := hg.growth ε hε
  refine ⟨C + D, fun z => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hC z) (hD z)

lemma const_mul (hf : ExpTypeLE σ f) (c : ℂ) : ExpTypeLE σ (fun z => c * f z) := by
  simpa using (const c).mul hf

lemma sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (hσ : 0 ≤ σ) (h : ∀ i ∈ s, ExpTypeLE σ (F i)) :
    ExpTypeLE σ (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const 0).mono hσ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma comp_mul (hf : ExpTypeLE σ f) {c : ℝ} (hc : 0 ≤ c) :
    ExpTypeLE (c * σ) (fun z => f ((c : ℂ) * z)) := by
  refine ⟨hf.diff.comp (by fun_prop), fun ε hε => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.growth_nonneg (show 0 < ε / (c + 1) by positivity)
  refine ⟨C, fun z => (hC _).trans ?_⟩
  have h1 : ‖(c : ℂ) * z‖ = c * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  rw [h1]
  have h2 : ε / (c + 1) * c ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : (σ + ε / (c + 1)) * (c * ‖z‖) ≤ (c * σ + ε) * ‖z‖ := by
    have := mul_le_mul_of_nonneg_right h2 (norm_nonneg z)
    nlinarith
  gcongr

/-- A bound outside the unit disc is enough. -/
lemma of_bound (hd : Differentiable ℂ g) (hσ : 0 ≤ σ) {C : ℝ}
    (h : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖g z‖ ≤ C * Real.exp (σ * ‖z‖)) : ExpTypeLE σ g := by
  refine ⟨hd, fun ε hε => ?_⟩
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨|C| + |D|, fun z => ?_⟩
  have h1 : 1 ≤ Real.exp ((σ + ε) * ‖z‖) := Real.one_le_exp (by positivity)
  have h2 : Real.exp (σ * ‖z‖) ≤ Real.exp ((σ + ε) * ‖z‖) := by
    apply Real.exp_le_exp.mpr; nlinarith [norm_nonneg z]
  rcases le_total 1 ‖z‖ with hz | hz
  · refine (h z hz).trans ?_
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    have h3 : C * Real.exp (σ * ‖z‖) ≤ |C| * Real.exp (σ * ‖z‖) := by
      gcongr; exact le_abs_self C
    nlinarith [abs_nonneg D]
  · have h4 := hD z (by simpa using hz)
    nlinarith [abs_nonneg C, abs_nonneg D, le_abs_self D]

lemma id_type : ExpTypeLE 0 (fun z => z) := by
  refine ⟨differentiable_id, fun ε hε => ⟨1 / ε, fun z => ?_⟩⟩
  have := Real.add_one_le_exp ((0 + ε) * ‖z‖)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

/-- The bound in the closed upper half plane. -/
lemma norm_le_upper (hσ : 0 ≤ σ) (h : ExpTypeLE σ g) {M : ℝ} (hM : ∀ x : ℝ, ‖g x‖ ≤ M) (z : ℂ) (hz : 0 ≤ z.im) :
    ‖g z‖ ≤ M * Real.exp (σ * z.im) := by
  have key : ∀ ε : ℝ, 0 < ε → ‖g z‖ ≤ M * Real.exp ((σ + ε) * z.im) := by
    intro ε hε
    obtain ⟨C, hC0, hC⟩ := h.growth_nonneg hε
    set f : ℂ → ℂ := fun w => g (I * w) * cexp (-((σ + ε : ℝ) : ℂ) * w) with hf
    have hfd : Differentiable ℂ f := by
      have h1 := h.diff.comp (show Differentiable ℂ fun w : ℂ => I * w by fun_prop)
      exact h1.mul (by fun_prop)
    have hfn : ∀ w, ‖f w‖ = ‖g (I * w)‖ * Real.exp (-(σ + ε) * w.re) := by
      intro w
      rw [hf]; simp only [norm_mul, Complex.norm_exp]
      congr 2
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]
    have hw := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := f) (C := M) (z := -I * z)
      hfd.diffContOnCl ?_ ?_ ?_ ?_
    · rw [hfn] at hw
      have e1 : I * (-I * z) = z := by
        rw [← mul_assoc]; simp
      have e2 : (-I * z).re = z.im := by simp
      rw [e1, e2] at hw
      calc ‖g z‖ = ‖g z‖ * Real.exp (-(σ + ε) * z.im) * Real.exp ((σ + ε) * z.im) := by
            rw [mul_assoc, ← Real.exp_add, show -(σ + ε) * z.im + (σ + ε) * z.im = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ M * Real.exp ((σ + ε) * z.im) := by gcongr
    · refine ⟨1, by norm_num, σ + ε, ?_⟩
      refine Asymptotics.IsBigO.of_bound C ?_
      refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
      rw [hfn, Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := hC (I * w)
      have h2 : ‖I * w‖ = ‖w‖ := by simp
      rw [h2] at h1
      have h3 : Real.exp (-(σ + ε) * w.re) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : 0 < w.re := hw
        nlinarith
      calc ‖g (I * w)‖ * Real.exp (-(σ + ε) * w.re) ≤ ‖g (I * w)‖ * 1 := by gcongr
        _ ≤ _ := by rw [mul_one]; exact h1
    · refine ⟨C, ?_⟩
      rw [eventually_map]
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [hfn]
      have h1 := hC (I * x)
      have h2 : ‖I * (x : ℂ)‖ = x := by simp [abs_of_nonneg hx]
      rw [h2] at h1
      calc ‖g (I * x)‖ * Real.exp (-(σ + ε) * (x : ℂ).re)
          ≤ C * Real.exp ((σ + ε) * x) * Real.exp (-(σ + ε) * (x : ℂ).re) := by gcongr
        _ = C := by
            rw [mul_assoc, ← Real.exp_add, Complex.ofReal_re, show (σ + ε) * x + -(σ + ε) * x = 0 by ring, Real.exp_zero, mul_one]
    · intro x
      rw [hfn]
      have e1 : I * ((x : ℂ) * I) = ((-x : ℝ) : ℂ) := by
        push_cast
        rw [mul_comm (x : ℂ) I, ← mul_assoc, I_mul_I]; ring
      rw [e1]
      simpa using hM (-x)
    · simpa using hz
  have ht : Tendsto (fun ε : ℝ => M * Real.exp ((σ + ε) * z.im)) (𝓝[>] 0) (𝓝 (M * Real.exp ((σ + 0) * z.im))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) 0
  rw [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε

/-- **Phragmén–Lindelöf bound.** A function of exponential type at most `σ` that is bounded by `M` on the real line
satisfies `|g(z)| ≤ M e^{σ |Im z|}` in the whole plane. -/
theorem norm_le (hσ : 0 ≤ σ) (h : ExpTypeLE σ g) {M : ℝ} (hM : ∀ x : ℝ, ‖g x‖ ≤ M) (z : ℂ) :
    ‖g z‖ ≤ M * Real.exp (σ * |z.im|) := by
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]
    exact h.norm_le_upper hσ hM z hz
  · have hn : ExpTypeLE σ (fun w => g (-w)) := by
      refine ⟨h.diff.comp (by fun_prop), fun ε hε => ?_⟩
      obtain ⟨C, hC⟩ := h.growth ε hε
      exact ⟨C, fun w => by simpa using hC (-w)⟩
    have := hn.norm_le_upper hσ (M := M) (fun x => by simpa using hM (-x)) (-z) (by simpa using hz)
    rw [abs_of_nonpos hz]
    simpa using this

/-- With a second bound `x² |g(x)| ≤ S` on the real line, `(1 + |z|²) |g(z)| ≤ (M + S) e^{σ |Im z|}` in the plane. -/
theorem norm_le_decay (hσ : 0 ≤ σ) (h : ExpTypeLE σ g) {M S : ℝ} (hM : ∀ x : ℝ, ‖g x‖ ≤ M)
    (hS : ∀ x : ℝ, x ^ 2 * ‖g x‖ ≤ S) (z : ℂ) :
    (1 + ‖z‖ ^ 2) * ‖g z‖ ≤ (M + S) * Real.exp (σ * |z.im|) := by
  have h1 := h.norm_le hσ hM z
  have h2 : ExpTypeLE σ (fun w => w ^ 2 * g w) := by
    have := (id_type.pow 2).mul h
    exact this.mono (by simp)
  have h3 := h2.norm_le hσ (M := S) (fun x => by simpa using hS x) z
  simp only [norm_mul, norm_pow] at h3
  nlinarith

/-- The derivative on the real line of a function bounded by `M` there (a crude form of Bernstein's inequality). -/
theorem norm_deriv_le (hσ : 0 ≤ σ) (h : ExpTypeLE σ g) {M : ℝ} (hM : ∀ x : ℝ, ‖g x‖ ≤ M) (x : ℝ) :
    ‖deriv g x‖ ≤ M * Real.exp σ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := g) (c := (x : ℂ)) (R := 1) (C := M * Real.exp σ)
    one_pos h.diff.diffContOnCl ?_
  · simpa using this
  · intro z hz
    refine (h.norm_le hσ hM z).trans ?_
    have h1 : |z.im| ≤ 1 := by
      have h2 := Complex.abs_im_le_norm (z - x)
      rw [mem_sphere_iff_norm.mp hz] at h2
      simpa using h2
    have : σ * |z.im| ≤ σ := by nlinarith
    gcongr

end ExpTypeLE

/-! ## The entire function `sin z / z` -/

/-- `sin z / z`, with value `1` at `0`. -/
noncomputable def sincC (z : ℂ) : ℂ := dslope Complex.sin 0 z

lemma sincC_zero : sincC 0 = 1 := by simp [sincC, dslope_same]

lemma sincC_of_ne {z : ℂ} (hz : z ≠ 0) : sincC z = Complex.sin z / z := by
  simp [sincC, dslope_of_ne _ hz, slope_def_field]

lemma sincC_ofReal (x : ℝ) : sincC (x : ℂ) = ((Real.sinc x : ℝ) : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [sincC_zero]
  · rw [sincC_of_ne (by exact_mod_cast hx), Real.sinc_of_ne_zero hx]
    push_cast; rfl

lemma sincC_neg (z : ℂ) : sincC (-z) = sincC z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [sincC_of_ne hz, sincC_of_ne (neg_ne_zero.mpr hz), Complex.sin_neg, neg_div_neg_eq]

lemma sincC_differentiable : Differentiable ℂ sincC := by
  have h : DifferentiableOn ℂ (dslope Complex.sin 0) Set.univ :=
    (Complex.differentiableOn_dslope (by simp)).mpr Complex.differentiable_sin.differentiableOn
  exact differentiableOn_univ.mp h

lemma norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.sin]
  have h1 : ‖cexp (-z * I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simp))
  have h2 : ‖cexp (z * I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simp))
  have h3 := norm_sub_le (cexp (-z * I)) (cexp (z * I))
  rw [norm_div, norm_mul]
  simp only [Complex.norm_I, mul_one, Complex.norm_ofNat]
  linarith

lemma sincC_type : ExpTypeLE 1 sincC := by
  refine ExpTypeLE.of_bound (C := 1) sincC_differentiable zero_le_one fun z hz => ?_
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  rw [sincC_of_ne hz0, norm_div, one_mul, one_mul, div_le_iff₀ (by linarith)]
  have := norm_sin_le z
  nlinarith [Real.exp_pos ‖z‖]

lemma norm_sincC_ofReal_le (x : ℝ) : ‖sincC (x : ℂ)‖ ≤ 1 := by
  rw [sincC_ofReal, Complex.norm_real]
  exact Real.abs_sinc_le_one x

lemma norm_sincC_mul (x : ℝ) : |x| * ‖sincC (x : ℂ)‖ = |Real.sin x| := by
  rw [sincC_ofReal, Complex.norm_real, Real.norm_eq_abs, ← abs_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- The exponential `e^{i c z}` has type `|c|`. -/
lemma cexp_type (c : ℝ) : ExpTypeLE |c| (fun z => cexp (I * c * z)) := by
  refine ⟨by fun_prop, fun ε hε => ⟨1, fun z => ?_⟩⟩
  rw [Complex.norm_exp, one_mul]
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_nonneg z]

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.ExpTypeLE.norm_le
#print axioms DiscreteSmoothing.Limit.ExpTypeLE.norm_le_decay
