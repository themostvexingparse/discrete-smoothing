import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import DiscreteSmoothing.Chebyshev

/-!
# Fourier Representation of the `ℓ²(ℤ)` Smoothing Constant

Lemma L1.1: for every `k ≥ 1`, `n : ℕ`, and symmetric kernel `u : ℤ → ℝ` supported on `{-n, ..., n}`,
  `smoothingRatio' k n u = sSup { Real.sqrt (4^k * t^k * (P_u(t))^2) | t ∈ [0, 1] }`
and the supremum is attained on `[0, 1]`.

Proof:
- Upper bound: finite-support Plancherel identity via `intervalIntegral.integral_exp_mul_complex`,
  finite-sum Fourier multiplier for `conv'` and `fwdDiffPow'`, and truncation from `ℓ²(ℤ)`.
- Lower bound: real wave-packet test functions `f_R(j) = 1_{|j| ≤ R} Re(e^{i j ξ₀})`
  with `ξ₀ = arccos(1 - 2 t₀) ∈ (0, π]` and geometric-sum bound `geom_sum_mul`.
-/

open scoped BigOperators
open Polynomial Real MeasureTheory

namespace SmoothProof

/-- The real Hilbert space `ℓ²(ℤ)`. -/
abbrev l2Z := lp (fun _ : ℤ => ℝ) 2

/-- Forward difference operator `(∇ g)(j) = g(j + 1) - g(j)`. -/
def fwdDiff' (g : ℤ → ℝ) : ℤ → ℝ :=
  fun j => g (j + 1) - g j

/-- `k`-th iterated forward difference `∇^k`. -/
def fwdDiffPow' (k : ℕ) (g : ℤ → ℝ) : ℤ → ℝ :=
  fwdDiff'^[k] g

/-- Discrete convolution `(u * f)(j) = ∑_{r = -n}^{n} u(r) f(j - r)`. -/
def conv' (n : ℕ) (u : ℤ → ℝ) (f : ℤ → ℝ) : ℤ → ℝ :=
  fun j => ∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), u r * f (j - r)

/-- The `ℓ²(ℤ)`-norm `√(∑' j : ℤ, (g j)^2)`. -/
noncomputable def l2Norm' (g : ℤ → ℝ) : ℝ :=
  Real.sqrt (∑' j : ℤ, (g j) ^ 2)

/-- The smoothing constant of `u` for `∇^k`. -/
noncomputable def smoothingRatio' (k n : ℕ) (u : ℤ → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : l2Z, f ≠ 0 ∧ r = l2Norm' (fwdDiffPow' k (conv' n u (fun j => f j))) / ‖f‖ }

/-- Symmetric integer box `{-A, ..., A}`. -/
def intBox (A : ℕ) : Finset ℤ := Finset.Icc (-(A : ℤ)) (A : ℤ)

lemma mem_intBox_iff {A : ℕ} {j : ℤ} : j ∈ intBox A ↔ j.natAbs ≤ A := by
  simp only [intBox, Finset.mem_Icc]
  omega

/-! ## 1. Finite-Support Plancherel Identity -/

/-- Orthogonality of complex exponentials on `[0, 2π]`. -/
lemma integral_exp_int_mul_I (m : ℤ) :
    (∫ ξ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (ξ : ℂ))) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [Complex.real_smul]
  · simp only [hm, ite_false]
    have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hc
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    rw [h]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have heq : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hexp, sub_self, zero_div]

/-- Finite-support Plancherel identity on `ℤ`. -/
lemma finite_plancherel (s : Finset ℤ) (g : ℤ → ℝ) :
    ∑ j ∈ s, (g j) ^ 2 =
      (1 / (2 * Real.pi)) * ∫ ξ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j ∈ s, (g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ))‖ ^ 2 := by
  -- Lift equality to ℂ
  apply Complex.ofReal_injective
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  -- Rewrite integrand as double sum of exponentials
  have hint_eq : ∀ ξ : ℝ,
      ((‖∑ j ∈ s, (g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ s, ∑ l ∈ s, ((g j : ℂ) * (g l : ℂ)) *
        Complex.exp (Complex.I * ((l - j : ℤ) : ℂ) * (ξ : ℂ)) := by
    intro ξ
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-Complex.I * (l : ℂ) * (ξ : ℂ)) =
        Complex.I * (l : ℂ) * (ξ : ℂ) := by
      simp [Complex.conj_I]
    rw [hconj]
    calc (g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) *
          ((g l : ℂ) * Complex.exp (Complex.I * (l : ℂ) * (ξ : ℂ)))
        = ((g j : ℂ) * (g l : ℂ)) *
          (Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) * Complex.exp (Complex.I * (l : ℂ) * (ξ : ℂ))) := by ring
      _ = ((g j : ℂ) * (g l : ℂ)) *
          Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ) + Complex.I * (l : ℂ) * (ξ : ℂ)) := by
            rw [← Complex.exp_add]
      _ = ((g j : ℂ) * (g l : ℂ)) * Complex.exp (Complex.I * ((l - j : ℤ) : ℂ) * (ξ : ℂ)) := by
            congr 2; push_cast; ring
  have hRHS_int : ((∫ ξ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ j ∈ s, (g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * ∑ j ∈ s, (g j : ℂ) ^ 2 := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hint_eq]
    rw [intervalIntegral.integral_finsetSum]
    · trans ∑ j ∈ s, ((2 * Real.pi : ℝ) : ℂ) * (g j : ℂ) ^ 2
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [intervalIntegral.integral_finsetSum]
        · have hterm : ∀ l ∈ s,
              (∫ ξ in (0 : ℝ)..(2 * Real.pi),
                ((g j : ℂ) * (g l : ℂ)) * Complex.exp (Complex.I * ((l - j : ℤ) : ℂ) * (ξ : ℂ))) =
              if l = j then ((2 * Real.pi : ℝ) : ℂ) * (g j : ℂ) ^ 2 else 0 := by
            intro l _
            rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
            by_cases hlj : l = j
            · subst hlj; simp only [sub_self, ite_true]; ring
            · have hne : l - j ≠ 0 := sub_ne_zero.mpr hlj
              simp [hlj, hne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s j]
          simp [hj]
        · intro l _
          exact (Continuous.intervalIntegrable (by fun_prop) _ _)
      · rw [← Finset.mul_sum]
    · intro j _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Complex.ofReal_mul, hRHS_int]
  push_cast
  have hpi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_ne
  push_cast at hpi_c
  field_simp [hpi_c]

/-! ## 2. Finite-Support Fourier Multipliers -/

lemma conv_supp_box (n R : ℕ) (u f : ℤ → ℝ)
    (hf : ∀ j : ℤ, R < j.natAbs → f j = 0) :
    ∀ j : ℤ, R + n < j.natAbs → conv' n u f j = 0 := by
  intro j hj
  unfold conv'
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr' : r.natAbs ≤ n := by simp only [Finset.mem_Icc] at hr; omega
  have hjr : R < (j - r).natAbs := by omega
  rw [hf (j - r) hjr, mul_zero]

lemma fwdDiff_supp_box (B : ℕ) (g : ℤ → ℝ)
    (hg : ∀ j : ℤ, B < j.natAbs → g j = 0) :
    ∀ j : ℤ, B + 1 < j.natAbs → fwdDiff' g j = 0 := by
  intro j hj
  unfold fwdDiff'
  rw [hg (j + 1) (by omega), hg j (by omega), sub_zero]

lemma fwdDiffPow_supp_box (k B : ℕ) (g : ℤ → ℝ)
    (hg : ∀ j : ℤ, B < j.natAbs → g j = 0) :
    ∀ j : ℤ, B + k < j.natAbs → fwdDiffPow' k g j = 0 := by
  induction k generalizing g B with
  | zero => simpa [fwdDiffPow'] using hg
  | succ m ih =>
    intro j hj
    have hstep : fwdDiffPow' (m + 1) g = fwdDiffPow' m (fwdDiff' g) := by
      unfold fwdDiffPow'; exact Function.iterate_succ_apply fwdDiff' m g
    rw [hstep]
    exact ih (B + 1) (fwdDiff' g) (fwdDiff_supp_box B g hg) j (by omega)

/-- Rewriting a finite Fourier sum on a larger box when `g` is supported on `intBox B`. -/
lemma fourierSum_box_eq (B C : ℕ) (hBC : B ≤ C) (g : ℤ → ℝ)
    (hg : ∀ j : ℤ, B < j.natAbs → g j = 0) (ξ : ℝ) :
    ∑ j ∈ intBox C, (g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) =
    ∑ j ∈ intBox B, (g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) := by
  symm
  refine Finset.sum_subset (fun j hj => ?_) (fun j _ hnot => ?_)
  · rw [mem_intBox_iff] at hj ⊢; omega
  · rw [mem_intBox_iff] at hnot
    rw [hg j (by omega), Complex.ofReal_zero, zero_mul]

/-- Convolution theorem on finite support. -/
lemma fourierSum_conv (n R : ℕ) (u f : ℤ → ℝ)
    (hf : ∀ j : ℤ, R < j.natAbs → f j = 0) (ξ : ℝ) :
    ∑ j ∈ intBox (R + n), (conv' n u f j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) =
      (∑ r ∈ intBox n, (u r : ℂ) * Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ))) *
      (∑ l ∈ intBox R, (f l : ℂ) * Complex.exp (-Complex.I * (l : ℂ) * (ξ : ℂ))) := by
  have h1 : ∑ j ∈ intBox (R + n), (conv' n u f j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) =
      ∑ j ∈ intBox (R + n), ∑ r ∈ intBox n,
        ((u r : ℂ) * (f (j - r) : ℂ)) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold conv' intBox
    push_cast
    rw [Finset.sum_mul]
  rw [h1, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mul_sum]
  have hrn : r.natAbs ≤ n := mem_intBox_iff.mp hr
  -- Reindex l = j - r: as l ranges over intBox R, j = l + r lies in intBox (R + n)
  -- and outside j = l + r with l ∈ intBox R, f (j - r) = 0!
  let sImg : Finset ℤ := (intBox R).image (fun l => l + r)
  have hsub : sImg ⊆ intBox (R + n) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨l, hl, rfl⟩
    rw [mem_intBox_iff] at hl ⊢
    omega
  have htrim : ∑ j ∈ intBox (R + n),
      ((u r : ℂ) * (f (j - r) : ℂ)) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) =
      ∑ j ∈ sImg, ((u r : ℂ) * (f (j - r) : ℂ)) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) := by
    symm
    refine Finset.sum_subset hsub fun j _ hnot => ?_
    have hgt : R < (j - r).natAbs := by
      by_contra hle
      push Not at hle
      apply hnot
      exact Finset.mem_image.mpr ⟨j - r, mem_intBox_iff.mpr hle, sub_add_cancel j r⟩
    rw [hf (j - r) hgt, Complex.ofReal_zero, mul_zero, zero_mul]
  rw [htrim, Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_sub_cancel_right]
  have hexp : Complex.exp (-Complex.I * ((l + r : ℤ) : ℂ) * (ξ : ℂ)) =
      Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (ξ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Forward-difference multiplier on finite support. -/
lemma fourierSum_fwdDiff (B : ℕ) (g : ℤ → ℝ)
    (hg : ∀ j : ℤ, B < j.natAbs → g j = 0) (ξ : ℝ) :
    ∑ j ∈ intBox (B + 1), (fwdDiff' g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) =
      (Complex.exp (Complex.I * (ξ : ℂ)) - 1) *
      ∑ j ∈ intBox B, (g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) := by
  have hsplit : ∑ j ∈ intBox (B + 1), (fwdDiff' g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) =
      (∑ j ∈ intBox (B + 1), (g (j + 1) : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ))) -
      (∑ j ∈ intBox (B + 1), (g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold fwdDiff'; push_cast; ring
  rw [hsplit]
  have h2 := fourierSum_box_eq B (B + 1) (Nat.le_succ B) g hg ξ
  have h1 : ∑ j ∈ intBox (B + 1), (g (j + 1) : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) =
      Complex.exp (Complex.I * (ξ : ℂ)) *
      ∑ l ∈ intBox B, (g l : ℂ) * Complex.exp (-Complex.I * (l : ℂ) * (ξ : ℂ)) := by
    let sImg : Finset ℤ := (intBox B).image (fun l => l - 1)
    have hsub : sImg ⊆ intBox (B + 1) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨l, hl, rfl⟩
      rw [mem_intBox_iff] at hl ⊢; omega
    have htrim : ∑ j ∈ intBox (B + 1), (g (j + 1) : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) =
        ∑ j ∈ sImg, (g (j + 1) : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) := by
      symm
      refine Finset.sum_subset hsub fun j _ hnot => ?_
      have hgt : B < (j + 1).natAbs := by
        by_contra hle; push Not at hle
        apply hnot
        exact Finset.mem_image.mpr ⟨j + 1, mem_intBox_iff.mpr hle, by omega⟩
      rw [hg (j + 1) hgt, Complex.ofReal_zero, zero_mul]
    rw [htrim, Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl1 : l - 1 + 1 = l := by omega
    rw [hl1]
    have hexp : Complex.exp (-Complex.I * ((l - 1 : ℤ) : ℂ) * (ξ : ℂ)) =
        Complex.exp (Complex.I * (ξ : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [h1, h2]; ring

/-- `k`-th forward-difference multiplier on finite support. -/
lemma fourierSum_fwdDiffPow (k B : ℕ) (g : ℤ → ℝ)
    (hg : ∀ j : ℤ, B < j.natAbs → g j = 0) (ξ : ℝ) :
    ∑ j ∈ intBox (B + k), (fwdDiffPow' k g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) =
      (Complex.exp (Complex.I * (ξ : ℂ)) - 1) ^ k *
      ∑ j ∈ intBox B, (g j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ)) := by
  induction k generalizing B g with
  | zero => simp [fwdDiffPow']
  | succ m ih =>
    have hstep : fwdDiffPow' (m + 1) g = fwdDiffPow' m (fwdDiff' g) := by
      unfold fwdDiffPow'; exact Function.iterate_succ_apply fwdDiff' m g
    rw [hstep, show B + (m + 1) = (B + 1) + m by omega]
    rw [ih (B + 1) (fwdDiff' g) (fwdDiff_supp_box B g hg), fourierSum_fwdDiff B g hg]
    ring

/-- Finite-support energy bound from pointwise polynomial bound. -/
lemma finite_support_energy_bound (k n R : ℕ) (u f : ℤ → ℝ)
    (hsymm : ∀ r : ℤ, u (-r) = u r)
    (hf : ∀ j : ℤ, R < j.natAbs → f j = 0)
    (M : ℝ) (_hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2 ≤ M ^ 2) :
    ∑ j ∈ intBox (R + n + k), (fwdDiffPow' k (conv' n u f) j) ^ 2 ≤
      M ^ 2 * ∑ j ∈ intBox R, (f j) ^ 2 := by
  rw [finite_plancherel (intBox (R + n + k)), finite_plancherel (intBox R)]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hstep : ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ j ∈ intBox (R + n + k), (fwdDiffPow' k (conv' n u f) j : ℂ) *
        Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ))‖ ^ 2 ≤
      ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      M ^ 2 * ‖∑ j ∈ intBox R, (f j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ))‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (le_of_lt hpi_pos) ?_ ?_ fun ξ _ => ?_
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · rw [fourierSum_fwdDiffPow k (R + n) (conv' n u f) (conv_supp_box n R u f hf) ξ,
          fourierSum_conv n R u f hf ξ]
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      have hfu : ∑ r ∈ intBox n, (u r : ℂ) * Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ)) =
          (((polyOfKernel n u).eval ((1 - Real.cos ξ) / 2) : ℝ) : ℂ) := by
        unfold intBox
        rw [fourierTransformC_eq_real n u hsymm ξ, polyOfKernel_eval_half_sub_cos n u ξ]
      rw [hfu, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_exp_I_sub_one_pow_sq k ξ]
      have ht_mem : (1 - Real.cos ξ) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
        have hc1 := Real.neg_one_le_cos ξ
        have hc2 := Real.cos_le_one ξ
        constructor <;> linarith
      have hpt := hbound ((1 - Real.cos ξ) / 2) ht_mem
      have hsq_nn : 0 ≤ ‖∑ j ∈ intBox R, (f j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ))‖ ^ 2 :=
        sq_nonneg _
      nlinarith
  rw [intervalIntegral.integral_const_mul] at hstep
  have h1 : (1 / (2 * Real.pi)) * ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ j ∈ intBox (R + n + k), (fwdDiffPow' k (conv' n u f) j : ℂ) *
        Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ))‖ ^ 2 ≤
      (1 / (2 * Real.pi)) * (M ^ 2 * ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ j ∈ intBox R, (f j : ℂ) * Complex.exp (-Complex.I * (j : ℂ) * (ξ : ℂ))‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hstep (by positivity)
  linarith

/-! ## 3. Locality & Upper Bound for All `f ∈ ℓ²(ℤ)` -/

lemma fwdDiffPow_congr_window (k : ℕ) (g1 g2 : ℤ → ℝ) (j : ℤ)
    (h : ∀ l : ℤ, j ≤ l → l ≤ j + k → g1 l = g2 l) :
    fwdDiffPow' k g1 j = fwdDiffPow' k g2 j := by
  induction k generalizing g1 g2 j with
  | zero => exact h j le_rfl (by omega)
  | succ m ih =>
    have hstep1 : fwdDiffPow' (m + 1) g1 j = fwdDiffPow' m (fwdDiff' g1) j := by
      unfold fwdDiffPow'; rw [Function.iterate_succ_apply]
    have hstep2 : fwdDiffPow' (m + 1) g2 j = fwdDiffPow' m (fwdDiff' g2) j := by
      unfold fwdDiffPow'; rw [Function.iterate_succ_apply]
    rw [hstep1, hstep2]
    refine ih (fwdDiff' g1) (fwdDiff' g2) j fun l hl1 hl2 => ?_
    unfold fwdDiff'
    rw [h (l + 1) (by omega) (by omega), h l (by omega) (by omega)]

lemma conv_congr_window (n : ℕ) (u f1 f2 : ℤ → ℝ) (l : ℤ)
    (h : ∀ m : ℤ, l - n ≤ m → m ≤ l + n → f1 m = f2 m) :
    conv' n u f1 l = conv' n u f2 l := by
  unfold conv'
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Finset.mem_Icc] at hr
  rw [h (l - r) (by omega) (by omega)]

/-- For `f ∈ ℓ²(ℤ)`, `∑_{j ∈ s} (f j)^2 ≤ ‖f‖^2`. -/
lemma lp2_sum_sq_le_norm_sq (f : l2Z) (s : Finset ℤ) :
    ∑ j ∈ s, (f j) ^ 2 ≤ ‖f‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.sum_rpow_le_norm_rpow hp f s
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2] at h
  have hrew1 : ∀ j : ℤ, ‖f j‖ ^ (2 : ℝ) = (f j) ^ 2 := by
    intro j
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hrew2 : ‖f‖ ^ (2 : ℝ) = ‖f‖ ^ 2 := Real.rpow_two ‖f‖
  simp_rw [hrew1] at h
  rwa [hrew2] at h

/-- Partial sum upper bound for every `f ∈ ℓ²(ℤ)` under a pointwise polynomial bound. -/
lemma partial_sum_sq_le_of_poly_bound (k n : ℕ) (u : ℤ → ℝ)
    (hsymm : ∀ r : ℤ, u (-r) = u r)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2 ≤ M ^ 2)
    (f : l2Z) (T : Finset ℤ) :
    ∑ j ∈ T, (fwdDiffPow' k (conv' n u (fun j => f j)) j) ^ 2 ≤ M ^ 2 * ‖f‖ ^ 2 := by
  let S : ℕ := T.sup Int.natAbs
  let R : ℕ := S + n + k
  let fR : ℤ → ℝ := fun j => if j.natAbs ≤ R then f j else 0
  have hfR_supp : ∀ j : ℤ, R < j.natAbs → fR j = 0 := by
    intro j hj; simp [fR, show ¬ (j.natAbs ≤ R) by omega]
  have hT_sub : T ⊆ intBox (R + n + k) := by
    intro j hj
    rw [mem_intBox_iff]
    have hle : j.natAbs ≤ S := Finset.le_sup (f := Int.natAbs) hj
    omega
  have hT_eq : ∀ j ∈ T,
      fwdDiffPow' k (conv' n u (fun j => f j)) j = fwdDiffPow' k (conv' n u fR) j := by
    intro j hj
    have hle : j.natAbs ≤ S := Finset.le_sup (f := Int.natAbs) hj
    refine fwdDiffPow_congr_window k _ _ j fun l hl1 hl2 => ?_
    refine conv_congr_window n u _ _ l fun m hm1 hm2 => ?_
    have hm_abs : m.natAbs ≤ R := by omega
    simp [fR, hm_abs]
  calc ∑ j ∈ T, (fwdDiffPow' k (conv' n u (fun j => f j)) j) ^ 2
      = ∑ j ∈ T, (fwdDiffPow' k (conv' n u fR) j) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => by rw [hT_eq j hj]
    _ ≤ ∑ j ∈ intBox (R + n + k), (fwdDiffPow' k (conv' n u fR) j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun _ _ _ => sq_nonneg _)
    _ ≤ M ^ 2 * ∑ j ∈ intBox R, (fR j) ^ 2 :=
          finite_support_energy_bound k n R u fR hsymm hfR_supp M hM hbound
    _ = M ^ 2 * ∑ j ∈ intBox R, (f j) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun j hj => by simp [fR, mem_intBox_iff.mp hj]
    _ ≤ M ^ 2 * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (lp2_sum_sq_le_norm_sq f (intBox R)) (sq_nonneg M)

/-- Square-summability of `∇^k (u * f)` for any symmetric kernel `u` and any `f ∈ ℓ²(ℤ)`. -/
theorem summable_sq_fwdDiffPow_conv (k n : ℕ) (u : ℤ → ℝ)
    (hsymm : ∀ r : ℤ, u (-r) = u r) (f : l2Z) :
    Summable (fun j : ℤ => (fwdDiffPow' k (conv' n u (fun l => f l)) j) ^ 2) := by
  have hcont : ContinuousOn (fun t : ℝ => (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2) (Set.Icc 0 1) :=
    (by fun_prop : Continuous _).continuousOn
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  let M : ℝ := Real.sqrt ((4 : ℝ) ^ k * t0 ^ k * ((polyOfKernel n u).eval t0) ^ 2)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2 ≤ M ^ 2 := by
    intro t ht
    have hnn : 0 ≤ (4 : ℝ) ^ k * t0 ^ k * ((polyOfKernel n u).eval t0) ^ 2 := by
      have h0t : 0 ≤ t0 := ht0.1; positivity
    rw [Real.sq_sqrt hnn]
    exact hmax ht
  exact summable_of_sum_le (fun _ => sq_nonneg _)
    (partial_sum_sq_le_of_poly_bound k n u hsymm M (Real.sqrt_nonneg _) hbound f)

/-- Upper bound for every `f ∈ ℓ²(ℤ)`. -/
theorem l2Norm_le_of_poly_bound (k n : ℕ) (u : ℤ → ℝ)
    (hsymm : ∀ r : ℤ, u (-r) = u r)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2 ≤ M ^ 2)
    (f : l2Z) :
    l2Norm' (fwdDiffPow' k (conv' n u (fun j => f j))) ≤ M * ‖f‖ := by
  have hpartial := partial_sum_sq_le_of_poly_bound k n u hsymm M hM hbound f
  have hsumm : Summable (fun j : ℤ => (fwdDiffPow' k (conv' n u (fun j => f j)) j) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hpartial
  have htsum : ∑' j : ℤ, (fwdDiffPow' k (conv' n u (fun j => f j)) j) ^ 2 ≤ M ^ 2 * ‖f‖ ^ 2 :=
    hsumm.tsum_le_of_sum_le hpartial
  unfold l2Norm'
  calc Real.sqrt (∑' j : ℤ, (fwdDiffPow' k (conv' n u (fun j => f j)) j) ^ 2)
      ≤ Real.sqrt (M ^ 2 * ‖f‖ ^ 2) := Real.sqrt_le_sqrt htsum
    _ = Real.sqrt ((M * ‖f‖) ^ 2) := by rw [mul_pow]
    _ = M * ‖f‖ := Real.sqrt_sq (mul_nonneg hM (norm_nonneg f))

/-- There exists a nonzero element in `ℓ²(ℤ)` (namely the Kronecker delta at `0`). -/
lemma exists_nonzero_l2Z : ∃ f : l2Z, f ≠ 0 := by
  refine ⟨lp.single 2 (0 : ℤ) (1 : ℝ), ?_⟩
  intro h0
  have := congrArg (fun g : l2Z => g 0) h0
  simp [lp.single_apply] at this

/-- Upper bound on `smoothingRatio' k n u`. -/
theorem smoothingRatio_le_of_poly_bound (k n : ℕ) (u : ℤ → ℝ)
    (hsymm : ∀ r : ℤ, u (-r) = u r)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2 ≤ M ^ 2) :
    smoothingRatio' k n u ≤ M := by
  unfold smoothingRatio'
  obtain ⟨f0, hf0⟩ := exists_nonzero_l2Z
  refine csSup_le ⟨_, ⟨f0, hf0, rfl⟩⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  rw [div_le_iff₀ hfnorm]
  exact l2Norm_le_of_poly_bound k n u hsymm M hM hbound f

/-- The set of smoothing ratios is bounded above (by the maximum of the continuous polynomial on `[0, 1]`). -/
lemma smoothingRatio_bddAbove (k n : ℕ) (u : ℤ → ℝ) (hsymm : ∀ r : ℤ, u (-r) = u r) :
    BddAbove { r : ℝ | ∃ f : l2Z, f ≠ 0 ∧ r = l2Norm' (fwdDiffPow' k (conv' n u (fun j => f j))) / ‖f‖ } := by
  have hcont : ContinuousOn (fun t : ℝ => (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2) (Set.Icc 0 1) :=
    (by fun_prop : Continuous _).continuousOn
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  let M : ℝ := Real.sqrt ((4 : ℝ) ^ k * t0 ^ k * ((polyOfKernel n u).eval t0) ^ 2)
  refine ⟨M, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  rw [div_le_iff₀ hfnorm]
  refine l2Norm_le_of_poly_bound k n u hsymm M (Real.sqrt_nonneg _) (fun t ht => ?_) f
  have hnn : 0 ≤ (4 : ℝ) ^ k * t0 ^ k * ((polyOfKernel n u).eval t0) ^ 2 := by
    have h0t : 0 ≤ t0 := ht0.1
    positivity
  rw [Real.sq_sqrt hnn]
  exact hmax ht

/-! ## 4. Lower Bound via Real Wave Packets -/

/-- Elementary identity: `(u.re)^2 = (‖u‖^2 + (u^2).re) / 2` for every `u : ℂ`. -/
lemma complex_re_sq_eq (u : ℂ) :
    u.re ^ 2 = (‖u‖ ^ 2 + (u ^ 2).re) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq u, Complex.mul_re]
  ring

/-- Action of `fwdDiffPow' k` on `j ↦ Re(c * e^{i j ξ})` on an interior window. -/
lemma fwdDiffPow_re_exp (k : ℕ) (c : ℂ) (ξ : ℝ) (g : ℤ → ℝ) (a b : ℤ)
    (hg : ∀ j : ℤ, a ≤ j → j ≤ b + k → g j = (c * Complex.exp (Complex.I * (j : ℂ) * (ξ : ℂ))).re) :
    ∀ j : ℤ, a ≤ j → j ≤ b →
      fwdDiffPow' k g j = (c * (Complex.exp (Complex.I * (ξ : ℂ)) - 1) ^ k *
        Complex.exp (Complex.I * (j : ℂ) * (ξ : ℂ))).re := by
  induction k generalizing c g b with
  | zero =>
    intro j hj1 hj2
    simpa [fwdDiffPow'] using hg j hj1 (by omega)
  | succ m ih =>
    intro j hj1 hj2
    have hstep : fwdDiffPow' (m + 1) g j = fwdDiffPow' m (fwdDiff' g) j := by
      unfold fwdDiffPow'; rw [Function.iterate_succ_apply]
    rw [hstep]
    have hdg : ∀ l : ℤ, a ≤ l → l ≤ b + m →
        fwdDiff' g l = (c * (Complex.exp (Complex.I * (ξ : ℂ)) - 1) *
          Complex.exp (Complex.I * (l : ℂ) * (ξ : ℂ))).re := by
      intro l hl1 hl2
      unfold fwdDiff'
      rw [hg (l + 1) (by omega) (by omega), hg l (by omega) (by omega), ← Complex.sub_re]
      congr 1
      have hexp : Complex.exp (Complex.I * ((l + 1 : ℤ) : ℂ) * (ξ : ℂ)) =
          Complex.exp (Complex.I * (ξ : ℂ)) * Complex.exp (Complex.I * (l : ℂ) * (ξ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [ih (c * (Complex.exp (Complex.I * (ξ : ℂ)) - 1)) (fwdDiff' g) b hdg j hj1 hj2]
    congr 1; ring

/-- Geometric sum bound for `∑_{j=-A}^{A} e^{2 i j ξ}` when `0 < ξ < π`. -/
lemma norm_sum_exp_two_I_le (A : ℕ) (ξ : ℝ) (h0 : 0 < ξ) (hpi : ξ < Real.pi) :
    ‖∑ j ∈ intBox A, Complex.exp (Complex.I * (2 : ℂ) * (j : ℂ) * (ξ : ℂ))‖ ≤
      2 / ‖Complex.exp (Complex.I * ((2 * ξ : ℝ) : ℂ)) - 1‖ := by
  let q : ℂ := Complex.exp (Complex.I * ((2 * ξ : ℝ) : ℂ))
  have hq_ne : q ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have him := congrArg Complex.im hm
    have h2 : (m : ℝ) * (2 * Real.pi) = 2 * ξ := by
      have hl : (Complex.I * ((2 * ξ : ℝ) : ℂ)).im = 2 * ξ := by
        simp [Complex.mul_im]
      have hr : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
        have : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_im]
        simp
      linarith
    have hm_gt : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have hm_lt : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm_gt
    have hm_lt1 : m < (1 : ℤ) := by exact_mod_cast hm_lt
    omega
  -- Reindex intBox A as {m - A | m ∈ range (2A + 1)}
  have hbij : ∑ j ∈ intBox A, Complex.exp (Complex.I * (2 : ℂ) * (j : ℂ) * (ξ : ℂ)) =
      Complex.exp (Complex.I * (2 : ℂ) * (-(A : ℤ) : ℂ) * (ξ : ℂ)) *
        ∑ m ∈ Finset.range (2 * A + 1), q ^ m := by
    have hset : intBox A = (Finset.range (2 * A + 1)).image (fun m : ℕ => (m : ℤ) - (A : ℤ)) := by
      ext j
      simp only [intBox, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨(j + (A : ℤ)).toNat, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hset, Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show q ^ m = Complex.exp ((m : ℂ) * (Complex.I * ((2 * ξ : ℝ) : ℂ))) from
        (Complex.exp_nat_mul _ m).symm, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hbij, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * (2 : ℂ) * (-(A : ℤ) : ℂ) * (ξ : ℂ))‖ = 1 := by
    have heq : Complex.I * (2 : ℂ) * (-(A : ℤ) : ℂ) * (ξ : ℂ) =
        (((2 * (-(A : ℤ) : ℝ) * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hgeom : ∑ m ∈ Finset.range (2 * A + 1), q ^ m = (q ^ (2 * A + 1) - 1) / (q - 1) := by
    have hmul : (∑ m ∈ Finset.range (2 * A + 1), q ^ m) * (q - 1) = q ^ (2 * A + 1) - 1 := by
      clear hq_ne hbij hunit
      induction (2 * A + 1) with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    exact eq_div_of_mul_eq (sub_ne_zero.mpr hq_ne) hmul
  rw [hunit, one_mul, hgeom, norm_div]
  have hnum : ‖q ^ (2 * A + 1) - 1‖ ≤ 2 := by
    have hq1 : ‖q‖ = 1 := by
      have heq : Complex.I * ((2 * ξ : ℝ) : ℂ) = (((2 * ξ : ℝ) : ℂ) * Complex.I) := by ring
      rw [show q = Complex.exp (Complex.I * ((2 * ξ : ℝ) : ℂ)) from rfl, heq,
          Complex.norm_exp_ofReal_mul_I]
    calc ‖q ^ (2 * A + 1) - 1‖ ≤ ‖q ^ (2 * A + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, hq1, one_pow, norm_one]
      _ = 2 := by norm_num
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)

/-- Construct an `l2Z` element from a finitely supported function on `intBox R`. -/
noncomputable def mkFinL2 (R : ℕ) (g : ℤ → ℝ) : l2Z :=
  ⟨fun j => if j.natAbs ≤ R then g j else 0, by
    change Memℓp (fun j : ℤ => if j.natAbs ≤ R then g j else 0) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    refine summable_of_ne_finset_zero (s := intBox R) fun j hj => ?_
    have hnot : ¬ (j.natAbs ≤ R) := fun h => hj (mem_intBox_iff.mpr h)
    simp [hnot]⟩

lemma mkFinL2_norm_sq (R : ℕ) (g : ℤ → ℝ) :
    ‖mkFinL2 R g‖ ^ 2 = ∑ j ∈ intBox R, (g j) ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp (mkFinL2 R g)
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2, Real.rpow_two] at h
  rw [h]
  have hrew : ∀ j : ℤ, ‖(mkFinL2 R g) j‖ ^ (2 : ℝ) = if j ∈ intBox R then (g j) ^ 2 else 0 := by
    intro j
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    show (if j.natAbs ≤ R then g j else 0) ^ 2 = _
    by_cases hj : j ∈ intBox R
    · simp [hj, mem_intBox_iff.mp hj]
    · have hnot : ¬ (j.natAbs ≤ R) := fun h => hj (mem_intBox_iff.mpr h)
      simp [hj, hnot]
  simp_rw [hrew]
  rw [tsum_eq_sum (s := intBox R) (fun j hj => by simp [hj])]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

private lemma wave_ineq_aux {val ε R nk B : ℝ} (hε : 0 < ε) (hve : ε < val)
    (hnk : 0 ≤ nk) (hB : 0 ≤ B)
    (hR_big : (nk + B + 1) * val < ε * R) :
    (val - ε) ^ 2 * ((2 * R + 1 + B) / 2) ≤ val ^ 2 * ((2 * R + 1 - 2 * nk - B) / 2) := by
  have hval : 0 < val := by linarith
  have hR_pos : 0 < R := by nlinarith
  have hsq_le : (val - ε) ^ 2 ≤ val ^ 2 - val * ε := by nlinarith
  have hpos_fac : 0 ≤ (2 * R + 1 + B) / 2 := by linarith
  have hstep1 : (val - ε) ^ 2 * ((2 * R + 1 + B) / 2) ≤
      (val ^ 2 - val * ε) * ((2 * R + 1 + B) / 2) :=
    mul_le_mul_of_nonneg_right hsq_le hpos_fac
  have hgap : val * (2 * nk + 2 * B) ≤ ε * (2 * R + 1 + B) := by nlinarith
  have hstep2 : val ^ 2 * (2 * nk + 2 * B) ≤ val * ε * (2 * R + 1 + B) := by nlinarith
  linarith

private lemma sum_re_exp_sq_bounds (A : ℕ) (w : ℂ) (ξ0 : ℝ) (h0 : 0 < ξ0) (hpi : ξ0 < Real.pi) :
    let B : ℝ := 2 / ‖Complex.exp (Complex.I * ((2 * ξ0 : ℝ) : ℂ)) - 1‖
    ‖w‖ ^ 2 * (((2 * A + 1 : ℕ) : ℝ) - B) / 2 ≤
      ∑ j ∈ intBox A, ((w * Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re) ^ 2 ∧
    ∑ j ∈ intBox A, ((w * Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re) ^ 2 ≤
      ‖w‖ ^ 2 * (((2 * A + 1 : ℕ) : ℝ) + B) / 2 := by
  intro B
  have hcard : (intBox A).card = 2 * A + 1 := by
    unfold intBox; rw [Int.card_Icc]; omega
  have hpt : ∀ j ∈ intBox A,
      ((w * Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re) ^ 2 =
      (‖w‖ ^ 2 + (w ^ 2 * Complex.exp (Complex.I * (2 : ℂ) * (j : ℂ) * (ξ0 : ℂ))).re) / 2 := by
    intro j _
    rw [complex_re_sq_eq]
    have hn1 : ‖Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))‖ = 1 := by
      have heq : Complex.I * (j : ℂ) * (ξ0 : ℂ) = (((j : ℝ) * ξ0 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    have hexp2 : (Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))) ^ 2 =
        Complex.exp (Complex.I * (2 : ℂ) * (j : ℂ) * (ξ0 : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [norm_mul, hn1, mul_one, mul_pow, hexp2]
  have hrew : ∑ j ∈ intBox A, ((w * Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re) ^ 2 =
      (‖w‖ ^ 2 * ((2 * A + 1 : ℕ) : ℝ) +
        (w ^ 2 * ∑ j ∈ intBox A, Complex.exp (Complex.I * (2 : ℂ) * (j : ℂ) * (ξ0 : ℂ))).re) / 2 := by
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_const, hcard, nsmul_eq_mul, mul_comm ((2 * A + 1 : ℕ) : ℝ),
        ← Complex.re_sum, ← Finset.mul_sum]
  have herr : |(w ^ 2 * ∑ j ∈ intBox A, Complex.exp (Complex.I * (2 : ℂ) * (j : ℂ) * (ξ0 : ℂ))).re| ≤
      ‖w‖ ^ 2 * B := by
    calc |(w ^ 2 * ∑ j ∈ intBox A, Complex.exp (Complex.I * (2 : ℂ) * (j : ℂ) * (ξ0 : ℂ))).re|
        ≤ ‖w ^ 2 * ∑ j ∈ intBox A, Complex.exp (Complex.I * (2 : ℂ) * (j : ℂ) * (ξ0 : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖w‖ ^ 2 * ‖∑ j ∈ intBox A, Complex.exp (Complex.I * (2 : ℂ) * (j : ℂ) * (ξ0 : ℂ))‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ ‖w‖ ^ 2 * B :=
          mul_le_mul_of_nonneg_left (norm_sum_exp_two_I_le A ξ0 h0 hpi) (sq_nonneg _)
  have habs := abs_le.mp herr
  rw [hrew]
  constructor <;> linarith

/-- Lower bound: for every `t₀ ∈ [0, 1]`,
    `√(4^k t₀^k P_u(t₀)^2) ≤ smoothingRatio' k n u`. -/
theorem poly_val_le_smoothingRatio (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (u : ℤ → ℝ)
    (hsymm : ∀ r : ℤ, u (-r) = u r)
    (t0 : ℝ) (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt ((4 : ℝ) ^ k * t0 ^ k * ((polyOfKernel n u).eval t0) ^ 2) ≤
      smoothingRatio' k n u := by
  let p0 : ℝ := (polyOfKernel n u).eval t0
  let val := Real.sqrt ((4 : ℝ) ^ k * t0 ^ k * p0 ^ 2)
  change val ≤ smoothingRatio' k n u
  have hval_nn : 0 ≤ val := Real.sqrt_nonneg _
  have hbdd := smoothingRatio_bddAbove k n u hsymm
  -- Trivial if val = 0
  by_cases hval0 : val = 0
  · rw [hval0]
    obtain ⟨f0, hf0⟩ := exists_nonzero_l2Z
    have hmem : l2Norm' (fwdDiffPow' k (conv' n u (fun j => f0 j))) / ‖f0‖ ∈
        { r : ℝ | ∃ f : l2Z, f ≠ 0 ∧ r = l2Norm' (fwdDiffPow' k (conv' n u (fun j => f j))) / ‖f‖ } :=
      ⟨f0, hf0, rfl⟩
    have hnn : 0 ≤ l2Norm' (fwdDiffPow' k (conv' n u (fun j => f0 j))) / ‖f0‖ :=
      div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact hnn.trans (le_csSup hbdd hmem)
  -- Otherwise val > 0, so t0 > 0 and ξ0 := arccos (1 - 2 t0) ∈ (0, π]
  have hval_pos : 0 < val := lt_of_le_of_ne hval_nn (Ne.symm hval0)
  have ht0_pos : 0 < t0 := by
    by_contra hle
    have ht0_eq : t0 = 0 := le_antisymm (le_of_not_gt hle) ht0.1
    have h0 : val = 0 := by
      simp [val, ht0_eq, zero_pow (show k ≠ 0 by omega)]
    exact hval0 h0
  let ξ0 : ℝ := Real.arccos (1 - 2 * t0)
  have hcos_ξ0 : Real.cos ξ0 = 1 - 2 * t0 :=
    Real.cos_arccos (by linarith [ht0.2]) (by linarith [ht0.1])
  have ht0_eq : (1 - Real.cos ξ0) / 2 = t0 := by linarith
  have hξ0_pos : 0 < ξ0 := by
    have hge : 0 ≤ ξ0 := Real.arccos_nonneg _
    refine lt_of_le_of_ne hge ?_
    intro h0
    have := hcos_ξ0
    rw [← h0, Real.cos_zero] at this
    linarith
  have hξ0_le_pi : ξ0 ≤ Real.pi := Real.arccos_le_pi _
  let z : ℂ := (p0 : ℂ) * (Complex.exp (Complex.I * (ξ0 : ℂ)) - 1) ^ k
  have hz_norm : ‖z‖ = val := by
    have hsq : ‖z‖ ^ 2 = (4 : ℝ) ^ k * t0 ^ k * p0 ^ 2 := by
      simp only [z, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
                 norm_exp_I_sub_one_pow_sq k ξ0, ht0_eq]
      ring
    rw [← Real.sqrt_sq (norm_nonneg z), hsq]
  -- For any R > n + k, test with fR := mkFinL2 R (fun j => cos (j * ξ0))
  have hwave : ∀ R : ℕ, n + k < R →
      let fR := mkFinL2 R (fun j => (Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re)
      fR ≠ 0 ∧
      (∀ j : ℤ, j.natAbs ≤ R - n - k →
        fwdDiffPow' k (conv' n u (fun l => fR l)) j =
          (z * Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re) := by
    intro R hR
    let fR := mkFinL2 R (fun j => (Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re)
    refine ⟨?_, ?_⟩
    · intro h0
      have := congrArg (fun g : l2Z => g 0) h0
      simp [mkFinL2] at this
    · have hconv : ∀ l : ℤ, -(R - n : ℤ) ≤ l → l ≤ (R - n : ℤ) →
          conv' n u (fun m => fR m) l =
            ((p0 : ℂ) * Complex.exp (Complex.I * (l : ℂ) * (ξ0 : ℂ))).re := by
        intro l hl1 hl2
        unfold conv'
        have hterm : ∀ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            u r * fR (l - r) =
              ((u r : ℂ) * Complex.exp (-Complex.I * (r : ℂ) * (ξ0 : ℂ)) *
                Complex.exp (Complex.I * (l : ℂ) * (ξ0 : ℂ))).re := by
          intro r hr
          simp only [Finset.mem_Icc] at hr
          have hlr : (l - r).natAbs ≤ R := by omega
          have hfR_val : fR (l - r) = (Complex.exp (Complex.I * ((l - r : ℤ) : ℂ) * (ξ0 : ℂ))).re := by
            show (if (l - r).natAbs ≤ R then _ else 0) = _
            simp [hlr]
          rw [hfR_val]
          have hexp : Complex.exp (-Complex.I * (r : ℂ) * (ξ0 : ℂ)) *
              Complex.exp (Complex.I * (l : ℂ) * (ξ0 : ℂ)) =
              Complex.exp (Complex.I * ((l - r : ℤ) : ℂ) * (ξ0 : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc u r * (Complex.exp (Complex.I * ((l - r : ℤ) : ℂ) * (ξ0 : ℂ))).re
              = ((u r : ℂ) * Complex.exp (Complex.I * ((l - r : ℤ) : ℂ) * (ξ0 : ℂ))).re :=
                (Complex.re_ofReal_mul _ _).symm
            _ = ((u r : ℂ) * Complex.exp (-Complex.I * (r : ℂ) * (ξ0 : ℂ)) *
                  Complex.exp (Complex.I * (l : ℂ) * (ξ0 : ℂ))).re := by
                rw [← hexp, ← mul_assoc]
        rw [Finset.sum_congr rfl hterm, ← Complex.re_sum, ← Finset.sum_mul,
            fourierTransformC_eq_real n u hsymm ξ0, ← polyOfKernel_eval_half_sub_cos n u ξ0, ht0_eq]
      intro j hj
      have ha : -((R - n - k : ℕ) : ℤ) ≤ j := by omega
      have hb : j ≤ ((R - n - k : ℕ) : ℤ) := by omega
      have hconv' : ∀ l : ℤ, -((R - n - k : ℕ) : ℤ) ≤ l → l ≤ ((R - n - k : ℕ) : ℤ) + k →
          conv' n u (fun m => fR m) l =
            ((p0 : ℂ) * Complex.exp (Complex.I * (l : ℂ) * (ξ0 : ℂ))).re := by
        intro l hl1 hl2
        exact hconv l (by omega) (by omega)
      exact fwdDiffPow_re_exp k (p0 : ℂ) ξ0
        (conv' n u (fun m => fR m)) (-((R - n - k : ℕ) : ℤ)) ((R - n - k : ℕ) : ℤ) hconv' j ha hb
  -- Prove val ≤ smoothingRatio' by showing ∀ ε > 0, val - ε ≤ smoothingRatio'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Split into ξ0 = π (t0 = 1) vs 0 < ξ0 < π
  by_cases hpi : ξ0 = Real.pi
  · have hexp_pi : ∀ j : ℤ,
        Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ)) = (((-1 : ℝ) ^ j.natAbs : ℝ) : ℂ) := by
      intro j
      have h1 : Complex.I * (j : ℂ) * (ξ0 : ℂ) = (j : ℂ) * (Real.pi * Complex.I) := by
        rw [hpi]; ring
      rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      have hm1 : ((-1 : ℂ) ^ j.natAbs) = (((-1 : ℝ) ^ j.natAbs : ℝ) : ℂ) := by push_cast; rfl
      rw [← hm1]
      rcases Int.natAbs_eq j with hj | hj
      · conv_lhs => rw [hj]
        exact zpow_natCast (-1 : ℂ) j.natAbs
      · conv_lhs => rw [hj]
        rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    have hre_z : ∀ j : ℤ,
        ((z * Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re) ^ 2 = val ^ 2 := by
      intro j
      have hz_real : z = ((p0 * (-2 : ℝ) ^ k : ℝ) : ℂ) := by
        have h1 : Complex.exp (Complex.I * (ξ0 : ℂ)) = -1 := by
          rw [hpi, mul_comm, Complex.exp_pi_mul_I]
        simp only [z, h1]
        push_cast; ring
      rw [hz_real, hexp_pi j]
      have hprod : ((p0 * (-2 : ℝ) ^ k : ℝ) : ℂ) * (((-1 : ℝ) ^ j.natAbs : ℝ) : ℂ) =
          (((p0 * (-2 : ℝ) ^ k * (-1 : ℝ) ^ j.natAbs : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hprod, Complex.ofReal_re]
      have ht1 : t0 = 1 := by rw [← ht0_eq, hpi, Real.cos_pi]; norm_num
      have hsq : (p0 * (-2 : ℝ) ^ k * (-1 : ℝ) ^ j.natAbs) ^ 2 =
          (4 : ℝ) ^ k * t0 ^ k * p0 ^ 2 := by
        rw [ht1, one_pow, mul_one, mul_pow, mul_pow]
        have hm1 : ((-1 : ℝ) ^ j.natAbs) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hm2 : ((-2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hm1, hm2]; ring
      rw [hsq]
      show (4 : ℝ) ^ k * t0 ^ k * p0 ^ 2 = (Real.sqrt ((4 : ℝ) ^ k * t0 ^ k * p0 ^ 2)) ^ 2
      exact (Real.sq_sqrt (by rw [ht1]; positivity)).symm
    have hre_1 : ∀ j : ℤ,
        ((Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re) ^ 2 = 1 := by
      intro j
      rw [hexp_pi j, Complex.ofReal_re, ← pow_mul, mul_comm, pow_mul]; norm_num
    -- Pick R large enough
    obtain ⟨R0, hR0⟩ := exists_nat_gt (((n + k : ℝ) + 1) * (val / ε) + (n + k : ℝ) + 1)
    let R : ℕ := R0 + n + k + 1
    have hR : n + k < R := by omega
    obtain ⟨hfR_ne, hfR_eq⟩ := hwave R hR
    let fR := mkFinL2 R (fun j => (Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re)
    have hmem : l2Norm' (fwdDiffPow' k (conv' n u (fun j => fR j))) / ‖fR‖ ≤ smoothingRatio' k n u :=
      le_csSup hbdd ⟨fR, hfR_ne, rfl⟩
    have hcard_box : ∀ A : ℕ, (intBox A).card = 2 * A + 1 := by
      intro A; unfold intBox; rw [Int.card_Icc]; omega
    have hden_sq : ‖fR‖ ^ 2 = (2 * R + 1 : ℕ) := by
      rw [mkFinL2_norm_sq]
      simp_rw [hre_1]
      rw [Finset.sum_const, hcard_box, nsmul_eq_mul, mul_one]
    have hsumm_num : Summable (fun j : ℤ => (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2) := by
      refine summable_of_ne_finset_zero (s := intBox (R + n + k)) fun j hj => ?_
      have hfR_supp : ∀ l : ℤ, R < l.natAbs → fR l = 0 := by
        intro l hl; show (if l.natAbs ≤ R then _ else 0) = 0; simp [show ¬ (l.natAbs ≤ R) by omega]
      rw [fwdDiffPow_supp_box k (R + n) _ (conv_supp_box n R u _ hfR_supp) j (by
        rw [mem_intBox_iff] at hj; omega), sq, mul_zero]
    have hnum_sq : ((2 * (R - n - k) + 1 : ℕ) : ℝ) * val ^ 2 ≤
        ∑' j : ℤ, (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2 := by
      calc ((2 * (R - n - k) + 1 : ℕ) : ℝ) * val ^ 2
          = ∑ j ∈ intBox (R - n - k), val ^ 2 := by
              rw [Finset.sum_const, hcard_box, nsmul_eq_mul]
        _ = ∑ j ∈ intBox (R - n - k), (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [hfR_eq j (mem_intBox_iff.mp hj), hre_z j]
        _ ≤ ∑' j : ℤ, (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2 :=
              hsumm_num.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    by_cases hve : val ≤ ε
    · have hnn : 0 ≤ smoothingRatio' k n u :=
        (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans hmem
      linarith
    · push Not at hve
      have hsq_ineq : (val - ε) ^ 2 * ‖fR‖ ^ 2 ≤
          ∑' j : ℤ, (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2 := by
        refine le_trans ?_ hnum_sq
        rw [hden_sq]
        have hR_cast : ((2 * (R - n - k) + 1 : ℕ) : ℝ) = (2 * R + 1 : ℝ) - 2 * ((n + k : ℝ)) := by
          have : 2 * (R - n - k) + 1 + 2 * (n + k) = 2 * R + 1 := by omega
          have hcast : ((2 * (R - n - k) + 1 + 2 * (n + k) : ℕ) : ℝ) = ((2 * R + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at hcast ⊢; linarith
        rw [hR_cast]; push_cast
        have hR_big : ((n + k : ℝ) + 0 + 1) * val < ε * (R : ℝ) := by
          have h1 : ((n + k : ℝ) + 1) * (val / ε) < (R : ℝ) := by
            have hR0_le : (R0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show R0 ≤ R by omega)
            linarith
          have h2 := mul_lt_mul_of_pos_left h1 hε
          rw [show ε * (((n + k : ℝ) + 1) * (val / ε)) = ((n + k : ℝ) + 1) * val by field_simp] at h2
          linarith
        have haux := wave_ineq_aux (nk := (n + k : ℝ)) (B := 0) hε hve (by positivity) le_rfl hR_big
        linarith
      have hroot : (val - ε) * ‖fR‖ ≤ l2Norm' (fwdDiffPow' k (conv' n u (fun l => fR l))) := by
        calc (val - ε) * ‖fR‖ = Real.sqrt (((val - ε) * ‖fR‖) ^ 2) :=
              (Real.sqrt_sq (mul_nonneg (by linarith) (norm_nonneg _))).symm
          _ = Real.sqrt ((val - ε) ^ 2 * ‖fR‖ ^ 2) := by rw [mul_pow]
          _ ≤ Real.sqrt (∑' j : ℤ, (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2) :=
              Real.sqrt_le_sqrt hsq_ineq
      have hfnorm : 0 < ‖fR‖ := norm_pos_iff.mpr hfR_ne
      have hdiv : val - ε ≤ l2Norm' (fwdDiffPow' k (conv' n u (fun l => fR l))) / ‖fR‖ :=
        (le_div_iff₀ hfnorm).mpr hroot
      linarith
  · -- Case 0 < ξ0 < π: use geometric sum bound B := 2 / ‖e^{2iξ0} - 1‖
    have hξ0_lt_pi : ξ0 < Real.pi := lt_of_le_of_ne hξ0_le_pi hpi
    let B : ℝ := 2 / ‖Complex.exp (Complex.I * ((2 * ξ0 : ℝ) : ℂ)) - 1‖
    have hB_nn : 0 ≤ B := div_nonneg (by norm_num) (norm_nonneg _)
    have hsum_bound : ∀ (A : ℕ) (w : ℂ),
        ‖w‖ ^ 2 * (((2 * A + 1 : ℕ) : ℝ) - B) / 2 ≤
          ∑ j ∈ intBox A, ((w * Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re) ^ 2 ∧
        ∑ j ∈ intBox A, ((w * Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re) ^ 2 ≤
          ‖w‖ ^ 2 * (((2 * A + 1 : ℕ) : ℝ) + B) / 2 :=
      fun A w => sum_re_exp_sq_bounds A w ξ0 hξ0_pos hξ0_lt_pi
    -- Now pick R large enough
    by_cases hve : val ≤ ε
    · obtain ⟨f0, hf0⟩ := exists_nonzero_l2Z
      have hnn : 0 ≤ smoothingRatio' k n u :=
        (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans (le_csSup hbdd ⟨f0, hf0, rfl⟩)
      linarith
    · push Not at hve
      obtain ⟨R0, hR0⟩ := exists_nat_gt (((n + k : ℝ) + B + 1) * (val / ε) + (n + k : ℝ) + B + 1)
      let R : ℕ := R0 + n + k + 1
      have hR : n + k < R := by omega
      obtain ⟨hfR_ne, hfR_eq⟩ := hwave R hR
      let fR := mkFinL2 R (fun j => (Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re)
      have hmem : l2Norm' (fwdDiffPow' k (conv' n u (fun j => fR j))) / ‖fR‖ ≤ smoothingRatio' k n u :=
        le_csSup hbdd ⟨fR, hfR_ne, rfl⟩
      have hden_le : ‖fR‖ ^ 2 ≤ (((2 * R + 1 : ℕ) : ℝ) + B) / 2 := by
        rw [mkFinL2_norm_sq]
        have hb1 := (hsum_bound R 1).2
        simp only [one_mul, norm_one, one_pow] at hb1
        exact hb1
      have hsumm_num : Summable (fun j : ℤ => (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2) := by
        refine summable_of_ne_finset_zero (s := intBox (R + n + k)) fun j hj => ?_
        have hfR_supp : ∀ l : ℤ, R < l.natAbs → fR l = 0 := by
          intro l hl; show (if l.natAbs ≤ R then _ else 0) = 0; simp [show ¬ (l.natAbs ≤ R) by omega]
        rw [fwdDiffPow_supp_box k (R + n) _ (conv_supp_box n R u _ hfR_supp) j (by
          rw [mem_intBox_iff] at hj; omega), sq, mul_zero]
      have hnum_ge : val ^ 2 * (((2 * (R - n - k) + 1 : ℕ) : ℝ) - B) / 2 ≤
          ∑' j : ℤ, (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2 := by
        calc val ^ 2 * (((2 * (R - n - k) + 1 : ℕ) : ℝ) - B) / 2
            = ‖z‖ ^ 2 * (((2 * (R - n - k) + 1 : ℕ) : ℝ) - B) / 2 := by rw [hz_norm]
          _ ≤ ∑ j ∈ intBox (R - n - k), ((z * Complex.exp (Complex.I * (j : ℂ) * (ξ0 : ℂ))).re) ^ 2 :=
              (hsum_bound (R - n - k) z).1
          _ = ∑ j ∈ intBox (R - n - k), (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [hfR_eq j (mem_intBox_iff.mp hj)]
          _ ≤ ∑' j : ℤ, (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2 :=
              hsumm_num.sum_le_tsum _ (fun _ _ => sq_nonneg _)
      have hsq_ineq : (val - ε) ^ 2 * ‖fR‖ ^ 2 ≤
          ∑' j : ℤ, (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2 := by
        refine le_trans (mul_le_mul_of_nonneg_left hden_le (sq_nonneg _)) (le_trans ?_ hnum_ge)
        have hR_cast : ((2 * (R - n - k) + 1 : ℕ) : ℝ) = (2 * R + 1 : ℝ) - 2 * ((n + k : ℝ)) := by
          have : 2 * (R - n - k) + 1 + 2 * (n + k) = 2 * R + 1 := by omega
          have hcast : ((2 * (R - n - k) + 1 + 2 * (n + k) : ℕ) : ℝ) = ((2 * R + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at hcast ⊢; linarith
        rw [hR_cast]; push_cast
        have hR_big : ((n + k : ℝ) + B + 1) * val < ε * (R : ℝ) := by
          have h1 : ((n + k : ℝ) + B + 1) * (val / ε) < (R : ℝ) := by
            have hR0_le : (R0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show R0 ≤ R by omega)
            linarith
          have h2 := mul_lt_mul_of_pos_left h1 hε
          rw [show ε * (((n + k : ℝ) + B + 1) * (val / ε)) = ((n + k : ℝ) + B + 1) * val by field_simp] at h2
          exact h2
        have haux := wave_ineq_aux (nk := (n + k : ℝ)) (B := B) hε hve (by positivity) hB_nn hR_big
        linarith
      have hroot : (val - ε) * ‖fR‖ ≤ l2Norm' (fwdDiffPow' k (conv' n u (fun l => fR l))) := by
        calc (val - ε) * ‖fR‖ = Real.sqrt (((val - ε) * ‖fR‖) ^ 2) :=
              (Real.sqrt_sq (mul_nonneg (by linarith) (norm_nonneg _))).symm
          _ = Real.sqrt ((val - ε) ^ 2 * ‖fR‖ ^ 2) := by rw [mul_pow]
          _ ≤ Real.sqrt (∑' j : ℤ, (fwdDiffPow' k (conv' n u (fun l => fR l)) j) ^ 2) :=
              Real.sqrt_le_sqrt hsq_ineq
      have hfnorm : 0 < ‖fR‖ := norm_pos_iff.mpr hfR_ne
      have hdiv : val - ε ≤ l2Norm' (fwdDiffPow' k (conv' n u (fun l => fR l))) / ‖fR‖ :=
        (le_div_iff₀ hfnorm).mpr hroot
      linarith

/-! ## 5. Main Lemma L1.1: Exact Equivalence with Polynomial Maximum on `[0, 1]` -/

/-- **Lemma L1.1:** For `k ≥ 1`, `n : ℕ`, and symmetric `u : ℤ → ℝ`,
    `smoothingRatio' k n u` equals the maximum of `√(4^k t^k P_u(t)^2)` on `[0, 1]`. -/
theorem smoothingRatio_eq_max_on_Icc (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (u : ℤ → ℝ)
    (hsymm : ∀ r : ℤ, u (-r) = u r) :
    ∃ t_max ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (fun t : ℝ => (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2)
        (Set.Icc (0 : ℝ) 1) t_max ∧
      smoothingRatio' k n u =
        Real.sqrt ((4 : ℝ) ^ k * t_max ^ k * ((polyOfKernel n u).eval t_max) ^ 2) := by
  have hcont : ContinuousOn (fun t : ℝ => (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2)
      (Set.Icc 0 1) := (by fun_prop : Continuous _).continuousOn
  obtain ⟨t_max, ht_max, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  refine ⟨t_max, ht_max, hmax, ?_⟩
  let M : ℝ := Real.sqrt ((4 : ℝ) ^ k * t_max ^ k * ((polyOfKernel n u).eval t_max) ^ 2)
  have hnn : 0 ≤ (4 : ℝ) ^ k * t_max ^ k * ((polyOfKernel n u).eval t_max) ^ 2 := by
    have h0 : 0 ≤ t_max := ht_max.1; positivity
  refine le_antisymm ?_ (poly_val_le_smoothingRatio k hk n u hsymm t_max ht_max)
  refine smoothingRatio_le_of_poly_bound k n u hsymm M (Real.sqrt_nonneg _) fun t ht => ?_
  rw [Real.sq_sqrt hnn]
  exact hmax ht

/-- Direct inequality form of L1.1:
    `smoothingRatio' k n u ≤ M` iff `∀ t ∈ [0, 1], 4^k t^k P_u(t)^2 ≤ M^2` (for `M ≥ 0`). -/
theorem smoothingRatio_le_iff (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (u : ℤ → ℝ)
    (hsymm : ∀ r : ℤ, u (-r) = u r) {M : ℝ} (hM : 0 ≤ M) :
    smoothingRatio' k n u ≤ M ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2 ≤ M ^ 2 := by
  constructor
  · intro hle t ht
    have hpt := (poly_val_le_smoothingRatio k hk n u hsymm t ht).trans hle
    have hnn : 0 ≤ (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2 := by
      have h0 : 0 ≤ t := ht.1; positivity
    calc (4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2
        = (Real.sqrt ((4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2)) ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ M ^ 2 := by nlinarith [Real.sqrt_nonneg ((4 : ℝ) ^ k * t ^ k * ((polyOfKernel n u).eval t) ^ 2)]
  · exact smoothingRatio_le_of_poly_bound k n u hsymm M hM

end SmoothProof
