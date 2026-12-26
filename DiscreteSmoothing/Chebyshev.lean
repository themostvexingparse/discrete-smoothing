import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev Bijection and Trigonometric Bridge 

Uses Mathlib's `Polynomial.Chebyshev` (Lemma L1.2):
1. Bijection between symmetric kernels `u : ℤ → ℝ` supported on `{-n, ..., n}` and
   real polynomials `P : ℝ[X]` of degree `≤ n`, via
   `P(t) = u(0) + 2 ∑_{r=1}^n u(r) T_r(1 - 2t)` and the inverse Chebyshev integral
   `u(r) = (1/π) ∫_{-1}^{1} P((1-x)/2) T_{|r|}(x) / √(1-x²) dx`.
2. Normalization `∑_{r=-n}^n u(r) = P(0)` and Fourier identity
   `∑_{r=-n}^n u(r) e^{-i r ξ} = (P((1 - cos ξ)/2) : ℂ)`.
3. Difference multiplier identity `‖(e^{iξ} - 1)^k‖^2 = 4^k * ((1 - cos ξ)/2)^k`.
-/

open scoped BigOperators
open Polynomial Real MeasureTheory

namespace SmoothProof

/-- Chebyshev polynomial in `t = (1 - x) / 2`: `T_r(1 - 2t)`. -/
noncomputable def chebInT (r : ℕ) : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ r).comp (1 - 2 * X)

/-- Polynomial associated to a kernel `u : ℤ → ℝ` of width `n`:
    `P_u(t) = u(0) + 2 ∑_{r=1}^n u(r) T_r(1 - 2t)`. -/
noncomputable def polyOfKernel (n : ℕ) (u : ℤ → ℝ) : ℝ[X] :=
  C (u 0) + ∑ r ∈ Finset.Icc 1 n, C (2 * u (r : ℤ)) * chebInT r

/-- Inverse Chebyshev-integral kernel from a polynomial `P : ℝ[X]` of degree `≤ n`. -/
noncomputable def kernelFromPolyAux (n : ℕ) (P : ℝ[X]) : ℤ → ℝ :=
  fun r =>
    if r.natAbs ≤ n then
      (1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        P.eval ((1 - x) / 2) * (Polynomial.Chebyshev.T ℝ r.natAbs).eval x / Real.sqrt (1 - x ^ 2)
    else 0

lemma chebInT_eval_half_sub_cos (r : ℕ) (ξ : ℝ) :
    (chebInT r).eval ((1 - Real.cos ξ) / 2) = Real.cos ((r : ℝ) * ξ) := by
  unfold chebInT
  rw [eval_comp]
  have h1 : (1 - 2 * X : ℝ[X]).eval ((1 - Real.cos ξ) / 2) = Real.cos ξ := by
    simp; ring
  rw [h1]
  simp

lemma chebInT_eval_zero (r : ℕ) : (chebInT r).eval 0 = 1 := by
  have h := chebInT_eval_half_sub_cos r 0
  simp at h
  exact h

lemma chebInT_natDegree (r : ℕ) : (chebInT r).natDegree = r := by
  unfold chebInT
  have hlin : (1 - 2 * X : ℝ[X]).natDegree = 1 := by
    have h2 : (1 - 2 * X : ℝ[X]) = C (-2) * X + C 1 := by
      rw [map_neg, map_ofNat, map_one]; ring
    rw [h2, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T, hlin, mul_one, Int.natAbs_natCast]

lemma polyOfKernel_natDegree_le (n : ℕ) (u : ℤ → ℝ) :
    (polyOfKernel n u).natDegree ≤ n := by
  unfold polyOfKernel
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
  have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
  exact (natDegree_C_mul_le _ _).trans (by rw [chebInT_natDegree]; exact hrn)

lemma polyOfKernel_eval_half_sub_cos (n : ℕ) (u : ℤ → ℝ) (ξ : ℝ) :
    (polyOfKernel n u).eval ((1 - Real.cos ξ) / 2) =
      u 0 + 2 * ∑ r ∈ Finset.Icc 1 n, u (r : ℤ) * Real.cos ((r : ℝ) * ξ) := by
  unfold polyOfKernel
  rw [eval_add, eval_C, eval_finsetSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [eval_mul, eval_C, chebInT_eval_half_sub_cos]
  ring

/-- Splitting a symmetric sum `∑_{r=-n}^n f(r)` into `f(0) + ∑_{r=1}^n (f(r) + f(-r))`. -/
lemma sum_Icc_neg_eq {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    ∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f r =
      f 0 + ∑ r ∈ Finset.Icc 1 n, (f (r : ℤ) + f (-(r : ℤ))) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((m + 1 : ℕ) : ℤ) ∉ insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : (-((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
    have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot3 : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [h2, Finset.sum_insert hnot3]
    abel

/-- For symmetric `u`, `∑_{r=-n}^n u(r) = u(0) + 2 ∑_{r=1}^n u(r) = P_u(0)`. -/
lemma sum_symm_eq_polyOfKernel_eval_zero (n : ℕ) (u : ℤ → ℝ) (hsymm : ∀ r : ℤ, u (-r) = u r) :
    ∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), u r = (polyOfKernel n u).eval 0 := by
  rw [sum_Icc_neg_eq]
  have h0 : (polyOfKernel n u).eval 0 = u 0 + 2 * ∑ r ∈ Finset.Icc 1 n, u (r : ℤ) := by
    have := polyOfKernel_eval_half_sub_cos n u 0
    simpa using this
  rw [h0, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hsymm (r : ℤ)]; ring

/-- For symmetric `u`, the complex Fourier transform equals the real cosine sum. -/
lemma fourierTransformC_eq_real (n : ℕ) (u : ℤ → ℝ) (hsymm : ∀ r : ℤ, u (-r) = u r) (ξ : ℝ) :
    ∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (u r : ℂ) * Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ)) =
      ((u 0 + 2 * ∑ r ∈ Finset.Icc 1 n, u (r : ℤ) * Real.cos ((r : ℝ) * ξ) : ℝ) : ℂ) := by
  rw [sum_Icc_neg_eq]
  push_cast
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hsymm (r : ℤ)]
  have hcos : Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ)) +
      Complex.exp (-Complex.I * -(r : ℂ) * (ξ : ℂ)) = 2 * ((Real.cos ((r : ℝ) * ξ) : ℝ) : ℂ) := by
    have heq1 : -Complex.I * (r : ℂ) * (ξ : ℂ) = -(((r : ℝ) * ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have heq2 : -Complex.I * -(r : ℂ) * (ξ : ℂ) = (((r : ℝ) * ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq1, heq2, add_comm, Complex.ofReal_cos, Complex.cos]
    ring
  calc (u (r : ℤ) : ℂ) * Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ)) +
        (u (r : ℤ) : ℂ) * Complex.exp (-Complex.I * -(r : ℂ) * (ξ : ℂ))
      = (u (r : ℤ) : ℂ) * (Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ)) +
          Complex.exp (-Complex.I * -(r : ℂ) * (ξ : ℂ))) := by ring
    _ = (u (r : ℤ) : ℂ) * (2 * ((Real.cos ((r : ℝ) * ξ) : ℝ) : ℂ)) := by rw [hcos]
    _ = 2 * ((u (r : ℤ) : ℂ) * (Real.cos ((r : ℝ) * ξ) : ℂ)) := by ring
    _ = 2 * ((u (r : ℤ) : ℂ) * Complex.cos ((r : ℂ) * (ξ : ℂ))) := by
          rw [Complex.ofReal_cos]; push_cast; rfl

/-- Chord modulus squared: `‖e^{iξ} - 1‖^2 = 4 * ((1 - cos ξ) / 2)`. -/
lemma norm_exp_I_sub_one_sq (ξ : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ)) - 1‖ ^ 2 = 4 * ((1 - Real.cos ξ) / 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.exp (Complex.I * (ξ : ℂ)) - 1).re = Real.cos ξ - 1 := by
    rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (Complex.I * (ξ : ℂ)) - 1).im = Real.sin ξ := by
    rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  nlinarith [Real.sin_sq_add_cos_sq ξ]

lemma norm_exp_I_sub_one_pow_sq (k : ℕ) (ξ : ℝ) :
    ‖(Complex.exp (Complex.I * (ξ : ℂ)) - 1) ^ k‖ ^ 2 = 4 ^ k * ((1 - Real.cos ξ) / 2) ^ k := by
  rw [norm_pow, ← pow_mul, mul_comm k 2, pow_mul, norm_exp_I_sub_one_sq, mul_pow]

/-- Every polynomial `P : ℝ[X]` of degree `≤ n` is a linear combination of `chebInT 0, ..., chebInT n`. -/
lemma exists_chebInT_expansion : ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n →
    ∃ c : ℕ → ℝ, P = ∑ r ∈ Finset.range (n + 1), C (c r) * chebInT r := by
  intro n
  induction n with
  | zero =>
    intro P hP
    refine ⟨fun _ => P.coeff 0, ?_⟩
    have hP0 : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
    rw [Finset.sum_range_one, chebInT, Nat.cast_zero, Polynomial.Chebyshev.T_zero,
        Polynomial.one_comp, mul_one]
    exact hP0
  | succ m ih =>
    intro P hP
    have hdegT : (chebInT (m + 1)).natDegree = m + 1 := chebInT_natDegree (m + 1)
    have hlead_ne : (chebInT (m + 1)).leadingCoeff ≠ 0 := by
      intro h0
      have hT0 : chebInT (m + 1) = 0 := leadingCoeff_eq_zero.mp h0
      have := hdegT; rw [hT0, natDegree_zero] at this; omega
    let a := P.coeff (m + 1) / (chebInT (m + 1)).leadingCoeff
    let P' := P - C a * chebInT (m + 1)
    have hP'_deg : P'.natDegree ≤ m := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      simp only [P', coeff_sub, coeff_C_mul]
      by_cases him : i = m + 1
      · subst him
        have hlc : (chebInT (m + 1)).coeff (m + 1) = (chebInT (m + 1)).leadingCoeff := by
          rw [leadingCoeff, hdegT]
        rw [hlc, div_mul_cancel₀ _ hlead_ne, sub_self]
      · have hgt : m + 1 < i := by omega
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt),
            coeff_eq_zero_of_natDegree_lt (by rw [hdegT]; exact hgt), mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := ih P' hP'_deg
    refine ⟨fun r => if r = m + 1 then a else c' r, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [ite_true]
    have hsum : ∑ r ∈ Finset.range (m + 1), C (if r = m + 1 then a else c' r) * chebInT r = P' := by
      rw [hc']
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : r ≠ m + 1 := Nat.ne_of_lt (Finset.mem_range.mp hr)
      simp [hne]
    rw [hsum]
    simp [P']

/-- Evaluating `kernelFromPolyAux` on `chebInT j` via Mathlib's `Chebyshev.Orthogonality`. -/
lemma integral_cheb_orthog (j m : ℕ) :
    (1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
      (chebInT j).eval ((1 - x) / 2) * (Polynomial.Chebyshev.T ℝ m).eval x / Real.sqrt (1 - x ^ 2) =
      if j = m then (if m = 0 then 1 else 1 / 2) else 0 := by
  have heq_f : ∀ x : ℝ, (chebInT j).eval ((1 - x) / 2) = (Polynomial.Chebyshev.T ℝ j).eval x := by
    intro x
    unfold chebInT
    rw [eval_comp]
    congr 1
    simp; ring
  have hint_eq : ∫ x in (-1 : ℝ)..1,
      (chebInT j).eval ((1 - x) / 2) * (Polynomial.Chebyshev.T ℝ m).eval x / Real.sqrt (1 - x ^ 2) =
      ∫ x, (Polynomial.Chebyshev.T ℝ j).eval x * (Polynomial.Chebyshev.T ℝ m).eval x ∂Polynomial.Chebyshev.measureT := by
    rw [Polynomial.Chebyshev.integral_measureT]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [heq_f x, div_eq_mul_inv, Real.sqrt_inv]
  rw [hint_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hjm : j = m
  · subst hjm
    simp only [ite_true]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true, Nat.cast_zero]
      rw [Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero]
      field_simp [hpi]
    · simp only [hj0, ite_false]
      rw [Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hj0]
      field_simp [hpi]
  · simp only [hjm, ite_false]
    rw [Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hjm,
        mul_zero]

/-- **Inverse identity 1:** For any `P : ℝ[X]` with `P.natDegree ≤ n`,
    `polyOfKernel n (kernelFromPolyAux n P) = P`. -/
theorem polyOfKernel_kernelFromPolyAux (n : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ n) :
    polyOfKernel n (kernelFromPolyAux n P) = P := by
  obtain ⟨c, rfl⟩ := exists_chebInT_expansion n P hP
  -- Compute kernelFromPolyAux n (∑_{j=0}^n c j * chebInT j) r for 0 ≤ r ≤ n
  have hcoeff : ∀ m ≤ n,
      kernelFromPolyAux n (∑ j ∈ Finset.range (n + 1), C (c j) * chebInT j) (m : ℤ) =
        if m = 0 then c 0 else c m / 2 := by
    intro m hm
    unfold kernelFromPolyAux
    simp only [Int.natAbs_natCast, hm, ite_true]
    -- Convert intervalIntegral to measureT integral to distribute finite sum cleanly
    have hconv : ∫ x in (-1 : ℝ)..1,
        (∑ j ∈ Finset.range (n + 1), C (c j) * chebInT j).eval ((1 - x) / 2) *
          (Polynomial.Chebyshev.T ℝ m).eval x / Real.sqrt (1 - x ^ 2) =
        ∫ x, (∑ j ∈ Finset.range (n + 1),
          c j * ((Polynomial.Chebyshev.T ℝ j).eval x * (Polynomial.Chebyshev.T ℝ m).eval x))
          ∂Polynomial.Chebyshev.measureT := by
      rw [Polynomial.Chebyshev.integral_measureT]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [eval_finsetSum, Finset.sum_mul, div_eq_mul_inv, Real.sqrt_inv]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C]
      have hx : (chebInT j).eval ((1 - x) / 2) = (Polynomial.Chebyshev.T ℝ j).eval x := by
        unfold chebInT; rw [eval_comp]; congr 1; simp; ring
      rw [hx]; ring
    rw [hconv, MeasureTheory.integral_finsetSum]
    · rw [Finset.mul_sum]
      have hsingle : ∀ j ∈ Finset.range (n + 1),
          (1 / Real.pi) * ∫ x, c j * ((Polynomial.Chebyshev.T ℝ j).eval x *
            (Polynomial.Chebyshev.T ℝ m).eval x) ∂Polynomial.Chebyshev.measureT =
          if j = m then (if m = 0 then c 0 else c m / 2) else 0 := by
        intro j _
        rw [MeasureTheory.integral_const_mul]
        have horth := integral_cheb_orthog j m
        have hint_eq : ∫ x in (-1 : ℝ)..1,
            (chebInT j).eval ((1 - x) / 2) * (Polynomial.Chebyshev.T ℝ m).eval x / Real.sqrt (1 - x ^ 2) =
            ∫ x, (Polynomial.Chebyshev.T ℝ j).eval x * (Polynomial.Chebyshev.T ℝ m).eval x ∂Polynomial.Chebyshev.measureT := by
          rw [Polynomial.Chebyshev.integral_measureT]
          refine intervalIntegral.integral_congr fun x _ => ?_
          have hx : (chebInT j).eval ((1 - x) / 2) = (Polynomial.Chebyshev.T ℝ j).eval x := by
            unfold chebInT; rw [eval_comp]; congr 1; simp; ring
          rw [hx, div_eq_mul_inv, Real.sqrt_inv]
        rw [hint_eq] at horth
        calc (1 / Real.pi) * (c j * ∫ x, (Polynomial.Chebyshev.T ℝ j).eval x *
                (Polynomial.Chebyshev.T ℝ m).eval x ∂Polynomial.Chebyshev.measureT)
            = c j * ((1 / Real.pi) * ∫ x, (Polynomial.Chebyshev.T ℝ j).eval x *
                (Polynomial.Chebyshev.T ℝ m).eval x ∂Polynomial.Chebyshev.measureT) := by ring
          _ = c j * (if j = m then (if m = 0 then 1 else 1 / 2) else 0) := by rw [horth]
          _ = if j = m then (if m = 0 then c 0 else c m / 2) else 0 := by
                split_ifs with h1 h2
                · subst h1; subst h2; ring
                · subst h1; ring
                · ring
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' (Finset.range (n + 1)) m]
      have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      simp [hm_mem]
    · intro j _
      exact Polynomial.Chebyshev.integrable_measureT (by fun_prop)
  -- Plug hcoeff into polyOfKernel
  unfold polyOfKernel
  have h0 := hcoeff 0 (Nat.zero_le n)
  simp only [Nat.cast_zero, ite_true] at h0
  rw [h0]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hT0 : chebInT 0 = 1 := by
    rw [chebInT, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.one_comp]
  conv_rhs => rw [hrange, Finset.sum_insert (by simp), hT0, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
  have hcr := hcoeff r hrn
  have hr0 : r ≠ 0 := by omega
  simp only [hr0, ite_false] at hcr
  rw [hcr]
  congr 1
  ring

/-- **Inverse identity 2 (Uniqueness):** If `u` is symmetric and supported in `{-n, ..., n}`,
    then `kernelFromPolyAux n (polyOfKernel n u) = u`. -/
theorem kernelFromPolyAux_polyOfKernel (n : ℕ) (u : ℤ → ℝ)
    (hsupp : ∀ r : ℤ, n < r.natAbs → u r = 0)
    (hsymm : ∀ r : ℤ, u (-r) = u r) :
    kernelFromPolyAux n (polyOfKernel n u) = u := by
  -- Use polyOfKernel_kernelFromPolyAux + uniqueness of Chebyshev expansion (from orthogonality)
  ext r
  by_cases hr : r.natAbs ≤ n
  · -- Evaluate via orthogonality on polyOfKernel n u = C (u 0) + ∑_{j=1}^n C (2 u j) * chebInT j
    have hEq : polyOfKernel n u =
        ∑ j ∈ Finset.range (n + 1), C (if j = 0 then u 0 else 2 * u (j : ℤ)) * chebInT j := by
      unfold polyOfKernel
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have hT0 : chebInT 0 = 1 := by
        rw [chebInT, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.one_comp]
      simp only [ite_true, hT0, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp [hj0]
    have habs : kernelFromPolyAux n (polyOfKernel n u) r =
        kernelFromPolyAux n (polyOfKernel n u) (r.natAbs : ℤ) := by
      unfold kernelFromPolyAux; simp only [Int.natAbs_natCast]
    have hur : u r = u (r.natAbs : ℤ) := by
      rcases Int.natAbs_eq r with h | h
      · conv_lhs => rw [h]
      · conv_lhs => rw [h]
        exact hsymm (r.natAbs : ℤ)
    rw [habs, hur, hEq]
    let m := r.natAbs
    have hmn : m ≤ n := hr
    show kernelFromPolyAux n (∑ j ∈ Finset.range (n + 1), C (if j = 0 then u 0 else 2 * u (j : ℤ)) * chebInT j) (m : ℤ) = u (m : ℤ)
    unfold kernelFromPolyAux
    simp only [Int.natAbs_natCast, hmn, ite_true]
    let c : ℕ → ℝ := fun j => if j = 0 then u 0 else 2 * u (j : ℤ)
    have hconv : ∫ x in (-1 : ℝ)..1,
        (∑ j ∈ Finset.range (n + 1), C (c j) * chebInT j).eval ((1 - x) / 2) *
          (Polynomial.Chebyshev.T ℝ m).eval x / Real.sqrt (1 - x ^ 2) =
        ∫ x, (∑ j ∈ Finset.range (n + 1),
          c j * ((Polynomial.Chebyshev.T ℝ j).eval x * (Polynomial.Chebyshev.T ℝ m).eval x))
          ∂Polynomial.Chebyshev.measureT := by
      rw [Polynomial.Chebyshev.integral_measureT]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [eval_finsetSum, Finset.sum_mul, div_eq_mul_inv, Real.sqrt_inv]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C]
      have hx : (chebInT j).eval ((1 - x) / 2) = (Polynomial.Chebyshev.T ℝ j).eval x := by
        unfold chebInT; rw [eval_comp]; congr 1; simp; ring
      rw [hx]; ring
    rw [hconv, MeasureTheory.integral_finsetSum]
    · rw [Finset.mul_sum]
      have hsingle : ∀ j ∈ Finset.range (n + 1),
          (1 / Real.pi) * ∫ x, c j * ((Polynomial.Chebyshev.T ℝ j).eval x *
            (Polynomial.Chebyshev.T ℝ m).eval x) ∂Polynomial.Chebyshev.measureT =
          if j = m then u (m : ℤ) else 0 := by
        intro j _
        rw [MeasureTheory.integral_const_mul]
        have horth := integral_cheb_orthog j m
        have hint_eq : ∫ x in (-1 : ℝ)..1,
            (chebInT j).eval ((1 - x) / 2) * (Polynomial.Chebyshev.T ℝ m).eval x / Real.sqrt (1 - x ^ 2) =
            ∫ x, (Polynomial.Chebyshev.T ℝ j).eval x * (Polynomial.Chebyshev.T ℝ m).eval x ∂Polynomial.Chebyshev.measureT := by
          rw [Polynomial.Chebyshev.integral_measureT]
          refine intervalIntegral.integral_congr fun x _ => ?_
          have hx : (chebInT j).eval ((1 - x) / 2) = (Polynomial.Chebyshev.T ℝ j).eval x := by
            unfold chebInT; rw [eval_comp]; congr 1; simp; ring
          rw [hx, div_eq_mul_inv, Real.sqrt_inv]
        rw [hint_eq] at horth
        calc (1 / Real.pi) * (c j * ∫ x, (Polynomial.Chebyshev.T ℝ j).eval x *
                (Polynomial.Chebyshev.T ℝ m).eval x ∂Polynomial.Chebyshev.measureT)
            = c j * ((1 / Real.pi) * ∫ x, (Polynomial.Chebyshev.T ℝ j).eval x *
                (Polynomial.Chebyshev.T ℝ m).eval x ∂Polynomial.Chebyshev.measureT) := by ring
          _ = c j * (if j = m then (if m = 0 then 1 else 1 / 2) else 0) := by rw [horth]
          _ = if j = m then u (m : ℤ) else 0 := by
                split_ifs with h1 h2
                · subst h1; simp [c, h2]
                · subst h1; simp [c, h2]; ring
                · ring
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' (Finset.range (n + 1)) m]
      have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      simp [hm_mem]
    · intro j _
      exact Polynomial.Chebyshev.integrable_measureT (by fun_prop)
  · unfold kernelFromPolyAux
    simp only [hr, ite_false]
    exact (hsupp r (by omega)).symm

lemma kernelFromPolyAux_supp (n : ℕ) (P : ℝ[X]) (r : ℤ) (hr : n < r.natAbs) :
    kernelFromPolyAux n P r = 0 := by
  unfold kernelFromPolyAux
  have hnot : ¬ (r.natAbs ≤ n) := by omega
  simp [hnot]

lemma kernelFromPolyAux_symm (n : ℕ) (P : ℝ[X]) (r : ℤ) :
    kernelFromPolyAux n P (-r) = kernelFromPolyAux n P r := by
  unfold kernelFromPolyAux
  simp

end SmoothProof
