import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DiscreteSmoothing.Chebyshev
import DiscreteSmoothing.Fourier
import DiscreteSmoothing.Interpolation
import DiscreteSmoothing.Minimax
import DiscreteSmoothing.Recipe

/-!
# The Optimal Discrete Smoothing Theorems: Definitions, Statements, Proofs

States and proves the main theorems (Theorem C for all orders `k ≥ 1`, all widths `n ≥ 0`,
and both classes `ℱ_{n,1}` and `ℱ_{n,2}`, together with Corollary D giving the width-independent
`(k - 1)`-unknown recurrence for Class 1) using the exact definitions of Gaitán, Garzón, and Madrid
(*The smoothest average and some extremal problems for polynomials*, arXiv:2604.25074;
J. London Math. Soc. 114, 2026, e70679).
-/

open scoped BigOperators
open Polynomial Real

namespace DiscreteSmoothing

/-! ## 1. Definitions from Gaitán–Garzón–Madrid (arXiv:2604.25074) -/

/-- The real Hilbert space `ℓ²(ℤ)`. -/
abbrev l2Z := lp (fun _ : ℤ => ℝ) 2

/-- Forward difference operator `(∇ g)(j) = g(j + 1) - g(j)` on sequences `ℤ → ℝ`. -/
def fwdDiff (g : ℤ → ℝ) : ℤ → ℝ :=
  fun j => g (j + 1) - g j

/-- `k`-th iterated forward difference `∇^k`. -/
def fwdDiffPow (k : ℕ) (g : ℤ → ℝ) : ℤ → ℝ :=
  fwdDiff^[k] g

/-- Discrete convolution `(u * f)(j) = ∑_{r = -n}^{n} u(r) f(j - r)` for `u` supported in `{-n, ..., n}`. -/
def conv (n : ℕ) (u : ℤ → ℝ) (f : ℤ → ℝ) : ℤ → ℝ :=
  fun j => ∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), u r * f (j - r)

/-- Class 1 (`ℱ_{n,1}`): real symmetric normalized kernels supported in `{-n, ..., n}`. -/
structure IsClass1Kernel (n : ℕ) (u : ℤ → ℝ) : Prop where
  supp : ∀ r : ℤ, n < r.natAbs → u r = 0
  symm : ∀ r : ℤ, u (-r) = u r
  sum_one : ∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), u r = 1

/-- Complex Fourier transform `û(ξ) = ∑_{r=-n}^{n} u(r) e^{-i r ξ}`. -/
noncomputable def fourierTransformC (n : ℕ) (u : ℤ → ℝ) (ξ : ℝ) : ℂ :=
  ∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (u r : ℂ) * Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ))

/-- Real cosine form `û(ξ) = u(0) + 2 ∑_{r=1}^n u(r) cos(r ξ)` (equals `fourierTransformC` for symmetric `u`). -/
noncomputable def fourierTransformR (n : ℕ) (u : ℤ → ℝ) (ξ : ℝ) : ℝ :=
  u 0 + 2 * ∑ r ∈ Finset.Icc 1 n, u (r : ℤ) * Real.cos ((r : ℝ) * ξ)

/-- Class 2 (`ℱ_{n,2}`): symmetric normalized kernels with non-negative Fourier transform `û(ξ) ≥ 0`. -/
structure IsClass2Kernel (n : ℕ) (u : ℤ → ℝ) : Prop extends IsClass1Kernel n u where
  fourier_nonneg : ∀ ξ : ℝ, (0 : ℝ) ≤ (fourierTransformC n u ξ).re

/-- Unified class selector: `class1` (`ℱ_{n,1}`, unrestricted) and `class2` (`ℱ_{n,2}`, `û ≥ 0`). -/
inductive KernelClass : Type
  | class1 : KernelClass
  | class2 : KernelClass
  deriving DecidableEq

def InKernelClass (n : ℕ) (cls : KernelClass) (u : ℤ → ℝ) : Prop :=
  match cls with
  | .class1 => IsClass1Kernel n u
  | .class2 => IsClass2Kernel n u

/-- The `ℓ²(ℤ)`-norm `√(∑' j : ℤ, (g j)^2)`. -/
noncomputable def l2Norm (g : ℤ → ℝ) : ℝ :=
  Real.sqrt (∑' j : ℤ, (g j) ^ 2)

/-- The smoothing constant of a kernel `u` for `∇^k`:
    `sup_{0 ≠ f ∈ ℓ²(ℤ)} ‖∇^k (u * f)‖₂ / ‖f‖₂`. -/
noncomputable def smoothingRatio (k n : ℕ) (u : ℤ → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : l2Z, f ≠ 0 ∧ r = l2Norm (fwdDiffPow k (conv n u (fun j => f j))) / ‖f‖ }

/-- Chebyshev polynomial of the first kind `T_m` evaluated at `x : ℝ`. -/
noncomputable def chebyshevT (m : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ m).eval x

/-- The symmetric kernel `u : ℤ → ℝ` associated to a polynomial `P(t)` of degree `≤ n` via
    the exact Chebyshev integral of Gaitán–Garzón–Madrid:
    `u(r) = u(-r) = (1/π) ∫_{-1}^{1} P((1-x)/2) T_{|r|}(x) / √(1-x²) dx` for `|r| ≤ n`,
    and `0` for `|r| > n`. -/
noncomputable def kernelFromPoly (n : ℕ) (P : ℝ[X]) : ℤ → ℝ :=
  fun r =>
    if r.natAbs ≤ n then
      (1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        P.eval ((1 - x) / 2) * chebyshevT r.natAbs x / Real.sqrt (1 - x ^ 2)
    else 0

/-! ## 2. The Unified Algebraic Recipe (Theorem C) -/

def paramM (n : ℕ) (cls : KernelClass) : ℕ :=
  match cls with
  | .class1 => n
  | .class2 => n / 2

def paramH (cls : KernelClass) : ℕ :=
  match cls with
  | .class1 => 2
  | .class2 => 4

def paramE (n : ℕ) (cls : KernelClass) : ℕ :=
  match cls with
  | .class1 => 0
  | .class2 => n % 2

def paramN (k n : ℕ) : ℕ := k + 2 * n

def paramD (n : ℕ) (cls : KernelClass) : ℕ :=
  paramM n cls + paramE n cls

/-- `F_Q(t) = t^k (t - 1)^{2e} Q(t)^h`. -/
noncomputable def F_poly (k n : ℕ) (cls : KernelClass) (Q : ℝ[X]) : ℝ[X] :=
  X ^ k * (X - 1) ^ (2 * paramE n cls) * Q ^ (paramH cls)

/-- `D_Q(t) = k Q + h t Q'` if `e = 0`, and `((k+2)t - k) Q + h t(t-1) Q'` if `e = 1`. -/
noncomputable def D_poly (k n : ℕ) (cls : KernelClass) (Q : ℝ[X]) : ℝ[X] :=
  if paramE n cls = 0 then
    C (k : ℝ) * Q + C (paramH cls : ℝ) * X * derivative Q
  else
    (C ((k + 2 : ℕ) : ℝ) * X - C (k : ℝ)) * Q +
      C (paramH cls : ℝ) * X * (X - 1) * derivative Q

/-- Euclidean quotient `H_Q = quo(F_Q, D_Q^2)` in `ℝ[X]`. -/
noncomputable def H_poly (k n : ℕ) (cls : KernelClass) (Q : ℝ[X]) : ℝ[X] :=
  F_poly k n cls Q / (D_poly k n cls Q) ^ 2

/-- Euclidean remainder `R_Q = F_Q % D_Q^2` in `ℝ[X]`. -/
noncomputable def R_poly (k n : ℕ) (cls : KernelClass) (Q : ℝ[X]) : ℝ[X] :=
  F_poly k n cls Q % (D_poly k n cls Q) ^ 2

/-- `S_Q = R_Q' / D_Q` (exact division identically in `ℝ[X]`). -/
noncomputable def S_poly (k n : ℕ) (cls : KernelClass) (Q : ℝ[X]) : ℝ[X] :=
  derivative (R_poly k n cls Q) / D_poly k n cls Q

/-- The polynomial system `(𝒮_{k,n,j})` of Theorem C. -/
def SolvesRecipe (k n : ℕ) (cls : KernelClass) (Q : ℝ[X]) : Prop :=
  Q.Monic ∧ Q.natDegree = paramM n cls ∧
  (paramM n cls = 0 ∨
    ((∀ r : ℕ, r + 2 ≤ paramD n cls → (S_poly k n cls Q).coeff r = 0) ∧
     (paramE n cls = 0 → (H_poly k n cls Q).eval 1 = 0)))

/-- The real-root selection rule: `Q` has `m` distinct real roots in `(0, 1)`. -/
def HasAllRootsInOpenUnitInterval (m : ℕ) (Q : ℝ[X]) : Prop :=
  ∃ r : Fin m → ℝ,
    StrictMono r ∧
    (∀ i, 0 < r i ∧ r i < 1) ∧
    Q = ∏ i : Fin m, (X - C (r i))

/-- The level constant `L_*` determined by `Q_*`. -/
noncomputable def levelL (k n : ℕ) (cls : KernelClass) (Q : ℝ[X]) : ℝ :=
  if paramM n cls = 0 then
    if paramE n cls = 0 then 1
    else ((k : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ k * ((2 : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2
  else
    (R_poly k n cls Q).eval 0

/-- The sharp constant `C_{k,n,j} = 2^k √(L_*) / |Q_*(0)|^{h/2}`. -/
noncomputable def optimalConstant (k n : ℕ) (cls : KernelClass) (Q : ℝ[X]) : ℝ :=
  (2 : ℝ) ^ k * Real.sqrt (levelL k n cls Q) / |Q.eval 0| ^ (paramH cls / 2)

/-- The optimal polynomial `P_*(t) = (1 - t)^e (Q_*(t) / Q_*(0))^{h/2}`. -/
noncomputable def optimalPoly (n : ℕ) (cls : KernelClass) (Q : ℝ[X]) : ℝ[X] :=
  (1 - X) ^ (paramE n cls) * (C (Q.eval 0)⁻¹ * Q) ^ (paramH cls / 2)

/-! ## 3. Main Theorem (Theorem C) -/

private lemma kernelFromPoly_eq (n : ℕ) (P : ℝ[X]) :
    kernelFromPoly n P = SmoothProof.kernelFromPolyAux n P := rfl

private lemma smoothingRatio_eq (k n : ℕ) (u : ℤ → ℝ) :
    smoothingRatio k n u = SmoothProof.smoothingRatio' k n u := rfl

private lemma fourier_nonneg_iff_poly_nonneg (n : ℕ) (u : ℤ → ℝ)
    (hsymm : ∀ r : ℤ, u (-r) = u r) :
    (∀ ξ : ℝ, (0 : ℝ) ≤ (fourierTransformC n u ξ).re) ↔
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (SmoothProof.polyOfKernel n u).eval t) := by
  have hre : ∀ ξ : ℝ, (fourierTransformC n u ξ).re =
      (SmoothProof.polyOfKernel n u).eval ((1 - Real.cos ξ) / 2) := by
    intro ξ
    unfold fourierTransformC
    rw [SmoothProof.fourierTransformC_eq_real n u hsymm ξ, Complex.ofReal_re,
        SmoothProof.polyOfKernel_eval_half_sub_cos n u ξ]
  constructor
  · intro hξ t ht
    let ξ : ℝ := Real.arccos (1 - 2 * t)
    have hcos : Real.cos ξ = 1 - 2 * t := Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])
    have ht_eq : (1 - Real.cos ξ) / 2 = t := by linarith
    have h := hξ ξ
    rwa [hre ξ, ht_eq] at h
  · intro ht ξ
    rw [hre ξ]
    exact ht _ ⟨by linarith [Real.cos_le_one ξ], by linarith [Real.neg_one_le_cos ξ]⟩

private lemma inKernelClass_kernelFromPoly (n : ℕ) (cls : KernelClass) (P : ℝ[X])
    (hdeg : P.natDegree ≤ n) (h0 : P.eval 0 = 1)
    (hnn : cls = .class2 → ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval t) :
    InKernelClass n cls (kernelFromPoly n P) := by
  have hpoly : SmoothProof.polyOfKernel n (kernelFromPoly n P) = P :=
    SmoothProof.polyOfKernel_kernelFromPolyAux n P hdeg
  have hc1 : IsClass1Kernel n (kernelFromPoly n P) :=
    { supp := SmoothProof.kernelFromPolyAux_supp n P
      symm := SmoothProof.kernelFromPolyAux_symm n P
      sum_one := by
        rw [kernelFromPoly_eq,
            SmoothProof.sum_symm_eq_polyOfKernel_eval_zero n _ (SmoothProof.kernelFromPolyAux_symm n P),
            ← kernelFromPoly_eq, hpoly, h0] }
  cases cls with
  | class1 => exact hc1
  | class2 =>
    exact
      { toIsClass1Kernel := hc1
        fourier_nonneg :=
          (fourier_nonneg_iff_poly_nonneg n _ hc1.symm).mpr (by rw [hpoly]; exact hnn rfl) }

private lemma monic_natDegree_zero_eq_one {Q : ℝ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = 0) :
    Q = 1 := by
  have hC := eq_C_of_natDegree_eq_zero hdeg
  have hc0 : Q.coeff 0 = 1 := by simpa [leadingCoeff, hdeg] using hmon.leadingCoeff
  rw [hC, hc0, map_one]

/-- Convention check 1: for every kernel `u` in `ℱ_{n,1}` or `ℱ_{n,2}` and every `f ∈ ℓ²(ℤ)`,
    the `k`-th forward difference `∇^k (u * f)` is square-summable (so `l2Norm`'s `tsum`
    is never `0` by Lean's non-summable convention). -/
theorem fwdDiffPow_conv_square_summable (k n : ℕ) (cls : KernelClass) (u : ℤ → ℝ)
    (hu : InKernelClass n cls u) (f : l2Z) :
    Summable (fun j : ℤ => (fwdDiffPow k (conv n u (fun l => f l)) j) ^ 2) := by
  have hsymm : ∀ r : ℤ, u (-r) = u r := by
    cases cls with
    | class1 => exact hu.symm
    | class2 => exact hu.symm
  exact SmoothProof.summable_sq_fwdDiffPow_conv k n u hsymm f

/-- Convention check 2: for every kernel `u` in `ℱ_{n,1}` or `ℱ_{n,2}`, the ratio set in
    `smoothingRatio k n u` is nonempty and bounded above (so `sSup` is a genuine real
    supremum, never `0` by Lean's empty/unbounded `sSup` convention). -/
theorem smoothingRatio_set_nonempty_and_bddAbove (k n : ℕ) (cls : KernelClass) (u : ℤ → ℝ)
    (hu : InKernelClass n cls u) :
    let S : Set ℝ :=
      { r : ℝ | ∃ f : l2Z, f ≠ 0 ∧ r = l2Norm (fwdDiffPow k (conv n u (fun j => f j))) / ‖f‖ }
    S.Nonempty ∧ BddAbove S := by
  have hsymm : ∀ r : ℤ, u (-r) = u r := by
    cases cls with
    | class1 => exact hu.symm
    | class2 => exact hu.symm
  obtain ⟨f0, hf0⟩ := SmoothProof.exists_nonzero_l2Z
  exact ⟨⟨_, ⟨f0, hf0, rfl⟩⟩, SmoothProof.smoothingRatio_bddAbove k n u hsymm⟩

/-- **Theorem C (All orders `k ≥ 1`, all widths `n ≥ 0`, both classes `ℱ_{n,1}` and `ℱ_{n,2}`).**
    1. There is a unique monic polynomial `Q_*` of degree `m` solving `(𝒮_{k,n,j})` with
       `m` distinct real roots in `(0, 1)`.
    2. For EVERY `Q` solving `(𝒮_{k,n,j})` with `m` distinct real roots in `(0, 1)`:
       `levelL k n cls Q > 0`, `Q.eval 0 ≠ 0`, the reconstructed kernel lies in `ℱ_{n,j}`,
       every `u ∈ ℱ_{n,j}` satisfies `smoothingRatio k n u ≥ optimalConstant k n cls Q`,
       and equality holds if and only if `u = kernelFromPoly n (optimalPoly n cls Q)`. -/
theorem main_smoothing_theorem
    (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (cls : KernelClass) :
    (∃! Q : ℝ[X],
      SolvesRecipe k n cls Q ∧ HasAllRootsInOpenUnitInterval (paramM n cls) Q) ∧
    (∀ Q : ℝ[X],
      SolvesRecipe k n cls Q → HasAllRootsInOpenUnitInterval (paramM n cls) Q →
        0 < levelL k n cls Q ∧ Q.eval 0 ≠ 0 ∧
        InKernelClass n cls (kernelFromPoly n (optimalPoly n cls Q)) ∧
        (∀ u : ℤ → ℝ, InKernelClass n cls u →
          optimalConstant k n cls Q ≤ smoothingRatio k n u) ∧
        (∀ u : ℤ → ℝ, InKernelClass n cls u →
          (smoothingRatio k n u = optimalConstant k n cls Q ↔
            u = kernelFromPoly n (optimalPoly n cls Q)))) := by
  -- First prove the universal optimality property for EVERY solution Q passing the root rule
  have hAll : ∀ Q : ℝ[X],
      SolvesRecipe k n cls Q → HasAllRootsInOpenUnitInterval (paramM n cls) Q →
        0 < levelL k n cls Q ∧ Q.eval 0 ≠ 0 ∧
        InKernelClass n cls (kernelFromPoly n (optimalPoly n cls Q)) ∧
        (∀ u : ℤ → ℝ, InKernelClass n cls u →
          optimalConstant k n cls Q ≤ smoothingRatio k n u) ∧
        (∀ u : ℤ → ℝ, InKernelClass n cls u →
          (smoothingRatio k n u = optimalConstant k n cls Q ↔
            u = kernelFromPoly n (optimalPoly n cls Q))) := by
    intro Q hsol hroots
    cases cls with
    | class1 =>
      by_cases hn0 : n = 0
      · subst hn0
        have hQ1 : Q = 1 := monic_natDegree_zero_eq_one hsol.1 hsol.2.1
        subst hQ1
        have hL : levelL k 0 .class1 1 = 1 := by simp [levelL, paramM, paramE]
        have hC : optimalConstant k 0 .class1 1 = (2 : ℝ) ^ k := by
          simp [optimalConstant, hL, paramH]
        have hP : optimalPoly 0 .class1 1 = 1 := by simp [optimalPoly, paramE, paramH]
        refine ⟨by rw [hL]; exact zero_lt_one, by simp, ?_, ?_, ?_⟩
        · rw [hP]
          exact inKernelClass_kernelFromPoly 0 .class1 1 (by simp) (by simp) (fun h => by cases h)
        · intro u hu
          have h0 := SmoothProof.case_n0_optimality hk u hu.supp hu.symm hu.sum_one
          rw [hC, smoothingRatio_eq]; exact le_of_eq h0.2.symm
        · intro u hu
          have h0 := SmoothProof.case_n0_optimality hk u hu.supp hu.symm hu.sum_one
          rw [hC, hP, smoothingRatio_eq, kernelFromPoly_eq]
          exact ⟨fun _ => h0.1, fun _ => h0.2⟩
      · have hn : 1 ≤ n := by omega
        obtain ⟨y, hy_mono, hy_Ioo, hQ_fac⟩ := hroots
        have hrec := hsol.2.2.resolve_left (by simp [paramM, hn0])
        have hopt := SmoothProof.class1_optimality_of_recipe hk hn hy_mono hy_Ioo hQ_fac
          (fun r hr => hrec.1 r hr) (hrec.2 rfl)
        have hL_eq : levelL k n .class1 Q = (SmoothProof.Rpoly k 0 2 Q).eval 0 := by
          simp [levelL, paramM, hn0, R_poly, F_poly, D_poly, paramE, paramH, SmoothProof.Rpoly,
                SmoothProof.Fpoly, SmoothProof.Dpoly]
        have hC_eq : optimalConstant k n .class1 Q =
            (2 : ℝ) ^ k * Real.sqrt ((SmoothProof.Rpoly k 0 2 Q).eval 0) / |Q.eval 0| := by
          simp [optimalConstant, hL_eq, paramH]
        have hP_eq : optimalPoly n .class1 Q = C (Q.eval 0)⁻¹ * Q := by
          simp [optimalPoly, paramE, paramH]
        have hQ_in : InKernelClass n .class1 (kernelFromPoly n (optimalPoly n .class1 Q)) :=
          inKernelClass_kernelFromPoly n .class1 _ (hP_eq ▸ hopt.2.2.1) (hP_eq ▸ hopt.2.2.2.1)
            (fun h => by cases h)
        refine ⟨hL_eq ▸ hopt.1, hopt.2.1, hQ_in,
                fun u hu => by
                  rw [hC_eq, smoothingRatio_eq]
                  exact (hopt.2.2.2.2 u hu.supp hu.symm hu.sum_one).1,
                fun u hu => by
                  rw [hC_eq, hP_eq, smoothingRatio_eq, kernelFromPoly_eq]
                  exact (hopt.2.2.2.2 u hu.supp hu.symm hu.sum_one).2⟩
    | class2 =>
      by_cases hn0 : n = 0
      · subst hn0
        have hQ1 : Q = 1 := monic_natDegree_zero_eq_one hsol.1 hsol.2.1
        subst hQ1
        have hL : levelL k 0 .class2 1 = 1 := by simp [levelL, paramM, paramE]
        have hC : optimalConstant k 0 .class2 1 = (2 : ℝ) ^ k := by
          simp [optimalConstant, hL, paramH]
        have hP : optimalPoly 0 .class2 1 = 1 := by simp [optimalPoly, paramE, paramH]
        refine ⟨by rw [hL]; exact zero_lt_one, by simp, ?_, ?_, ?_⟩
        · rw [hP]
          exact inKernelClass_kernelFromPoly 0 .class2 1 (by simp) (by simp) (fun _ _ _ => by simp)
        · intro u hu
          have h0 := SmoothProof.case_n0_optimality hk u hu.supp hu.symm hu.sum_one
          rw [hC, smoothingRatio_eq]; exact le_of_eq h0.2.symm
        · intro u hu
          have h0 := SmoothProof.case_n0_optimality hk u hu.supp hu.symm hu.sum_one
          rw [hC, hP, smoothingRatio_eq, kernelFromPoly_eq]
          exact ⟨fun _ => h0.1, fun _ => h0.2⟩
      · by_cases hn1 : n = 1
        · subst hn1
          have hQ1 : Q = 1 := monic_natDegree_zero_eq_one hsol.1 hsol.2.1
          subst hQ1
          have hopt1 := SmoothProof.case_class2_n1_optimality hk
          have hL : levelL k 1 .class2 1 =
              ((k : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ k * ((2 : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 := by
            simp [levelL, paramM, paramE]
          have hC : optimalConstant k 1 .class2 1 = (2 : ℝ) ^ k * Real.sqrt (levelL k 1 .class2 1) := by
            simp [optimalConstant, paramH]
          have hP : optimalPoly 1 .class2 1 = 1 - X := by simp [optimalPoly, paramE, paramH]
          have h1mX_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := by
            have : (1 - X : ℝ[X]) = -(X - C 1) := by simp
            rw [this, natDegree_neg, natDegree_X_sub_C]
          refine ⟨hL ▸ hopt1.1, by simp, ?_, ?_, ?_⟩
          · rw [hP]
            exact inKernelClass_kernelFromPoly 1 .class2 (1 - X) h1mX_deg (by simp)
              (fun _ t ht => by simp; linarith [ht.2])
          · intro u hu
            have hPnn := (fourier_nonneg_iff_poly_nonneg 1 u hu.symm).mp hu.fourier_nonneg
            rw [hC, hL, smoothingRatio_eq]
            exact (hopt1.2 u hu.supp hu.symm (by simpa using hu.sum_one) hPnn).1
          · intro u hu
            have hPnn := (fourier_nonneg_iff_poly_nonneg 1 u hu.symm).mp hu.fourier_nonneg
            rw [hC, hL, hP, smoothingRatio_eq, kernelFromPoly_eq]
            exact (hopt1.2 u hu.supp hu.symm (by simpa using hu.sum_one) hPnn).2
        · have hn2 : 2 ≤ n := by omega
          let m := n / 2
          let e := n % 2
          have hm0 : m ≠ 0 := by omega
          obtain ⟨y, hy_mono, hy_Ioo, hQ_fac⟩ := hroots
          have hrec := hsol.2.2.resolve_left (by simp [paramM, hm0, m])
          have hopt := SmoothProof.class2_optimality_of_recipe hk hn2 hy_mono hy_Ioo hQ_fac
            hrec.1 hrec.2
          have hL_eq : levelL k n .class2 Q = (SmoothProof.Rpoly k e 4 Q).eval 0 := by
            simp [levelL, paramM, hm0, R_poly, F_poly, D_poly, paramE, paramH, SmoothProof.Rpoly,
                  SmoothProof.Fpoly, SmoothProof.Dpoly, m, e]
          have hC_eq : optimalConstant k n .class2 Q =
              (2 : ℝ) ^ k * Real.sqrt ((SmoothProof.Rpoly k e 4 Q).eval 0) / |Q.eval 0| ^ 2 := by
            simp [optimalConstant, hL_eq, paramH]
          have hP_eq : optimalPoly n .class2 Q = (1 - X) ^ e * (C (Q.eval 0)⁻¹ * Q) ^ 2 := by
            simp [optimalPoly, paramE, paramH, e]
          have hQ_in : InKernelClass n .class2 (kernelFromPoly n (optimalPoly n .class2 Q)) :=
            inKernelClass_kernelFromPoly n .class2 _ (hP_eq ▸ hopt.2.2.1)
              (hP_eq ▸ hopt.2.2.2.1) (fun _ => hP_eq ▸ hopt.2.2.2.2.1)
          refine ⟨hL_eq ▸ hopt.1, hopt.2.1, hQ_in,
                  fun u hu => by
                    have hPnn := (fourier_nonneg_iff_poly_nonneg n u hu.symm).mp hu.fourier_nonneg
                    rw [hC_eq, smoothingRatio_eq]
                    exact (hopt.2.2.2.2.2 u hu.supp hu.symm hu.sum_one hPnn).1,
                  fun u hu => by
                    have hPnn := (fourier_nonneg_iff_poly_nonneg n u hu.symm).mp hu.fourier_nonneg
                    rw [hC_eq, hP_eq, smoothingRatio_eq, kernelFromPoly_eq]
                    exact (hopt.2.2.2.2.2 u hu.supp hu.symm hu.sum_one hPnn).2⟩
  -- Second, prove existence and uniqueness of Q solving SolvesRecipe ∧ HasAllRootsInOpenUnitInterval
  refine ⟨?_, hAll⟩
  -- Helper: any two solutions Q1, Q2 passing the root rule are equal
  have hUniq : ∀ Q1 Q2 : ℝ[X],
      SolvesRecipe k n cls Q1 → HasAllRootsInOpenUnitInterval (paramM n cls) Q1 →
      SolvesRecipe k n cls Q2 → HasAllRootsInOpenUnitInterval (paramM n cls) Q2 →
      Q1 = Q2 := by
    intro Q1 Q2 hsol1 hroots1 hsol2 hroots2
    obtain ⟨_, hQ1_0, hQ1_in, hQ1_lb, hQ1_eq⟩ := hAll Q1 hsol1 hroots1
    obtain ⟨_, hQ2_0, hQ2_in, hQ2_lb, hQ2_eq⟩ := hAll Q2 hsol2 hroots2
    have hC1 : optimalConstant k n cls Q2 ≤ optimalConstant k n cls Q1 := by
      have h1 := hQ2_lb _ hQ1_in
      have h2 : smoothingRatio k n (kernelFromPoly n (optimalPoly n cls Q1)) =
          optimalConstant k n cls Q1 := (hQ1_eq _ hQ1_in).mpr rfl
      linarith
    have hC2 : optimalConstant k n cls Q1 ≤ optimalConstant k n cls Q2 := by
      have h1 := hQ1_lb _ hQ2_in
      have h2 : smoothingRatio k n (kernelFromPoly n (optimalPoly n cls Q2)) =
          optimalConstant k n cls Q2 := (hQ2_eq _ hQ2_in).mpr rfl
      linarith
    have hCeq : optimalConstant k n cls Q1 = optimalConstant k n cls Q2 := le_antisymm hC2 hC1
    have hu_eq : kernelFromPoly n (optimalPoly n cls Q1) =
        kernelFromPoly n (optimalPoly n cls Q2) := by
      have hratio : smoothingRatio k n (kernelFromPoly n (optimalPoly n cls Q1)) =
          optimalConstant k n cls Q2 := by
        rw [← hCeq]; exact (hQ1_eq _ hQ1_in).mpr rfl
      exact (hQ2_eq _ hQ1_in).mp hratio
    have hdeg_opt : ∀ Q : ℝ[X], Q.natDegree = paramM n cls → (optimalPoly n cls Q).natDegree ≤ n := by
      intro Q hQd
      cases cls with
      | class1 =>
        simp only [optimalPoly, paramE, paramH, pow_zero, one_mul,
                   Nat.div_self (by norm_num : 0 < 2), pow_one]
        exact (natDegree_C_mul_le _ _).trans (le_of_eq hQd)
      | class2 =>
        simp only [optimalPoly, paramE, paramH, show 4 / 2 = 2 from rfl]
        refine natDegree_mul_le.trans ?_
        have h1 : ((1 - X : ℝ[X]) ^ (n % 2)).natDegree ≤ n % 2 := by
          refine natDegree_pow_le.trans ?_
          have h1mX : (1 - X : ℝ[X]).natDegree ≤ 1 := by
            have : (1 - X : ℝ[X]) = -(X - C 1) := by simp
            rw [this, natDegree_neg, natDegree_X_sub_C]
          calc (n % 2) * (1 - X : ℝ[X]).natDegree ≤ (n % 2) * 1 := Nat.mul_le_mul_left _ h1mX
            _ = n % 2 := mul_one _
        have h2 : ((C (Q.eval 0)⁻¹ * Q) ^ 2).natDegree ≤ 2 * (n / 2) := by
          refine natDegree_pow_le.trans ?_
          exact Nat.mul_le_mul_left 2 ((natDegree_C_mul_le _ _).trans (le_of_eq hQd))
        omega
    have hP_eq : optimalPoly n cls Q1 = optimalPoly n cls Q2 := by
      have := congrArg (SmoothProof.polyOfKernel n) hu_eq
      rwa [kernelFromPoly_eq, kernelFromPoly_eq,
           SmoothProof.polyOfKernel_kernelFromPolyAux n _ (hdeg_opt Q1 hsol1.2.1),
           SmoothProof.polyOfKernel_kernelFromPolyAux n _ (hdeg_opt Q2 hsol2.2.1)] at this
    have hh2 : paramH cls / 2 = 1 ∨ paramH cls / 2 = 2 := by
      cases cls <;> simp [paramH]
    exact SmoothProof.root_recovery_monic (m := paramM n cls) (e := paramE n cls) (h2 := paramH cls / 2)
      hh2 hsol1.1 hsol2.1 hsol1.2.1 hsol2.2.1 hQ1_0 hQ2_0 hP_eq
  -- Existence of Qstar
  cases cls with
  | class1 =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨1, ⟨⟨monic_one, natDegree_one, Or.inl rfl⟩,
                  ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, by show (1 : ℝ[X]) = ∏ i : Fin 0, _; simp⟩⟩,
              fun Q' hQ' => monic_natDegree_zero_eq_one hQ'.1.1 hQ'.1.2.1⟩
    · have hn : 1 ≤ n := by omega
      obtain ⟨Qstar, hQmon, hQdeg, _, hQmin⟩ :=
        SmoothProof.exists_minimax_monic k 0 2 n hn (Or.inl rfl)
      obtain ⟨_, y, p, hy_mono, hy_Ioo, hQ_fac, hp_mono, hp_Ioo, hD_fac, hFp, hF1⟩ :=
        SmoothProof.minimax_peaks_equal hk hn (Or.inl rfl) (Or.inl rfl) hQmon hQdeg hQmin
      have hR_eq := SmoothProof.Rpoly_eq_C_of_equal_peaks hk hn (Or.inl rfl) (by norm_num)
        hp_mono (hQ_fac ▸ hD_fac) (hQ_fac ▸ hFp)
      have hrec := (SmoothProof.recipe_iff_equal_peaks (k := k) (e := 0) (h := 2)
        hk hn (Or.inl rfl) (Or.inl rfl) hy_mono hy_Ioo hp_mono hp_Ioo (hQ_fac ▸ hD_fac)).mpr
        ⟨SmoothProof.supF k 0 2 (∏ i : Fin n, (X - C (y i))), hR_eq, hQ_fac ▸ hFp, hQ_fac ▸ hF1⟩
      rw [← hQ_fac] at hrec
      have hsol_s : SolvesRecipe k n .class1 Qstar :=
        ⟨hQmon, hQdeg, Or.inr ⟨fun r hr => hrec.1 r hr, fun _ => hrec.2 rfl⟩⟩
      have hroots_s : HasAllRootsInOpenUnitInterval (paramM n .class1) Qstar :=
        ⟨y, hy_mono, hy_Ioo, hQ_fac⟩
      exact ⟨Qstar, ⟨hsol_s, hroots_s⟩, fun Q' hQ' => hUniq Q' Qstar hQ'.1 hQ'.2 hsol_s hroots_s⟩
  | class2 =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨1, ⟨⟨monic_one, natDegree_one, Or.inl rfl⟩,
                  ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, by show (1 : ℝ[X]) = ∏ i : Fin 0, _; simp⟩⟩,
              fun Q' hQ' => monic_natDegree_zero_eq_one hQ'.1.1 hQ'.1.2.1⟩
    · by_cases hn1 : n = 1
      · subst hn1
        refine ⟨1, ⟨⟨monic_one, natDegree_one, Or.inl rfl⟩,
                    ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, by show (1 : ℝ[X]) = ∏ i : Fin 0, _; simp⟩⟩,
                fun Q' hQ' => monic_natDegree_zero_eq_one hQ'.1.1 hQ'.1.2.1⟩
      · have hn2 : 2 ≤ n := by omega
        let m := n / 2
        let e := n % 2
        have hm : 1 ≤ m := by omega
        have he : e = 0 ∨ e = 1 := Nat.mod_two_eq_zero_or_one n
        obtain ⟨Qstar, hQmon, hQdeg, _, hQmin⟩ :=
          SmoothProof.exists_minimax_monic k e 4 m hm (Or.inr rfl)
        obtain ⟨_, y, p, hy_mono, hy_Ioo, hQ_fac, hp_mono, hp_Ioo, hD_fac, hFp, hF1⟩ :=
          SmoothProof.minimax_peaks_equal hk hm he (Or.inr rfl) hQmon hQdeg hQmin
        have hR_eq := SmoothProof.Rpoly_eq_C_of_equal_peaks hk hm he (by norm_num)
          hp_mono (hQ_fac ▸ hD_fac) (hQ_fac ▸ hFp)
        have hrec := (SmoothProof.recipe_iff_equal_peaks (k := k) (e := e) (h := 4)
          hk hm he (Or.inr rfl) hy_mono hy_Ioo hp_mono hp_Ioo (hQ_fac ▸ hD_fac)).mpr
          ⟨SmoothProof.supF k e 4 (∏ i : Fin m, (X - C (y i))), hR_eq, hQ_fac ▸ hFp, hQ_fac ▸ hF1⟩
        rw [← hQ_fac] at hrec
        have hsol_s : SolvesRecipe k n .class2 Qstar :=
          ⟨hQmon, hQdeg, Or.inr ⟨hrec.1, hrec.2⟩⟩
        have hroots_s : HasAllRootsInOpenUnitInterval (paramM n .class2) Qstar :=
          ⟨y, hy_mono, hy_Ioo, hQ_fac⟩
        exact ⟨Qstar, ⟨hsol_s, hroots_s⟩, fun Q' hQ' => hUniq Q' Qstar hQ'.1 hQ'.2 hsol_s hroots_s⟩

/-- Corollary: the infimum of `smoothingRatio k n u` over all `u ∈ ℱ_{n,j}` equals
    `optimalConstant k n cls Q` for the unique (or any) solution `Q` of `(𝒮_{k,n,j})`
    passing the root rule. -/
theorem smoothingRatio_sInf_eq_optimalConstant
    (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (cls : KernelClass)
    (Q : ℝ[X]) (hsol : SolvesRecipe k n cls Q)
    (hroots : HasAllRootsInOpenUnitInterval (paramM n cls) Q) :
    sInf { c : ℝ | ∃ u : ℤ → ℝ, InKernelClass n cls u ∧ c = smoothingRatio k n u } =
      optimalConstant k n cls Q := by
  obtain ⟨_, _, hQ_in, hQ_lb, hQ_eq⟩ := (main_smoothing_theorem k hk n cls).2 Q hsol hroots
  let S : Set ℝ := { c : ℝ | ∃ u : ℤ → ℝ, InKernelClass n cls u ∧ c = smoothingRatio k n u }
  have hmem : optimalConstant k n cls Q ∈ S :=
    ⟨kernelFromPoly n (optimalPoly n cls Q), hQ_in, ((hQ_eq _ hQ_in).mpr rfl).symm⟩
  have hlb : ∀ c ∈ S, optimalConstant k n cls Q ≤ c := by
    rintro c ⟨u, hu, rfl⟩
    exact hQ_lb u hu
  exact le_antisymm (csInf_le ⟨optimalConstant k n cls Q, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-! ## 4. Width-Independent `(k - 1)`-Unknown Recurrence for Class 1 (Corollary D) -/

/-- Given `k ≥ 1` and `v : Fin (k - 1) → ℝ`, extend to `vExt 0 = 1`,
    `vExt j = v (j - 1)` for `1 ≤ j ≤ k - 1`, and `vExt k = -(1 + ∑ i, v i)`. -/
def vExtend (k : ℕ) (v : Fin (k - 1) → ℝ) (j : ℕ) : ℝ :=
  if h0 : j = 0 then 1
  else if h : j < k then v ⟨j - 1, by omega⟩
  else if j = k then -(1 + ∑ i : Fin (k - 1), v i)
  else 0

/-- The linear recurrence `q_0 = 1`, `q_r = T_r / (4 r (N - r))` for `1 ≤ r ≤ n`
    where `N = 2n + k` and `T_r = ∑_{i+j=r, 0 ≤ i ≤ n, 1 ≤ j ≤ k} (N - 2i - j)(N - 2i) q_i v_j`. -/
noncomputable def qCoeff (k n : ℕ) (v : Fin (k - 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 =>
    let N : ℤ := 2 * (n : ℤ) + (k : ℤ)
    let Tr : ℝ :=
      ∑ j ∈ (Finset.Icc 1 (min (r + 1) k)).attach,
        let i := r + 1 - j.1
        ((N - 2 * (i : ℤ) - (j.1 : ℤ)) : ℝ) * ((N - 2 * (i : ℤ)) : ℝ) *
          qCoeff k n v i * vExtend k v j.1
    Tr / (4 * ((r + 1 : ℕ) : ℝ) * ((2 * n + k - (r + 1) : ℕ) : ℝ))
  termination_by r => r
  decreasing_by
    have hj : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
    omega

/-- The recurrence residual `T_r` for any `r ≥ 1`. -/
noncomputable def recT (k n : ℕ) (v : Fin (k - 1) → ℝ) (r : ℕ) : ℝ :=
  let N : ℤ := 2 * (n : ℤ) + (k : ℤ)
  ∑ j ∈ Finset.Icc 1 k,
    if j ≤ r ∧ r - j ≤ n then
      let i := r - j
      ((N - 2 * (i : ℤ) - (j : ℤ)) : ℝ) * ((N - 2 * (i : ℤ)) : ℝ) *
        qCoeff k n v i * vExtend k v j
    else 0

/-- The monic polynomial `Q_v(t) = ∑_{i=0}^n q_i t^{n - i}` generated by `v`. -/
noncomputable def Q_from_v (k n : ℕ) (v : Fin (k - 1) → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (qCoeff k n v i) * X ^ (n - i)

private lemma qCoeff_eq_aux (k n : ℕ) (v : Fin (k - 1) → ℝ) :
    ∀ r : ℕ, qCoeff k n v r = SmoothProof.qCoeff' k n v r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => rw [qCoeff, SmoothProof.qCoeff']
    | succ r' =>
      rw [qCoeff, SmoothProof.qCoeff']
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
      dsimp only
      rw [ih (r' + 1 - j.1) (by omega)]
      rfl

private lemma recT_eq_aux (k n : ℕ) (v : Fin (k - 1) → ℝ) (r : ℕ) :
    recT k n v r = SmoothProof.recT' k n v r := by
  unfold recT SmoothProof.recT'
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · dsimp only; rw [qCoeff_eq_aux]; rfl
  · rfl

private lemma Q_from_v_eq_aux (k n : ℕ) (v : Fin (k - 1) → ℝ) :
    Q_from_v k n v = SmoothProof.Q_from_v' k n v := by
  unfold Q_from_v SmoothProof.Q_from_v'
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qCoeff_eq_aux]

/-- **Corollary D (Fixed-dimension recurrence for Class 1, `k ≥ 1`, `n ≥ 1`).**
    1. There is a unique real tuple `v : Fin (k - 1) → ℝ` satisfying `T_{n+1} = ... = T_{n+k-1} = 0`
       whose `Q_v` has `n` distinct real roots in `(0, 1)`.
    2. For EVERY such tuple `v`, `v_k < 0`, `C_{k,n,1} = (2^k * k / (2n + k)) * √(-v_k)`,
       and `P_*(t) = Q_v(t) / Q_v(0)` gives the sharp lower bound and unique optimal kernel. -/
theorem class1_recurrence_theorem
    (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    (∃! v : Fin (k - 1) → ℝ,
      (∀ r ∈ Finset.Icc (n + 1) (n + k - 1), recT k n v r = 0) ∧
      HasAllRootsInOpenUnitInterval n (Q_from_v k n v)) ∧
    (∀ v : Fin (k - 1) → ℝ,
      (∀ r ∈ Finset.Icc (n + 1) (n + k - 1), recT k n v r = 0) →
      HasAllRootsInOpenUnitInterval n (Q_from_v k n v) →
        vExtend k v k < 0 ∧
        (let Cval : ℝ := (2 : ℝ) ^ k * (k : ℝ) / ((2 * n + k : ℕ) : ℝ) * Real.sqrt (-(vExtend k v k))
         let Pstar : ℝ[X] := C ((Q_from_v k n v).eval 0)⁻¹ * Q_from_v k n v
         (∀ u : ℤ → ℝ, IsClass1Kernel n u → Cval ≤ smoothingRatio k n u) ∧
         (∀ u : ℤ → ℝ, IsClass1Kernel n u →
           (smoothingRatio k n u = Cval ↔ u = kernelFromPoly n Pstar)))) := by
  have hn0 : n ≠ 0 := by omega
  let N : ℕ := 2 * n + k
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2_ne : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hN_pos.ne'
  -- Obtain the unique Class 1 solution Qstar and its optimality from main_smoothing_theorem
  obtain ⟨⟨Qstar, ⟨hsol, hroots⟩, hQ_uniq⟩, hAll_cls1⟩ := main_smoothing_theorem k hk n .class1
  obtain ⟨hL_pos, hQ0_ne, _, hstar_lb, hstar_eq⟩ := hAll_cls1 Qstar hsol hroots
  have hQmon : Qstar.Monic := hsol.1
  have hQdeg : Qstar.natDegree = n := hsol.2.1
  have hrec_star := hsol.2.2.resolve_left (by simp [paramM, hn0])
  -- Extract D, H, R, L and set Vstar := C (N^2) * Hstar
  let Dstar := SmoothProof.Dpoly k 0 2 Qstar
  let Fstar := SmoothProof.Fpoly k 0 2 Qstar
  let Hstar := SmoothProof.Hpoly k 0 2 Qstar
  let Rstar := SmoothProof.Rpoly k 0 2 Qstar
  let Lstar := Rstar.eval 0
  have hLstar_eq : levelL k n .class1 Qstar = Lstar := by
    simp [levelL, paramM, hn0, Lstar, Rstar, R_poly, F_poly, D_poly, paramE, paramH,
          SmoothProof.Rpoly, SmoothProof.Fpoly, SmoothProof.Dpoly]
  rw [hLstar_eq] at hL_pos
  have hS0 : SmoothProof.Spoly k 0 2 Qstar = 0 :=
    (SmoothProof.Spoly_eq_zero_iff_coeffs hk hn (Or.inl rfl) (by norm_num) hQmon hQdeg).mpr
      (fun r hr => hrec_star.1 r hr)
  have hR_const : Rstar = C Lstar :=
    (SmoothProof.Spoly_eq_zero_iff_Rpoly_const hk (Or.inl rfl) (by norm_num) hQmon hQdeg).mp hS0
  have hdiv : Dstar ^ 2 * Hstar + C Lstar = Fstar := by
    have := (SmoothProof.deriv_Rpoly_factor (k := k) (e := 0) (h := 2) hk (Or.inl rfl) (by norm_num) hQmon hQdeg).1
    change Dstar ^ 2 * Hstar + Rstar = Fstar at this
    rwa [hR_const] at this
  have hH1 : Hstar.eval 1 = 0 := hrec_star.2 rfl
  let Vstar : ℝ[X] := C ((N : ℝ) ^ 2) * Hstar
  have hEq_star : C ((N : ℝ) ^ 2) * Fstar - C ((N : ℝ) ^ 2 * Lstar) = Dstar ^ 2 * Vstar := by
    dsimp [Vstar]
    have hmul : C ((N : ℝ) ^ 2) * (Dstar ^ 2 * Hstar + C Lstar) = C ((N : ℝ) ^ 2) * Fstar :=
      congrArg (C ((N : ℝ) ^ 2) * ·) hdiv
    rw [mul_add, ← map_mul] at hmul
    linear_combination -hmul
  -- Prove Vstar is monic of degree k and Vstar.eval 1 = 0
  have hFstar_mon : Fstar.Monic := by
    dsimp [Fstar, SmoothProof.Fpoly]; simp only [pow_zero, mul_one]
    exact (monic_X_pow k).mul (hQmon.pow 2)
  have hFstar_deg : Fstar.natDegree = N := by
    dsimp [Fstar, SmoothProof.Fpoly]; simp only [pow_zero, mul_one]
    rw [natDegree_mul (pow_ne_zero k X_ne_zero) (hQmon.pow 2).ne_zero,
        natDegree_X_pow, natDegree_pow, hQdeg]
    dsimp [N]; omega
  have hDstar_deg_lc := SmoothProof.Dpoly_natDegree_leadingCoeff (k := k) (e := 0) (h := 2)
    hk (Or.inl rfl) hQmon hQdeg
  have hDstar_ne : Dstar ≠ 0 := SmoothProof.Dpoly_ne_zero hk (Or.inl rfl) hQmon hQdeg
  have hD2_deg : (Dstar ^ 2).natDegree = 2 * n := by rw [natDegree_pow, hDstar_deg_lc.1]; omega
  have hD2_lc : (Dstar ^ 2).leadingCoeff = (N : ℝ) ^ 2 := by
    rw [leadingCoeff_pow, hDstar_deg_lc.2]; simp [N]; ring
  have hLHS_deg : (C ((N : ℝ) ^ 2) * Fstar - C ((N : ℝ) ^ 2 * Lstar)).natDegree = N := by
    have h1_deg : (C ((N : ℝ) ^ 2) * Fstar).natDegree = N := by
      rw [natDegree_C_mul hN2_ne, hFstar_deg]
    have hlt : (C ((N : ℝ) ^ 2 * Lstar)).natDegree < (C ((N : ℝ) ^ 2) * Fstar).natDegree := by
      rw [natDegree_C, h1_deg]; dsimp [N]; omega
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg]), h1_deg]
  have hLHS_lc : (C ((N : ℝ) ^ 2) * Fstar - C ((N : ℝ) ^ 2 * Lstar)).leadingCoeff = (N : ℝ) ^ 2 := by
    rw [leadingCoeff, hLHS_deg, coeff_sub, coeff_C_mul, coeff_C]
    have hN0 : N ≠ 0 := by omega
    simp only [hN0, ite_false, sub_zero]
    have hFm : Fstar.coeff N = 1 := by simpa [leadingCoeff, hFstar_deg] using hFstar_mon.leadingCoeff
    rw [hFm, mul_one]
  have hVstar_ne : Vstar ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hEq_star
    have := hLHS_lc
    rw [hEq_star, leadingCoeff_zero] at this
    exact hN2_ne this.symm
  have hVstar_deg : Vstar.natDegree = k := by
    have hdeg_eq := hLHS_deg
    rw [hEq_star, natDegree_mul (pow_ne_zero 2 hDstar_ne) hVstar_ne, hD2_deg] at hdeg_eq
    dsimp [N] at hdeg_eq; omega
  have hVstar_mon : Vstar.Monic := by
    have hlc_eq := hLHS_lc
    rw [hEq_star, leadingCoeff_mul, hD2_lc] at hlc_eq
    exact mul_left_cancel₀ hN2_ne (by rw [mul_one]; exact hlc_eq)
  have hVstar_eval1 : Vstar.eval 1 = 0 := by simp [Vstar, hH1]
  -- Extract tuple vstar from Vstar and prove Vstar = V_from_v k vstar
  let vstar : Fin (k - 1) → ℝ := fun i => Vstar.coeff (k - (i.1 + 1))
  have hVstar_eq : Vstar = SmoothProof.V_from_v k vstar := by
    let diff := Vstar - SmoothProof.V_from_v k vstar
    have hdiff_deg : diff.natDegree = 0 := by
      refine Nat.eq_zero_of_le_zero (natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_)
      rw [coeff_sub]
      unfold SmoothProof.V_from_v
      rw [SmoothProof.desc_poly_coeff]
      by_cases hmk : m ≤ k
      · simp only [hmk, ite_true]
        by_cases hmeq : m = k
        · rw [hmeq, Nat.sub_self]
          have h1 : Vstar.coeff k = 1 := by simpa [leadingCoeff, hVstar_deg] using hVstar_mon.leadingCoeff
          simp [SmoothProof.vExtend', h1]
        · have h1 : k - m ≠ 0 := by omega
          have h2 : k - m < k := by omega
          simp only [SmoothProof.vExtend', h1, h2, ↓reduceDIte, vstar]
          have hsub : k - (k - m - 1 + 1) = m := by omega
          rw [hsub, sub_self]
      · simp only [hmk, ite_false, sub_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hC := eq_C_of_natDegree_eq_zero hdiff_deg
    have hev1 : diff.eval 1 = 0 := by
      simp [diff, hVstar_eval1, SmoothProof.V_from_v_eval_one hk vstar]
    rw [hC, eval_C] at hev1
    rw [hev1, map_zero] at hC
    exact sub_eq_zero.mp hC
  -- Apply ODE + recurrence equivalence to (Qstar, Vstar)
  have hODE := (SmoothProof.ode_iff_const_remainder hk hQmon hQdeg).mpr ⟨(N : ℝ) ^ 2 * Lstar, hEq_star⟩
  have hRec := (SmoothProof.ode_iff_recurrence hk hQmon hQdeg hVstar_mon hVstar_deg).mp hODE
  rw [hVstar_eq] at hRec hEq_star
  have hQ_eq_v : Qstar = SmoothProof.Q_from_v' k n vstar :=
    SmoothProof.eq_Q_from_v'_of_recurrence hQmon hQdeg hRec.1
  have hQ_eq_stmt : Q_from_v k n vstar = Qstar := by rw [Q_from_v_eq_aux, ← hQ_eq_v]
  have hrecT_zero : ∀ r ∈ Finset.Icc (n + 1) (n + k - 1), recT k n vstar r = 0 := by
    intro r hr
    rw [recT_eq_aux, ← SmoothProof.recT_poly_eq_recT', ← hQ_eq_v]
    exact hRec.2 r hr
  have hvk_and_C := SmoothProof.class1_const_from_vk hk hL_pos hQ0_ne hEq_star
  have hC_opt : optimalConstant k n .class1 Qstar =
      (2 : ℝ) ^ k * (k : ℝ) / ((2 * n + k : ℕ) : ℝ) * Real.sqrt (-(vExtend k vstar k)) := by
    have h1 : optimalConstant k n .class1 Qstar = (2 : ℝ) ^ k * Real.sqrt Lstar / |Qstar.eval 0| := by
      simp [optimalConstant, hLstar_eq, paramH]
    rw [h1]; exact hvk_and_C.2.symm
  have hP_opt : optimalPoly n .class1 Qstar = C ((Q_from_v k n vstar).eval 0)⁻¹ * Q_from_v k n vstar := by
    simp [optimalPoly, paramE, paramH, hQ_eq_stmt]
  -- Prove uniqueness: ANY v' solving the recurrence equations and root rule equals vstar
  have hv_uniq : ∀ v' : Fin (k - 1) → ℝ,
      (∀ r ∈ Finset.Icc (n + 1) (n + k - 1), recT k n v' r = 0) →
      HasAllRootsInOpenUnitInterval n (Q_from_v k n v') →
      v' = vstar := by
    intro v' hrecT' hroots'
    let Q' := SmoothProof.Q_from_v' k n v'
    let V' := SmoothProof.V_from_v k v'
    have hQ'_eq : Q_from_v k n v' = Q' := Q_from_v_eq_aux k n v'
    have hQ'_mon : Q'.Monic := (SmoothProof.desc_poly_monic_deg (d := n) (SmoothProof.qCoeff' k n v') (by rw [SmoothProof.qCoeff'])).1
    have hQ'_deg : Q'.natDegree = n := (SmoothProof.desc_poly_monic_deg (d := n) (SmoothProof.qCoeff' k n v') (by rw [SmoothProof.qCoeff'])).2
    have hV'_mon : V'.Monic := (SmoothProof.desc_poly_monic_deg (d := k) (SmoothProof.vExtend' k v') (by simp [SmoothProof.vExtend'])).1
    have hV'_deg : V'.natDegree = k := (SmoothProof.desc_poly_monic_deg (d := k) (SmoothProof.vExtend' k v') (by simp [SmoothProof.vExtend'])).2
    have hODE' : 2 * derivative (SmoothProof.Dpoly k 0 2 Q') * V' +
        SmoothProof.Dpoly k 0 2 Q' * derivative V' = C ((N : ℝ) ^ 2) * X ^ (k - 1) * Q' := by
      refine (SmoothProof.ode_iff_recurrence hk hQ'_mon hQ'_deg hV'_mon hV'_deg).mpr ⟨?_, ?_⟩
      · intro r hr1 hrn
        rw [SmoothProof.recT_poly_eq_recT', ← SmoothProof.qCoeff'_eq_recT'_div k n v' hr1 hrn]
        dsimp [Q', SmoothProof.Q_from_v']
        rw [SmoothProof.desc_poly_coeff]
        simp only [Nat.sub_le, ite_true, show n - (n - r) = r by omega]
      · intro r hr
        rw [SmoothProof.recT_poly_eq_recT', ← recT_eq_aux]
        exact hrecT' r hr
    obtain ⟨L', hEq'⟩ := (SmoothProof.ode_iff_const_remainder hk hQ'_mon hQ'_deg).mp hODE'
    let D' := SmoothProof.Dpoly k 0 2 Q'
    let F' := SmoothProof.Fpoly k 0 2 Q'
    let H1' : ℝ[X] := C (((N : ℝ) ^ 2)⁻¹) * V'
    have hF'_eq : F' = D' ^ 2 * H1' + C (L' / (N : ℝ) ^ 2) := by
      have hmul := congrArg (C (((N : ℝ) ^ 2)⁻¹) * ·) hEq'
      rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hN2_ne, map_one, one_mul,
          ← map_mul] at hmul
      have hdiv_eq : ((N : ℝ) ^ 2)⁻¹ * L' = L' / (N : ℝ) ^ 2 := by ring
      rw [hdiv_eq] at hmul
      have hcomm : C (((N : ℝ) ^ 2)⁻¹) * (D' ^ 2 * V') = D' ^ 2 * H1' := by dsimp [H1']; ring
      rw [hcomm] at hmul
      linear_combination hmul
    have hD'_ne : D' ≠ 0 := SmoothProof.Dpoly_ne_zero hk (Or.inl rfl) hQ'_mon hQ'_deg
    have hD'2_ne : D' ^ 2 ≠ 0 := pow_ne_zero 2 hD'_ne
    have hD'_deg := (SmoothProof.Dpoly_natDegree_leadingCoeff (k := k) (e := 0) (h := 2) hk (Or.inl rfl) hQ'_mon hQ'_deg).1
    have hD'2_deg : (D' ^ 2).degree = ((2 * n : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hD'2_ne, natDegree_pow, hD'_deg]; ring_nf
    have hR'_lt : (SmoothProof.Rpoly k 0 2 Q').degree < (D' ^ 2).degree :=
      Polynomial.degree_mod_lt F' hD'2_ne
    have hCL'_lt : (C (L' / (N : ℝ) ^ 2)).degree < (D' ^ 2).degree := by
      rw [hD'2_deg]; exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (show (0 : ℕ) < 2 * n by omega))
    have hdiv' : D' ^ 2 * SmoothProof.Hpoly k 0 2 Q' + SmoothProof.Rpoly k 0 2 Q' = F' :=
      EuclideanDomain.div_add_mod F' (D' ^ 2)
    have hdiff' : D' ^ 2 * (SmoothProof.Hpoly k 0 2 Q' - H1') = C (L' / (N : ℝ) ^ 2) - SmoothProof.Rpoly k 0 2 Q' := by
      rw [mul_sub]; linear_combination hdiv' + hF'_eq
    have hH'_eq : SmoothProof.Hpoly k 0 2 Q' = H1' := by
      apply sub_eq_zero.mp
      by_contra hne
      have hge : (D' ^ 2).degree ≤ (D' ^ 2 * (SmoothProof.Hpoly k 0 2 Q' - H1')).degree := by
        rw [degree_mul]
        have hnn : (0 : WithBot ℕ) ≤ (SmoothProof.Hpoly k 0 2 Q' - H1').degree :=
          Polynomial.zero_le_degree_iff.mpr hne
        calc (D' ^ 2).degree = (D' ^ 2).degree + 0 := (add_zero _).symm
          _ ≤ (D' ^ 2).degree + (SmoothProof.Hpoly k 0 2 Q' - H1').degree := by gcongr
      have hlt : (C (L' / (N : ℝ) ^ 2) - SmoothProof.Rpoly k 0 2 Q').degree < (D' ^ 2).degree :=
        lt_of_le_of_lt (degree_sub_le _ _) (max_lt hCL'_lt hR'_lt)
      rw [hdiff'] at hge
      exact not_lt_of_ge hge hlt
    have hR'_eq : SmoothProof.Rpoly k 0 2 Q' = C (L' / (N : ℝ) ^ 2) := by
      rw [hH'_eq, sub_self, mul_zero] at hdiff'
      exact (sub_eq_zero.mp hdiff'.symm).symm
    have hS'_zero : SmoothProof.Spoly k 0 2 Q' = 0 :=
      (SmoothProof.Spoly_eq_zero_iff_Rpoly_const hk (Or.inl rfl) (by norm_num) hQ'_mon hQ'_deg).mpr
        (by rw [hR'_eq, eval_C])
    have hH'_eval1 : (SmoothProof.Hpoly k 0 2 Q').eval 1 = 0 := by
      rw [hH'_eq]; simp [H1', V', SmoothProof.V_from_v_eval_one hk v']
    -- Therefore Q' solves SolvesRecipe ∧ HasAllRootsInOpenUnitInterval → Q' = Qstar!
    rw [hQ'_eq] at hroots'
    have hQ'_is_star : Q' = Qstar := hQ_uniq Q'
      ⟨⟨hQ'_mon, hQ'_deg, Or.inr ⟨fun r _ => by show (SmoothProof.Spoly k 0 2 Q').coeff r = 0; rw [hS'_zero, coeff_zero],
        fun _ => hH'_eval1⟩⟩, hroots'⟩
    have hV'_eq_star : V' = SmoothProof.V_from_v k vstar := by
      rw [← hVstar_eq]
      have hH_same : SmoothProof.Hpoly k 0 2 Q' = Hstar := by rw [hQ'_is_star]
      calc V' = C ((N : ℝ) ^ 2) * H1' := by
              dsimp [H1']; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hN2_ne, map_one, one_mul]
        _ = C ((N : ℝ) ^ 2) * SmoothProof.Hpoly k 0 2 Q' := by rw [hH'_eq]
        _ = C ((N : ℝ) ^ 2) * Hstar := by rw [hH_same]
        _ = Vstar := rfl
    ext i
    have hc := congrArg (fun p => p.coeff (k - (i.1 + 1))) hV'_eq_star
    dsimp [V', SmoothProof.V_from_v] at hc
    rw [SmoothProof.desc_poly_coeff, SmoothProof.desc_poly_coeff] at hc
    have hle : k - (i.1 + 1) ≤ k := Nat.sub_le _ _
    have hsub : k - (k - (i.1 + 1)) = i.1 + 1 := by have := i.2; omega
    have hlt : i.1 + 1 < k := by have := i.2; omega
    simp only [hle, ite_true, hsub, SmoothProof.vExtend', Nat.succ_ne_zero, hlt, ↓reduceDIte,
               Nat.add_sub_cancel] at hc
    exact hc
  refine ⟨⟨vstar, ⟨hrecT_zero, hQ_eq_stmt ▸ hroots⟩, fun v' hv' => hv_uniq v' hv'.1 hv'.2⟩, ?_⟩
  intro v' hrecT' hroots'
  rw [hv_uniq v' hrecT' hroots']
  refine ⟨hvk_and_C.1, ?_, ?_⟩
  · intro u hu; rw [← hC_opt]; exact hstar_lb u hu
  · intro u hu; rw [← hC_opt, ← hP_opt]; exact hstar_eq u hu

end DiscreteSmoothing
