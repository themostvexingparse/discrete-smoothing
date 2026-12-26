import PaperA.ExpType
import DiscreteSmoothing.Main

/-!
# The finite problem with a real exponent, and the limit problem

* `finiteConst a n cls` is `C_j(a, n)` of Paper A, equation (3.1) and the sentence after it.
* `limitConst a cls` is `E_j(a)`, Definition 3.1.

Both are infima of the bounds `S` that some admissible function satisfies. That these are the infima of suprema
written in the paper is proved in `finiteConst_eq_sInf_sSup` and `limitConst_eq_iInf_iSup`; for integer orders
`finiteConst_eq_smoothing` identifies `C_j(k, n)` with the constant `C_{k,n,j}` of the smoothing problem on `ℓ²(ℤ)`.
-/

open Complex Filter Topology

namespace DiscreteSmoothing.Limit

/-- The weighted value `|2 sin(ξ/2)|^a |p(ξ)|`, where `p` is the Fourier transform of `u`. -/
noncomputable def trigValue (a : ℝ) (n : ℕ) (u : ℤ → ℝ) (ξ : ℝ) : ℝ :=
  |2 * Real.sin (ξ / 2)| ^ a * |fourierTransformR n u ξ|

/-- `C_j(a, n)`: the least `S` such that `|2 sin(ξ/2)|^a |p(ξ)| ≤ S` for all `ξ`, for some kernel of the class. -/
noncomputable def finiteConst (a : ℝ) (n : ℕ) (cls : KernelClass) : ℝ :=
  sInf {S : ℝ | ∃ u : ℤ → ℝ, InKernelClass n cls u ∧ ∀ ξ : ℝ, trigValue a n u ξ ≤ S}

/-- `𝒢₁`: even entire functions of exponential type at most `1`, real on the real line, with `g(0) = 1`. -/
structure LimitClass1 (g : ℂ → ℂ) : Prop where
  type : ExpTypeLE 1 g
  even : ∀ z, g (-z) = g z
  real : ∀ x : ℝ, (g x).im = 0
  one : g 0 = 1

/-- `𝒢₁` for the first class, and `𝒢₂` (those `g ∈ 𝒢₁` with `g ≥ 0` on the real line) for the second. -/
def InLimitClass (cls : KernelClass) (g : ℂ → ℂ) : Prop :=
  match cls with
  | .class1 => LimitClass1 g
  | .class2 => LimitClass1 g ∧ ∀ x : ℝ, 0 ≤ (g x).re

/-- `E_j(a)`: the least `S` such that `|x|^a |g(x)| ≤ S` on the real line, for some `g` of the class. -/
noncomputable def limitConst (a : ℝ) (cls : KernelClass) : ℝ :=
  sInf {S : ℝ | ∃ g : ℂ → ℂ, InLimitClass cls g ∧ ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ S}

/-! ## Simple facts -/

lemma _root_.DiscreteSmoothing.InKernelClass.class1 {n : ℕ} {cls : KernelClass} {u : ℤ → ℝ} (h : InKernelClass n cls u) : IsClass1Kernel n u := by
  cases cls with
  | class1 => exact h
  | class2 => exact h.toIsClass1Kernel

lemma InLimitClass.class1 {cls : KernelClass} {g : ℂ → ℂ} (h : InLimitClass cls g) : LimitClass1 g := by
  cases cls with
  | class1 => exact h
  | class2 => exact h.1

lemma transformC_re {n : ℕ} {u : ℤ → ℝ} (hsymm : ∀ r : ℤ, u (-r) = u r) (ξ : ℝ) :
    (fourierTransformC n u ξ).re = fourierTransformR n u ξ := by
  have := SmoothProof.fourierTransformC_eq_real n u hsymm ξ
  unfold fourierTransformC fourierTransformR
  rw [this]
  exact Complex.ofReal_re _

lemma transform_nonneg {n : ℕ} {u : ℤ → ℝ} (h : InKernelClass n .class2 u) (ξ : ℝ) : 0 ≤ fourierTransformR n u ξ := by
  have h' : IsClass2Kernel n u := h
  rw [← transformC_re h'.symm]
  exact h'.fourier_nonneg ξ

lemma sum_eq_transform_zero {n : ℕ} {u : ℤ → ℝ} (hsymm : ∀ r : ℤ, u (-r) = u r) :
    ∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), u r = fourierTransformR n u 0 := by
  rw [SmoothProof.sum_symm_eq_polyOfKernel_eval_zero n u hsymm]
  have := SmoothProof.polyOfKernel_eval_half_sub_cos n u 0
  simp only [Real.cos_zero, sub_self, zero_div] at this
  exact this

lemma transform_zero {n : ℕ} {cls : KernelClass} {u : ℤ → ℝ} (h : InKernelClass n cls u) : fourierTransformR n u 0 = 1 := by
  rw [← sum_eq_transform_zero h.class1.symm, h.class1.sum_one]

lemma trigValue_nonneg (a : ℝ) (n : ℕ) (u : ℤ → ℝ) (ξ : ℝ) : 0 ≤ trigValue a n u ξ := by
  unfold trigValue; positivity

lemma transform_bdd (n : ℕ) (u : ℤ → ℝ) (ξ : ℝ) :
    |fourierTransformR n u ξ| ≤ |u 0| + 2 * ∑ r ∈ Finset.Icc 1 n, |u (r : ℤ)| := by
  unfold fourierTransformR
  refine (abs_add_le _ _).trans ?_
  gcongr
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma trigValue_bdd {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (u : ℤ → ℝ) (ξ : ℝ) :
    trigValue a n u ξ ≤ 2 ^ a * (|u 0| + 2 * ∑ r ∈ Finset.Icc 1 n, |u (r : ℤ)|) := by
  unfold trigValue
  have h1 : |2 * Real.sin (ξ / 2)| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_sin_le_one (ξ / 2)]
  gcongr
  exact transform_bdd n u ξ

lemma finiteSet_bddBelow (a : ℝ) (n : ℕ) (cls : KernelClass) :
    BddBelow {S : ℝ | ∃ u : ℤ → ℝ, InKernelClass n cls u ∧ ∀ ξ : ℝ, trigValue a n u ξ ≤ S} :=
  ⟨0, by rintro S ⟨u, _, h⟩; exact (trigValue_nonneg a n u 0).trans (h 0)⟩

lemma limitSet_bddBelow (a : ℝ) (cls : KernelClass) :
    BddBelow {S : ℝ | ∃ g : ℂ → ℂ, InLimitClass cls g ∧ ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ S} :=
  ⟨0, by rintro S ⟨g, _, h⟩; exact (by positivity : (0 : ℝ) ≤ |(0 : ℝ)| ^ a * ‖g (0 : ℝ)‖).trans (h 0)⟩

/-- The kernel `δ₀` belongs to every class. -/
lemma delta_mem (n : ℕ) (cls : KernelClass) : InKernelClass n cls (fun r => if r = 0 then 1 else 0) := by
  have h1 : IsClass1Kernel n (fun r : ℤ => if r = 0 then (1 : ℝ) else 0) := by
    refine ⟨fun r hr => ?_, fun r => by simp, ?_⟩
    · have : r ≠ 0 := by rintro rfl; simp at hr
      simp [this]
    · rw [Finset.sum_ite_eq' ]; simp
  cases cls with
  | class1 => exact h1
  | class2 =>
    refine ⟨h1, fun ξ => ?_⟩
    rw [transformC_re h1.symm]
    have : fourierTransformR n (fun r : ℤ => if r = 0 then (1 : ℝ) else 0) ξ = 1 := by
      unfold fourierTransformR
      rw [Finset.sum_eq_zero]
      · simp
      · intro r hr
        have : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
        simp [this]
    rw [this]; exact zero_le_one

lemma finiteSet_nonempty {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (cls : KernelClass) :
    {S : ℝ | ∃ u : ℤ → ℝ, InKernelClass n cls u ∧ ∀ ξ : ℝ, trigValue a n u ξ ≤ S}.Nonempty :=
  ⟨_, _, delta_mem n cls, fun ξ => trigValue_bdd ha n _ ξ⟩

lemma finiteConst_nonneg (a : ℝ) (n : ℕ) (cls : KernelClass) : 0 ≤ finiteConst a n cls :=
  Real.sInf_nonneg (by rintro S ⟨u, _, h⟩; exact (trigValue_nonneg a n u 0).trans (h 0))

lemma limitConst_nonneg (a : ℝ) (cls : KernelClass) : 0 ≤ limitConst a cls :=
  Real.sInf_nonneg (by
    rintro S ⟨g, _, h⟩; exact (by positivity : (0 : ℝ) ≤ |(0 : ℝ)| ^ a * ‖g (0 : ℝ)‖).trans (h 0))

/-- `C_j(a, n)` is literally `inf_u sup_ξ |2 sin(ξ/2)|^a |p(ξ)|`. -/
theorem finiteConst_eq_sInf_sSup {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (cls : KernelClass) :
    finiteConst a n cls = sInf ((fun u => ⨆ ξ : ℝ, trigValue a n u ξ) '' {u : ℤ → ℝ | InKernelClass n cls u}) := by
  have hb : ∀ u : ℤ → ℝ, BddAbove (Set.range (trigValue a n u)) := fun u =>
    ⟨_, by rintro _ ⟨ξ, rfl⟩; exact trigValue_bdd ha n u ξ⟩
  apply le_antisymm
  · refine le_csInf (Set.Nonempty.image _ ⟨_, delta_mem n cls⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact csInf_le (finiteSet_bddBelow a n cls) ⟨u, hu, fun ξ => le_ciSup (hb u) ξ⟩
  · refine le_csInf (finiteSet_nonempty ha n cls) ?_
    rintro S ⟨u, hu, hS⟩
    have hbb : BddBelow ((fun u => ⨆ ξ : ℝ, trigValue a n u ξ) '' {u : ℤ → ℝ | InKernelClass n cls u}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      exact (trigValue_nonneg a n v 0).trans (le_ciSup (hb v) 0)
    exact (csInf_le hbb (Set.mem_image_of_mem _ hu)).trans (ciSup_le hS)

/-- For every integer order `k ≥ 1`, `C_j(k, n)` is the constant `C_{k,n,j}` of the smoothing problem, the infimum over the
kernels of the operator norm of `f ↦ ∇^k (u * f)` on `ℓ²(ℤ)`. -/
theorem finiteConst_eq_smoothing (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (cls : KernelClass) :
    finiteConst k n cls = sInf {r : ℝ | ∃ u : ℤ → ℝ, InKernelClass n cls u ∧ r = smoothingRatio k n u} := by
  have key : ∀ u : ℤ → ℝ, (∀ r : ℤ, u (-r) = u r) → ∀ M : ℝ, 0 ≤ M →
      (smoothingRatio k n u ≤ M ↔ ∀ ξ : ℝ, trigValue k n u ξ ≤ M) := by
    intro u hs M hM
    have hle := SmoothProof.smoothingRatio_le_iff k hk n u hs hM
    have hval : ∀ ξ : ℝ, (4 : ℝ) ^ k * ((1 - Real.cos ξ) / 2) ^ k *
        ((SmoothProof.polyOfKernel n u).eval ((1 - Real.cos ξ) / 2)) ^ 2 = trigValue k n u ξ ^ 2 := by
      intro ξ
      rw [SmoothProof.polyOfKernel_eval_half_sub_cos]
      unfold trigValue fourierTransformR
      rw [Real.rpow_natCast, mul_pow, sq_abs, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← mul_pow]
      congr 2
      have := Real.cos_sq' (ξ / 2)
      have h2 : Real.cos ξ = 2 * Real.cos (ξ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
      rw [h2, this]; ring
    have hsm : smoothingRatio k n u = SmoothProof.smoothingRatio' k n u := rfl
    rw [hsm, hle]
    constructor
    · intro h ξ
      have := h ((1 - Real.cos ξ) / 2) ⟨by linarith [Real.cos_le_one ξ], by linarith [Real.neg_one_le_cos ξ]⟩
      rw [hval] at this
      exact (sq_le_sq₀ (trigValue_nonneg _ _ _ _) hM).mp this
    · intro h t ht
      have h1 : Real.cos (Real.arccos (1 - 2 * t)) = 1 - 2 * t :=
        Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])
      have h2 : t = (1 - Real.cos (Real.arccos (1 - 2 * t))) / 2 := by rw [h1]; ring
      rw [h2, hval]
      exact pow_le_pow_left₀ (trigValue_nonneg _ _ _ _) (h _) 2
  have hnn : ∀ u : ℤ → ℝ, 0 ≤ smoothingRatio k n u := by
    intro u
    refine Real.sSup_nonneg ?_
    rintro r ⟨f, _, rfl⟩
    exact div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply le_antisymm
  · refine le_csInf ⟨smoothingRatio k n (fun r => if r = 0 then 1 else 0), _, delta_mem n cls, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact csInf_le (finiteSet_bddBelow _ n cls) ⟨u, hu, (key u hu.class1.symm _ (hnn u)).mp le_rfl⟩
  · refine le_csInf (finiteSet_nonempty (Nat.cast_nonneg k) n cls) ?_
    rintro S ⟨u, hu, hS⟩
    have hbb : BddBelow {r : ℝ | ∃ u : ℤ → ℝ, InKernelClass n cls u ∧ r = smoothingRatio k n u} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      exact hnn v
    have hmem : smoothingRatio k n u ∈ {r : ℝ | ∃ u : ℤ → ℝ, InKernelClass n cls u ∧ r = smoothingRatio k n u} := ⟨u, hu, rfl⟩
    exact (csInf_le hbb hmem).trans ((key u hu.class1.symm S ((trigValue_nonneg _ n u 0).trans (hS 0))).mpr hS)

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.finiteConst_eq_sInf_sSup
#print axioms DiscreteSmoothing.Limit.finiteConst_eq_smoothing
