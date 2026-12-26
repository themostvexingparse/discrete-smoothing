import DiscreteSmoothing.Main

/-!
# The Definitions Mean What the Problem Says

The problem (Gaitán, Garzón and Madrid, arXiv:2604.25074, abstract and Section 1): given `k ≥ 1`, minimize

  `sup_{0 ≠ f ∈ ℓ²(ℤ)} ‖∇^k (u * f)‖ / ‖f‖`

over the symmetric `u : {-n, ..., n} → ℝ` with `∑ u(j) = 1`, or over those of them whose Fourier transform is
non-negative, and find the kernel that attains the least constant. There `∇g(k) = g(k + 1) - g(k)` and `∇^ℓ = ∇(∇^{ℓ-1})`.

`Main.lean` writes these notions out by hand. Here each of them is proven equal to the usual one, and the main
theorem is stated once more with Mathlib's own norm of `ℓ²(ℤ)`, for real and for complex sequences.
-/

open scoped BigOperators
open Polynomial Real

namespace DiscreteSmoothing

/-! ## 1. The difference operator -/

theorem fwdDiffPow_zero (g : ℤ → ℝ) : fwdDiffPow 0 g = g := rfl

/-- `∇^{k+1} = ∇(∇^k)`, the recursion of the paper. -/
theorem fwdDiffPow_succ (k : ℕ) (g : ℤ → ℝ) (j : ℤ) :
    fwdDiffPow (k + 1) g j = fwdDiffPow k g (j + 1) - fwdDiffPow k g j := by
  unfold fwdDiffPow
  rw [Function.iterate_succ_apply']
  rfl

/-! ## 2. The convolution is the full sum over `ℤ` -/

theorem conv_eq_tsum (n : ℕ) (u f : ℤ → ℝ) (hu : ∀ r : ℤ, n < r.natAbs → u r = 0) (j : ℤ) :
    conv n u f j = ∑' r : ℤ, u r * f (j - r) := by
  unfold conv
  refine (tsum_eq_sum fun r hr => ?_).symm
  have : n < r.natAbs := by
    rw [Finset.mem_Icc] at hr
    omega
  rw [hu r this, zero_mul]

/-- The normalization is the full sum over `ℤ` too. -/
theorem sum_one_iff_tsum (n : ℕ) (u : ℤ → ℝ) (hu : ∀ r : ℤ, n < r.natAbs → u r = 0) :
    ∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), u r = ∑' r : ℤ, u r := by
  refine (tsum_eq_sum fun r hr => ?_).symm
  refine hu r ?_
  rw [Finset.mem_Icc] at hr
  omega

/-! ## 3. The norms are Mathlib's norm of `ℓ²(ℤ)` -/

theorem norm_eq_l2Norm (f : l2Z) : ‖f‖ = l2Norm (fun j => f j) := by
  have h := lp.norm_eq_tsum_rpow (p := 2) (by norm_num) f
  rw [h, l2Norm, Real.sqrt_eq_rpow]
  norm_num

/-- `∇^k (u * f)` as an element of `ℓ²(ℤ)`. -/
noncomputable def smoothed (k n : ℕ) (cls : KernelClass) (u : ℤ → ℝ) (hu : InKernelClass n cls u) (f : l2Z) : l2Z :=
  ⟨fwdDiffPow k (conv n u (fun j => f j)), by
    refine memℓp_gen ?_
    have h := fwdDiffPow_conv_square_summable k n cls u hu f
    simpa using h⟩

theorem smoothed_apply (k n : ℕ) (cls : KernelClass) (u : ℤ → ℝ) (hu : InKernelClass n cls u) (f : l2Z) (j : ℤ) :
    smoothed k n cls u hu f j = fwdDiffPow k (conv n u (fun j => f j)) j := rfl

/-- The quantity of `Main.lean` is `sup ‖∇^k (u * f)‖ / ‖f‖` with both norms taken in `ℓ²(ℤ)`. -/
theorem smoothingRatio_eq_sSup_norm (k n : ℕ) (cls : KernelClass) (u : ℤ → ℝ) (hu : InKernelClass n cls u) :
    smoothingRatio k n u = sSup { r : ℝ | ∃ f : l2Z, f ≠ 0 ∧ r = ‖smoothed k n cls u hu f‖ / ‖f‖ } := by
  unfold smoothingRatio
  congr 1
  ext r
  refine exists_congr fun f => and_congr_right fun _ => ?_
  rw [norm_eq_l2Norm (smoothed k n cls u hu f)]
  rfl

/-- It is the best constant `c` in `‖∇^k (u * f)‖ ≤ c ‖f‖`. -/
theorem smoothingRatio_isLeast (k n : ℕ) (cls : KernelClass) (u : ℤ → ℝ) (hu : InKernelClass n cls u) :
    IsLeast { c : ℝ | ∀ f : l2Z, ‖smoothed k n cls u hu f‖ ≤ c * ‖f‖ } (smoothingRatio k n u) := by
  obtain ⟨hne, hbdd⟩ := smoothingRatio_set_nonempty_and_bddAbove k n cls u hu
  constructor
  · intro f
    by_cases hf : f = 0
    · subst hf
      have h0 : smoothed k n cls u hu 0 = 0 := by
        have hc : conv n u (fun j => (0 : l2Z) j) = 0 := by
          funext j
          simp [conv]
        ext j
        rw [smoothed_apply, hc]
        have : ∀ m : ℕ, fwdDiffPow m (0 : ℤ → ℝ) = 0 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            funext i
            rw [fwdDiffPow_succ, ih]
            simp
        rw [this k]
        simp
      rw [h0]
      simp
    · have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
      rw [← div_le_iff₀ hpos]
      refine le_csSup hbdd ⟨f, hf, ?_⟩
      rw [norm_eq_l2Norm (smoothed k n cls u hu f)]
      rfl
  · intro c hc
    refine csSup_le hne ?_
    rintro r ⟨f, hf, rfl⟩
    have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    rw [div_le_iff₀ hpos]
    have := hc f
    rw [norm_eq_l2Norm (smoothed k n cls u hu f)] at this
    exact this

/-! ## 4. The Fourier transform of a symmetric kernel is real -/

theorem fourierTransformC_conj (n : ℕ) (u : ℤ → ℝ) (hsymm : ∀ r : ℤ, u (-r) = u r) (ξ : ℝ) :
    (starRingEnd ℂ) (fourierTransformC n u ξ) = fourierTransformC n u ξ := by
  unfold fourierTransformC
  rw [map_sum]
  refine Finset.sum_nbij' (fun r => -r) (fun r => -r) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    omega
  · intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    omega
  · intro r _
    simp
  · intro r _
    simp
  · intro r _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hsymm r]
    congr 2
    simp

theorem fourierTransformC_im (n : ℕ) (u : ℤ → ℝ) (hsymm : ∀ r : ℤ, u (-r) = u r) (ξ : ℝ) :
    (fourierTransformC n u ξ).im = 0 :=
  Complex.conj_eq_iff_im.mp (fourierTransformC_conj n u hsymm ξ)

/-- So the second class consists of the kernels of the first one with `û(ξ) ≥ 0`, as complex numbers. -/
theorem class2_iff (n : ℕ) (u : ℤ → ℝ) :
    IsClass2Kernel n u ↔ IsClass1Kernel n u ∧
      ∀ ξ : ℝ, ∃ y : ℝ, 0 ≤ y ∧ ∑' r : ℤ, (u r : ℂ) * Complex.exp (-Complex.I * r * ξ) = y := by
  have hts : ∀ (_ : IsClass1Kernel n u) (ξ : ℝ),
      ∑' r : ℤ, (u r : ℂ) * Complex.exp (-Complex.I * r * ξ) = fourierTransformC n u ξ := by
    intro h ξ
    unfold fourierTransformC
    refine tsum_eq_sum fun r hr => ?_
    have : n < r.natAbs := by
      rw [Finset.mem_Icc] at hr
      omega
    rw [h.supp r this]
    simp
  constructor
  · intro h
    refine ⟨h.toIsClass1Kernel, fun ξ => ⟨(fourierTransformC n u ξ).re, h.fourier_nonneg ξ, ?_⟩⟩
    rw [hts h.toIsClass1Kernel ξ]
    exact Complex.ext rfl (fourierTransformC_im n u h.symm ξ)
  · rintro ⟨h1, h2⟩
    refine { toIsClass1Kernel := h1, fourier_nonneg := fun ξ => ?_ }
    obtain ⟨y, hy, he⟩ := h2 ξ
    rw [hts h1 ξ] at he
    rw [he]
    simpa using hy

/-! ## 5. Real or complex sequences: the same constant -/

/-- `ℓ²(ℤ)` with complex values. -/
noncomputable abbrev l2ZC := lp (fun _ : ℤ => ℂ) 2

/-- `∇` and `u *` for complex sequences. -/
noncomputable def fwdDiffC (g : ℤ → ℂ) : ℤ → ℂ := fun j => g (j + 1) - g j
noncomputable def convC (n : ℕ) (u : ℤ → ℝ) (f : ℤ → ℂ) : ℤ → ℂ :=
  fun j => ∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (u r : ℂ) * f (j - r)

theorem convC_re (n : ℕ) (u : ℤ → ℝ) (f : ℤ → ℂ) (j : ℤ) : (convC n u f j).re = conv n u (fun i => (f i).re) j := by
  simp [convC, conv]

theorem convC_im (n : ℕ) (u : ℤ → ℝ) (f : ℤ → ℂ) (j : ℤ) : (convC n u f j).im = conv n u (fun i => (f i).im) j := by
  simp [convC, conv]

theorem fwdDiffC_iterate_re (k : ℕ) (g : ℤ → ℂ) (j : ℤ) : (fwdDiffC^[k] g j).re = fwdDiffPow k (fun i => (g i).re) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', fwdDiffPow_succ, ← ih, ← ih]; simp [fwdDiffC]

theorem fwdDiffC_iterate_im (k : ℕ) (g : ℤ → ℂ) (j : ℤ) : (fwdDiffC^[k] g j).im = fwdDiffPow k (fun i => (g i).im) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', fwdDiffPow_succ, ← ih, ← ih]; simp [fwdDiffC]

theorem summable_sq_norm (f : l2ZC) : Summable fun j : ℤ => ‖f j‖ ^ 2 := by
  have h := (lp.memℓp f).summable (by norm_num)
  simpa using h

theorem norm_sq_eq_tsum (f : l2ZC) : ‖f‖ ^ 2 = ∑' j : ℤ, ‖f j‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa using h

theorem normR_sq_eq_tsum (f : l2Z) : ‖f‖ ^ 2 = ∑' j : ℤ, (f j) ^ 2 := by
  rw [norm_eq_l2Norm, l2Norm, Real.sq_sqrt (tsum_nonneg fun j => sq_nonneg _)]

/-- Real and imaginary part of a complex sequence of `ℓ²(ℤ)`. -/
noncomputable def rePart (f : l2ZC) : l2Z := ⟨fun j => (f j).re, by
  refine memℓp_gen ?_
  have h := summable_sq_norm f
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h
  have := Complex.abs_re_le_norm (f j)
  simpa using pow_le_pow_left₀ (abs_nonneg _) this 2⟩

noncomputable def imPart (f : l2ZC) : l2Z := ⟨fun j => (f j).im, by
  refine memℓp_gen ?_
  have h := summable_sq_norm f
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h
  have := Complex.abs_im_le_norm (f j)
  simpa using pow_le_pow_left₀ (abs_nonneg _) this 2⟩

theorem summable_sq (f : l2Z) : Summable fun j : ℤ => (f j) ^ 2 := by
  have h := (lp.memℓp f).summable (by norm_num)
  simpa using h

theorem norm_sq_parts (f : l2ZC) : ‖f‖ ^ 2 = ‖rePart f‖ ^ 2 + ‖imPart f‖ ^ 2 := by
  rw [norm_sq_eq_tsum, normR_sq_eq_tsum, normR_sq_eq_tsum, ← (summable_sq (rePart f)).tsum_add (summable_sq (imPart f))]
  refine tsum_congr fun j => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change _ = (f j).re ^ 2 + (f j).im ^ 2
  ring

/-- `‖∇^k (u * f)‖ ≤ c ‖f‖` holds for all complex `f` in `ℓ²(ℤ)` exactly if it holds for all real ones. The left side
is written as a sum of squares, which is finite. -/
theorem complex_iff_real (k n : ℕ) (cls : KernelClass) (u : ℤ → ℝ) (hu : InKernelClass n cls u) (c : ℝ) (hc : 0 ≤ c) :
    (∀ f : l2ZC, Summable (fun j : ℤ => ‖fwdDiffC^[k] (convC n u (fun i => f i)) j‖ ^ 2) ∧
        Real.sqrt (∑' j : ℤ, ‖fwdDiffC^[k] (convC n u (fun i => f i)) j‖ ^ 2) ≤ c * ‖f‖) ↔
      ∀ f : l2Z, ‖smoothed k n cls u hu f‖ ≤ c * ‖f‖ := by
  have hpt : ∀ (f : l2ZC) (j : ℤ), ‖fwdDiffC^[k] (convC n u (fun i => f i)) j‖ ^ 2 =
      (smoothed k n cls u hu (rePart f) j) ^ 2 + (smoothed k n cls u hu (imPart f) j) ^ 2 := by
    intro f j
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, fwdDiffC_iterate_re, fwdDiffC_iterate_im, smoothed_apply, smoothed_apply]
    simp only [convC_re, convC_im]
    change _ = (fwdDiffPow k (conv n u fun i => (f i).re) j) ^ 2 + (fwdDiffPow k (conv n u fun i => (f i).im) j) ^ 2
    ring
  constructor
  · intro h f
    let F : l2ZC := ⟨fun j => (f j : ℂ), by
      refine memℓp_gen ?_
      simpa using summable_sq f⟩
    have hre : rePart F = f := by ext j; rfl
    have him : imPart F = 0 := by ext j; rfl
    have h0 : smoothed k n cls u hu 0 = 0 := by
      have := (smoothingRatio_isLeast k n cls u hu).1 0
      rw [norm_zero, mul_zero] at this
      exact norm_le_zero_iff.mp this
    have hF : ‖F‖ = ‖f‖ := by
      have := norm_sq_parts F
      rw [hre, him, norm_zero] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)
    have h1 := (h F).2
    rw [hF] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [norm_eq_l2Norm, l2Norm]
    congr 1
    refine tsum_congr fun j => ?_
    rw [hpt F j, hre, him, h0]
    simp
  · intro h f
    have hs := (summable_sq (smoothed k n cls u hu (rePart f))).add (summable_sq (smoothed k n cls u hu (imPart f)))
    refine ⟨hs.congr fun j => (hpt f j).symm, ?_⟩
    rw [tsum_congr (hpt f), (summable_sq _).tsum_add (summable_sq _), ← normR_sq_eq_tsum, ← normR_sq_eq_tsum]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (h (rePart f)) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h (imPart f)) 2
    calc _ ≤ (c * ‖rePart f‖) ^ 2 + (c * ‖imPart f‖) ^ 2 := add_le_add h1 h2
      _ = (c * ‖f‖) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, norm_sq_parts f]; ring

/-! ## 6. The answer to the problem, in its own words -/

/-- For every order `k ≥ 1`, width `n ≥ 0` and both classes there is a polynomial `Q`, the only one with the equations
and the rule, such that with `C = optimalConstant k n cls Q`:
1. whatever kernel `u` of the class is taken, a constant `c` with `‖∇^k (u * f)‖ ≤ c ‖f‖` for all `f ∈ ℓ²(ℤ)` is at least `C`;
2. exactly one kernel of the class has this inequality with `c = C`: the one that belongs to `optimalPoly n cls Q`. -/
theorem answer (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (cls : KernelClass) :
    ∃ Q : ℝ[X], (SolvesRecipe k n cls Q ∧ HasAllRootsInOpenUnitInterval (paramM n cls) Q) ∧
      (∀ Q' : ℝ[X], SolvesRecipe k n cls Q' ∧ HasAllRootsInOpenUnitInterval (paramM n cls) Q' → Q' = Q) ∧
      (∀ (u : ℤ → ℝ) (hu : InKernelClass n cls u) (c : ℝ),
        (∀ f : l2Z, ‖smoothed k n cls u hu f‖ ≤ c * ‖f‖) → optimalConstant k n cls Q ≤ c) ∧
      (∀ (u : ℤ → ℝ) (hu : InKernelClass n cls u),
        (∀ f : l2Z, ‖smoothed k n cls u hu f‖ ≤ optimalConstant k n cls Q * ‖f‖) ↔
          u = kernelFromPoly n (optimalPoly n cls Q)) ∧
      InKernelClass n cls (kernelFromPoly n (optimalPoly n cls Q)) := by
  obtain ⟨⟨Q, hQ, huniq⟩, hall⟩ := main_smoothing_theorem k hk n cls
  obtain ⟨_, _, hin, hlb, heq⟩ := hall Q hQ.1 hQ.2
  refine ⟨Q, hQ, huniq, ?_, ?_, hin⟩
  · intro u hu c hc
    exact (hlb u hu).trans ((smoothingRatio_isLeast k n cls u hu).2 hc)
  · intro u hu
    constructor
    · intro h
      exact (heq u hu).mp (le_antisymm ((smoothingRatio_isLeast k n cls u hu).2 h) (hlb u hu))
    · intro h
      have := (smoothingRatio_isLeast k n cls u hu).1
      rwa [(heq u hu).mpr h] at this

/-! ## 7. What else the paper says about `R` and about the recurrence -/

private lemma paramE_or (n : ℕ) (cls : KernelClass) : paramE n cls = 0 ∨ paramE n cls = 1 := by
  cases cls with
  | class1 => exact Or.inl rfl
  | class2 => exact Nat.mod_two_eq_zero_or_one n

private lemma paramH_pos (cls : KernelClass) : 1 ≤ paramH cls := by cases cls <;> decide

/-- Euclidean division, and `D_Q` divides `R_Q'` exactly, with the quotient `S_Q`, for every monic `Q` of degree `m`. -/
theorem division (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (cls : KernelClass) (Q : ℝ[X]) (hmon : Q.Monic)
    (hdeg : Q.natDegree = paramM n cls) :
    F_poly k n cls Q = D_poly k n cls Q ^ 2 * H_poly k n cls Q + R_poly k n cls Q ∧
      (R_poly k n cls Q).degree < (D_poly k n cls Q ^ 2).degree ∧
      derivative (R_poly k n cls Q) = D_poly k n cls Q * S_poly k n cls Q := by
  have h := SmoothProof.deriv_Rpoly_factor (k := k) (e := paramE n cls) (h := paramH cls) hk (paramE_or n cls)
    (paramH_pos cls) hmon hdeg
  have hD : D_poly k n cls Q ≠ 0 :=
    SmoothProof.Dpoly_ne_zero (k := k) (e := paramE n cls) (h := paramH cls) hk (paramE_or n cls) hmon hdeg
  exact ⟨h.1.symm, Polynomial.degree_mod_lt _ (pow_ne_zero 2 hD), h.2.2⟩

/-- The equations say that `R_Q` is a constant (the level `L`). -/
theorem remainder_constant (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (cls : KernelClass) (hm : 1 ≤ paramM n cls) (Q : ℝ[X])
    (h : SolvesRecipe k n cls Q) : R_poly k n cls Q = C (levelL k n cls Q) := by
  obtain ⟨hmon, hdeg, hz | ⟨hS, _⟩⟩ := h
  · omega
  have h0 := (SmoothProof.Spoly_eq_zero_iff_coeffs (k := k) (e := paramE n cls) (h := paramH cls) hk hm (paramE_or n cls)
    (paramH_pos cls) hmon hdeg).mpr hS
  have h1 := (SmoothProof.Spoly_eq_zero_iff_Rpoly_const (k := k) (e := paramE n cls) (h := paramH cls) hk (paramE_or n cls)
    (paramH_pos cls) hmon hdeg).mp h0
  have h2 : levelL k n cls Q = (R_poly k n cls Q).eval 0 := by
    unfold levelL
    rw [ite_eq_right (by omega)]
  rw [h2]
  exact h1

/-- A polynomial of degree at most `n` with value 1 at 0 gives a kernel of the first class. -/
theorem inKernelClass_kernelFromPoly' (n : ℕ) (P : ℝ[X]) (hdeg : P.natDegree ≤ n) (h0 : P.eval 0 = 1) :
    IsClass1Kernel n (kernelFromPoly n P) where
  supp := SmoothProof.kernelFromPolyAux_supp n P
  symm := SmoothProof.kernelFromPolyAux_symm n P
  sum_one := by
    have h := SmoothProof.sum_symm_eq_polyOfKernel_eval_zero n _ (SmoothProof.kernelFromPolyAux_symm n P)
    rw [SmoothProof.polyOfKernel_kernelFromPolyAux n P hdeg, h0] at h
    exact h

/-- A monic polynomial from the rule: degree `n`, and not zero at 0. -/
theorem of_roots (n : ℕ) (P : ℝ[X]) (h : HasAllRootsInOpenUnitInterval n P) : P.Monic ∧ P.natDegree = n ∧ P.eval 0 ≠ 0 := by
  obtain ⟨r, _, hr, rfl⟩ := h
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i), ?_, ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [(hr i).1.ne']

/-- Two monic polynomials that both describe the best constant and the only best kernel are the same, and so are the constants. -/
theorem same_description (k n : ℕ) (Q V : ℝ[X]) (cQ cV : ℝ)
    (hQ : Q.Monic ∧ Q.natDegree = n ∧ Q.eval 0 ≠ 0) (hV : V.Monic ∧ V.natDegree = n ∧ V.eval 0 ≠ 0)
    (hlb : ∀ u : ℤ → ℝ, IsClass1Kernel n u → cQ ≤ smoothingRatio k n u)
    (heq : ∀ u : ℤ → ℝ, IsClass1Kernel n u → (smoothingRatio k n u = cQ ↔ u = kernelFromPoly n (C (Q.eval 0)⁻¹ * Q)))
    (hlb' : ∀ u : ℤ → ℝ, IsClass1Kernel n u → cV ≤ smoothingRatio k n u)
    (heq' : ∀ u : ℤ → ℝ, IsClass1Kernel n u → (smoothingRatio k n u = cV ↔ u = kernelFromPoly n (C (V.eval 0)⁻¹ * V))) :
    Q = V ∧ cQ = cV := by
  have hdQ : (C (Q.eval 0)⁻¹ * Q).natDegree ≤ n := (natDegree_C_mul_le _ _).trans (le_of_eq hQ.2.1)
  have hdV : (C (V.eval 0)⁻¹ * V).natDegree ≤ n := (natDegree_C_mul_le _ _).trans (le_of_eq hV.2.1)
  have hinQ := inKernelClass_kernelFromPoly' n _ hdQ (by simp [hQ.2.2])
  have hinV := inKernelClass_kernelFromPoly' n _ hdV (by simp [hV.2.2])
  have h1 := (heq _ hinQ).mpr rfl
  have h2 := (heq' _ hinV).mpr rfl
  have hc : cQ = cV := le_antisymm ((hlb _ hinV).trans_eq h2) ((hlb' _ hinQ).trans_eq h1)
  refine ⟨?_, hc⟩
  have hker := (heq' _ hinQ).mp (h1.trans hc)
  have h := congrArg (SmoothProof.polyOfKernel n) hker
  have e1 : SmoothProof.polyOfKernel n (kernelFromPoly n (C (Q.eval 0)⁻¹ * Q)) = C (Q.eval 0)⁻¹ * Q :=
    SmoothProof.polyOfKernel_kernelFromPolyAux n _ hdQ
  have e2 : SmoothProof.polyOfKernel n (kernelFromPoly n (C (V.eval 0)⁻¹ * V)) = C (V.eval 0)⁻¹ * V :=
    SmoothProof.polyOfKernel_kernelFromPolyAux n _ hdV
  rw [e1, e2] at h
  exact SmoothProof.root_recovery_monic (m := n) (e := 0) (h2 := 1) (Or.inl rfl) hQ.1 hV.1 hQ.2.1 hV.2.1 hQ.2.2 hV.2.2
    (by simpa using h)

/-- The polynomial of the recurrence is the polynomial of the main theorem, and both constants agree. -/
theorem recurrence_polynomial (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) (v : Fin (k - 1) → ℝ)
    (hv : ∀ r ∈ Finset.Icc (n + 1) (n + k - 1), recT k n v r = 0)
    (hroots : HasAllRootsInOpenUnitInterval n (Q_from_v k n v)) :
    ∃ Q : ℝ[X], SolvesRecipe k n .class1 Q ∧ HasAllRootsInOpenUnitInterval n Q ∧ Q = Q_from_v k n v ∧
      optimalConstant k n .class1 Q = (2 : ℝ) ^ k * (k : ℝ) / ((2 * n + k : ℕ) : ℝ) * Real.sqrt (-(vExtend k v k)) := by
  obtain ⟨⟨Q, hQ, _⟩, hall⟩ := main_smoothing_theorem k hk n .class1
  obtain ⟨_, _, _, hlb, heq⟩ := hall Q hQ.1 hQ.2
  obtain ⟨_, hlb', heq'⟩ := (class1_recurrence_theorem k hk n hn).2 v hv hroots
  have hPQ : optimalPoly n .class1 Q = C (Q.eval 0)⁻¹ * Q := by simp [optimalPoly, paramE, paramH]
  rw [hPQ] at heq
  have h := same_description k n Q _ _ _ (of_roots n Q hQ.2) (of_roots n _ hroots) hlb heq hlb' heq'
  exact ⟨Q, hQ.1, hQ.2, h.1, h.2⟩

end DiscreteSmoothing

#print axioms DiscreteSmoothing.answer
#print axioms DiscreteSmoothing.complex_iff_real
#print axioms DiscreteSmoothing.class2_iff
#print axioms DiscreteSmoothing.conv_eq_tsum
#print axioms DiscreteSmoothing.smoothingRatio_eq_sSup_norm
#print axioms DiscreteSmoothing.division
#print axioms DiscreteSmoothing.remainder_constant
#print axioms DiscreteSmoothing.recurrence_polynomial
