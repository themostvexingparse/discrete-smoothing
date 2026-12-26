import PaperA.Defs

/-!
# Lower bounds, finiteness and positivity (Theorem 3.2, part (1) and the first sentence)

From a kernel `u` of radius `n` with transform `p`, the function `g(z) = p(z/N) (sin(z/2N)/(z/2N))^q`, `N = n + q/2`,
lies in the limit class and `|x|^a |g(x)| ≤ N^a sup |2 sin(ξ/2)|^a |p(ξ)|` for `0 < a ≤ q`.
-/

open Complex Filter Topology

namespace DiscreteSmoothing.Limit

/-- The transform `p` as an entire function. -/
noncomputable def transEntire (n : ℕ) (u : ℤ → ℝ) (z : ℂ) : ℂ :=
  (u 0 : ℂ) + ∑ r ∈ Finset.Icc 1 n, (2 * u (r : ℤ) : ℂ) * Complex.cos (r * z)

lemma transEntire_ofReal (n : ℕ) (u : ℤ → ℝ) (ξ : ℝ) :
    transEntire n u (ξ : ℂ) = ((fourierTransformR n u ξ : ℝ) : ℂ) := by
  unfold transEntire fourierTransformR
  push_cast
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

lemma transEntire_neg (n : ℕ) (u : ℤ → ℝ) (z : ℂ) : transEntire n u (-z) = transEntire n u z := by
  unfold transEntire
  simp

lemma cos_type (c : ℝ) : ExpTypeLE |c| (fun z => Complex.cos (c * z)) := by
  have h := ((cexp_type c).add ((cexp_type (-c)).mono (le_of_eq (abs_neg c)))).const_mul (1 / 2)
  refine ⟨by fun_prop, fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := h.growth ε hε
  refine ⟨C, fun z => ?_⟩
  have : Complex.cos (c * z) = 1 / 2 * (cexp (I * c * z) + cexp (I * ((-c : ℝ) : ℂ) * z)) := by
    rw [Complex.cos]; push_cast
    rw [show (c * z * I : ℂ) = I * c * z by ring, show (-(c * z) * I : ℂ) = I * -c * z by ring]; ring
  rw [this]; exact hC z

lemma transEntire_type (n : ℕ) (u : ℤ → ℝ) : ExpTypeLE n (transEntire n u) := by
  refine ((ExpTypeLE.const _).mono (Nat.cast_nonneg n)).add (ExpTypeLE.sum _ _ (Nat.cast_nonneg n) fun r hr => ?_)
  have h1 := (cos_type (r : ℝ)).const_mul (2 * u (r : ℤ) : ℂ)
  have h2 : |(r : ℝ)| ≤ n := by
    rw [abs_of_nonneg (Nat.cast_nonneg r)]; exact_mod_cast (Finset.mem_Icc.mp hr).2
  simpa using h1.mono h2

/-- The construction behind part (1) of Theorem 3.2. -/
lemma lower_construction {n q : ℕ} {cls : KernelClass} {u : ℤ → ℝ} {a S : ℝ} (hu : InKernelClass n cls u) (hq : 1 ≤ q)
    (hcls : cls = .class1 ∨ Even q) (ha : 0 < a) (haq : a ≤ q) (hS : ∀ ξ : ℝ, trigValue a n u ξ ≤ S) :
    ∃ g : ℂ → ℂ, InLimitClass cls g ∧ ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ ((n : ℝ) + q / 2) ^ a * S := by
  set N : ℝ := (n : ℝ) + q / 2 with hN
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN0 : 0 < N := by rw [hN]; linarith
  set g : ℂ → ℂ := fun z => transEntire n u ((N⁻¹ : ℝ) * z) * sincC (((2 * N)⁻¹ : ℝ) * z) ^ q with hg
  have hval : ∀ x : ℝ, g x = ((fourierTransformR n u (N⁻¹ * x) * Real.sinc ((2 * N)⁻¹ * x) ^ q : ℝ) : ℂ) := by
    intro x
    simp only [hg]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, transEntire_ofReal, sincC_ofReal]
    push_cast; rfl
  have h1 : LimitClass1 g := by
    refine ⟨?_, fun z => ?_, fun x => ?_, ?_⟩
    · have t1 := (transEntire_type n u).comp_mul (c := N⁻¹) (by positivity)
      have t2 := (sincC_type.comp_mul (c := (2 * N)⁻¹) (by positivity)).pow q
      refine (t1.mul t2).mono (le_of_eq ?_)
      field_simp
      rw [hN]; ring
    · simp only [hg, mul_neg, transEntire_neg, sincC_neg]
    · rw [hval]; exact Complex.ofReal_im _
    · have := hval 0
      simp only [Complex.ofReal_zero, mul_zero, Real.sinc_zero, one_pow, mul_one, transform_zero hu, Complex.ofReal_one] at this
      exact this
  refine ⟨g, ?_, fun x => ?_⟩
  · cases cls with
    | class1 => exact h1
    | class2 =>
      refine ⟨h1, fun x => ?_⟩
      have he : Even q := by simpa using hcls
      rw [hval, Complex.ofReal_re]
      exact mul_nonneg (transform_nonneg hu _) (he.pow_nonneg _)
  · rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
    set s := |Real.sinc ((2 * N)⁻¹ * x)| with hs
    have hs0 : 0 ≤ s := abs_nonneg _
    have hs1 : s ≤ 1 := Real.abs_sinc_le_one _
    have h2 : s ^ q ≤ s ^ a := by
      rw [← Real.rpow_natCast]
      rcases hs0.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow ha.ne', Real.zero_rpow (by linarith)]
      · exact Real.rpow_le_rpow_of_exponent_ge h0 hs1 haq
    have h3 : |x| * s = N * |2 * Real.sin (N⁻¹ * x / 2)| := by
      have e := norm_sincC_mul ((2 * N)⁻¹ * x)
      rw [sincC_ofReal, Complex.norm_real, Real.norm_eq_abs, ← hs, abs_mul, abs_of_pos (by positivity : 0 < (2 * N)⁻¹)] at e
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), show N⁻¹ * x / 2 = (2 * N)⁻¹ * x by field_simp, ← e]
      field_simp
    calc |x| ^ a * (|fourierTransformR n u (N⁻¹ * x)| * s ^ q)
        ≤ |x| ^ a * (|fourierTransformR n u (N⁻¹ * x)| * s ^ a) := by gcongr
      _ = (|x| * s) ^ a * |fourierTransformR n u (N⁻¹ * x)| := by
          rw [Real.mul_rpow (abs_nonneg x) hs0]; ring
      _ = N ^ a * trigValue a n u (N⁻¹ * x) := by
          rw [h3, Real.mul_rpow hN0.le (abs_nonneg _)]; unfold trigValue; ring
      _ ≤ N ^ a * S := by
          have := hS (N⁻¹ * x)
          gcongr

lemma limit_le_finite {n q : ℕ} {cls : KernelClass} {a : ℝ} (hq : 1 ≤ q) (hcls : cls = .class1 ∨ Even q) (ha : 0 < a)
    (haq : a ≤ q) : limitConst a cls ≤ ((n : ℝ) + q / 2) ^ a * finiteConst a n cls := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN0 : 0 < ((n : ℝ) + q / 2) ^ a := by positivity
  rw [← div_le_iff₀' hN0]
  refine le_csInf (finiteSet_nonempty ha.le n cls) ?_
  rintro S ⟨u, hu, hS⟩
  rw [div_le_iff₀' hN0]
  exact csInf_le (limitSet_bddBelow a cls) (lower_construction hu hq hcls ha haq hS)

/-- **Theorem 3.2, part (1), integer order, first class:** `E₁(k) ≤ (n + k/2)^k C₁(k, n)` for every `n ≥ 0`. -/
theorem theoremA_part1_integer (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    limitConst k .class1 ≤ ((n : ℝ) + k / 2) ^ (k : ℝ) * finiteConst k n .class1 :=
  limit_le_finite hk (Or.inl rfl) (by exact_mod_cast hk) le_rfl

/-- **Theorem 3.2, part (1), every real order and both classes:** `E_j(a) ≤ (n + r)^a C_j(a, n)` with `r = ⌈a/2⌉`. -/
theorem theoremA_part1 {a : ℝ} (ha : 0 < a) (n : ℕ) (cls : KernelClass) :
    limitConst a cls ≤ ((n : ℝ) + ⌈a / 2⌉₊) ^ a * finiteConst a n cls := by
  have h1 : 1 ≤ ⌈a / 2⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have h2 := limit_le_finite (n := n) (q := 2 * ⌈a / 2⌉₊) (cls := cls) (a := a) (by omega) (Or.inr (even_two_mul _)) ha
    (by push_cast; linarith [Nat.le_ceil (a / 2)])
  have h3 : ((2 * ⌈a / 2⌉₊ : ℕ) : ℝ) / 2 = ⌈a / 2⌉₊ := by push_cast; ring
  rwa [h3] at h2

lemma limitSet_nonempty {a : ℝ} (ha : 0 < a) (cls : KernelClass) :
    {S : ℝ | ∃ g : ℂ → ℂ, InLimitClass cls g ∧ ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ S}.Nonempty := by
  obtain ⟨S, u, hu, hS⟩ := finiteSet_nonempty ha.le 0 cls
  have h1 : 1 ≤ ⌈a / 2⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  exact ⟨_, lower_construction (q := 2 * ⌈a / 2⌉₊) hu (by omega) (Or.inr (even_two_mul _)) ha
    (by push_cast; linarith [Nat.le_ceil (a / 2)]) hS⟩

/-- A function of the limit class with finite weighted supremum is bounded on the real line. -/
lemma bounded_of_weighted {g : ℂ → ℂ} (hg : LimitClass1 g) {a S : ℝ} (ha : 0 < a) (hS : ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ S) :
    ∃ M : ℝ, ∀ x : ℝ, ‖g x‖ ≤ M := by
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.type.diff.continuous.continuousOn
  refine ⟨max D S, fun x => ?_⟩
  rcases le_total |x| 1 with h | h
  · exact (hD x (by simpa using h)).trans (le_max_left _ _)
  · refine le_trans ?_ ((hS x).trans (le_max_right _ _))
    have := Real.one_le_rpow h ha.le
    nlinarith [norm_nonneg (g x)]

/-- A lower bound for the weighted supremum, uniform over the class. -/
lemma weighted_lower {g : ℂ → ℂ} (hg : LimitClass1 g) {a S : ℝ} (ha : 0 < a) (hS : ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ S) :
    (1 / (8 * Real.exp 1)) ^ a / 2 ≤ S := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := 1 / (8 * Real.exp 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hfar : ∀ x : ℝ, δ ≤ |x| → ‖g x‖ ≤ 1 / 2 := by
    intro x hx
    have h1 : δ ^ a ≤ |x| ^ a := Real.rpow_le_rpow hδ0.le hx ha.le
    have h2 : 0 < δ ^ a := by positivity
    by_contra h3
    push Not at h3
    have := hS x
    nlinarith
  obtain ⟨M₀, hM₀⟩ := bounded_of_weighted hg ha hS
  have hbdd : BddAbove (Set.range fun x : ℝ => ‖g x‖) := ⟨M₀, by rintro _ ⟨x, rfl⟩; exact hM₀ x⟩
  set M : ℝ := ⨆ x : ℝ, ‖g x‖ with hM
  have hMle : ∀ x : ℝ, ‖g x‖ ≤ M := fun x => le_ciSup hbdd x
  have hM1 : 1 ≤ M := by have := hMle 0; simpa [hg.one] using this
  have hder := fun x : ℝ => hg.type.norm_deriv_le zero_le_one hMle x
  have hnear : ∀ x : ℝ, |x| ≤ δ → ‖g x‖ ≤ 1 / 2 + M / 4 := by
    intro x hx
    have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ => g t) (deriv g y) y := fun y =>
      (hg.type.diff y).hasDerivAt.comp_ofReal
    have h1 := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => g t) (f' := fun t : ℝ => deriv g t) (C := M * Real.exp 1)
      (fun y _ => (hd y).hasDerivWithinAt) (fun y _ => hder y) (Set.mem_univ δ) (Set.mem_univ x)
    have h2 : ‖x - δ‖ ≤ 2 * δ := by
      rw [Real.norm_eq_abs]
      have := abs_le.mp hx
      rw [abs_le]; constructor <;> linarith
    have h3 : M * Real.exp 1 * ‖x - δ‖ ≤ M / 4 := by
      calc M * Real.exp 1 * ‖x - δ‖ ≤ M * Real.exp 1 * (2 * δ) := by gcongr
        _ = M / 4 := by rw [hδ]; field_simp; norm_num
    have h4 : ‖g x‖ ≤ ‖g x - g δ‖ + ‖g δ‖ := by simpa using norm_add_le (g x - g δ) (g δ)
    have h5 := hfar δ (le_abs_self δ)
    linarith
  have : M ≤ 1 / 2 + M / 4 := by
    refine ciSup_le fun x => ?_
    rcases le_total |x| δ with h | h
    · exact hnear x h
    · linarith [hfar x h]
  linarith

/-- **Theorem 3.2, first sentence:** `0 < E_j(a)`. Finiteness is `limitSet_nonempty`: some function of the class has a finite
weighted supremum, so the infimum is a real number that is attained as a limit of admissible bounds. -/
theorem limitConst_pos {a : ℝ} (ha : 0 < a) (cls : KernelClass) : 0 < limitConst a cls := by
  refine lt_of_lt_of_le (by positivity : 0 < (1 / (8 * Real.exp 1)) ^ a / 2) (le_csInf (limitSet_nonempty ha cls) ?_)
  rintro S ⟨g, hg, hS⟩
  exact weighted_lower hg.class1 ha hS

/-- `E_j(a)` is literally `inf_g sup_x |x|^a |g(x)|`, computed in `[0, ∞]`; in particular this infimum is finite. -/
theorem limitConst_eq_iInf_iSup {a : ℝ} (ha : 0 < a) (cls : KernelClass) :
    ENNReal.ofReal (limitConst a cls) =
      ⨅ (g : ℂ → ℂ) (_ : InLimitClass cls g), ⨆ x : ℝ, ENNReal.ofReal (|x| ^ a * ‖g x‖) := by
  apply le_antisymm
  · refine le_iInf₂ fun g hg => ?_
    rcases eq_or_ne (⨆ x : ℝ, ENNReal.ofReal (|x| ^ a * ‖g x‖)) ⊤ with h | h
    · rw [h]; exact le_top
    · rw [← ENNReal.ofReal_toReal h]
      refine ENNReal.ofReal_le_ofReal (csInf_le (limitSet_bddBelow a cls) ⟨g, hg, fun x => ?_⟩)
      rw [← ENNReal.ofReal_le_iff_le_toReal h]
      exact le_iSup (fun x : ℝ => ENNReal.ofReal (|x| ^ a * ‖g x‖)) x
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨S, ⟨g, hg, hS⟩, hlt⟩ := exists_lt_of_csInf_lt (limitSet_nonempty ha cls)
      (show sInf _ < limitConst a cls + ε from lt_add_of_pos_right _ (by exact_mod_cast hε))
    refine (iInf₂_le g hg).trans ((iSup_le fun x => ENNReal.ofReal_le_ofReal ((hS x).trans hlt.le)).trans ?_)
    rw [ENNReal.ofReal_add (limitConst_nonneg a cls) (by positivity), ENNReal.ofReal_coe_nnreal]

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.theoremA_part1_integer
#print axioms DiscreteSmoothing.Limit.theoremA_part1
#print axioms DiscreteSmoothing.Limit.limitConst_pos
#print axioms DiscreteSmoothing.Limit.limitConst_eq_iInf_iSup
