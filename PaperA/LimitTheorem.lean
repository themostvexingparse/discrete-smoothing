import PaperA.Upper

/-!
# The limit theorem (Theorem 3.2)

`n^a C_j(a, n) → E_j(a)` for every real `a > 0` and both classes. The upper estimate periodizes
`g_δ(z) = g((1 - δ) z) (sin(δz/2)/(δz/2))²` at the scale `n + 1`.
-/

open Complex Filter Topology MeasureTheory

namespace DiscreteSmoothing.Limit

/-- The smoothed function `g_δ`. -/
noncomputable def smoothed (δ : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := g ((1 - δ : ℝ) * z) * sincC ((δ / 2 : ℝ) * z) ^ 2

lemma smoothed_mem {cls : KernelClass} {g : ℂ → ℂ} (hg : InLimitClass cls g) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    InLimitClass cls (smoothed δ g) := by
  have hc := hg.class1
  have hval : ∀ x : ℝ, smoothed δ g x = g (((1 - δ) * x : ℝ) : ℂ) * ((Real.sinc (δ / 2 * x) ^ 2 : ℝ) : ℂ) := by
    intro x
    unfold smoothed
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, sincC_ofReal, ← Complex.ofReal_pow]
  have hl : LimitClass1 (smoothed δ g) := by
    refine ⟨?_, fun z => ?_, fun x => ?_, ?_⟩
    · have t1 := hc.type.comp_mul (c := 1 - δ) (by linarith)
      have t2 := (sincC_type.comp_mul (c := δ / 2) (by linarith)).pow 2
      exact (t1.mul t2).mono (by push_cast; linarith)
    · simp only [smoothed, mul_neg, hc.even, sincC_neg]
    · rw [hval, Complex.im_mul_ofReal, hc.real, zero_mul]
    · simp [smoothed, hc.one, sincC_zero]
  cases cls with
  | class1 => exact hl
  | class2 =>
    refine ⟨hl, fun x => ?_⟩
    rw [hval, Complex.re_mul_ofReal]
    exact mul_nonneg (hg.2 _) (sq_nonneg _)

lemma smoothed_norm (δ : ℝ) (g : ℂ → ℂ) (x : ℝ) :
    ‖smoothed δ g x‖ = ‖g (((1 - δ) * x : ℝ) : ℂ)‖ * Real.sinc (δ / 2 * x) ^ 2 := by
  unfold smoothed
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, sincC_ofReal, ← Complex.ofReal_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

lemma sinc_sq_le_one (y : ℝ) : Real.sinc y ^ 2 ≤ 1 := by
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

/-- `y² sinc(cy)² ≤ 1/c²`. -/
lemma sq_mul_sinc_sq {c : ℝ} (hc : 0 < c) (y : ℝ) : y ^ 2 * Real.sinc (c * y) ^ 2 ≤ (c ^ 2)⁻¹ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp; positivity
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hc.ne' hy), div_pow, mul_pow]
    have h := Real.sin_sq_le_one (c * y)
    have : y ^ 2 * (Real.sin (c * y) ^ 2 / (c ^ 2 * y ^ 2)) = Real.sin (c * y) ^ 2 * (c ^ 2)⁻¹ := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (by positivity) h

lemma smoothed_weight {g : ℂ → ℂ} {a S δ : ℝ} (h1 : δ < 1) (hS : ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ S) (x : ℝ) :
    |x| ^ a * ‖g (((1 - δ) * x : ℝ) : ℂ)‖ ≤ S / (1 - δ) ^ a := by
  have hd : 0 < 1 - δ := by linarith
  have := hS ((1 - δ) * x)
  rw [abs_mul, abs_of_pos hd, Real.mul_rpow hd.le (abs_nonneg x)] at this
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma trigValue_periodic (a : ℝ) (n : ℕ) (u : ℤ → ℝ) (ξ : ℝ) (m : ℤ) :
    trigValue a n u (ξ - m * (2 * Real.pi)) = trigValue a n u ξ := by
  have h1 : ∀ r : ℕ, Real.cos (r * (ξ - m * (2 * Real.pi))) = Real.cos (r * ξ) := by
    intro r
    have := Real.cos_sub_int_mul_two_pi (r * ξ) (r * m)
    rw [← this]; congr 1; push_cast; ring
  have h2 : |Real.sin ((ξ - m * (2 * Real.pi)) / 2)| = |Real.sin (ξ / 2)| := by
    rw [show (ξ - m * (2 * Real.pi)) / 2 = ξ / 2 - m * Real.pi by ring, Real.sin_sub_int_mul_pi, abs_mul]
    simp
  unfold trigValue fourierTransformR
  simp only [h1, abs_mul, h2]

/-- The periodization of `g_δ` at the scale `M = n + 1`: a kernel whose weighted maximum is at most
`(S/(1 - δ)^a + B M^{-2})/M^a`, whose transform is `1 + O(M^{-(a+2)})` at `0` and `g_δ(x) + O(M^{-(a+2)})` at `x/M`. -/
lemma upper_kernel {cls : KernelClass} {g : ℂ → ℂ} (hg : InLimitClass cls g) {a S δ : ℝ} (ha : 0 < a)
    (hS : ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ S) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∃ u : ℤ → ℝ, (∀ r : ℤ, n < r.natAbs → u r = 0) ∧ (∀ r : ℤ, u (-r) = u r) ∧
      (cls = .class1 ∨ ∀ ξ : ℝ, 0 ≤ fourierTransformR n u ξ) ∧
      (∀ ξ : ℝ, trigValue a n u ξ ≤ (S / (1 - δ) ^ a + B * ((n : ℝ) + 1) ^ (-(2 : ℝ))) / ((n : ℝ) + 1) ^ a) ∧
      |fourierTransformR n u 0 - 1| ≤ B * ((n : ℝ) + 1) ^ (-(a + 2)) ∧
      ∀ x : ℝ, |x| ≤ 1 / 2 → |fourierTransformR n u (2 * Real.pi * x) -
        (smoothed δ g ((2 * Real.pi * ((n : ℝ) + 1) * x : ℝ) : ℂ)).re| ≤ B * ((n : ℝ) + 1) ^ (-(a + 2)) := by
  have hd : 0 < 1 - δ := by linarith
  have hS0 : 0 ≤ S := (by positivity : (0 : ℝ) ≤ |(0 : ℝ)| ^ a * ‖g (0 : ℝ)‖).trans (hS 0)
  have hπ := Real.pi_pos
  obtain ⟨M₀, hM₀⟩ := bounded_of_weighted hg.class1 ha hS
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  set f := smoothed δ g with hf
  have hfm := smoothed_mem hg h0 h1
  -- decay of `f`
  set A : ℝ := S / (1 - δ) ^ a * ((δ / 2) ^ 2)⁻¹ with hA
  have hA0 : 0 ≤ A := by positivity
  have hfdec : ∀ x : ℝ, |x| ^ a * x ^ 2 * ‖f x‖ ≤ A := by
    intro x
    rw [hf, smoothed_norm]
    calc _ = (|x| ^ a * ‖g (((1 - δ) * x : ℝ) : ℂ)‖) * (x ^ 2 * Real.sinc (δ / 2 * x) ^ 2) := by ring
      _ ≤ _ := mul_le_mul (smoothed_weight h1 hS x) (sq_mul_sinc_sq (by linarith) x) (by positivity) (by positivity)
  have hfS : ∀ x : ℝ, |x| ^ a * ‖f x‖ ≤ S / (1 - δ) ^ a := by
    intro x
    rw [hf, smoothed_norm, ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) (sinc_sq_le_one _)).trans (smoothed_weight h1 hS x)
  have hfK : ∀ x : ℝ, (1 + x ^ 2) * ‖f x‖ ≤ M₀ + M₀ * ((δ / 2) ^ 2)⁻¹ := by
    intro x
    rw [hf, smoothed_norm, add_mul, one_mul]
    refine add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (sinc_sq_le_one _)).trans (hM₀ _)) ?_
    calc _ = ‖g (((1 - δ) * x : ℝ) : ℂ)‖ * (x ^ 2 * Real.sinc (δ / 2 * x) ^ 2) := by ring
      _ ≤ _ := mul_le_mul (hM₀ _) (sq_mul_sinc_sq (by linarith) x) (by positivity) hM₀0
  -- the constants
  set B : ℝ := 2 * A * zetaSum (a + 2) with hB
  have hZ := zetaSum_nonneg (a + 2)
  have hB0 : 0 ≤ B := by positivity
  refine ⟨2 ^ a * B, by positivity, fun n => ?_⟩
  set M : ℝ := (n : ℝ) + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨u, hu1, hu2, hu3⟩ := periodic_kernel n hfm hfK
  -- the terms with `l ≠ 0`, for `|x| ≤ 1/2`
  have htail : ∀ x : ℝ, |x| ≤ 1 / 2 →
      ‖(∑' l : ℤ, f ((2 * Real.pi * M * (x + l) : ℝ) : ℂ)) - f ((2 * Real.pi * M * x : ℝ) : ℂ)‖ ≤ B * M ^ (-(a + 2)) := by
    intro x hx
    have := (tail_bound (F := fun l : ℤ => f ((2 * Real.pi * M * (x + l) : ℝ) : ℂ)) (B := A * M ^ (-(a + 2)))
      (b := a + 2) (by linarith) (fun l hl => by
        have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hl
        have hl0 : (0 : ℝ) < |(l : ℝ)| := by linarith
        have hxl : |(l : ℝ)| / 2 ≤ |x + l| := by
          have := abs_sub_abs_le_abs_sub (l : ℝ) (-x)
          rw [abs_neg, sub_neg_eq_add, add_comm (l : ℝ) x] at this
          linarith
        set y : ℝ := 2 * Real.pi * M * (x + l) with hy
        have hy1 : M * |(l : ℝ)| ≤ |y| := by
          have hcp : (0 : ℝ) < 2 * Real.pi * M := by positivity
          rw [hy, abs_mul, abs_of_pos hcp]
          have : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
          calc M * |(l : ℝ)| = 2 * 1 * M * (|(l : ℝ)| / 2) := by ring
            _ ≤ 2 * Real.pi * M * |x + l| := by gcongr
        have hpos : 0 < M * |(l : ℝ)| := by positivity
        have hy0 : 0 < |y| := hpos.trans_le hy1
        have h2 := hfdec y
        have e1 : |y| ^ a * y ^ 2 = |y| ^ (a + 2) := by
          rw [Real.rpow_add hy0, Real.rpow_two, sq_abs]
        rw [e1] at h2
        have h3 : (M * |(l : ℝ)|) ^ (a + 2) ≤ |y| ^ (a + 2) := Real.rpow_le_rpow hpos.le hy1 (by linarith)
        have e2 : A * M ^ (-(a + 2)) * |(l : ℝ)| ^ (-(a + 2)) = A / (M * |(l : ℝ)|) ^ (a + 2) := by
          rw [mul_assoc, ← Real.mul_rpow hM0.le (abs_nonneg _), Real.rpow_neg hpos.le, div_eq_mul_inv]
        rw [e2, le_div_iff₀ (by positivity)]
        calc _ ≤ ‖f (y : ℂ)‖ * |y| ^ (a + 2) := by gcongr
          _ ≤ A := by linarith)).2
    simp only [Int.cast_zero, add_zero] at this
    refine this.trans (le_of_eq ?_)
    rw [hB]; ring
  -- the value at `0`
  have hp0 : |fourierTransformR n u 0 - 1| ≤ B * M ^ (-(a + 2)) := by
    have h2 := htail 0 (by norm_num)
    have h3 := hu3 0
    rw [mul_zero] at h3
    have h1' : f 0 = 1 := hfm.class1.one
    rw [mul_zero, Complex.ofReal_zero, h1'] at h2
    rw [← hM, ← hf] at h3
    have h4 := (Complex.abs_re_le_norm _).trans h2
    rw [Complex.sub_re, Complex.one_re, ← h3] at h4
    exact h4
  -- the weighted bound for `|x| ≤ 1/2`
  have hmain : ∀ x : ℝ, |x| ≤ 1 / 2 →
      M ^ a * trigValue a n u (2 * Real.pi * x) ≤ S / (1 - δ) ^ a + 2 ^ a * B * M ^ (-(2 : ℝ)) := by
    intro x hx
    set y : ℝ := 2 * Real.pi * M * x with hy
    have h2 : |fourierTransformR n u (2 * Real.pi * x)| ≤ ‖f (y : ℂ)‖ + B * M ^ (-(a + 2)) := by
      rw [hu3]
      refine (Complex.abs_re_le_norm _).trans ?_
      have := htail x hx
      have h3 := norm_add_le ((∑' l : ℤ, f ((2 * Real.pi * M * (x + l) : ℝ) : ℂ)) - f (y : ℂ)) (f (y : ℂ))
      rw [sub_add_cancel] at h3
      linarith
    have h3 : M * |2 * Real.sin (2 * Real.pi * x / 2)| ≤ |y| := by
      have h4 := Real.abs_sin_le_abs (x := 2 * Real.pi * x / 2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |y| = M * (2 * |2 * Real.pi * x / 2|) := by
        rw [hy, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), show 2 * Real.pi * M * x = M * (2 * Real.pi * x) by ring,
          abs_mul M, abs_of_pos hM0]; ring
      rw [this]; gcongr
    have h5 : |2 * Real.sin (2 * Real.pi * x / 2)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.abs_sin_le_one (2 * Real.pi * x / 2)]
    set s := |2 * Real.sin (2 * Real.pi * x / 2)| with hs
    have hs0 : 0 ≤ s := abs_nonneg _
    have e1 : M ^ a * M ^ (-(a + 2)) = M ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hM0]; congr 1; ring
    calc M ^ a * trigValue a n u (2 * Real.pi * x) = M ^ a * (s ^ a * |fourierTransformR n u (2 * Real.pi * x)|) := rfl
      _ ≤ M ^ a * (s ^ a * (‖f (y : ℂ)‖ + B * M ^ (-(a + 2)))) := by gcongr
      _ = (M * s) ^ a * ‖f (y : ℂ)‖ + s ^ a * B * (M ^ a * M ^ (-(a + 2))) := by rw [Real.mul_rpow hM0.le hs0]; ring
      _ ≤ |y| ^ a * ‖f (y : ℂ)‖ + 2 ^ a * B * M ^ (-(2 : ℝ)) := by rw [e1]; gcongr
      _ ≤ _ := by linarith [hfS y]
  have h2a : (1 : ℝ) ≤ 2 ^ a := Real.one_le_rpow (by norm_num) ha.le
  have hMp : 0 < M ^ (-(a + 2)) := by positivity
  have hB1 : B * M ^ (-(a + 2)) ≤ 2 ^ a * B * M ^ (-(a + 2)) := by
    gcongr
    nlinarith
  have hall : ∀ ξ : ℝ, trigValue a n u ξ ≤ (S / (1 - δ) ^ a + 2 ^ a * B * M ^ (-(2 : ℝ))) / M ^ a := by
    intro ξ
    set x : ℝ := ξ / (2 * Real.pi) - round (ξ / (2 * Real.pi)) with hx
    have h2 := hmain x (abs_sub_round _)
    have h3 : 2 * Real.pi * x = ξ - round (ξ / (2 * Real.pi)) * (2 * Real.pi) := by
      rw [hx, mul_sub, mul_div_cancel₀ _ (by positivity)]; ring
    rw [h3, trigValue_periodic] at h2
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h3 : cls = .class1 ∨ ∀ ξ : ℝ, 0 ≤ fourierTransformR n u ξ := by
    cases cls with
    | class1 => exact Or.inl rfl
    | class2 =>
      refine Or.inr fun ξ => ?_
      have h4 := hu3 (ξ / (2 * Real.pi))
      rw [mul_div_cancel₀ _ (by positivity)] at h4
      have hreal : ∀ y : ℝ, smoothed δ g (y : ℂ) = (((smoothed δ g y).re : ℝ) : ℂ) := fun y => by
        apply Complex.ext <;> simp [hfm.1.real y]
      rw [h4, tsum_congr fun l => hreal _, ← Complex.ofReal_tsum, Complex.ofReal_re]
      exact tsum_nonneg fun l => hfm.2 _
  refine ⟨u, hu1, hu2, h3, hall, hp0.trans hB1, fun x hx => le_trans ?_ hB1⟩
  have h4 := (Complex.abs_re_le_norm _).trans (htail x hx)
  rw [Complex.sub_re] at h4
  rw [hu3, ← hM]
  exact h4

/-- The estimate behind the limit: for a function of the class with bound `S` and `0 < δ < 1` there is a constant `B` with
`M^a C_j(a, n) (1 - B M^{-(a+2)}) ≤ S/(1 - δ)^a + B M^{-2}`, `M = n + 1`. -/
lemma upper_estimate {cls : KernelClass} {g : ℂ → ℂ} (hg : InLimitClass cls g) {a S δ : ℝ} (ha : 0 < a)
    (hS : ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ S) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, B * ((n : ℝ) + 1) ^ (-(a + 2)) < 1 →
      ((n : ℝ) + 1) ^ a * finiteConst a n cls ≤
        (S / (1 - δ) ^ a + B * ((n : ℝ) + 1) ^ (-(2 : ℝ))) / (1 - B * ((n : ℝ) + 1) ^ (-(a + 2))) := by
  obtain ⟨B, hB0, hB⟩ := upper_kernel hg ha hS h0 h1
  refine ⟨B, hB0, fun n hn => ?_⟩
  obtain ⟨u, hu1, hu2, h3, hall, hp0, _⟩ := hB n
  have hp1 : 1 - B * ((n : ℝ) + 1) ^ (-(a + 2)) ≤ fourierTransformR n u 0 := by linarith [(abs_le.mp hp0).1]
  have h5 := finiteConst_le_div hu1 hu2 h3 hp1 (by linarith) hall
  have hMa : 0 < ((n : ℝ) + 1) ^ a := by positivity
  calc ((n : ℝ) + 1) ^ a * finiteConst a n cls ≤ ((n : ℝ) + 1) ^ a *
        ((S / (1 - δ) ^ a + B * ((n : ℝ) + 1) ^ (-(2 : ℝ))) / ((n : ℝ) + 1) ^ a / (1 - B * ((n : ℝ) + 1) ^ (-(a + 2)))) := by
        gcongr
    _ = _ := by field_simp

/-- **Theorem 3.2, the limit:** `n^a C_j(a, n) → E_j(a)` for every real `a > 0` and both classes. -/
theorem theoremA_limit {a : ℝ} (ha : 0 < a) (cls : KernelClass) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a * finiteConst a n cls) atTop (𝓝 (limitConst a cls)) := by
  set E := limitConst a cls with hE
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hneg : ∀ b : ℝ, 0 < b → Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-b)) atTop (𝓝 0) := fun b hb =>
    (tendsto_rpow_neg_atTop hb).comp hcast
  refine tendsto_order.mpr ⟨fun L hL => ?_, fun L hL => ?_⟩
  · -- the lower estimate, from part (1)
    set r : ℝ := (⌈a / 2⌉₊ : ℝ) with hr
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + r)) ^ a * E) atTop (𝓝 (1 ^ a * E)) := by
      refine Tendsto.mul_const _ (Tendsto.rpow_const ?_ (Or.inl one_ne_zero))
      exact tendsto_natCast_div_add_atTop r
    rw [Real.one_rpow, one_mul] at h1
    filter_upwards [h1.eventually (lt_mem_nhds hL), eventually_ge_atTop 1] with n hn hn1
    refine hn.trans_le ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have h2 := theoremA_part1 ha n cls
    rw [Real.div_rpow hn0.le (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc (n : ℝ) ^ a * E ≤ (n : ℝ) ^ a * (((n : ℝ) + r) ^ a * finiteConst a n cls) := by gcongr
      _ = _ := by ring
  · -- the upper estimate
    obtain ⟨S, ⟨g, hg, hS⟩, hSL⟩ := exists_lt_of_csInf_lt (limitSet_nonempty ha cls) (show sInf _ < L from hL)
    have hS0 : 0 ≤ S := (by positivity : (0 : ℝ) ≤ |(0 : ℝ)| ^ a * ‖g (0 : ℝ)‖).trans (hS 0)
    obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ S / (1 - δ) ^ a < L := by
      have h1 : Tendsto (fun δ : ℝ => S / (1 - δ) ^ a) (𝓝[>] 0) (𝓝 (S / (1 - 0) ^ a)) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        refine Tendsto.div tendsto_const_nhds ?_ (by simp)
        refine Tendsto.rpow_const ?_ (Or.inr ha.le)
        exact Continuous.tendsto (by fun_prop) 0
      rw [sub_zero, Real.one_rpow, div_one] at h1
      obtain ⟨δ, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hSL)).and
        (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
      exact ⟨δ, h3.1, h3.2, h2⟩
    obtain ⟨B, hB0, hB⟩ := upper_estimate hg ha hS hδ0 hδ1
    have h2 := (hneg 2 two_pos).const_mul B
    have h3 := (hneg (a + 2) (by linarith)).const_mul B
    rw [mul_zero] at h2 h3
    have h4 : Tendsto (fun n : ℕ => (S / (1 - δ) ^ a + B * ((n : ℝ) + 1) ^ (-(2 : ℝ))) /
        (1 - B * ((n : ℝ) + 1) ^ (-(a + 2)))) atTop (𝓝 ((S / (1 - δ) ^ a + 0) / (1 - 0))) :=
      (tendsto_const_nhds.add h2).div (tendsto_const_nhds.sub h3) (by norm_num)
    rw [add_zero, sub_zero, div_one] at h4
    filter_upwards [h4.eventually (gt_mem_nhds hδ), h3.eventually (gt_mem_nhds zero_lt_one)] with n hn hn1
    refine lt_of_le_of_lt ?_ ((hB n hn1).trans_lt hn)
    have := finiteConst_nonneg a n cls
    gcongr
    linarith

/-- **Theorem 3.2 for integer orders, in the terms of the smoothing problem on `ℓ²(ℤ)`**: `n^k C_{k,n,j} → E_j(k)`. -/
theorem smoothing_limit (k : ℕ) (hk : 1 ≤ k) (cls : KernelClass) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * sInf {r : ℝ | ∃ u : ℤ → ℝ, InKernelClass n cls u ∧ r = smoothingRatio k n u})
      atTop (𝓝 (limitConst k cls)) := by
  have := theoremA_limit (a := (k : ℝ)) (by exact_mod_cast hk) cls
  simpa only [Real.rpow_natCast, finiteConst_eq_smoothing k hk] using this

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.theoremA_limit
#print axioms DiscreteSmoothing.Limit.smoothing_limit
