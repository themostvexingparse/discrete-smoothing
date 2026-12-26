import PaperA.Expansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
# Roots of the phase to first order (Corollary 5.10(2), analysis)

`F ε z = ∫_0^z u^q/√(v ε u) du` with `v ε u = (1 - ε u²) ∑ Ω_i(ε) u^{2i}`. If `Ω_i(ε) = W_i + ε ω_i + O(ε²)` with the `ω_i` of Theorem
5.1, then the solutions `ζ` of `F ε ζ = c` satisfy `ζ = x + ε (w x - x³)/6 + O(ε²)` where `F 0 x = c` (`phase_root`).
-/

open Filter Topology Asymptotics Set MeasureTheory

namespace DiscreteSmoothing.Limit

/-- `(1 - ε u²) W_ε(u²)`. -/
noncomputable def vv (q : ℕ) (Ω : ℕ → ℝ → ℝ) (ε u : ℝ) : ℝ := (1 - ε * u ^ 2) * ∑ i ∈ Finset.range (q + 1), Ω i ε * u ^ (2 * i)

/-- The phase. -/
noncomputable def ph (q : ℕ) (Ω : ℕ → ℝ → ℝ) (ε z : ℝ) : ℝ := ∫ u in (0 : ℝ)..z, u ^ q / Real.sqrt (vv q Ω ε u)

lemma vv_continuous (q : ℕ) (Ω : ℕ → ℝ → ℝ) (ε : ℝ) : Continuous (vv q Ω ε) := by unfold vv; fun_prop

lemma ph_zero (q : ℕ) (Ω : ℕ → ℝ → ℝ) (ε : ℝ) : ph q Ω ε 0 = 0 := by simp [ph]

section
variable {q : ℕ} {Ω : ℕ → ℝ → ℝ} {ε Z : ℝ}

lemma ph_contOn (h : ∀ u ∈ Icc 0 Z, 0 < vv q Ω ε u) : ContinuousOn (fun u => u ^ q / Real.sqrt (vv q Ω ε u)) (Icc 0 Z) :=
  (continuous_pow q).continuousOn.div (Real.continuous_sqrt.comp (vv_continuous q Ω ε)).continuousOn fun u hu =>
    (Real.sqrt_pos.mpr (h u hu)).ne'

lemma ph_hasDerivAt (h : ∀ u ∈ Icc 0 Z, 0 < vv q Ω ε u) {z : ℝ} (hz : z ∈ Ioo 0 Z) :
    HasDerivAt (ph q Ω ε) (z ^ q / Real.sqrt (vv q Ω ε z)) z := by
  have hc := ph_contOn h
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · refine ContinuousOn.intervalIntegrable (hc.mono ?_)
    rw [uIcc_of_le hz.1.le]; exact Icc_subset_Icc le_rfl hz.2.le
  · exact (hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz
  · exact hc.continuousAt (Icc_mem_nhds hz.1 hz.2)

lemma ph_continuousOn (h : ∀ u ∈ Icc 0 Z, 0 < vv q Ω ε u) (hZ : 0 ≤ Z) : ContinuousOn (ph q Ω ε) (Icc 0 Z) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := Z)
    (f := fun u => u ^ q / Real.sqrt (vv q Ω ε u)) (by rw [uIcc_of_le hZ]; exact (ph_contOn h).integrableOn_Icc)
  rwa [uIcc_of_le hZ] at h1

lemma ph_strictMono (h : ∀ u ∈ Icc 0 Z, 0 < vv q Ω ε u) (hZ : 0 ≤ Z) : StrictMonoOn (ph q Ω ε) (Icc 0 Z) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 Z) (ph_continuousOn h hZ) fun z hz => ?_
  rw [interior_Icc] at hz
  rw [(ph_hasDerivAt h hz).deriv]
  exact div_pos (pow_pos hz.1 q) (Real.sqrt_pos.mpr (h z ⟨hz.1.le, hz.2.le⟩))

end

/-- The second-order remainder of `s ↦ s^{-1/2}`. -/
lemma inv_sqrt_expand {c s h : ℝ} (hc : 0 < c) (hs : c ≤ s) (hh : |h| ≤ c / 2) :
    |1 / Real.sqrt (s + h) - 1 / Real.sqrt s + h / (2 * s * Real.sqrt s)| ≤ 2 / (c ^ 2 * Real.sqrt (c / 2)) * h ^ 2 := by
  have hs0 : 0 < s := hc.trans_le hs
  have hsh : c / 2 ≤ s + h := by have := (abs_le.mp hh).1; linarith
  have hsh0 : 0 < s + h := by linarith
  set a := Real.sqrt s with ha
  set b := Real.sqrt (s + h) with hb
  have ha0 : 0 < a := Real.sqrt_pos.mpr hs0
  have hb0 : 0 < b := Real.sqrt_pos.mpr hsh0
  have ea : s = a ^ 2 := (Real.sq_sqrt hs0.le).symm
  have eb : s + h = b ^ 2 := (Real.sq_sqrt hsh0.le).symm
  have eh : h = (b - a) * (b + a) := by linear_combination eb - ea
  have hbl : Real.sqrt (c / 2) ≤ b := Real.sqrt_le_sqrt hsh
  have hcl : 0 < Real.sqrt (c / 2) := Real.sqrt_pos.mpr (by positivity)
  have e1 : 1 / b - 1 / a + h / (2 * s * a) = h ^ 2 * ((b + 2 * a) / ((b + a) ^ 2 * (2 * a ^ 3 * b))) := by
    rw [eh, ea]; field_simp; ring
  rw [e1, abs_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
  have h4 : c ^ 2 ≤ a ^ 4 := by
    have : a ^ 4 = s ^ 2 := by rw [ea]; ring
    rw [this]; exact pow_le_pow_left₀ hc.le hs 2
  calc (b + 2 * a) / ((b + a) ^ 2 * (2 * a ^ 3 * b)) ≤ 1 / (a ^ 4 * b) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < a ^ 3 * b := by positivity
        nlinarith [mul_pos ha0 hb0, mul_pos (mul_pos ha0 hb0) this, mul_pos (mul_pos ha0 ha0) this, mul_pos (mul_pos hb0 hb0) this]
    _ ≤ 1 / (c ^ 2 * Real.sqrt (c / 2)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul h4 hbl hcl.le (by positivity)
    _ ≤ _ := by apply div_le_div_of_nonneg_right (by norm_num) (by positivity)

section
variable {q : ℕ} {Ω : ℕ → ℝ → ℝ} {W : Polynomial ℝ} {om : ℕ → ℝ}

/-- The first-order term of `vv`. -/
noncomputable def v1 (q : ℕ) (W : Polynomial ℝ) (om : ℕ → ℝ) (u : ℝ) : ℝ := ∑ i ∈ Finset.range (q + 1), om i * u ^ (2 * i) - u ^ 2 * W.eval (u ^ 2)

lemma vv_expand (hWd : W.natDegree = q) (hΩ : ∀ i, (fun ε => Ω i ε - W.coeff i - ε * om i) =O[𝓝 0] fun ε : ℝ => ε ^ 2) (Z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝 0, ∀ u ∈ Icc 0 Z, |vv q Ω ε u - W.eval (u ^ 2) - ε * v1 q W om u| ≤ C * ε ^ 2 := by
  choose K hK using fun i => (hΩ i).exists_nonneg
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i ∈ Finset.range (q + 1), |Ω i ε - W.coeff i - ε * om i| ≤ K i * ε ^ 2 := by
    rw [Filter.eventually_all_finset]
    intro i _
    filter_upwards [(hK i).2.bound] with ε h
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)] at h
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
    have : Tendsto (fun ε : ℝ => |ε|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.eventually_le_const one_pos
  set B := max Z 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  refine ⟨∑ i ∈ Finset.range (q + 1), ((1 + B ^ 2) * K i + B ^ 2 * |om i|) * B ^ (2 * i),
    Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg (mul_nonneg (by positivity) (hK i).1) (by positivity)) (by positivity), ?_⟩
  filter_upwards [hev, h1] with ε he hε1 u hu
  have huB : u ≤ B := hu.2.trans (le_max_left _ _)
  have hu0 := hu.1
  have e1 : vv q Ω ε u - W.eval (u ^ 2) - ε * v1 q W om u =
      ∑ i ∈ Finset.range (q + 1), ((1 - ε * u ^ 2) * (Ω i ε - W.coeff i - ε * om i) - ε ^ 2 * u ^ 2 * om i) * u ^ (2 * i) := by
    have e2 : W.eval (u ^ 2) = ∑ i ∈ Finset.range (q + 1), W.coeff i * u ^ (2 * i) := by
      rw [Polynomial.eval_eq_sum_range, hWd]; exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul]
    have e3 : ∑ i ∈ Finset.range (q + 1), ((1 - ε * u ^ 2) * (Ω i ε - W.coeff i - ε * om i) - ε ^ 2 * u ^ 2 * om i) * u ^ (2 * i) =
        (1 - ε * u ^ 2) * ∑ i ∈ Finset.range (q + 1), Ω i ε * u ^ (2 * i) - (1 - ε * u ^ 2) * ∑ i ∈ Finset.range (q + 1), W.coeff i * u ^ (2 * i)
          - ε * ∑ i ∈ Finset.range (q + 1), om i * u ^ (2 * i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e3, vv, v1, e2]; ring
  rw [e1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
  have hu2 : u ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hu0 huB 2
  have h2 : |1 - ε * u ^ 2| ≤ 1 + B ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg u)]
    have : |ε| * u ^ 2 ≤ 1 * B ^ 2 := mul_le_mul hε1 hu2 (sq_nonneg u) zero_le_one
    linarith
  have h3 : |(1 - ε * u ^ 2) * (Ω i ε - W.coeff i - ε * om i) - ε ^ 2 * u ^ 2 * om i| ≤ ((1 + B ^ 2) * K i + B ^ 2 * |om i|) * ε ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (sq_nonneg u)]
    have h4 := mul_le_mul h2 (he i hi) (abs_nonneg _) (by positivity)
    have h5 : ε ^ 2 * u ^ 2 * |om i| ≤ ε ^ 2 * B ^ 2 * |om i| := by gcongr
    linarith
  have h6 : 0 ≤ ((1 + B ^ 2) * K i + B ^ 2 * |om i|) * ε ^ 2 := (abs_nonneg _).trans h3
  calc _ ≤ (((1 + B ^ 2) * K i + B ^ 2 * |om i|) * ε ^ 2) * B ^ (2 * i) :=
        mul_le_mul h3 (pow_le_pow_left₀ hu0 huB _) (pow_nonneg hu0 _) h6
    _ = _ := by ring

/-- The phase to first order: `F ε z = F 0 z + ε ∫ f₁ + O(ε²)` uniformly on `[0, Z]`. -/
lemma ph_expand (hWd : W.natDegree = q) (hW : ∀ s : ℝ, 0 ≤ s → 0 < W.eval s)
    (hΩ : ∀ i, (fun ε => Ω i ε - W.coeff i - ε * om i) =O[𝓝 0] fun ε : ℝ => ε ^ 2) {Z : ℝ} (hZ : 0 < Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝 0, (∀ u ∈ Icc 0 Z, 0 < vv q Ω ε u) ∧ ∀ z ∈ Icc 0 Z,
      |ph q Ω ε z - (∫ u in (0 : ℝ)..z, u ^ q / Real.sqrt (W.eval (u ^ 2))) -
        ε * ∫ u in (0 : ℝ)..z, -(u ^ q * v1 q W om u / (2 * W.eval (u ^ 2) * Real.sqrt (W.eval (u ^ 2))))| ≤ C * ε ^ 2 := by
  have hWc : Continuous fun u : ℝ => W.eval (u ^ 2) := W.continuous.comp (continuous_pow 2)
  have hWp : ∀ u : ℝ, 0 < W.eval (u ^ 2) := fun u => hW _ (sq_nonneg u)
  have hv1c : Continuous (v1 q W om) := by unfold v1; exact (by fun_prop : Continuous fun u : ℝ => ∑ i ∈ Finset.range (q + 1), om i * u ^ (2 * i)).sub ((continuous_pow 2).mul hWc)
  obtain ⟨u0, _, hu0⟩ := isCompact_Icc.exists_isMinOn (s := Icc 0 Z) ⟨0, le_rfl, hZ.le⟩ hWc.continuousOn
  set c := W.eval (u0 ^ 2) with hc
  have hc0 : 0 < c := hWp u0
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Z) hv1c.continuousOn
  have hK10 : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0 ⟨le_rfl, hZ.le⟩)
  obtain ⟨C, hC0, hC⟩ := vv_expand hWd hΩ Z
  set L := 2 / (c ^ 2 * Real.sqrt (c / 2)) with hL
  have hL0 : 0 ≤ L := by positivity
  set K2 : ℝ := L * (K1 + C) ^ 2 + C / (2 * c * Real.sqrt c) with hK2
  have hK20 : 0 ≤ K2 := by positivity
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 ∧ (K1 + C) * |ε| ≤ c / 2 := by
    have t1 : Tendsto (fun ε : ℝ => |ε|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    have t2 := t1.const_mul (K1 + C)
    rw [mul_zero] at t2
    exact (t1.eventually_le_const one_pos).and (t2.eventually_le_const (by positivity))
  refine ⟨Z ^ q * K2 * Z, by positivity, ?_⟩
  filter_upwards [hC, h1] with ε hε hε1
  have hh : ∀ u ∈ Icc 0 Z, |vv q Ω ε u - W.eval (u ^ 2)| ≤ (K1 + C) * |ε| := fun u hu => by
    have e1 : vv q Ω ε u - W.eval (u ^ 2) = (vv q Ω ε u - W.eval (u ^ 2) - ε * v1 q W om u) + ε * v1 q W om u := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h2 : |v1 q W om u| ≤ K1 := hK1 u hu
    have h3 : C * ε ^ 2 ≤ C * |ε| := by
      rw [← sq_abs]; exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg ε, hε1.1]) hC0
    nlinarith [hε u hu, mul_le_mul_of_nonneg_left h2 (abs_nonneg ε)]
  have hcW : ∀ u ∈ Icc 0 Z, c ≤ W.eval (u ^ 2) := fun u hu => hu0 hu
  have hpos : ∀ u ∈ Icc 0 Z, 0 < vv q Ω ε u := fun u hu => by
    have h2 := (abs_le.mp ((hh u hu).trans hε1.2)).1
    linarith [hcW u hu]
  refine ⟨hpos, fun z hz => ?_⟩
  have hsub : uIcc 0 z ⊆ Icc 0 Z := by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc le_rfl hz.2
  have hsq : ∀ u : ℝ, Real.sqrt (W.eval (u ^ 2)) ≠ 0 := fun u => (Real.sqrt_pos.mpr (hWp u)).ne'
  have hsc : Continuous fun u : ℝ => Real.sqrt (W.eval (u ^ 2)) := Real.continuous_sqrt.comp hWc
  have i1 : IntervalIntegrable (fun u => u ^ q / Real.sqrt (vv q Ω ε u)) volume 0 z := ((ph_contOn hpos).mono hsub).intervalIntegrable
  have i2 : IntervalIntegrable (fun u => u ^ q / Real.sqrt (W.eval (u ^ 2))) volume 0 z :=
    ((continuous_pow q).div hsc hsq).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun u => -(u ^ q * v1 q W om u / (2 * W.eval (u ^ 2) * Real.sqrt (W.eval (u ^ 2))))) volume 0 z :=
    ((((continuous_pow q).mul hv1c).div ((continuous_const.mul hWc).mul hsc) fun u =>
      mul_ne_zero (mul_ne_zero two_ne_zero (hWp u).ne') (hsq u)).neg).intervalIntegrable _ _
  rw [ph, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub (i1.sub i2) (i3.const_mul ε)]
  have hb : ∀ u ∈ uIoc 0 z, ‖u ^ q / Real.sqrt (vv q Ω ε u) - u ^ q / Real.sqrt (W.eval (u ^ 2)) -
      ε * -(u ^ q * v1 q W om u / (2 * W.eval (u ^ 2) * Real.sqrt (W.eval (u ^ 2))))‖ ≤ Z ^ q * K2 * ε ^ 2 := by
    intro u hu
    have hu' : u ∈ Icc 0 Z := hsub (uIoc_subset_uIcc hu)
    set s := W.eval (u ^ 2) with hs
    set h := vv q Ω ε u - s with hhdef
    have hcs := hcW u hu'
    have h2 := inv_sqrt_expand hc0 hcs ((hh u hu').trans hε1.2)
    have e0 : s + h = vv q Ω ε u := by rw [hhdef]; ring
    change |1 / Real.sqrt (s + h) - 1 / Real.sqrt s + h / (2 * s * Real.sqrt s)| ≤ L * h ^ 2 at h2
    rw [e0] at h2
    have hs0 : 0 < s := hWp u
    have hsqs : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have e1 : u ^ q / Real.sqrt (vv q Ω ε u) - u ^ q / Real.sqrt s - ε * -(u ^ q * v1 q W om u / (2 * s * Real.sqrt s)) =
        u ^ q * ((1 / Real.sqrt (vv q Ω ε u) - 1 / Real.sqrt s + h / (2 * s * Real.sqrt s)) - (h - ε * v1 q W om u) / (2 * s * Real.sqrt s)) := by
      field_simp; ring
    have e2 : Z ^ q * K2 * ε ^ 2 = Z ^ q * (K2 * ε ^ 2) := by ring
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu'.1 q), e2]
    refine mul_le_mul (pow_le_pow_left₀ hu'.1 hu'.2 q) ?_ (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    have h3 : h ^ 2 ≤ (K1 + C) ^ 2 * ε ^ 2 := by
      rw [← sq_abs h, ← sq_abs ε, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hh u hu') 2
    have h4 : |(h - ε * v1 q W om u) / (2 * s * Real.sqrt s)| ≤ C * ε ^ 2 / (2 * c * Real.sqrt c) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s * Real.sqrt s)]
      have : Real.sqrt c ≤ Real.sqrt s := Real.sqrt_le_sqrt hcs
      exact div_le_div₀ (by positivity) (hε u hu') (by positivity) (by gcongr)
    calc _ ≤ L * ((K1 + C) ^ 2 * ε ^ 2) + C * ε ^ 2 / (2 * c * Real.sqrt c) := add_le_add (h2.trans (mul_le_mul_of_nonneg_left h3 hL0)) h4
      _ = K2 * ε ^ 2 := by rw [hK2]; ring
  have h5 := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hz.1] at h5
  refine h5.trans ?_
  have : Z ^ q * K2 * ε ^ 2 * z ≤ Z ^ q * K2 * ε ^ 2 * Z := mul_le_mul_of_nonneg_left hz.2 (by positivity)
  linarith

end

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.ph_expand
