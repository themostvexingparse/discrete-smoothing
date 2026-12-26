import PaperA.ImplicitBranch
import PaperA.FlowTable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The first four coefficients of the expansion (Paper A, Section 5)

`approx`: the solution of the formal flow, cut off after `ε^μ`, solves the recurrence up to `O(ε^{μ+1})`.
`branch_expansion`: therefore the branch of `ImplicitBranch.lean` agrees with it up to `O(ε^{μ+1})`; for `μ = 4`,
`log (W_0(ε)/W_0(0)) = 2 k (c₁ ε + c₂ ε² + c₃ ε³ + c₄ ε⁴) + O(ε⁵)` with explicit `c_i`.
-/

open PowerSeries Filter Topology Asymptotics

namespace DiscreteSmoothing.Limit

open Flow

/-! ## Coefficients with integer index -/

/-- The coefficient, extended by `0` to negative indices. -/
noncomputable def cz (f : ℝ⟦X⟧) (m : ℤ) : ℝ := if 0 ≤ m then coeff m.toNat f else 0

lemma cz_nat (f : ℝ⟦X⟧) (n : ℕ) : cz f n = coeff n f := by simp [cz]

lemma cz_add (f g : ℝ⟦X⟧) (m : ℤ) : cz (f + g) m = cz f m + cz g m := by unfold cz; split_ifs <;> simp

lemma cz_C_mul (c : ℝ) (f : ℝ⟦X⟧) (m : ℤ) : cz (C c * f) m = c * cz f m := by unfold cz; split_ifs <;> simp

lemma cz_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ⟦X⟧) (m : ℤ) : cz (∑ i ∈ s, f i) m = ∑ i ∈ s, cz (f i) m := by
  unfold cz; split_ifs <;> simp

lemma cz_X_pow_mul (f : ℝ⟦X⟧) (s : ℕ) (m : ℤ) : cz (X ^ s * f) m = cz f (m - s) := by
  unfold cz
  by_cases h : 0 ≤ m
  · rw [ite_eq_left h, coeff_X_pow_mul']
    by_cases h1 : s ≤ m.toNat
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; congr 1; congr 1; omega
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma coeff_X_d (f : ℝ⟦X⟧) (i : ℕ) : coeff i (X * d⁄dX f) = i * coeff i f := by
  cases i with
  | zero => simp
  | succ i => rw [mul_comm, coeff_succ_mul_X, coeff_derivative]; push_cast; ring

lemma cz_X_d (f : ℝ⟦X⟧) (m : ℤ) : cz (X * d⁄dX f) m = m * cz f m := by
  unfold cz
  split_ifs with h
  · rw [coeff_X_d]; congr 1; exact_mod_cast Int.toNat_of_nonneg h
  · simp

/-- A polynomial of degree less than `L` in `X`. -/
noncomputable def pol (L : ℕ) (a : ℕ → ℝ) : ℝ⟦X⟧ := ∑ j ∈ Finset.range L, C (a j) * X ^ j

lemma X_d_pol (L : ℕ) (a : ℕ → ℝ) : X * d⁄dX (pol L a) = ∑ j ∈ Finset.range L, C (a j * j) * X ^ j := by
  unfold pol
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext i
  rw [coeff_X_d, coeff_C_mul, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [h]; ring
  · ring

lemma cz_term (V : ℝ⟦X⟧) (k : ℝ) (L : ℕ) (a : ℕ → ℝ) (m : ℤ) :
    cz (2 * X * d⁄dX V * pol L a - 2 * C k * V * pol L a - 4 * X * V * d⁄dX (pol L a)) m =
      ∑ j ∈ Finset.range L, (2 * ((m : ℝ) - k) - 6 * j) * cz V (m - j) * a j := by
  have h2 : (2 : ℝ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  have h4 : (4 : ℝ⟦X⟧) = C 4 := (map_ofNat C 4).symm
  have h : 2 * X * d⁄dX V * pol L a - 2 * C k * V * pol L a - 4 * X * V * d⁄dX (pol L a) =
      ∑ j ∈ Finset.range L, (C (2 * a j) * (X ^ j * (X * d⁄dX V)) + C (-(2 * k * a j + 4 * (a j * j))) * (X ^ j * V)) := by
    have e : 2 * X * d⁄dX V * pol L a - 2 * C k * V * pol L a - 4 * X * V * d⁄dX (pol L a) =
        (2 * (X * d⁄dX V) - 2 * C k * V) * pol L a - 4 * V * (X * d⁄dX (pol L a)) := by ring
    rw [e, X_d_pol, pol, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, map_neg, map_mul, h2, h4]; ring
  rw [h, cz_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cz_add, cz_C_mul, cz_C_mul, cz_X_pow_mul, cz_X_pow_mul, cz_X_d]; push_cast; ring

/-! ## Series with geometrically decaying coefficients -/

/-- The complexification. -/
noncomputable abbrev cpx : ℝ⟦X⟧ →+* ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom

lemma cpx_coeff (f : ℝ⟦X⟧) (j : ℕ) : coeff j (cpx f) = ((coeff j f : ℝ) : ℂ) := by simp [cpx]

lemma cpx_d (f : ℝ⟦X⟧) : d⁄dX (cpx f) = cpx (d⁄dX f) := by
  ext j; rw [coeff_derivative, cpx_coeff, cpx_coeff, coeff_derivative]; push_cast; ring

lemma cpx_mk (a : ℕ → ℝ) : cpx (mk a) = ser a := by ext j; rw [cpx_coeff, coeff_ser, coeff_mk]

/-- `f` converges in the disc of radius `3/2`. -/
def Geo (f : ℝ⟦X⟧) : Prop := Conv (rescale (3 / 2 : ℂ) (cpx f))

lemma Geo.add {f g : ℝ⟦X⟧} (hf : Geo f) (hg : Geo g) : Geo (f + g) := by
  unfold Geo; rw [map_add, map_add]; exact Conv.add hf hg

lemma Geo.mul {f g : ℝ⟦X⟧} (hf : Geo f) (hg : Geo g) : Geo (f * g) := by
  unfold Geo; rw [map_mul, map_mul]; exact Conv.mul hf hg

lemma geo_C (c : ℝ) : Geo (C c) := by
  have : rescale (3 / 2 : ℂ) (cpx (C c)) = C (c : ℂ) := by
    ext j; rw [coeff_rescale, cpx_coeff, coeff_C, coeff_C]; split_ifs with h <;> simp [h]
  unfold Geo; rw [this]; exact conv_C _

lemma geo_X : Geo X := by
  have : rescale (3 / 2 : ℂ) (cpx X) = C (3 / 2 : ℂ) * X ^ 1 := by simp [rescale_X]
  unfold Geo; rw [this]; exact (conv_C _).mul (conv_X_pow 1)

lemma Geo.deriv {f : ℝ⟦X⟧} (hf : Geo f) : Geo (d⁄dX f) := by
  have : rescale (3 / 2 : ℂ) (cpx (d⁄dX f)) = C (2 / 3 : ℂ) * d⁄dX (rescale (3 / 2 : ℂ) (cpx f)) := by
    ext j
    rw [coeff_rescale, coeff_C_mul, coeff_derivative, coeff_rescale, cpx_coeff, cpx_coeff, coeff_derivative, pow_succ]
    push_cast; ring
  unfold Geo; rw [this]; exact (conv_C _).mul (Conv.deriv hf)

lemma Geo.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ⟦X⟧} (h : ∀ i ∈ s, Geo (f i)) : Geo (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; simpa using geo_C 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma geo_X_pow (j : ℕ) : Geo (X ^ j) := by
  induction j with
  | zero => simpa using geo_C 1
  | succ j ih => rw [pow_succ]; exact ih.mul geo_X

lemma geo_pol (L : ℕ) (a : ℕ → ℝ) : Geo (pol L a) := Geo.sum _ fun j _ => (geo_C _).mul (geo_X_pow j)

lemma Geo.bounded {f : ℝ⟦X⟧} (hf : Geo f) : ∃ K : ℝ, ∀ j, |coeff j f| ≤ K := by
  have h1 := hf (2 / 3) (by norm_num)
  obtain ⟨K, hK⟩ := h1.tendsto_atTop_zero.bddAbove_range
  refine ⟨K, fun j => ?_⟩
  have h2 : ‖coeff j (rescale (3 / 2 : ℂ) (cpx f)) * (2 / 3 : ℂ) ^ j‖ ≤ K := hK ⟨j, rfl⟩
  have h3 : coeff j (rescale (3 / 2 : ℂ) (cpx f)) * (2 / 3 : ℂ) ^ j = ((coeff j f : ℝ) : ℂ) := by
    rw [coeff_rescale, cpx_coeff, mul_right_comm, ← mul_pow]; norm_num
  rwa [h3, Complex.norm_real] at h2

lemma geo_of_bound {f : ℝ⟦X⟧} {M : ℝ} (h : ∀ j, |coeff j f| ≤ M * (1 / 2) ^ j) : Geo f := by
  have hM : 0 ≤ M := by have := (abs_nonneg _).trans (h 0); simpa using this
  refine conv_of_bound (K := M) fun j => ?_
  rw [coeff_rescale, cpx_coeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  rw [h1]
  calc (3 / 2 : ℝ) ^ j * |coeff j f| ≤ (3 / 2) ^ j * (M * (1 / 2) ^ j) := by gcongr; exact h j
    _ = M * (3 / 4) ^ j := by rw [mul_left_comm, ← mul_pow]; norm_num
    _ ≤ M * 1 := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = M := mul_one M

/-! ## Functions that are polynomials in `ε` -/

/-- `f ε = ∑ ε^m c_m`, a finite sum. -/
def IsPol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : Prop :=
  ∃ (M : ℕ) (c : ℕ → E), ∀ ε, f ε = ∑ m ∈ Finset.range M, ε ^ m • c m

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma isPol_mono (n : ℕ) (c : E) : IsPol fun ε : ℝ => ε ^ n • c := by
  classical
  refine ⟨n + 1, fun m => if m = n then c else 0, fun ε => ?_⟩
  beta_reduce
  rw [Finset.sum_eq_single n (fun m _ hm => by rw [ite_eq_right hm, smul_zero]) (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h),
    ite_eq_left rfl]

lemma isPol_const (c : E) : IsPol fun _ : ℝ => c := by simpa using isPol_mono 0 c

lemma IsPol.add {f g : ℝ → E} (hf : IsPol f) (hg : IsPol g) : IsPol fun ε => f ε + g ε := by
  classical
  obtain ⟨M, c, hc⟩ := hf
  obtain ⟨N, d, hd⟩ := hg
  have pad : ∀ (M L : ℕ) (c : ℕ → E) (ε : ℝ), M ≤ L →
      ∑ m ∈ Finset.range M, ε ^ m • c m = ∑ m ∈ Finset.range L, ε ^ m • (if m < M then c m else 0) := by
    intro M L c ε h
    rw [← Finset.sum_subset (Finset.range_mono h) fun m _ hm => by
      rw [ite_eq_right (by simpa using hm), smul_zero]]
    exact Finset.sum_congr rfl fun m hm => by rw [ite_eq_left (Finset.mem_range.mp hm)]
  refine ⟨max M N, fun m => (if m < M then c m else 0) + (if m < N then d m else 0), fun ε => ?_⟩
  beta_reduce
  rw [hc, hd, pad M _ c ε (le_max_left M N), pad N _ d ε (le_max_right M N), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => (smul_add _ _ _).symm

lemma IsPol.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} (h : ∀ i ∈ s, IsPol (f i)) : IsPol fun ε => ∑ i ∈ s, f i ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPol_const (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma IsPol.smul {f : ℝ → ℝ} {g : ℝ → E} (hf : IsPol f) (hg : IsPol g) : IsPol fun ε => f ε • g ε := by
  obtain ⟨M, c, hc⟩ := hf
  obtain ⟨N, d, hd⟩ := hg
  have h : (fun ε => f ε • g ε) = fun ε => ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range N, ε ^ (m + n) • (c m • d n) := by
    funext ε
    rw [hc, hd, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_smul, smul_smul, smul_eq_mul, pow_add]; congr 1; ring
  rw [h]
  exact IsPol.sum _ fun m _ => IsPol.sum _ fun n _ => isPol_mono _ _

lemma IsPol.clm {f : ℝ → E} (hf : IsPol f) (T : E →L[ℝ] F) : IsPol fun ε => T (f ε) := by
  obtain ⟨M, c, hc⟩ := hf
  refine ⟨M, fun m => T (c m), fun ε => ?_⟩
  beta_reduce
  rw [hc, map_sum]; exact Finset.sum_congr rfl fun m _ => map_smul _ _ _

lemma mono_isBigO {M m : ℕ} (hm : M ≤ m) (c : E) : (fun ε : ℝ => ε ^ m • c) =O[𝓝 0] fun ε : ℝ => ε ^ M := by
  refine IsBigO.of_bound ‖c‖ ?_
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
    have : Tendsto (fun ε : ℝ => |ε|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.eventually_le_const one_pos
  filter_upwards [h1] with ε hε
  rw [norm_smul, norm_pow, norm_pow, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hε hm) (norm_nonneg _)

end

lemma wc_isPol {q : ℕ} {f : ℝ → Seq} (hf : IsPol f) (i : ℕ) : IsPol fun ε => wc q (f ε) i := by
  unfold wc
  split_ifs
  · exact hf.clm (ev i)
  · exact isPol_const _
  · exact isPol_const _

lemma recMap_isPol {q : ℕ} {ρ : ℝ} {f : ℝ → Seq} (hf : IsPol f) : IsPol fun ε => recMap q ρ (ε, f ε) := by
  have hid : IsPol fun ε : ℝ => ε := by simpa using isPol_mono 1 (1 : ℝ)
  have hw' : ∀ i, IsPol fun ε => wc' q (f ε) i := fun i => by
    unfold wc'; split_ifs
    · exact isPol_const _
    · exact wc_isPol hf _
  have hsub : ∀ i, IsPol fun ε => wc q (f ε) i - ε * wc' q (f ε) i := fun i => by
    have h1 := (wc_isPol (q := q) hf i).add (((isPol_const (-1 : ℝ)).smul hid).smul (hw' i))
    refine (congrArg IsPol ?_).mp h1
    funext ε; simp only [smul_eq_mul]; ring
  exact (IsPol.sum _ fun i _ => (hsub i).smul ((hf.clm (shiftOp q i)).add (isPol_const (shiftConst q i)))).add
    ((hf.clm (tailOp q ρ)).add (isPol_const (tailConst q ρ)))

end DiscreteSmoothing.Limit
