import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# A residue formula for quotients with simple zeros

`residue_sum`: for entire `N`, `M`, if all zeros of `M` are simple and none lies on the circle `|z| = R`, then
`(1/2πi) ∮ N/M = ∑ N(z)/M'(z)` over the zeros in the disc. `residue_limit`: if `|N/M| ≤ C/R²` on circles `|z| = R_m → ∞`, these sums
tend to `0`.
-/

open Complex Filter Topology Metric Set

namespace DiscreteSmoothing.Limit

/-- The zeros of `M` in a closed ball are finitely many if they are simple. -/
lemma finite_zeros {M : ℂ → ℂ} (hM : Differentiable ℂ M) (hs : ∀ z, M z = 0 → deriv M z ≠ 0) (R : ℝ) :
    {z : ℂ | ‖z‖ < R ∧ M z = 0}.Finite := by
  by_contra hinf
  have hsub : {z : ℂ | ‖z‖ < R ∧ M z = 0} ⊆ closedBall 0 R := fun z hz => by simpa using hz.1.le
  obtain ⟨x, _, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall (0 : ℂ) R) hsub
  have hfr : ∃ᶠ z in 𝓝[≠] x, M z = 0 := (accPt_iff_frequently_nhdsNE.mp hx).mono fun z hz => hz.2
  have hx0 : M x = 0 := by
    have h1 : Tendsto M (𝓝[≠] x) (𝓝 (M x)) := (hM.continuous.tendsto x).mono_left nhdsWithin_le_nhds
    by_contra hne
    exact hfr ((h1.eventually_ne hne).mono fun z hz h => hz h)
  exact hfr (((hM x).hasDerivAt.eventually_ne (hs x hx0) (c := 0)).mono fun z hz h => hz h)

/-- The local form of `N/M` at a simple zero of `M`. -/
lemma local_quotient {N M : ℂ → ℂ} (hN : Differentiable ℂ N) (hM : Differentiable ℂ M) {z : ℂ} (h0 : M z = 0) (h1 : deriv M z ≠ 0) :
    ∃ l : ℂ → ℂ, DifferentiableAt ℂ l z ∧ ∀ᶠ w in 𝓝[≠] z, N w / M w = N z / deriv M z * (w - z)⁻¹ + l w := by
  have hm : Differentiable ℂ (dslope M z) := fun w =>
    ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr hM.differentiableOn).differentiableAt univ_mem
  set c := N z / deriv M z with hc
  let n : ℂ → ℂ := fun w => N w - c * dslope M z w
  have hn : Differentiable ℂ n := hN.sub (hm.const_mul c)
  have hn0 : n z = 0 := by simp only [n, dslope_same, hc]; field_simp; ring
  have hdn : Differentiable ℂ (dslope n z) := fun w =>
    ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr hn.differentiableOn).differentiableAt univ_mem
  have hmz : dslope M z z ≠ 0 := by rw [dslope_same]; exact h1
  refine ⟨fun w => dslope n z w / dslope M z w, (hdn z).div (hm z) hmz, ?_⟩
  have h2 : ∀ᶠ w in 𝓝[≠] z, dslope M z w ≠ 0 := nhdsWithin_le_nhds ((hm z).continuousAt.eventually_ne hmz)
  filter_upwards [h2, self_mem_nhdsWithin] with w hw hwz
  have hwz' : w - z ≠ 0 := sub_ne_zero.mpr hwz
  have e1 : M w = (w - z) * dslope M z w := by
    rw [dslope_of_ne _ hwz, slope_def_field, h0]; field_simp; ring
  have e2 : N w - c * dslope M z w = (w - z) * dslope n z w := by
    rw [dslope_of_ne n hwz, slope_def_field, hn0]; simp only [n]; field_simp; ring
  rw [e1]
  field_simp
  linear_combination e2

theorem residue_sum {N M : ℂ → ℂ} (hN : Differentiable ℂ N) (hM : Differentiable ℂ M) (hs : ∀ z, M z = 0 → deriv M z ≠ 0) {R : ℝ}
    (hR : 0 < R) (hb : ∀ z : ℂ, ‖z‖ = R → M z ≠ 0) (Z : Finset ℂ) (hZ : ∀ z, z ∈ Z ↔ ‖z‖ < R ∧ M z = 0) :
    (∮ z in C(0, R), N z / M z) = 2 * Real.pi * I * ∑ z ∈ Z, N z / deriv M z := by
  classical
  have hloc : ∀ z, ∃ l : ℂ → ℂ, z ∈ Z → DifferentiableAt ℂ l z ∧ ∀ᶠ w in 𝓝[≠] z, N w / M w = N z / deriv M z * (w - z)⁻¹ + l w := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨l, h1, h2⟩ := local_quotient hN hM ((hZ z).mp hz).2 (hs z ((hZ z).mp hz).2)
      exact ⟨l, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose l hl using hloc
  let c : ℂ → ℂ := fun z => N z / deriv M z
  let S : ℂ → ℂ := fun w => ∑ z ∈ Z, c z * (w - z)⁻¹
  let F : ℂ → ℂ := fun w => if w ∈ Z then l w w - ∑ z ∈ Z.erase w, c z * (w - z)⁻¹ else N w / M w - S w
  have hterm : ∀ (s : Finset ℂ) (w : ℂ), w ∉ s → DifferentiableAt ℂ (fun w => ∑ z ∈ s, c z * (w - z)⁻¹) w := fun s w hw => by
    refine DifferentiableAt.fun_sum fun z hz => ?_
    refine ((differentiableAt_id.sub_const z).inv ?_).const_mul _
    exact sub_ne_zero.mpr fun h => hw (by rw [show w = z from h]; exact hz)
  have hF : ∀ w : ℂ, ‖w‖ ≤ R → DifferentiableAt ℂ F w := by
    intro w hw
    by_cases hwZ : w ∈ Z
    · obtain ⟨h1, h2⟩ := hl w hwZ
      refine (h1.sub (hterm (Z.erase w) w (Finset.notMem_erase w Z))).congr_of_eventuallyEq ?_
      have h3 : ∀ᶠ v in 𝓝[≠] w, v ∉ Z := by
        have : ∀ᶠ v in 𝓝 w, v ∉ Z.erase w :=
          (Z.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using Finset.notMem_erase w Z)
        filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with v hv hvw h
        exact hv (Finset.mem_erase.mpr ⟨hvw, h⟩)
      have h4 : ∀ᶠ v in 𝓝[≠] w, F v = l w v - ∑ z ∈ Z.erase w, c z * (v - z)⁻¹ := by
        filter_upwards [h2, h3] with v hv hvZ
        simp only [F, hvZ, ite_false, S]
        rw [hv, ← Finset.add_sum_erase Z _ hwZ]; simp only [c]; ring
      rw [eventually_nhdsWithin_iff] at h4
      filter_upwards [h4] with v hv
      by_cases hvw : v = w
      · subst hvw; simp only [F, hwZ, ite_true, Pi.sub_apply]
      · rw [hv hvw]; rfl
    · have hMw : M w ≠ 0 := by
        rcases hw.lt_or_eq with h | h
        · exact fun h0 => hwZ ((hZ w).mpr ⟨h, h0⟩)
        · exact hb w h
      refine (((hN w).div (hM w) hMw).sub (hterm Z w hwZ)).congr_of_eventuallyEq ?_
      have : ∀ᶠ v in 𝓝 w, v ∉ Z := Z.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hwZ)
      filter_upwards [this] with v hv
      simp only [F, hv, ite_false, S, Pi.sub_apply, Pi.div_apply]
  have h0 : (∮ z in C(0, R), F z) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le countable_empty
      (fun w hw => (hF w (by simpa using hw)).continuousAt.continuousWithinAt) fun w hw => hF w ?_
    have : w ∈ ball (0 : ℂ) R := hw.1
    simpa using (mem_ball_zero_iff.mp this).le
  have hsph : ∀ w ∈ sphere (0 : ℂ) R, w ∉ Z := fun w hw h => by
    have h1 := ((hZ w).mp h).1
    have h2 : ‖w‖ = R := by simpa using hw
    linarith
  have h1 : (∮ z in C(0, R), F z) = ∮ z in C(0, R), (N z / M z - S z) :=
    circleIntegral.integral_congr hR.le fun w hw => by simp only [F, hsph w hw, ite_false]
  have hci1 : CircleIntegrable (fun z => N z / M z) 0 R := ContinuousOn.circleIntegrable hR.le fun w hw =>
    ((hN w).continuousAt.div (hM w).continuousAt (hb w (by simpa using hw))).continuousWithinAt
  have hci2 : ∀ z ∈ Z, CircleIntegrable (fun w => c z * (w - z)⁻¹) 0 R := fun z hz => ContinuousOn.circleIntegrable hR.le fun w hw => by
    have h2 : w - z ≠ 0 := sub_ne_zero.mpr fun h => hsph w hw (by rw [h]; exact hz)
    have h3 : DifferentiableAt ℂ (fun w => c z * (w - z)⁻¹) w := ((differentiableAt_id.sub_const z).inv h2).const_mul _
    exact h3.continuousAt.continuousWithinAt
  have hciS : CircleIntegrable S 0 R := ContinuousOn.circleIntegrable hR.le fun w hw =>
    (hterm Z w (hsph w hw)).continuousAt.continuousWithinAt
  rw [h1, circleIntegral.integral_sub hci1 hciS, sub_eq_zero] at h0
  rw [h0]
  simp only [S]
  rw [circleIntegral.integral_fun_sum hci2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball (by simpa using ((hZ z).mp hz).1)]
  simp only [c]; ring

/-- On circles with `|N/M| ≤ C/R²` the residue sums tend to `0`. -/
theorem residue_limit {N M : ℂ → ℂ} (hN : Differentiable ℂ N) (hM : Differentiable ℂ M) (hs : ∀ z, M z = 0 → deriv M z ≠ 0) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {C : ℝ} (hb : ∀ᶠ m in atTop, ∀ z : ℂ, ‖z‖ = r m → M z ≠ 0 ∧ ‖N z / M z‖ ≤ C / r m ^ 2)
    (Z : ℕ → Finset ℂ) (hZ : ∀ m z, z ∈ Z m ↔ ‖z‖ < r m ∧ M z = 0) :
    Tendsto (fun m => ∑ z ∈ Z m, N z / deriv M z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m => C / r m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hb, hr.eventually_gt_atTop 0] with m hm hr0
  have h2 := residue_sum hN hM hs hr0 (fun z hz => (hm z hz).1) (Z m) (hZ m)
  have h3 := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c := 0) hr0.le (f := fun z => N z / M z) (C := C / r m ^ 2)
    fun z hz => (hm z (by simpa using hz)).2
  rw [h2, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul] at h3
  refine h3.trans (le_of_eq ?_)
  field_simp

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.residue_limit
