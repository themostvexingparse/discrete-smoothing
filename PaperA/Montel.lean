import PaperA.ExpType
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Compactness and zeros of limits

* `montel`: a sequence of entire functions of exponential type at most `1`, bounded by one constant on the real line, has a
  subsequence that converges locally uniformly on `ℂ` (by the Taylor coefficients).
* `hurwitz`: a zero of a locally uniform limit that is not identically zero is a limit of zeros.
-/

open Complex Filter Topology

namespace DiscreteSmoothing.Limit

/-- Taylor coefficients at `0`. -/
noncomputable def taylorC (g : ℂ → ℂ) (j : ℕ) : ℂ := (j.factorial : ℂ)⁻¹ * iteratedDeriv j g 0

lemma taylorC_hasSum {g : ℂ → ℂ} (h : Differentiable ℂ g) (z : ℂ) : HasSum (fun j => taylorC g j * z ^ j) (g z) := by
  have := Complex.hasSum_taylorSeries_of_entire h 0 z
  simp only [sub_zero, smul_eq_mul] at this
  refine this.congr_fun ?_ |> id
  intro j; unfold taylorC; ring

lemma taylorC_bound {g : ℂ → ℂ} (h : ExpTypeLE 1 g) {M : ℝ} (hM : ∀ x : ℝ, ‖g x‖ ≤ M) {R : ℝ} (hR : 0 < R) (j : ℕ) :
    ‖taylorC g j‖ ≤ M * Real.exp R / R ^ j := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := g) (c := 0) (R := R) (C := M * Real.exp R) j hR
    h.diff.diffContOnCl (fun z hz => by
      refine (h.norm_le zero_le_one hM z).trans ?_
      have : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans (by simpa using hz.le)
      rw [one_mul]; gcongr)
  unfold taylorC
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [inv_mul_le_iff₀ hf]
  refine h1.trans (le_of_eq ?_)
  ring

/-- **Compactness.** -/
theorem montel {M : ℝ} (g : ℕ → ℂ → ℂ) (h : ∀ m, ExpTypeLE 1 (g m)) (hM : ∀ m, ∀ x : ℝ, ‖g m x‖ ≤ M) :
    ∃ (G : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ ExpTypeLE 1 G ∧ (∀ x : ℝ, ‖G x‖ ≤ M) ∧
      TendstoLocallyUniformly (fun m => g (φ m)) G atTop := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hcomp : IsCompact (Set.univ.pi fun _ : ℕ => Metric.closedBall (0 : ℂ) (M * Real.exp 1)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨c, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun m => taylorC (g m)) fun m j _ => by
    have := taylorC_bound (h m) (hM m) one_pos j
    simpa using this
  have hcj : ∀ j, Tendsto (fun m => taylorC (g (φ m)) j) atTop (𝓝 (c j)) := fun j =>
    (tendsto_pi_nhds.mp hlim) j
  have hcb : ∀ {R : ℝ}, 0 < R → ∀ j, ‖c j‖ ≤ M * Real.exp R / R ^ j := fun hR j =>
    le_of_tendsto (hcj j).norm (Eventually.of_forall fun m => taylorC_bound (h _) (hM _) hR j)
  let G : ℂ → ℂ := fun z => ∑' j, c j * z ^ j
  have hgeo : ∀ ρ : ℝ, 0 ≤ ρ → Summable fun j : ℕ => 2 * (M * Real.exp (ρ + 1)) * (ρ / (ρ + 1)) ^ j := fun ρ hρ =>
    (summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one (by linarith)]; linarith)).mul_left _
  have hdom : ∀ ρ : ℝ, 0 ≤ ρ → ∀ m j, ‖taylorC (g (φ m)) j - c j‖ * ρ ^ j ≤
      2 * (M * Real.exp (ρ + 1)) * (ρ / (ρ + 1)) ^ j := by
    intro ρ hρ m j
    have h1 := taylorC_bound (h (φ m)) (hM (φ m)) (show 0 < ρ + 1 by linarith) j
    have h2 := hcb (show 0 < ρ + 1 by linarith) j
    calc _ ≤ (‖taylorC (g (φ m)) j‖ + ‖c j‖) * ρ ^ j := by gcongr; exact norm_sub_le _ _
      _ ≤ (M * Real.exp (ρ + 1) / (ρ + 1) ^ j + M * Real.exp (ρ + 1) / (ρ + 1) ^ j) * ρ ^ j := by gcongr
      _ = _ := by rw [div_pow]; ring
  have hGs : ∀ z : ℂ, Summable fun j => c j * z ^ j := by
    intro z
    refine Summable.of_norm_bounded (hgeo ‖z‖ (norm_nonneg z)) fun j => ?_
    rw [norm_mul, norm_pow]
    have h2 := hcb (show 0 < ‖z‖ + 1 by positivity) j
    calc _ ≤ M * Real.exp (‖z‖ + 1) / (‖z‖ + 1) ^ j * ‖z‖ ^ j := by gcongr
      _ = M * Real.exp (‖z‖ + 1) * (‖z‖ / (‖z‖ + 1)) ^ j := by rw [div_pow]; ring
      _ ≤ _ := by
        have : 0 ≤ M * Real.exp (‖z‖ + 1) * (‖z‖ / (‖z‖ + 1)) ^ j := by positivity
        linarith
  have hbound : ∀ ρ : ℝ, 0 ≤ ρ → ∀ m, ∀ z : ℂ, ‖z‖ ≤ ρ →
      ‖g (φ m) z - G z‖ ≤ ∑' j, ‖taylorC (g (φ m)) j - c j‖ * ρ ^ j := by
    intro ρ hρ m z hz
    have h1 := (taylorC_hasSum (h (φ m)).diff z).sub (hGs z).hasSum
    have hs : Summable fun j => ‖taylorC (g (φ m)) j - c j‖ * ρ ^ j :=
      Summable.of_nonneg_of_le (fun j => by positivity) (hdom ρ hρ m) (hgeo ρ hρ)
    rw [← h1.tsum_eq]
    refine tsum_of_norm_bounded hs.hasSum fun j => ?_
    rw [← sub_mul, norm_mul, norm_pow]
    gcongr
  have hzero : ∀ ρ : ℝ, 0 ≤ ρ → Tendsto (fun m => ∑' j, ‖taylorC (g (φ m)) j - c j‖ * ρ ^ j) atTop (𝓝 0) := by
    intro ρ hρ
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun m j => ‖taylorC (g (φ m)) j - c j‖ * ρ ^ j) (g := fun _ => (0 : ℝ)) (hgeo ρ hρ) (fun j => by
        have h1 := ((hcj j).sub_const (c j)).norm.mul_const (ρ ^ j)
        simpa using h1) (Eventually.of_forall fun m j => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hdom ρ hρ m j)
    simpa using this
  have hloc : TendstoLocallyUniformly (fun m => g (φ m)) G atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε z
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ?_⟩
    filter_upwards [(hzero (‖z‖ + 1) (by positivity)).eventually (gt_mem_nhds hε)] with m hm w hw
    rw [dist_comm, dist_eq_norm]
    refine (hbound _ (by positivity) m w ?_).trans_lt hm
    have h1 := norm_sub_norm_le w z
    have h2 := mem_ball_iff_norm.mp hw
    linarith
  have hpt : ∀ z, Tendsto (fun m => g (φ m) z) atTop (𝓝 (G z)) := fun z =>
    (tendstoLocallyUniformlyOn_univ.mpr hloc).tendsto_at (Set.mem_univ z)
  refine ⟨G, φ, hφ, ⟨?_, fun ε hε => ⟨M, fun z => ?_⟩⟩, fun x => ?_, hloc⟩
  · rw [← differentiableOn_univ]
    exact (tendstoLocallyUniformlyOn_univ.mpr hloc).differentiableOn
      (Eventually.of_forall fun m => (h (φ m)).diff.differentiableOn) isOpen_univ
  · refine le_of_tendsto (hpt z).norm (Eventually.of_forall fun m => ((h (φ m)).norm_le zero_le_one (hM _) z).trans ?_)
    have := Complex.abs_im_le_norm z
    have h1 : 1 * |z.im| ≤ (1 + ε) * ‖z‖ := by nlinarith [norm_nonneg z]
    gcongr
  · exact le_of_tendsto (hpt x).norm (Eventually.of_forall fun m => hM _ x)

/-- **Zeros of limits (Hurwitz).** -/
theorem hurwitz {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hF : ∀ m, Differentiable ℂ (F m)) (hG : Differentiable ℂ G)
    (hlim : TendstoLocallyUniformly F G atTop) {w : ℂ} (hw : G w ≠ 0) {z : ℂ} (hz : G z = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m in atTop, ∃ y ∈ Metric.ball z r, F m y = 0 := by
  -- a circle around `z` of radius less than `r` on which `G` has no zero
  obtain ⟨s, hs0, hsr, hs⟩ : ∃ s, 0 < s ∧ s < r ∧ ∀ y ∈ Metric.sphere z s, G y ≠ 0 := by
    have han : AnalyticOnNhd ℂ G Set.univ := fun y _ => hG.analyticAt y
    rcases (hG.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) h1
      exact absurd (this (Set.mem_univ w)) hw
    · rw [eventually_nhdsWithin_iff] at h1
      obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.mp h1
      refine ⟨min ε r / 2, by positivity, ?_, fun y hy => ?_⟩
      · have := min_le_right ε r; linarith
      · have h3 : dist y z = min ε r / 2 := hy
        have h4 : 0 < min ε r := lt_min hε hr
        refine h2 (by rw [h3]; have := min_le_left ε r; linarith) ?_
        rintro rfl
        rw [dist_self] at h3; linarith
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere z s).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hs0.le)
    hG.continuous.norm.continuousOn
  set μ := ‖G y₀‖ with hμ
  have hμ0 : 0 < μ := norm_pos_iff.mpr (hs y₀ hy₀)
  have hunif : TendstoUniformlyOn F G atTop (Metric.closedBall z s) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall z s)).mp
      hlim.tendstoLocallyUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  filter_upwards [hunif (μ / 3) (by positivity)] with m hm
  by_contra hno
  push Not at hno
  have hne : ∀ y ∈ Metric.closedBall z s, F m y ≠ 0 := fun y hy =>
    hno y (Metric.closedBall_subset_ball hsr hy)
  have hsph : ∀ y ∈ Metric.sphere z s, ‖(F m y)⁻¹‖ ≤ (2 * μ / 3)⁻¹ := by
    intro y hy
    have h1 := hm y (Metric.sphere_subset_closedBall hy)
    rw [dist_eq_norm] at h1
    have h2 : μ ≤ ‖G y‖ := hmin hy
    have h3 := norm_sub_norm_le (G y) (F m y)
    rw [norm_inv]
    gcongr
    linarith
  have hd : DiffContOnCl ℂ (fun y => (F m y)⁻¹) (Metric.ball z s) := by
    refine ⟨fun y hy => ((hF m y).inv (hne y (Metric.ball_subset_closedBall hy))).differentiableWithinAt, ?_⟩
    rw [closure_ball z hs0.ne']
    exact (hF m).continuous.continuousOn.inv₀ hne
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd (C := (2 * μ / 3)⁻¹)
    (by rw [frontier_ball z hs0.ne']; exact hsph) (subset_closure (Metric.mem_ball_self hs0))
  have h1 := hm z (Metric.mem_closedBall_self hs0.le)
  rw [hz, dist_zero_left] at h1
  have h2 : 0 < ‖F m z‖ := norm_pos_iff.mpr (hne z (Metric.mem_closedBall_self hs0.le))
  rw [norm_inv, inv_le_inv₀ h2 (by positivity)] at hmax
  linarith

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.montel
#print axioms DiscreteSmoothing.Limit.hurwitz
