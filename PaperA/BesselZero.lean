import PaperA.BesselSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The first peak of `s^{a/2} F(s)` (for Theorem 4.3)
-/

open Filter Topology Set

namespace DiscreteSmoothing.Limit

section
variable {a : ℝ} (ha : 0 < a)
include ha

lemma FF_cont : Continuous (FF a) :=
  continuous_iff_continuousAt.mpr fun s => (Fw_deriv (by linarith : 0 < a + 1 / 2) one_two s).continuousAt

lemma GG_cont : Continuous (GG a) :=
  continuous_iff_continuousAt.mpr fun s => (Fw_deriv (by linarith : 0 < a + 1 / 2) (w_two (a / 2)) s).continuousAt

/-- `y = s^{a/2} F`, `y' = s^{a/2-1} G`. -/
lemma y_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt (fun s : ℝ => s ^ (a / 2) * FF a s) (s ^ (a / 2 - 1) * GG a s) s := by
  refine ((Real.hasDerivAt_rpow_const (p := a / 2) (Or.inl hs.ne')).mul (FG_sys ha hs).1).congr_deriv ?_
  have e : s ^ (a / 2) = s ^ (a / 2 - 1) * s := by rw [← Real.rpow_add_one hs.ne']; congr 1; ring
  rw [e]; field_simp; ring

/-- `H = s^{(a-1)/2} G`. -/
lemma H_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt (fun s : ℝ => s ^ ((a - 1) / 2) * GG a s)
    (-((s - a * (a - 1)) / (4 * s)) * (s ^ ((a - 1) / 2) * FF a s)) s := by
  refine ((Real.hasDerivAt_rpow_const (p := (a - 1) / 2) (Or.inl hs.ne')).mul (FG_sys ha hs).2).congr_deriv ?_
  have e : s ^ ((a - 1) / 2) = s ^ ((a - 1) / 2 - 1) * s := by rw [← Real.rpow_add_one hs.ne']; congr 1; ring
  rw [e]; field_simp; ring

lemma y_mono {σ : ℝ} (hG : ∀ s, 0 ≤ s → s < σ → 0 < GG a s) : StrictMonoOn (fun s : ℝ => s ^ (a / 2) * FF a s) (Icc 0 σ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 σ) ((Real.continuous_rpow_const (by positivity)).mul (FF_cont ha)).continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(y_deriv ha hs.1).deriv]
  exact mul_pos (Real.rpow_pos_of_pos hs.1 _) (hG s hs.1.le hs.2)

lemma F_pos {σ : ℝ} (hG : ∀ s, 0 ≤ s → s < σ → 0 < GG a s) {s : ℝ} (hs : 0 ≤ s) (hsσ : s ≤ σ) : 0 < FF a s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [FF_zero]; exact one_pos
  · have h := y_mono ha hG ⟨le_rfl, hs.le.trans hsσ⟩ ⟨hs.le, hsσ⟩ hs
    simp only [Real.zero_rpow (by positivity : a / 2 ≠ 0), zero_mul] at h
    exact pos_of_mul_pos_right h (Real.rpow_pos_of_pos hs _).le

lemma pos_before {σ : ℝ} (h : ∀ s, 0 ≤ s → s < σ → GG a s ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hsσ : s < σ) : 0 < GG a s := by
  by_contra hn
  push Not at hn
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs (GG_cont ha).continuousOn (show (0 : ℝ) ∈ Icc (GG a s) (GG a 0) from
    ⟨hn, by rw [GG_zero]; positivity⟩)
  exact h u hu.1 (hu.2.trans_lt hsσ) hu0

lemma exists_zero : ∃ s, 0 ≤ s ∧ GG a s = 0 := by
  by_contra hcon
  push Not at hcon
  have hG : ∀ s, 0 ≤ s → 0 < GG a s := fun s hs => pos_before ha (σ := s + 1) (fun u hu _ => hcon u hu) hs (by linarith)
  set c := a * (a - 1) with hc
  set S := 2 * |c| + 1 with hS
  have hS0 : 0 < S := by positivity
  set y1 := S ^ (a / 2) * FF a S with hy1
  have hFp : ∀ s, 0 ≤ s → 0 < FF a s := fun s hs => F_pos ha (σ := s) (fun u hu _ => hG u hu) hs le_rfl
  have hy1p : 0 < y1 := mul_pos (Real.rpow_pos_of_pos hS0 _) (hFp S hS0.le)
  let K : ℝ → ℝ := fun s => s ^ ((a - 1) / 2) * GG a s + y1 / 4 * Real.sqrt s
  have hKd : ∀ s, 0 < s → HasDerivAt K (-((s - c) / (4 * s)) * (s ^ ((a - 1) / 2) * FF a s) + y1 / 4 * (1 / (2 * Real.sqrt s))) s :=
    fun s hs => (H_deriv ha hs).add ((Real.hasDerivAt_sqrt hs.ne').const_mul _)
  have hK : AntitoneOn K (Ici S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici S) (fun s hs => (hKd s (hS0.trans_le hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hKd s (hS0.trans_le (interior_subset hs))).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hsS : S ≤ s := interior_subset hs
    have hs0 : 0 < s := hS0.trans_le hsS
    rw [(hKd s hs0).deriv]
    have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have h1 : y1 ≤ s ^ (a / 2) * FF a s :=
      (y_mono ha (σ := s) fun u hu _ => hG u hu).monotoneOn ⟨hS0.le, hsS⟩ ⟨hs0.le, le_rfl⟩ hsS
    have h2 : s ^ ((a - 1) / 2) * FF a s = s ^ (a / 2) * FF a s / Real.sqrt s := by
      have : s ^ (a / 2) = s ^ ((a - 1) / 2) * Real.sqrt s := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs0]; congr 1; ring
      rw [this]; field_simp
    have h3 : 1 / 8 ≤ (s - c) / (4 * s) := by
      rw [le_div_iff₀ (by positivity)]
      have := le_abs_self c
      rw [hS] at hsS; linarith
    have h4 : 1 / 8 * (y1 / Real.sqrt s) ≤ (s - c) / (4 * s) * (s ^ (a / 2) * FF a s / Real.sqrt s) := by
      refine mul_le_mul h3 (div_le_div_of_nonneg_right h1 hsq.le) (by positivity) ((by norm_num : (0 : ℝ) ≤ 1 / 8).trans h3)
    rw [h2]
    have h5 : y1 / 4 * (1 / (2 * Real.sqrt s)) = 1 / 8 * (y1 / Real.sqrt s) := by field_simp; ring
    rw [h5]; linarith
  set r := 4 * |K S| / y1 + 1 with hr
  have hr0 : 0 < r := by positivity
  have h6 := hK (Set.self_mem_Ici) (show S + r ^ 2 ∈ Ici S from by simp only [mem_Ici]; nlinarith) (by nlinarith)
  have h7 : r ≤ Real.sqrt (S + r ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h8 : 0 < (S + r ^ 2) ^ ((a - 1) / 2) * GG a (S + r ^ 2) := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (hG _ (by positivity))
  have h9 : y1 / 4 * r = |K S| + y1 / 4 := by rw [hr]; field_simp
  have h10 : y1 / 4 * r ≤ y1 / 4 * Real.sqrt (S + r ^ 2) := by gcongr
  have h11 : K (S + r ^ 2) = (S + r ^ 2) ^ ((a - 1) / 2) * GG a (S + r ^ 2) + y1 / 4 * Real.sqrt (S + r ^ 2) := rfl
  have := le_abs_self (K S)
  linarith

/-- The first zero of `G`. -/
theorem first_zero : ∃ s₀ : ℝ, 0 < s₀ ∧ GG a s₀ = 0 ∧ (∀ s, 0 ≤ s → s < s₀ → 0 < GG a s) ∧ (∀ s, 0 ≤ s → s ≤ s₀ → 0 < FF a s) ∧
    a * (a - 1) < s₀ ∧ ∀ᶠ s in 𝓝[>] s₀, GG a s < 0 := by
  let Z : Set ℝ := Ici 0 ∩ GG a ⁻¹' {0}
  have hZc : IsClosed Z := isClosed_Ici.inter ((isClosed_singleton).preimage (GG_cont ha))
  have hZn : Z.Nonempty := by obtain ⟨s, h1, h2⟩ := exists_zero ha; exact ⟨s, h1, h2⟩
  have hZb : BddBelow Z := ⟨0, fun s hs => hs.1⟩
  obtain ⟨h0, hz⟩ := hZc.csInf_mem hZn hZb
  set s₀ := sInf Z with hs₀
  have hz' : GG a s₀ = 0 := hz
  have hp : 0 < s₀ := lt_of_le_of_ne h0 fun h => by
    rw [← h, GG_zero] at hz'; linarith
  have hG : ∀ s, 0 ≤ s → s < s₀ → 0 < GG a s := fun s hs hss =>
    pos_before ha (fun u hu huσ hu0 => absurd (csInf_le hZb ⟨hu, hu0⟩) (not_le.mpr huσ)) hs hss
  have hF : ∀ s, 0 ≤ s → s ≤ s₀ → 0 < FF a s := fun s hs hss => F_pos ha hG hs hss
  have hc : a * (a - 1) < s₀ := by
    by_contra hn
    push Not at hn
    have h1 : MonotoneOn (fun s : ℝ => s ^ ((a - 1) / 2) * GG a s) (Icc (s₀ / 2) s₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs => (H_deriv ha (by linarith [hs.1])).continuousAt.continuousWithinAt)
        (fun s hs => (H_deriv ha (by rw [interior_Icc] at hs; linarith [hs.1])).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Icc] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      rw [(H_deriv ha hs0).deriv]
      refine mul_nonneg ?_ (mul_nonneg (Real.rpow_nonneg hs0.le _) (hF s hs0.le hs.2.le).le)
      rw [neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by positivity)
    have h2 := h1 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : s₀ / 2 ≤ s₀)
    simp only [hz', mul_zero] at h2
    have h3 := mul_pos (Real.rpow_pos_of_pos (half_pos hp) ((a - 1) / 2)) (hG (s₀ / 2) (by linarith) (by linarith))
    linarith
  refine ⟨s₀, hp, hz', hG, hF, hc, ?_⟩
  have hd := (FG_sys ha hp).2
  set d := ((1 - a + a * 0 * s₀) / 2 * GG a s₀ - (1 * s₀ - a * (a - 1)) / 4 * FF a s₀) / (s₀ * (1 - 0 * s₀)) with hdd
  have hd0 : d < 0 := by
    rw [hdd, hz']
    refine div_neg_of_neg_of_pos ?_ (by simpa using hp)
    have := mul_pos (by linarith : 0 < (1 * s₀ - a * (a - 1)) / 4) (hF s₀ hp.le le_rfl)
    linarith
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).eventually_lt_const hd0
  have h2 := h1.filter_mono (nhdsGT_le_nhdsNE s₀)
  filter_upwards [h2, self_mem_nhdsWithin] with s hs hss
  rw [slope_def_field, hz', sub_zero] at hs
  exact (div_neg_iff.mp hs).resolve_left (fun h => absurd h.2 (not_lt.mpr (sub_pos.mpr hss).le)) |>.1

end

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.first_zero
