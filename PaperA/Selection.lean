import PaperA.Exterior
import PaperA.Residue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The selection rule for integer orders (Theorem 4.2(1)), main part

`selection_core`: if `E² - z^{2k} g² = D² W(z²)` with `W` real monic of degree `k - 1`, `g` entire, even, real on the real line,
`g(0) = 1`, and all zeros of `g` are real, then `g` is the extremal function of order `k` and `E = E₁(k)`.
-/

open Complex Filter Topology Metric Set Polynomial

namespace DiscreteSmoothing.Limit

/-! ## Sine and cosine -/

lemma normSq_cos' (w : ℂ) : ‖Complex.cos w‖ ^ 2 = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have h : Complex.cos w = ((Real.cos w.re * Real.cosh w.im : ℝ) : ℂ) - ((Real.sin w.re * Real.sinh w.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im w, Complex.cos_add_mul_I]
    push_cast; ring
  have h2 : ‖Complex.cos w‖ ^ 2 = (Real.cos w.re * Real.cosh w.im) ^ 2 + (Real.sin w.re * Real.sinh w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, h, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [h2, mul_pow, mul_pow, Real.cosh_sq]
  linear_combination (Real.sinh w.im ^ 2) * Real.sin_sq_add_cos_sq w.re

lemma cos_upper (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖Complex.cos w‖ ^ 2 ≤ Real.cosh w.im ^ 2 := by
    rw [normSq_cos', Real.cosh_sq]; linarith [Real.cos_sq_le_one w.re]
  have h2 : ‖Complex.cos w‖ ≤ Real.cosh w.im := le_of_sq_le_sq h1 (Real.cosh_pos _).le
  refine h2.trans ?_
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_le_exp.mpr (by linarith [abs_nonneg w.im] : -|w.im| ≤ |w.im|)
  linarith

lemma cos_lower {w : ℂ} (h : 1 / 2 ≤ |Real.cos w.re| ∨ 1 / 2 ≤ |w.im|) : Real.exp |w.im| ≤ 8 * ‖Complex.cos w‖ := by
  have hn := norm_nonneg (Complex.cos w)
  have h1 := normSq_cos' w
  rcases le_or_gt (1 / 2) |w.im| with h2 | h2
  · have h3 : Real.sinh |w.im| ≤ ‖Complex.cos w‖ := by
      refine le_of_sq_le_sq ?_ hn
      rw [h1]
      have : Real.sinh |w.im| ^ 2 = Real.sinh w.im ^ 2 := by
        rcases abs_cases w.im with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> simp [Real.sinh_neg]
      rw [this]; nlinarith [sq_nonneg (Real.cos w.re)]
    have h4 : Real.exp (-|w.im|) ≤ Real.exp |w.im| / 2 := by
      have h5 : 2 ≤ Real.exp (2 * |w.im|) := by
        have := Real.add_one_le_exp (2 * |w.im|); linarith
      have h6 : Real.exp |w.im| = Real.exp (-|w.im|) * Real.exp (2 * |w.im|) := by rw [← Real.exp_add]; congr 1; ring
      rw [h6]; nlinarith [Real.exp_pos (-|w.im|)]
    rw [Real.sinh_eq] at h3
    linarith
  · have h3 := h.resolve_right (not_le.mpr h2)
    have h4 : 1 / 2 ≤ ‖Complex.cos w‖ := by
      refine le_of_sq_le_sq ?_ hn
      rw [h1, ← sq_abs (Real.cos w.re)]
      nlinarith [sq_nonneg (Real.sinh w.im), abs_nonneg (Real.cos w.re)]
    have h5 : Real.exp |w.im| ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_lt_d9]

/-- On a circle of radius `π m`, a point close to it has `|cos|` bounded below. -/
lemma circle_geom {z w : ℂ} {m : ℕ} {s : ℝ} (hs : |s| ≤ 2) (hz : ‖z‖ = m * Real.pi + s) (h3 : 6 ≤ ‖z‖) (hw : ‖w - z‖ ≤ 1 / 100) :
    1 / 2 ≤ |Real.cos (|w.re| - s)| ∨ 1 / 2 ≤ |w.im| := by
  have h1 : |w.re - z.re| ≤ 1 / 100 := by have := Complex.abs_re_le_norm (w - z); rw [Complex.sub_re] at this; linarith
  have h2 : |w.im - z.im| ≤ 1 / 100 := by have := Complex.abs_im_le_norm (w - z); rw [Complex.sub_im] at this; linarith
  rcases le_or_gt (51 / 100) |z.im| with h | h
  · right
    have := abs_sub_abs_le_abs_sub z.im w.im
    rw [abs_sub_comm] at this; linarith
  · left
    have h4 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, sq_abs]; ring
    have h5 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h6 : ‖z‖ - |z.re| ≤ 1 / 10 := by
      by_contra hc
      push Not at hc
      nlinarith [abs_nonneg z.re, abs_nonneg z.im]
    have h7 : |(|w.re| - |z.re|)| ≤ 1 / 100 := (abs_abs_sub_abs_le_abs_sub _ _).trans h1
    have h8 := abs_le.mp h7
    set δ : ℝ := |w.re| - s - m * Real.pi with hδ
    have h9 : |δ| ≤ 1 / 5 := by rw [abs_le]; constructor <;> linarith
    have h10 : |w.re| - s = δ + m * Real.pi := by rw [hδ]; ring
    rw [h10, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h11 := Real.one_sub_sq_div_two_le_cos (x := δ)
    have h12 : δ ^ 2 ≤ 1 / 25 := by rw [← sq_abs]; nlinarith [abs_nonneg δ]
    exact le_trans (by linarith) (le_abs_self _)

/-- The bounds near infinity. -/
lemma asymptotics {k : ℕ} (hk : 1 ≤ k) {W : ℝ[X]} (hW : W.Monic) (hWd : W.natDegree = k - 1) {E : ℝ} (hE : 0 < E) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (heven : ∀ z, g (-z) = g z) (h1 : g 0 = 1)
    (hid : ∀ z : ℂ, (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2)) :
    ∃ (R K : ℝ) (r₁ r₂ : ℕ → ℝ), 0 < R ∧ 0 < K ∧ Tendsto r₁ atTop atTop ∧ Tendsto r₂ atTop atTop ∧
      (∀ z : ℂ, R < ‖z‖ → ‖z ^ k * g z‖ ≤ K * Real.exp |z.im| ∧ ‖z ^ (k - 1) * (k * g z + z * deriv g z)‖ ≤ K * Real.exp |z.im|) ∧
      (∀ᶠ m in atTop, ∀ z : ℂ, ‖z‖ = r₁ m → Real.exp |z.im| ≤ K * ‖z ^ (k - 1) * (k * g z + z * deriv g z)‖) ∧
      (∀ᶠ m in atTop, ∀ z : ℂ, ‖z‖ = r₂ m → Real.exp |z.im| ≤ K * ‖z ^ k * g z‖) := by
  obtain ⟨R, T, σ, hR, hT, hσ, a, b, hcase⟩ := exterior hk hW hWd hE hg heven h1 hid
  have hπ := Real.pi_pos
  have hcp : Tendsto (fun m : ℕ => (m : ℝ) * Real.pi) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hπ
  have hsp : Tendsto (fun m : ℕ => (m : ℝ) * Real.pi + Real.pi / 2) atTop atTop := tendsto_atTop_add_const_right _ _ hcp
  have hπ2 : |Real.pi / 2| ≤ 2 := by rw [abs_of_pos (by positivity)]; linarith [Real.pi_lt_d2]
  -- the imaginary parts of `z` and `T z`
  have him : ∀ z, R < ‖z‖ → |(T z).im| ≤ |z.im| + 1 / 100 ∧ |z.im| ≤ |(T z).im| + 1 / 100 := by
    intro z hz
    have h2 : |(T z).im - z.im| ≤ 1 / 100 := by
      have := Complex.abs_im_le_norm (T z - z); rw [Complex.sub_im] at this; linarith [hT z hz]
    have h3 := abs_sub_abs_le_abs_sub (T z).im z.im
    have h4 := abs_sub_abs_le_abs_sub z.im (T z).im
    rw [abs_sub_comm z.im] at h4
    constructor <;> linarith
  have he : Real.exp (1 / 100) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 100 ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  have hup : ∀ z, R < ‖z‖ → Real.exp |(T z).im| ≤ 3 * Real.exp |z.im| := fun z hz => by
    refine (Real.exp_le_exp.mpr (him z hz).1).trans ?_
    rw [Real.exp_add, mul_comm]; gcongr
  have hdn : ∀ z, R < ‖z‖ → Real.exp |z.im| ≤ 3 * Real.exp |(T z).im| := fun z hz => by
    refine (Real.exp_le_exp.mpr (him z hz).2).trans ?_
    rw [Real.exp_add, mul_comm]; gcongr
  have hsin : ∀ w : ℂ, Complex.sin w = Complex.cos (w - Real.pi / 2) := fun w => (Complex.cos_sub_pi_div_two w).symm
  have hsim : ∀ w : ℂ, (w - Real.pi / 2).im = w.im := fun w => by
    have : ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hsre : ∀ w : ℂ, (w - Real.pi / 2).re = w.re - Real.pi / 2 := fun w => by
    have : ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.sub_re, Complex.ofReal_re]
  have cu : ∀ z, R < ‖z‖ → ‖Complex.cos (T z)‖ ≤ 3 * Real.exp |z.im| := fun z hz => (cos_upper _).trans (hup z hz)
  have su : ∀ z, R < ‖z‖ → ‖Complex.sin (T z)‖ ≤ 3 * Real.exp |z.im| := fun z hz => by
    rw [hsin]; refine (cos_upper _).trans ?_; rw [hsim]; exact hup z hz
  have cl : ∀ᶠ m : ℕ in atTop, ∀ z : ℂ, ‖z‖ = (m : ℝ) * Real.pi → R < ‖z‖ ∧ Real.exp |z.im| ≤ 24 * ‖Complex.cos (T z)‖ := by
    filter_upwards [hcp.eventually_gt_atTop (max R 6)] with m hm z hz
    have hzR : R < ‖z‖ := by rw [hz]; exact (le_max_left _ _).trans_lt hm
    have hz6 : 6 ≤ ‖z‖ := by rw [hz]; exact ((le_max_right _ _).trans_lt hm).le
    have h2 := circle_geom (z := z) (w := T z) (m := m) (s := 0) (by simp) (by rw [hz, add_zero]) hz6 (hT z hzR)
    rw [sub_zero, Real.cos_abs] at h2
    exact ⟨hzR, by linarith [cos_lower h2, hdn z hzR]⟩
  have sl : ∀ᶠ m : ℕ in atTop, ∀ z : ℂ, ‖z‖ = (m : ℝ) * Real.pi + Real.pi / 2 → R < ‖z‖ ∧ Real.exp |z.im| ≤ 24 * ‖Complex.sin (T z)‖ := by
    filter_upwards [hsp.eventually_gt_atTop (max R 6)] with m hm z hz
    have hzR : R < ‖z‖ := by rw [hz]; exact (le_max_left _ _).trans_lt hm
    have hz6 : 6 ≤ ‖z‖ := by rw [hz]; exact ((le_max_right _ _).trans_lt hm).le
    have h2 := circle_geom (z := z) (w := T z) (m := m) (s := Real.pi / 2) hπ2 hz hz6 (hT z hzR)
    have h3 : 1 / 2 ≤ |Real.cos (T z - Real.pi / 2).re| ∨ 1 / 2 ≤ |(T z - Real.pi / 2).im| := by
      rw [hsre, hsim]
      refine h2.imp_left fun h => ?_
      rw [Real.cos_sub_pi_div_two] at h ⊢
      rcases abs_cases (T z).re with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h
      · exact h
      · rwa [Real.sin_neg, abs_neg] at h
    have h4 := cos_lower h3
    rw [hsim, ← hsin] at h4
    exact ⟨hzR, by linarith [hdn z hzR]⟩
  have hnorm : ∀ c : ℂ, c ^ 2 = (E : ℂ) ^ 2 → ‖c‖ = E := fun c hc => by
    have h2 := congrArg norm hc
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hE.le] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) hE.le).mp h2
  -- the two cases have the same bounds
  have fin : ∀ (c : ℂ) (f f' : ℂ → ℂ), ‖c‖ = E → (∀ z, R < ‖z‖ → ‖f z‖ ≤ 3 * Real.exp |z.im| ∧ ‖f' z‖ ≤ 3 * Real.exp |z.im|) →
      (∀ z, R < ‖z‖ → ‖z ^ k * g z‖ = ‖c‖ * ‖f z‖ ∧ ‖z ^ (k - 1) * (k * g z + z * deriv g z)‖ = ‖σ z‖ * (‖c‖ * ‖f' z‖)) →
      (∀ z, R < ‖z‖ → ‖z ^ k * g z‖ ≤ (6 * E + 48 / E) * Real.exp |z.im| ∧
        ‖z ^ (k - 1) * (k * g z + z * deriv g z)‖ ≤ (6 * E + 48 / E) * Real.exp |z.im|) ∧
      (∀ z, R < ‖z‖ → Real.exp |z.im| ≤ 24 * ‖f' z‖ → Real.exp |z.im| ≤ (6 * E + 48 / E) * ‖z ^ (k - 1) * (k * g z + z * deriv g z)‖) ∧
      (∀ z, R < ‖z‖ → Real.exp |z.im| ≤ 24 * ‖f z‖ → Real.exp |z.im| ≤ (6 * E + 48 / E) * ‖z ^ k * g z‖) := by
    intro c f f' hc hb he
    have hE' : 0 < 48 / E := by positivity
    have hKE : ∀ y : ℝ, 0 ≤ y → 48 * y ≤ (6 * E + 48 / E) * (E * y) := fun y hy => by
      have : (6 * E + 48 / E) * (E * y) = 6 * E ^ 2 * y + 48 * y := by field_simp
      rw [this]; nlinarith [mul_nonneg (sq_nonneg E) hy]
    refine ⟨fun z hz => ?_, fun z hz h => ?_, fun z hz h => ?_⟩
    · obtain ⟨e1, e2⟩ := he z hz
      obtain ⟨b1, b2⟩ := hb z hz
      obtain ⟨_, s2⟩ := hσ z hz
      have hp := Real.exp_pos |z.im|
      rw [e1, e2, hc]
      constructor
      · calc E * ‖f z‖ ≤ E * (3 * Real.exp |z.im|) := by gcongr
          _ ≤ _ := by nlinarith [mul_pos hE hp, mul_pos hE' hp]
      · calc ‖σ z‖ * (E * ‖f' z‖) ≤ 2 * (E * (3 * Real.exp |z.im|)) := by gcongr
          _ ≤ _ := by nlinarith [mul_pos hE' hp]
    · obtain ⟨_, e2⟩ := he z hz
      obtain ⟨s1, _⟩ := hσ z hz
      rw [e2, hc]
      have h2 := hKE (‖σ z‖ * ‖f' z‖) (by positivity)
      calc _ ≤ 24 * ‖f' z‖ := h
        _ ≤ 48 * (‖σ z‖ * ‖f' z‖) := by nlinarith [norm_nonneg (f' z)]
        _ ≤ _ := h2
        _ = _ := by ring
    · obtain ⟨e1, _⟩ := he z hz
      rw [e1, hc]
      have h2 := hKE ‖f z‖ (norm_nonneg _)
      linarith [norm_nonneg (f z)]
  have hKpos : 0 < 6 * E + 48 / E := by positivity
  rcases hcase with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · obtain ⟨f1, f2, f3⟩ := fin a (fun z => Complex.cos (T z)) (fun z => Complex.sin (T z)) (hnorm a h3) (fun z hz => ⟨cu z hz, su z hz⟩)
      fun z hz => by rw [(h2 z hz).1, (h2 z hz).2]; simp
    exact ⟨R, _, _, _, hR, hKpos, hsp, hcp, f1, sl.mono fun m hm z hz => f2 z (hm z hz).1 (hm z hz).2,
      cl.mono fun m hm z hz => f3 z (hm z hz).1 (hm z hz).2⟩
  · obtain ⟨f1, f2, f3⟩ := fin b (fun z => Complex.sin (T z)) (fun z => Complex.cos (T z)) (hnorm b h3) (fun z hz => ⟨su z hz, cu z hz⟩)
      fun z hz => by rw [(h2 z hz).1, (h2 z hz).2]; simp
    exact ⟨R, _, _, _, hR, hKpos, hcp, hsp, f1, cl.mono fun m hm z hz => f2 z (hm z hz).1 (hm z hz).2,
      sl.mono fun m hm z hz => f3 z (hm z hz).1 (hm z hz).2⟩

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.asymptotics
