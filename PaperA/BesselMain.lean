import PaperA.BesselBounds
import PaperA.LowOrders
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Theorem 4.3 (bounds by Bessel functions), final form

The Bessel function is Mathlib's `Complex.besselJ`.
-/

open Filter Topology Set

namespace DiscreteSmoothing.Limit

/-- `2^{a-1/2} Γ(a + 1/2) √x J_{a-1/2}(x)`. -/
noncomputable def psiB (a x : ℝ) : ℝ :=
  2 ^ (a - 1 / 2) * Real.Gamma (a + 1 / 2) * Real.sqrt x * (Complex.besselJ ((a - 1 / 2 : ℝ) : ℂ) (x : ℂ)).re

lemma fc_gamma {b : ℝ} (hb : 0 < b) (m : ℕ) : fc b m = Real.Gamma b * ((-(1 / 4)) ^ m / (m.factorial * Real.Gamma (b + m))) := by
  induction m with
  | zero => have := (Real.Gamma_pos_of_pos hb).ne'; simp [fc]; field_simp
  | succ m ih =>
    have h1 : 0 < b + m := by positivity
    have h2 : Real.Gamma (b + ((m + 1 : ℕ) : ℝ)) = (b + m) * Real.Gamma (b + m) := by
      rw [← Real.Gamma_add_one h1.ne']; congr 1; push_cast; ring
    rw [fc, ih, h2, Nat.factorial_succ, pow_succ]
    have h3 := (Real.Gamma_pos_of_pos h1).ne'
    have h4 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    push_cast
    field_simp
    ring

/-- `J_{a-1/2}(x) = (x/2)^{a-1/2} F(x²)/Γ(a + 1/2)`. -/
lemma besselJ_eq {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    Complex.besselJ ((a - 1 / 2 : ℝ) : ℂ) (x : ℂ) = (((x / 2) ^ (a - 1 / 2) * FF a (x ^ 2) / Real.Gamma (a + 1 / 2) : ℝ) : ℂ) := by
  have hb : 0 < a + 1 / 2 := by linarith
  have hΓ := (Real.Gamma_pos_of_pos hb).ne'
  have h1 : Complex.regularizedHGFun 0 {(((a - 1 / 2 : ℝ) : ℂ) + 1)} (-((x : ℂ) / 2) ^ 2) = ((FF a (x ^ 2) / Real.Gamma (a + 1 / 2) : ℝ) : ℂ) := by
    rw [Complex.regularizedHGFun, FormalMultilinearSeries.sum]
    have h2 : FF a (x ^ 2) / Real.Gamma (a + 1 / 2) = ∑' m, 1 * fc (a + 1 / 2) m * (x ^ 2) ^ m / Real.Gamma (a + 1 / 2) := by
      rw [tsum_div_const]; rfl
    rw [h2, Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    rw [fc_gamma hb]
    have h3 : ((a - 1 / 2 : ℝ) : ℂ) + 1 + m = ((a + 1 / 2 + m : ℝ) : ℂ) := by push_cast; ring
    simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq, Complex.regularizedHGFunCoeff, Multiset.map_zero,
      Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton, h3, Complex.Gamma_ofReal, smul_eq_mul]
    have h4 : (-((x : ℂ) / 2) ^ 2) ^ m = ((((-(1 / 4)) ^ m * (x ^ 2) ^ m : ℝ)) : ℂ) := by rw [← mul_pow]; push_cast; congr 1; ring
    rw [h4]
    have h5 : 1 * (Real.Gamma (a + 1 / 2) * ((-(1 / 4)) ^ m / (m.factorial * Real.Gamma (a + 1 / 2 + m)))) * (x ^ 2) ^ m / Real.Gamma (a + 1 / 2) =
        1 / (m.factorial * Real.Gamma (a + 1 / 2 + m)) * ((-(1 / 4)) ^ m * (x ^ 2) ^ m) := by field_simp
    rw [h5]; push_cast; ring
  rw [Complex.besselJ, h1]
  have h6 : ((x : ℂ) / 2) ^ (((a - 1 / 2 : ℝ)) : ℂ) = (((x / 2) ^ (a - 1 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  rw [h6, ← Complex.ofReal_mul, mul_div_assoc]

lemma psiB_eq {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) : psiB a x = (x ^ 2) ^ (a / 2) * FF a (x ^ 2) := by
  have hΓ := (Real.Gamma_pos_of_pos (by linarith : 0 < a + 1 / 2)).ne'
  have e1 : (x ^ 2) ^ (a / 2) = 2 ^ (a - 1 / 2) * Real.sqrt x * (x / 2) ^ (a - 1 / 2) := by
    rw [mul_right_comm, ← Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel₀ _ (two_ne_zero), Real.sqrt_eq_rpow, ← Real.rpow_add hx,
      ← Real.rpow_two, ← Real.rpow_mul hx.le]
    congr 1; ring
  unfold psiB
  rw [besselJ_eq ha hx, Complex.ofReal_re, e1]
  field_simp

lemma psiB_deriv {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) : deriv (psiB a) x = (x ^ 2) ^ (a / 2 - 1) * (2 * x) * GG a (x ^ 2) := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 2) ^ (a / 2) * FF a (x ^ 2)) ((x ^ 2) ^ (a / 2 - 1) * GG a (x ^ 2) * (2 * x)) x :=
    HasDerivAt.comp x (y_deriv ha (by positivity : 0 < x ^ 2)) h1
  have h3 : psiB a =ᶠ[𝓝 x] fun x : ℝ => (x ^ 2) ^ (a / 2) * FF a (x ^ 2) := by
    filter_upwards [lt_mem_nhds hx] with u hu using psiB_eq ha hu
  rw [h3.deriv_eq, h2.deriv]; ring

/-- `s₀ - a(a-1) ≥ 2 √(a(a-1))`. -/
lemma s0_gap {a : ℝ} (ha : 1 < a) {s₀ : ℝ} (hz : GG a s₀ = 0) (hpos : ∀ s, 0 ≤ s → s < s₀ → 0 < GG a s)
    (hF : ∀ s, 0 ≤ s → s ≤ s₀ → 0 < FF a s) (hc : a * (a - 1) < s₀) : 4 * (a * (a - 1)) ≤ (s₀ - a * (a - 1)) ^ 2 := by
  have ha0 : 0 < a := one_pos.trans ha
  set c := a * (a - 1) with hcd
  have hc0 : 0 < c := mul_pos ha0 (by linarith)
  let H : ℝ → ℝ := fun s => s ^ ((a - 1) / 2) * GG a s
  let y : ℝ → ℝ := fun s => s ^ (a / 2) * FF a s
  have hHd : ∀ s, 0 < s → HasDerivAt H (-((s - c) / (4 * s)) * (s ^ ((a - 1) / 2) * FF a s)) s := fun s hs => H_deriv ha0 hs
  have hHc : Continuous H := (Real.continuous_rpow_const (by linarith)).mul (GG_cont ha0)
  have hyc : Continuous y := (Real.continuous_rpow_const (by linarith)).mul (FF_cont ha0)
  have hpw : ∀ s : ℝ, 0 < s → ∀ u : ℝ, 0 < s ^ u := fun s hs u => Real.rpow_pos_of_pos hs u
  have hup : MonotoneOn H (Icc 0 c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hHc.continuousOn (fun s hs => ?_) fun s hs => ?_ <;> rw [interior_Icc] at hs
    · exact (hHd s hs.1).differentiableAt.differentiableWithinAt
    · rw [(hHd s hs.1).deriv]
      refine mul_nonneg ?_ (mul_pos (hpw s hs.1 _) (hF s hs.1.le (hs.2.trans hc).le)).le
      rw [neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by linarith [hs.1])
  have hdown : AntitoneOn H (Icc c s₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hHc.continuousOn (fun s hs => ?_) fun s hs => ?_ <;> rw [interior_Icc] at hs
    · exact (hHd s (hc0.trans hs.1)).differentiableAt.differentiableWithinAt
    · have hs0 := hc0.trans hs.1
      rw [(hHd s hs0).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (mul_pos (hpw s hs0 _) (hF s hs0.le hs.2.le)).le
      rw [neg_nonpos]; exact div_nonneg (by linarith [hs.1]) (by linarith)
  have hHle : ∀ s ∈ Icc 0 s₀, H s ≤ H c := fun s hs => by
    rcases le_total s c with h | h
    · exact hup ⟨hs.1, h⟩ ⟨hc0.le, le_rfl⟩ h
    · exact hdown ⟨le_rfl, hc.le⟩ ⟨h, hs.2⟩ h
  have hHcp : 0 < H c := mul_pos (hpw c hc0 _) (hpos c hc0.le hc)
  have hsplit : ∀ s : ℝ, 0 < s → ∀ u : ℝ, s ^ (u + 1 / 2) = s ^ u * Real.sqrt s := fun s hs u => by rw [Real.rpow_add hs, Real.sqrt_eq_rpow]
  -- `y ≤ 2 √s H(c)`
  have hy : ∀ s ∈ Icc 0 s₀, y s ≤ 2 * Real.sqrt s * H c := by
    have h1 : AntitoneOn (fun s => y s - 2 * Real.sqrt s * H c) (Icc 0 s₀) := by
      have hd : ∀ s ∈ Ioo 0 s₀, HasDerivAt (fun s => y s - 2 * Real.sqrt s * H c) (s ^ (a / 2 - 1) * GG a s - 2 * (1 / (2 * Real.sqrt s)) * H c) s :=
        fun s hs => (y_deriv ha0 hs.1).sub (((Real.hasDerivAt_sqrt hs.1.ne').const_mul 2).mul_const _)
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hyc.sub ((continuous_const.mul Real.continuous_sqrt).mul continuous_const)).continuousOn (fun s hs => ?_) fun s hs => ?_ <;>
        rw [interior_Icc] at hs
      · exact (hd s hs).differentiableAt.differentiableWithinAt
      · rw [(hd s hs).deriv]
        have hsp := Real.sqrt_pos.mpr hs.1
        have e : s ^ (a / 2 - 1) * GG a s = H s / Real.sqrt s := by
          have : s ^ ((a - 1) / 2) = s ^ (a / 2 - 1) * Real.sqrt s := by rw [← hsplit s hs.1]; congr 1; ring
          simp only [H]; rw [this]; field_simp
        have e2 : 2 * (1 / (2 * Real.sqrt s)) * H c = H c / Real.sqrt s := by field_simp
        rw [e, e2, sub_nonpos]
        exact div_le_div_of_nonneg_right (hHle s (Ioo_subset_Icc_self hs)) hsp.le
    intro s hs
    have h2 := h1 ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
    simp only [y, Real.zero_rpow (by positivity : a / 2 ≠ 0), zero_mul, Real.sqrt_zero, mul_zero, sub_zero] at h2
    simp only [y]; linarith
  -- `H + (s - c)²/(4c) H(c)` increases
  have hK : MonotoneOn (fun s => H s + (s - c) ^ 2 / (4 * c) * H c) (Icc c s₀) := by
    have hd : ∀ s ∈ Ioo c s₀, HasDerivAt (fun s => H s + (s - c) ^ 2 / (4 * c) * H c)
        (-((s - c) / (4 * s)) * (s ^ ((a - 1) / 2) * FF a s) + 2 * (s - c) / (4 * c) * H c) s := fun s hs => by
      have h1 : HasDerivAt (fun s : ℝ => (s - c) ^ 2) (2 * (s - c)) s :=
        (((hasDerivAt_id s).sub_const c).pow 2).congr_deriv (by simp)
      exact (hHd s (hc0.trans hs.1)).add ((h1.div_const _).mul_const _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hHc.add ((((continuous_id.sub continuous_const).pow 2).div_const _).mul continuous_const)).continuousOn (fun s hs => ?_) fun s hs => ?_ <;>
      rw [interior_Icc] at hs
    · exact (hd s hs).differentiableAt.differentiableWithinAt
    · rw [(hd s hs).deriv]
      have hs0 := hc0.trans hs.1
      have hsp := Real.sqrt_pos.mpr hs0
      have e : s ^ ((a - 1) / 2) * FF a s = y s / Real.sqrt s := by
        have : s ^ (a / 2) = s ^ ((a - 1) / 2) * Real.sqrt s := by rw [← hsplit s hs0]; congr 1; ring
        simp only [y]; rw [this]; field_simp
      have h2 : s ^ ((a - 1) / 2) * FF a s ≤ 2 * H c := by
        rw [e, div_le_iff₀ hsp]; have := hy s ⟨hs0.le, hs.2.le⟩; linarith
      have h3 : 0 ≤ (s - c) / (4 * s) := div_nonneg (by linarith [hs.1]) (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      have h5 : (s - c) / (4 * s) ≤ (s - c) / (4 * c) := div_le_div_of_nonneg_left (by linarith [hs.1]) (by linarith) (by linarith [hs.1])
      have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ 2 * H c)
      have h7 : 2 * (s - c) / (4 * c) * H c = (s - c) / (4 * c) * (2 * H c) := by ring
      rw [h7]; linarith
  have h8 := hK ⟨le_rfl, hc.le⟩ ⟨hc.le, le_rfl⟩ hc.le
  have h9 : H s₀ = 0 := by simp only [H]; rw [hz, mul_zero]
  simp only [h9, sub_self, zero_add] at h8
  have h10 : H c ≤ (s₀ - c) ^ 2 / (4 * c) * H c := by simpa using h8
  have h11 : 1 ≤ (s₀ - c) ^ 2 / (4 * c) := by
    by_contra h; push Not at h; nlinarith
  rw [le_div_iff₀ (by linarith)] at h11; linarith

/-- `t^{a-1} ((N² t - c) P² + 4 (1 - t) D²)` increases; so `h₀² (N² t₀ - c)/t₀ ≤ N² P(1)²`. -/
lemma finite_ratio {a : ℝ} (ha : 1 < a) {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hz : (critPoly (a / 2) (BP a n)).eval τ = 0) :
    (τ ^ (a / 2) * |(BP a n).eval τ|) ^ 2 * ((2 * (n : ℝ) + a) ^ 2 * τ - a * (a - 1)) ≤ τ * ((2 * (n : ℝ) + a) ^ 2 * |(BP a n).eval 1| ^ 2) := by
  have ha0 : 0 < a := one_pos.trans ha
  set ν := (2 * (n : ℝ) + a) ^ 2 with hν
  set c := a * (a - 1) with hc
  have hc0 : 0 < c := mul_pos ha0 (by linarith)
  let P : ℝ → ℝ := fun x => (BP a n).eval x
  let D : ℝ → ℝ := fun x => (critPoly (a / 2) (BP a n)).eval x
  let T : ℝ → ℝ := fun t => t ^ (a - 1) * ((ν * t - c) * P t ^ 2 + 4 * (1 - t) * D t ^ 2)
  have hTd : ∀ t ∈ Ioo τ 1, HasDerivAt T (c * t ^ (a - 1 - 1) * P t ^ 2) t := fun t ht => by
    have ht0 := hτ.trans ht.1
    obtain ⟨hP, hD⟩ := jp_sys ha0 n ht0 ht.2
    have d0 : HasDerivAt (fun t : ℝ => t ^ (a - 1)) ((a - 1) * t ^ (a - 1 - 1)) t := Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have d1 : HasDerivAt (fun t : ℝ => ν * t - c) (ν * 1) t := ((hasDerivAt_id t).const_mul ν).sub_const _
    have d2 : HasDerivAt (fun t : ℝ => 4 * (1 - t)) (4 * (-1)) t := ((hasDerivAt_id t).const_sub 1).const_mul 4
    refine (d0.mul ((d1.mul (hP.pow 2)).add (d2.mul (hD.pow 2)))).congr_deriv ?_
    have e : t ^ (a - 1) = t ^ (a - 1 - 1) * t := by rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    rw [e]
    change _ = c * t ^ (a - 1 - 1) * (jp n a (a + 1 / 2)).eval t ^ 2
    have h1t : 1 - 1 * t ≠ 0 := by linarith [ht.2]
    have h1t' : 1 - t ≠ 0 := by linarith [ht.2]
    have ht' := ht0.ne'
    rw [hc]
    field_simp
    ring
  have hTc : ContinuousOn T (Icc τ 1) := by
    refine (ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Icc τ 1) => Or.inl (hτ.trans_le ht.1).ne').mul (Continuous.continuousOn ?_)
    exact (((continuous_const.mul continuous_id).sub continuous_const).mul ((BP a n).continuous.pow 2)).add
      ((continuous_const.mul (continuous_const.sub continuous_id)).mul ((critPoly (a / 2) (BP a n)).continuous.pow 2))
  have hT : MonotoneOn T (Icc τ 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hTc (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Icc] at ht
    · exact (hTd t ht).differentiableAt.differentiableWithinAt
    · rw [(hTd t ht).deriv]
      have := Real.rpow_nonneg (hτ.trans ht.1).le (a - 1 - 1)
      positivity
  have h1 := hT ⟨le_rfl, hτ1⟩ ⟨hτ1, le_rfl⟩ hτ1
  have e1 : T 1 = (ν - c) * |(BP a n).eval 1| ^ 2 := by simp only [T, P]; rw [Real.one_rpow, sq_abs]; ring
  have hz' : D τ = 0 := hz
  have e2 : (τ ^ (a / 2) * |(BP a n).eval τ|) ^ 2 * (ν * τ - c) = τ * T τ := by
    simp only [T]; rw [hz']
    have h2 : (τ ^ (a / 2)) ^ 2 = τ ^ (a - 1) * τ := by rw [pow_two, ← Real.rpow_add hτ, ← Real.rpow_add_one hτ.ne']; congr 1; ring
    rw [mul_pow, sq_abs, h2]; simp only [P]; ring
  rw [e2]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) hτ.le
  rw [e1]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- `B(a)² ≤ A(a)² (a + 2)/2` for `a > 1`. -/
theorem upper_B {a : ℝ} (ha : 1 < a) {s₀ : ℝ} (h0 : 0 < s₀) (hz : GG a s₀ = 0) (hpos : ∀ s, 0 ≤ s → s < s₀ → 0 < GG a s)
    (hF : ∀ s, 0 ≤ s → s ≤ s₀ → 0 < FF a s) (hc : a * (a - 1) < s₀) (hneg : ∀ᶠ s in 𝓝[>] s₀, GG a s < 0) :
    (s₀ ^ (a / 2) * |FF a s₀|) ^ 2 ≤ besselA a ^ 2 * ((a + 2) / 2) := by
  have ha0 : 0 < a := one_pos.trans ha
  have hgap := s0_gap ha hz hpos hF hc
  choose t ht ht0 htl hz1 hz2 hsg hp using fun n => BP_peaks ha0 n
  have hl : ∀ᶠ n in atTop, 0 < lam a n := lam_tendsto.eventually_gt_atTop 0
  have hτ := t0_limit ha0 h0 hpos hneg ht0 (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hz1 (m + 1) 0) hp
  have hB := h0_limit ha0 h0 ht0 hτ
  set B := s₀ ^ (a / 2) * |FF a s₀| with hBd
  set c := a * (a - 1) with hcd
  have hc0 : 0 < c := mul_pos ha0 (by linarith)
  have hli : Tendsto (fun n => 1 + a ^ 2 * (lam a n)⁻¹) atTop (𝓝 1) := by
    have := ((tendsto_inv_atTop_zero.comp (lam_tendsto (a := a))).const_mul (a ^ 2)).const_add 1; simpa using this
  have h1 : B ^ 2 * (1 * s₀ - c) ≤ s₀ * (1 * besselA a ^ 2) := by
    refine le_of_tendsto_of_tendsto ((hB.pow 2).mul ((hli.mul hτ).sub_const c)) (hτ.mul (hli.mul ((A_limit ha0).pow 2))) ?_
    filter_upwards [hl, eventually_ge_atTop 1] with n hln hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 := finite_ratio ha (ht0 (m + 1)) (by rw [← htl (m + 1)]; exact (ht (m + 1)).monotone (Fin.le_last _)) (hz1 (m + 1) 0)
    have hν : (2 * ((m + 1 : ℕ) : ℝ) + a) ^ 2 = lam a (m + 1) * (1 + a ^ 2 * (lam a (m + 1))⁻¹) := by
      rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ hln.ne']; unfold lam; ring
    rw [hν] at h2
    have hlp := (sq_nonneg (lam a (m + 1) ^ (a / 2)))
    have h3 := mul_le_mul_of_nonneg_left h2 hlp
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · ring
    · ring
  -- `s₀ ≤ (s₀ - c) (a + 2)/2`
  have hd : 0 < s₀ - c := sub_pos.mpr hc
  have h5 : 2 * c ≤ a * (s₀ - c) := by
    by_contra hcon
    push Not at hcon
    have h6 : (a * (s₀ - c)) ^ 2 < (2 * c) ^ 2 := pow_lt_pow_left₀ hcon (by positivity) two_ne_zero
    have h7 : a ^ 2 * (4 * c) ≤ (a * (s₀ - c)) ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hgap (sq_nonneg a)
    have h8 : c < a ^ 2 := by rw [hcd]; nlinarith
    nlinarith
  have h9 : s₀ ≤ (s₀ - c) * ((a + 2) / 2) := by linarith
  have h10 : B ^ 2 * (s₀ - c) ≤ (s₀ - c) * (besselA a ^ 2 * ((a + 2) / 2)) := by
    have := mul_le_mul_of_nonneg_right h9 (sq_nonneg (besselA a)); linarith
  exact le_of_mul_le_mul_left (by linarith) hd

/-- **Theorem 4.3.** For every real `a > 0` the function `ψ(x) = 2^{a-1/2} Γ(a + 1/2) √x J_{a-1/2}(x)`, `x > 0`, has a first peak
`x₀`: its derivative is positive before `x₀`, zero at `x₀` and negative right after. With `B(a) = ψ(x₀)` and
`A(a) = 2^a Γ(a + 1/2)/√π`: `A(a) < E₁(a) ≤ B(a) ≤ A(a) √((a + 2)/2)` for `a > 1`, `E₁(1) = 1`, and `B(a) ≤ E₁(a) ≤ A(a)` for `0 < a < 1`. -/
theorem bessel_bounds {a : ℝ} (ha : 0 < a) : ∃ x₀ : ℝ, 0 < x₀ ∧ deriv (psiB a) x₀ = 0 ∧ (∀ x, 0 < x → x < x₀ → 0 < deriv (psiB a) x) ∧
    (∀ᶠ x in 𝓝[>] x₀, deriv (psiB a) x < 0) ∧
    (1 < a → besselA a < limitConst a .class1 ∧ limitConst a .class1 ≤ psiB a x₀ ∧ psiB a x₀ ≤ besselA a * Real.sqrt ((a + 2) / 2)) ∧
    (a = 1 → limitConst a .class1 = 1) ∧
    (a < 1 → psiB a x₀ ≤ limitConst a .class1 ∧ limitConst a .class1 ≤ besselA a) := by
  obtain ⟨s₀, h0, hz, hpos, hF, hc, hneg⟩ := first_zero ha
  have hb := bounds_F ha h0 hz hpos hc hneg
  have hx0 : 0 < Real.sqrt s₀ := Real.sqrt_pos.mpr h0
  have hsq : Real.sqrt s₀ ^ 2 = s₀ := Real.sq_sqrt h0.le
  have hB : psiB a (Real.sqrt s₀) = s₀ ^ (a / 2) * |FF a s₀| := by rw [psiB_eq ha hx0, hsq, abs_of_pos (hF s₀ h0.le le_rfl)]
  have hfac : ∀ x : ℝ, 0 < x → 0 < (x ^ 2) ^ (a / 2 - 1) * (2 * x) := fun x hx => mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)
  refine ⟨Real.sqrt s₀, hx0, by rw [psiB_deriv ha hx0, hsq, hz, mul_zero], fun x hx hxs => ?_, ?_, fun h1 => ?_, ?_, by rw [hB]; exact hb.2⟩
  · rw [psiB_deriv ha hx]
    exact mul_pos (hfac x hx) (hpos _ (sq_nonneg x) (by rw [← hsq]; exact pow_lt_pow_left₀ hxs hx.le two_ne_zero))
  · have h1 : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] (Real.sqrt s₀)) (𝓝[>] s₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (continuous_pow 2).tendsto (Real.sqrt s₀)
        rw [hsq] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        change s₀ < x ^ 2
        rw [← hsq]; exact pow_lt_pow_left₀ hx hx0.le two_ne_zero
    filter_upwards [h1.eventually hneg, self_mem_nhdsWithin] with x hx hxs
    have hx' : 0 < x := hx0.trans hxs
    rw [psiB_deriv ha hx']
    exact mul_neg_of_pos_of_neg (hfac x hx') hx
  · rw [hB]
    refine ⟨(hb.1 h1).1, (hb.1 h1).2, ?_⟩
    have hAp : 0 ≤ besselA a := by unfold besselA; have := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1 / 2); positivity
    refine le_of_sq_le_sq ?_ (mul_nonneg hAp (Real.sqrt_nonneg _))
    rw [mul_pow (besselA a), Real.sq_sqrt (by linarith)]
    exact upper_B h1 h0 hz hpos hF hc hneg
  · rintro rfl; exact limit_one

/-- `A(k) = (2k - 1)!!`. -/
lemma besselA_nat (k : ℕ) : besselA k = ((2 * k - 1).doubleFactorial : ℝ) := by
  have h : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  unfold besselA
  rw [Real.Gamma_nat_add_half, Real.rpow_natCast]
  field_simp

/-- **Theorem 4.3, integer orders.** `E₁(k) ≥ (2k - 1)!!`, with equality only for `k = 1`. -/
theorem double_factorial_bound {k : ℕ} (hk : 1 ≤ k) : ((2 * k - 1).doubleFactorial : ℝ) ≤ limitConst k .class1 ∧
    (limitConst k .class1 = ((2 * k - 1).doubleFactorial : ℝ) ↔ k = 1) := by
  rcases hk.eq_or_lt with rfl | hk
  · have h1 : limitConst ((1 : ℕ) : ℝ) .class1 = 1 := by rw [Nat.cast_one]; exact limit_one
    rw [h1]; simp
  · have hk' : (1 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨_, _, _, _, _, h, _⟩ := bessel_bounds (one_pos.trans hk')
    have h1 := (h hk').1
    rw [besselA_nat] at h1
    exact ⟨h1.le, fun h2 => absurd h2 h1.ne', fun h2 => by omega⟩

/-! ## Large orders -/

/-- `log Γ(a + 1/2)/a - log a → -1`. -/
lemma gamma_log : Tendsto (fun a : ℝ => Real.log (Real.Gamma (a + 1 / 2)) / a - Real.log a) atTop (𝓝 (-1)) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  -- factorials
  have hr : Tendsto (fun n : ℕ => Real.log n.factorial / n - Real.log n + 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
      have := ((Stirling.tendsto_stirlingSeq_sqrt_pi.log (Real.sqrt_pos.mpr Real.pi_pos).ne').mul inv_n); simpa using this
    have h2 : Tendsto (fun n : ℕ => Real.log (2 * n) / (2 * n)) atTop (𝓝 0) :=
      hlog.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Stirling.log_stirlingSeq_formula, Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp]
    field_simp; ring
  have hfl : Tendsto (fun a : ℝ => ⌊a⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hfd : Tendsto (fun a : ℝ => (⌊a⌋₊ : ℝ) / a) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have hT1 := hfd.mul ((hr.comp hfl).sub_const 1)
  have hT3 : Tendsto (fun a : ℝ => Real.log ((⌊a⌋₊ : ℝ) / a)) atTop (𝓝 0) := by have := hfd.log one_ne_zero; rwa [Real.log_one] at this
  have hT2 : Tendsto (fun a : ℝ => ((⌊a⌋₊ : ℝ) / a - 1) * Real.log ⌊a⌋₊) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlog
    filter_upwards [eventually_ge_atTop 1] with a ha
    have ha0 : 0 < a := one_pos.trans_le ha
    have h1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha0.le
    have h2 : a - 1 < ⌊a⌋₊ := by have := Nat.lt_floor_add_one a; linarith
    have h3 : (1 : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff a).mpr ha
    have h4 : (⌊a⌋₊ : ℝ) / a - 1 = -((a - ⌊a⌋₊) / a) := by field_simp; ring
    rw [Real.norm_eq_abs, abs_mul, h4, abs_neg, abs_of_nonneg (div_nonneg (by linarith) ha0.le), abs_of_nonneg (Real.log_nonneg h3)]
    calc (a - ⌊a⌋₊) / a * Real.log ⌊a⌋₊ ≤ 1 / a * Real.log a := by
          refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) ha0.le) (Real.log_le_log (by linarith) h1) (Real.log_nonneg h3) (by positivity)
      _ = _ := by ring
  have hT4 : Tendsto (fun a : ℝ => Real.log (a + 1) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => Real.log (a + 1) / (a + 1) * (1 + a⁻¹)) atTop (𝓝 0) := by
      have := (hlog.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).mul (tendsto_inv_atTop_zero.const_add 1)
      simpa using this
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    field_simp
  have hsum := (hT1.add hT2).add hT3
  have key : ∀ᶠ a : ℝ in atTop, (⌊a⌋₊ : ℝ) / a * ((Real.log ⌊a⌋₊.factorial / ⌊a⌋₊ - Real.log ⌊a⌋₊ + 1) - 1) +
      ((⌊a⌋₊ : ℝ) / a - 1) * Real.log ⌊a⌋₊ + Real.log ((⌊a⌋₊ : ℝ) / a) = Real.log ⌊a⌋₊.factorial / a - Real.log a := by
    filter_upwards [eventually_ge_atTop 1] with a ha
    have ha0 : 0 < a := one_pos.trans_le ha
    have h3 : (0 : ℝ) < ⌊a⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff a).mpr ha
    rw [Real.log_div h3.ne' ha0.ne']; field_simp; ring
  have hmain := hsum.congr' (key.mono fun a h => by simpa [Function.comp] using h)
  have hlow := hmain.sub hT4
  have hupp := hmain.add hT4
  have e1 : (1 * (0 - 1) + 0 + 0 - 0 : ℝ) = -1 := by norm_num
  have e2 : (1 * (0 - 1) + 0 + 0 + 0 : ℝ) = -1 := by norm_num
  rw [e1] at hlow; rw [e2] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with a ha
    have ha0 : 0 < a := by linarith
    set n := ⌊a⌋₊ with hn
    have hna : (n : ℝ) ≤ a := Nat.floor_le ha0.le
    have hn2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast ha)
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have h1 : Real.Gamma n ≤ Real.Gamma (a + 1 / 2) := Real.Gamma_strictMonoOn_Ici.monotoneOn hn2' (by simp only [mem_Ici]; linarith) (by linarith)
    have h2 : (n.factorial : ℝ) = n * Real.Gamma n := by rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one (by positivity)]
    have h3 : (n.factorial : ℝ) ≤ (a + 1) * Real.Gamma (a + 1 / 2) := by
      rw [h2]; exact mul_le_mul (by linarith) h1 (Real.Gamma_pos_of_pos (by linarith)).le (by linarith)
    have h4 := Real.log_le_log (by exact_mod_cast n.factorial_pos) h3
    rw [Real.log_mul (by linarith) (Real.Gamma_pos_of_pos (by linarith)).ne'] at h4
    have h5 := div_le_div_of_nonneg_right h4 ha0.le
    rw [add_div] at h5; linarith
  · filter_upwards [eventually_ge_atTop 2] with a ha
    have ha0 : 0 < a := by linarith
    set n := ⌊a⌋₊ with hn
    have hna : (n : ℝ) ≤ a := Nat.floor_le ha0.le
    have hna' : a < n + 1 := Nat.lt_floor_add_one a
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast (Nat.le_floor (by exact_mod_cast ha) : 2 ≤ n)
    have h1 : Real.Gamma (a + 1 / 2) ≤ Real.Gamma ((n : ℝ) + 1 + 1) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp only [mem_Ici]; linarith) (by simp only [mem_Ici]; linarith) (by linarith)
    rw [Real.Gamma_add_one (by positivity), Real.Gamma_nat_eq_factorial] at h1
    have h3 : Real.Gamma (a + 1 / 2) ≤ (a + 1) * n.factorial := h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have h4 := Real.log_le_log (Real.Gamma_pos_of_pos (by linarith)) h3
    rw [Real.log_mul (by linarith) (by exact_mod_cast n.factorial_ne_zero)] at h4
    have h5 := div_le_div_of_nonneg_right h4 ha0.le
    rw [add_div] at h5; linarith

/-- **Theorem 4.3, large orders.** `E₁(a)^{1/a}/a → 2/e` as `a → ∞`. -/
theorem large_order : Tendsto (fun a : ℝ => limitConst a .class1 ^ (1 / a) / a) atTop (𝓝 (2 / Real.exp 1)) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hAp : ∀ a : ℝ, 0 < a → 0 < besselA a := fun a ha => by
    unfold besselA; have := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1 / 2); positivity
  have hA : Tendsto (fun a : ℝ => Real.log (besselA a) / a - Real.log a) atTop (𝓝 (Real.log 2 - 1)) := by
    have h1 := (gamma_log.const_add (Real.log 2)).sub (hinv.const_mul (Real.log (Real.sqrt Real.pi)))
    rw [mul_zero, sub_zero, ← sub_eq_add_neg] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    have hΓ := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1 / 2)
    unfold besselA
    rw [Real.log_div (by positivity) hsp.ne', Real.log_mul (by positivity) hΓ.ne', Real.log_rpow two_pos]
    field_simp; ring
  have hC : Tendsto (fun a : ℝ => Real.log ((a + 2) / 2) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => Real.log ((a + 2) / 2) / ((a + 2) / 2) * (1 / 2 + a⁻¹)) atTop (𝓝 0) := by
      have := (hlog.comp ((tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id).atTop_div_const two_pos)).mul (hinv.const_add (1 / 2))
      simpa using this
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    field_simp
  have hE : Tendsto (fun a : ℝ => Real.log (limitConst a .class1) / a - Real.log a) atTop (𝓝 (Real.log 2 - 1)) := by
    have hU := hA.add (hC.const_mul (1 / 2))
    rw [mul_zero, add_zero] at hU
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA hU ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with a ha
      have ha0 : 0 < a := one_pos.trans ha
      obtain ⟨_, _, _, _, _, h, _⟩ := bessel_bounds ha0
      have := div_le_div_of_nonneg_right (Real.log_le_log (hAp a ha0) (h ha).1.le) ha0.le
      linarith
    · filter_upwards [eventually_gt_atTop 1] with a ha
      have ha0 : 0 < a := one_pos.trans ha
      have hEp := limitConst_pos ha0 .class1
      have h0 : limitConst a .class1 ^ 2 ≤ besselA a ^ 2 * ((a + 2) / 2) := by
        obtain ⟨_, _, _, _, _, h, _⟩ := bessel_bounds ha0
        have h1 := pow_le_pow_left₀ hEp.le ((h ha).2.1.trans (h ha).2.2) 2
        rwa [mul_pow, Real.sq_sqrt (by linarith)] at h1
      have h1 := Real.log_le_log (by positivity) h0
      rw [Real.log_mul (by have := hAp a ha0; positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      have h2 : Real.log (limitConst a .class1) ≤ Real.log (besselA a) + 1 / 2 * Real.log ((a + 2) / 2) := by linarith
      have h3 := div_le_div_of_nonneg_right h2 ha0.le
      rw [add_div, mul_div_assoc] at h3; linarith
  have h5 := (Real.continuous_exp.tendsto _).comp hE
  have e : Real.exp (Real.log 2 - 1) = 2 / Real.exp 1 := by rw [Real.exp_sub, Real.exp_log two_pos]
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  simp only [Function.comp]
  rw [Real.exp_sub, Real.exp_log ha, Real.rpow_def_of_pos (limitConst_pos ha .class1)]
  congr 2; ring

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.bessel_bounds
#print axioms DiscreteSmoothing.Limit.double_factorial_bound
#print axioms DiscreteSmoothing.Limit.large_order
