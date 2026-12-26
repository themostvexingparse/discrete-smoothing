import PaperA.Extremal4
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Zeros and peaks of the extremal function (Theorem 4.1, first class)
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- A real polynomial of degree `n` with `n` distinct real zeros has no other complex zero. -/
lemma evalC_zero {n : ℕ} {Q : ℝ[X]} (hQ : Q ≠ 0) (hd : Q.natDegree = n) {f : Fin n → ℝ} (hf : Function.Injective f)
    (h0 : ∀ i, Q.eval (f i) = 0) {w : ℂ} (hw : evalC Q w = 0) : ∃ i, w = f i := by
  have h1 := SmoothProof.poly_eq_C_mul_prod_of_roots hd hf h0
  have h2 : evalC Q w = (Q.leadingCoeff : ℂ) * ∏ i, (w - f i) := by
    conv_lhs => rw [h1]
    simp [evalC]
  rw [h2] at hw
  have h3 : (Q.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hQ
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hw).resolve_left h3)
  exact ⟨i, sub_eq_zero.mp hi⟩

/-- `sin² w = u ∈ [0, 1]` and `|w| < 1` give `w = ± arcsin √u`. -/
lemma sin_sq_eq {w : ℂ} (hw : ‖w‖ < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (h : Complex.sin w ^ 2 = u) :
    w = Real.arcsin (Real.sqrt u) ∨ w = -(Real.arcsin (Real.sqrt u) : ℂ) := by
  have key : ∀ v : ℂ, ‖v‖ < 1 → Complex.sin v = Complex.sin (Real.arcsin (Real.sqrt u) : ℂ) → v = Real.arcsin (Real.sqrt u) := by
    intro v hv hs
    set θ := Real.arcsin (Real.sqrt u) with hθ
    have h0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg u)
    have h1 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hπ := Real.pi_gt_three
    obtain ⟨k, hk | hk⟩ := Complex.sin_eq_sin_iff.mp hs
    · have e : v = ((θ - 2 * k * Real.pi : ℝ) : ℂ) := by push_cast; rw [hk]; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hv
      have h2 : (k : ℝ) < 1 := by
        by_contra h3; push Not at h3; nlinarith [hv.1]
      have h3 : (-1 : ℝ) < k := by
        by_contra h3; push Not at h3; nlinarith [hv.2]
      have h4 : k = 0 := by
        have h5 : k < 1 := by exact_mod_cast h2
        have h6 : -1 < k := by exact_mod_cast h3
        omega
      rw [e, h4]; simp
    · exfalso
      have e : v = (((2 * k + 1) * Real.pi - θ : ℝ) : ℂ) := by push_cast; rw [hk]; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hv
      have h2 : (k : ℝ) < 0 := by
        by_contra h3; push Not at h3; nlinarith [hv.2]
      have h3 : (-1 : ℝ) < k := by
        by_contra h3; push Not at h3; nlinarith [hv.1]
      have h5 : k < 0 := by exact_mod_cast h2
      have h6 : -1 < k := by exact_mod_cast h3
      omega
  have hs : Complex.sin (Real.arcsin (Real.sqrt u) : ℂ) = (Real.sqrt u : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.mpr hu1)]
  have h2 : (Complex.sin w - Real.sqrt u) * (Complex.sin w + Real.sqrt u) = 0 := by
    have : ((Real.sqrt u : ℂ)) ^ 2 = u := by rw [← Complex.ofReal_pow, Real.sq_sqrt hu0]
    linear_combination h - this
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact Or.inl (key w hw (by rw [hs]; exact sub_eq_zero.mp h3))
  · right
    have := key (-w) (by rwa [norm_neg]) (by rw [hs, Complex.sin_neg, eq_neg_of_add_eq_zero_left h3, neg_neg])
    rw [← this, neg_neg]

lemma cos_ne_zero_of_small {w : ℂ} (hw : ‖w‖ < 1) : Complex.cos w ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have e : w = (((2 * k + 1) * Real.pi / 2 : ℝ) : ℂ) := by rw [hk]; push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hw
  have hπ := Real.pi_gt_three
  have h2 : (k : ℝ) < 0 := by
    by_contra h3; push Not at h3; nlinarith [hw.2]
  have h3 : (-1 : ℝ) < k := by
    by_contra h3; push Not at h3; nlinarith [hw.1]
  have h5 : k < 0 := by exact_mod_cast h2
  have h6 : -1 < k := by exact_mod_cast h3
  omega

/-- `a cos(z/2M) g + 2M sin(z/2M) g' = 2 cos(z/2M) (b P + t P')(sin²(z/2M))` for `g = P(sin²(z/2M))`, `b = a/2`. -/
lemma crit_identity (a : ℝ) (P : ℝ[X]) {M : ℝ} (hM : 0 < M) (z : ℂ) :
    a * Complex.cos (((2 * M)⁻¹ : ℝ) * z) * gfun P M z +
        (2 * M : ℝ) * Complex.sin (((2 * M)⁻¹ : ℝ) * z) * deriv (gfun P M) z =
      Complex.cos (((2 * M)⁻¹ : ℝ) * z) * (2 * evalC (critPoly (a / 2) P) (Complex.sin (((2 * M)⁻¹ : ℝ) * z) ^ 2)) := by
  set c : ℂ := (((2 * M)⁻¹ : ℝ) : ℂ) with hc
  have h1 : HasDerivAt (fun z : ℂ => Complex.sin (c * z) ^ 2) (2 * Complex.sin (c * z) * (Complex.cos (c * z) * c)) z := by
    have h2 : HasDerivAt (fun z : ℂ => c * z) c z := by simpa using (hasDerivAt_id z).const_mul c
    have h3 := (h2.csin).pow 2
    refine HasDerivAt.congr_deriv (f := fun z : ℂ => Complex.sin (c * z) ^ 2) h3 ?_
    simp
  have h2 : HasDerivAt (gfun P M) (evalC (derivative P) (Complex.sin (c * z) ^ 2) *
      (2 * Complex.sin (c * z) * (Complex.cos (c * z) * c))) z := by
    have h3 : HasDerivAt (fun w : ℂ => evalC P w) (evalC (derivative P) (Complex.sin (c * z) ^ 2)) (Complex.sin (c * z) ^ 2) :=
      P.hasDerivAt_aeval _
    exact h3.comp z h1
  rw [h2.deriv]
  have h3 : evalC (critPoly (a / 2) P) (Complex.sin (c * z) ^ 2) = ((a / 2 : ℝ) : ℂ) * evalC P (Complex.sin (c * z) ^ 2) +
      Complex.sin (c * z) ^ 2 * evalC (derivative P) (Complex.sin (c * z) ^ 2) := by
    simp [evalC, critPoly]
  have h4 : ((2 * M : ℝ) : ℂ) * c = 1 := by
    rw [hc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  rw [h3]
  unfold gfun
  rw [← hc]
  push_cast at h4 ⊢
  linear_combination (2 * Complex.sin (c * z) ^ 2 * evalC (derivative P) (Complex.sin (c * z) ^ 2) * Complex.cos (c * z)) * h4

/-- The position on the `x`-axis of a value `u` of `t = sin²(x/2M)`. -/
noncomputable def pos (M u : ℝ) : ℝ := 2 * M * Real.arcsin (Real.sqrt u)

lemma pos_nonneg {M : ℝ} (hM : 0 < M) (u : ℝ) : 0 ≤ pos M u :=
  mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg u))

lemma pos_mono {M : ℝ} (hM : 0 < M) {u v : ℝ} (h : u ≤ v) : pos M u ≤ pos M v := by
  unfold pos
  have := Real.monotone_arcsin (Real.sqrt_le_sqrt h)
  gcongr

lemma sin_pos_arg {M u : ℝ} (hM : 0 < M) (hu1 : u ≤ 1) : Real.sin ((2 * M)⁻¹ * pos M u) = Real.sqrt u := by
  unfold pos
  rw [inv_mul_cancel_left₀ (by positivity), Real.sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.mpr hu1)]

lemma pos_upper {M u T : ℝ} (hM : 0 < M) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hT : (2 * M) ^ 2 * u ≤ T) :
    pos M u ≤ Real.pi / 2 * Real.sqrt T := by
  have h1 : pos M u ≤ Real.pi / 2 * (2 * M * Real.sqrt u) := by
    have h2 := Real.mul_le_sin (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg u)) (Real.arcsin_le_pi_div_two (Real.sqrt u))
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.mpr hu1)] at h2
    have hπ := Real.pi_pos
    unfold pos
    calc _ = Real.pi / 2 * (2 * M) * (2 / Real.pi * Real.arcsin (Real.sqrt u)) := by field_simp
      _ ≤ Real.pi / 2 * (2 * M) * Real.sqrt u := by gcongr
      _ = _ := by ring
  have h3 : 2 * M * Real.sqrt u ≤ Real.sqrt T := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hu0]; exact hT
  have := Real.pi_pos
  exact h1.trans (by gcongr)

lemma gfun_pos (P : ℝ[X]) {M u : ℝ} (hM : 0 < M) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    gfun P M (pos M u) = ((P.eval u : ℝ) : ℂ) := by
  rw [gfun_ofReal, sin_pos_arg hM hu1, Real.sq_sqrt hu0]

/-- **Theorem 4.1, first class: zeros and peaks.** The extremal function has the zeros `± x_0, ± x_1, ...` and no others, all
real and simple; `a g + z g'` (which is `z^{1-a}` times the derivative of `z^a g`) has exactly the zeros `± p_0, ± p_1, ...`;
`0 < p_0 < x_0 < p_1 < x_1 < ...` tend to infinity; at every `p_i` the height `p_i^a |g(p_i)|` is `E₁(a)`, with alternating signs.
(In the paper the zeros are numbered from `1`.) -/
theorem extremal_structure {a : ℝ} (ha : 0 < a) {g : ℂ → ℂ} (hg : IsExtremal a .class1 g) :
    ∃ p x : ℕ → ℝ, 0 < p 0 ∧ (∀ i, p i < x i ∧ x i < p (i + 1)) ∧ Tendsto p atTop atTop ∧
      (∀ z : ℂ, g z = 0 ↔ ∃ i, z = x i ∨ z = -(x i : ℂ)) ∧ (∀ i, deriv g (x i) ≠ 0) ∧
      (∀ z : ℂ, a * g z + z * deriv g z = 0 ↔ ∃ i, z = p i ∨ z = -(p i : ℂ)) ∧
      ∀ i, p i ^ a * ((-1 : ℝ) ^ i * (g (p i)).re) = limitConst a .class1 := by
  have hE := limitConst_pos ha .class1
  set E := limitConst a .class1 with hEdef
  obtain ⟨g₀, _, huniq, hconv⟩ := extremal_class1 ha
  obtain rfl : g = g₀ := huniq g hg
  choose P hP using exists_polyMin (half_pos ha)
  have hlim0 := hconv P hP
  choose y t hd using fun n => exists_minData ha n (hP n)
  have hMpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  -- nodes and zeros on the `x`-axis
  let q : ℕ → ℕ → ℝ := fun n i => if h : i < n + 1 then pos ((n : ℝ) + 1) (t n ⟨i, h⟩) else 0
  let r : ℕ → ℕ → ℝ := fun n i => if h : i < n then pos ((n : ℝ) + 1) (y n ⟨i, h⟩) else 0
  have hq : ∀ n i (h : i < n + 1), q n i = pos ((n : ℝ) + 1) (t n ⟨i, h⟩) := fun n i h => dite_eq_left h
  have hr : ∀ n i (h : i < n), r n i = pos ((n : ℝ) + 1) (y n ⟨i, h⟩) := fun n i h => dite_eq_left h
  have hq0 : ∀ n i, 0 ≤ q n i := fun n i => by
    by_cases h : i < n + 1
    · rw [hq n i h]; exact pos_nonneg (hMpos n) _
    · simp only [q, h, dite_false]; exact le_rfl
  have hr0 : ∀ n i, 0 ≤ r n i := fun n i => by
    by_cases h : i < n
    · rw [hr n i h]; exact pos_nonneg (hMpos n) _
    · simp only [r, h, dite_false]; exact le_rfl
  have hqr : ∀ n i, i < n → q n i ≤ r n i ∧ r n i ≤ q n (i + 1) := by
    intro n i h
    rw [hq n i (by omega), hr n i h, hq n (i + 1) (by omega)]
    have := (hd n).between ⟨i, h⟩
    exact ⟨pos_mono (hMpos n) this.1.le, pos_mono (hMpos n) this.2.le⟩
  choose T hT0 hT using fun i => node_upper ha i
  let K : ℕ → ℝ := fun i => Real.pi / 2 * Real.sqrt (T i)
  have hK0 : ∀ i, 0 ≤ K i := fun i => by have := Real.pi_pos; positivity
  have hqK : ∀ i, ∀ᶠ n in atTop, q n i ≤ K i := by
    intro i
    filter_upwards [hT i, eventually_ge_atTop i] with n hn hin
    have h : i < n + 1 := by omega
    rw [hq n i h]
    exact pos_upper (hMpos n) ((hd n).tpos' _).le ((hd n).tle _) (hn _ _ _ (hd n) h)
  have hrK : ∀ i, ∀ᶠ n in atTop, r n i ≤ K (i + 1) := by
    intro i
    filter_upwards [hqK (i + 1), eventually_gt_atTop i] with n hn hin
    exact (hqr n i hin).2.trans hn
  -- a subsequence along which all nodes and zeros converge
  obtain ⟨c, _, φ, hφ, hc⟩ := (isCompact_univ_pi fun i : ℕ => (isCompact_Icc (a := (0 : ℝ)) (b := K i)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := K (i + 1)))).tendsto_subseq
    (x := fun n i => (min (q n i) (K i), min (r n i) (K (i + 1)))) (fun n i _ =>
      ⟨⟨le_min (hq0 n i) (hK0 i), min_le_right _ _⟩, ⟨le_min (hr0 n i) (hK0 (i + 1)), min_le_right _ _⟩⟩)
  let p : ℕ → ℝ := fun i => (c i).1
  let x : ℕ → ℝ := fun i => (c i).2
  have hφt := hφ.tendsto_atTop
  have hqp : ∀ i, Tendsto (fun k => q (φ k) i) atTop (𝓝 (p i)) := by
    intro i
    have h1 := (continuous_fst.tendsto _).comp ((tendsto_pi_nhds.mp hc) i)
    refine h1.congr' ?_
    filter_upwards [hφt.eventually (hqK i)] with k hk
    exact min_eq_left hk
  have hrx : ∀ i, Tendsto (fun k => r (φ k) i) atTop (𝓝 (x i)) := by
    intro i
    have h1 := (continuous_snd.tendsto _).comp ((tendsto_pi_nhds.mp hc) i)
    refine h1.congr' ?_
    filter_upwards [hφt.eventually (hrK i)] with k hk
    exact min_eq_left hk
  have hlim : TendstoLocallyUniformly (fun k => gfun (P (φ k)) ((φ k : ℝ) + 1)) g atTop := fun u hu z => by
    obtain ⟨s, hs, h⟩ := hlim0 u hu z
    exact ⟨s, hs, hφt.eventually h⟩
  have hMt : Tendsto (fun k => (φ k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφt)
  have hgd := hg.1.type.diff
  have hgk : ∀ k, Differentiable ℂ (gfun (P (φ k)) ((φ k : ℝ) + 1)) := fun k =>
    (gfun_type (hP (φ k)).deg (hMpos _) (by linarith)).diff
  have hge : ∀ i, ∀ᶠ k in atTop, i < φ k := fun i => hφt.eventually (eventually_gt_atTop i)
  -- heights
  have hheight : ∀ i, p i ^ a * ((-1 : ℝ) ^ i * (g (p i)).re) = E := by
    intro i
    have h1 : Tendsto (fun k => gfun (P (φ k)) ((φ k : ℝ) + 1) (q (φ k) i : ℂ)) atTop (𝓝 (g (p i))) :=
      hlim.tendsto_comp hgd.continuous.continuousAt ((Complex.continuous_ofReal.tendsto _).comp (hqp i))
    have h2 := (scaled_sin_tendsto hMt (hqp i)).rpow_const (p := a) (Or.inr ha.le)
    have h3 := h2.mul (((Complex.continuous_re.tendsto _).comp h1).const_mul ((-1 : ℝ) ^ i))
    refine tendsto_nhds_unique h3 (((scaled_const_tendsto ha).comp hφt).congr' ?_)
    filter_upwards [hge i] with k hk
    set n := φ k with hn
    have hi : i < n + 1 := by omega
    have ht0 := (hd n).tpos' ⟨i, hi⟩
    have ht1 := (hd n).tle ⟨i, hi⟩
    have h2M : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    simp only [Function.comp]
    rw [← hn, hq n i hi, gfun_pos _ (hMpos n) ht0.le ht1, sin_pos_arg (hMpos n) ht1, Complex.ofReal_re,
      ← (hd n).height' ⟨i, hi⟩, Real.mul_rpow h2M.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le,
      show 1 / 2 * a = a / 2 by ring]
    ring
  have hgp : ∀ i, (g (p i)).re ≠ 0 := by
    intro i h
    have := hheight i
    rw [h, mul_zero, mul_zero] at this
    exact hE.ne this
  have hp0 : ∀ i, 0 < p i := by
    intro i
    refine lt_of_le_of_ne (ge_of_tendsto' (hqp i) fun k => hq0 _ _) fun h => ?_
    have := hheight i
    rw [← h, Real.zero_rpow ha.ne', zero_mul] at this
    exact hE.ne this
  have hgx : ∀ i, g (x i) = 0 := by
    intro i
    have h1 : Tendsto (fun k => gfun (P (φ k)) ((φ k : ℝ) + 1) (r (φ k) i : ℂ)) atTop (𝓝 (g (x i))) :=
      hlim.tendsto_comp hgd.continuous.continuousAt ((Complex.continuous_ofReal.tendsto _).comp (hrx i))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hge i] with k hk
    have h2 := (hd (φ k)).ypos ⟨i, hk⟩
    rw [hr _ i hk, gfun_pos _ (hMpos _) h2.1.le h2.2.le, ((hd (φ k)).zeros _).mpr ⟨_, rfl⟩, Complex.ofReal_zero]
  have hpx : ∀ i, p i < x i ∧ x i < p (i + 1) := by
    intro i
    have h1 : p i ≤ x i := le_of_tendsto_of_tendsto (hqp i) (hrx i) (by
      filter_upwards [hge i] with k hk using (hqr _ i hk).1)
    have h2 : x i ≤ p (i + 1) := le_of_tendsto_of_tendsto (hrx i) (hqp (i + 1)) (by
      filter_upwards [hge i] with k hk using (hqr _ i hk).2)
    refine ⟨lt_of_le_of_ne h1 fun h => hgp i ?_, lt_of_le_of_ne h2 fun h => hgp (i + 1) ?_⟩
    · rw [h, hgx, Complex.zero_re]
    · rw [← h, hgx, Complex.zero_re]
  have hpmono : StrictMono p := strictMono_nat_of_lt_succ fun i => (hpx i).1.trans (hpx i).2
  have hpt : Tendsto p atTop atTop := by
    rcases tendsto_atTop_of_monotone hpmono.monotone with h | ⟨l, hl⟩
    · exact h
    · exfalso
      have hl0 : 0 < l := (hp0 0).trans_le (hpmono.monotone.ge_of_tendsto hl 0)
      have h1 : Tendsto (fun i => (-1 : ℝ) ^ i * (g (p i)).re) atTop (𝓝 (E / l ^ a)) := by
        have h2 : Tendsto (fun i => E / p i ^ a) atTop (𝓝 (E / l ^ a)) :=
          tendsto_const_nhds.div (hl.rpow_const (Or.inr ha.le)) (by positivity)
        refine h2.congr fun i => ?_
        have := Real.rpow_pos_of_pos (hp0 i) a
        rw [div_eq_iff this.ne', ← hheight i]; ring
      have h2 : Tendsto (fun i => (g (p i)).re) atTop (𝓝 (g l).re) :=
        ((Complex.continuous_re.comp (hgd.continuous.comp Complex.continuous_ofReal)).tendsto l).comp hl
      have h3 := h1.mul (h1.comp (tendsto_add_atTop_nat 1))
      have h4 := (h2.mul (h2.comp (tendsto_add_atTop_nat 1))).neg
      have h5 := tendsto_nhds_unique h3 (h4.congr fun i => by
        simp only [Function.comp, pow_succ]
        have : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
        linear_combination ((g (p i)).re * (g (p (i + 1))).re) * this)
      have h6 : 0 < E / l ^ a := by positivity
      nlinarith [mul_self_nonneg (g l).re]
  have hxt : Tendsto x atTop atTop := tendsto_atTop_mono (fun i => (hpx i).1.le) hpt
  have heven := hg.1.even
  -- small argument
  have hsmall : ∀ R : ℝ, ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ < R → ‖(((2 * ((φ k : ℝ) + 1))⁻¹ : ℝ) : ℂ) * z‖ < 1 := by
    intro R
    filter_upwards [hMt.eventually_gt_atTop R] with k hk z hz
    have := hMpos (φ k)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hback : ∀ (k : ℕ) (u : ℝ) (z : ℂ), ((((2 * ((φ k : ℝ) + 1))⁻¹ : ℝ) : ℂ) * z = Real.arcsin (Real.sqrt u) ∨
      (((2 * ((φ k : ℝ) + 1))⁻¹ : ℝ) : ℂ) * z = -(Real.arcsin (Real.sqrt u) : ℂ)) →
      z = pos ((φ k : ℝ) + 1) u ∨ z = -(pos ((φ k : ℝ) + 1) u : ℂ) := by
    intro k u z h
    have h1 : ((2 * ((φ k : ℝ) + 1) : ℝ) : ℂ) * (((2 * ((φ k : ℝ) + 1))⁻¹ : ℝ) : ℂ) = 1 := by
      have := hMpos (φ k)
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
    have h2 : z = ((2 * ((φ k : ℝ) + 1) : ℝ) : ℂ) * ((((2 * ((φ k : ℝ) + 1))⁻¹ : ℝ) : ℂ) * z) := by
      rw [← mul_assoc, h1, one_mul]
    unfold pos
    rcases h with h | h
    · left; rw [h2, h, ← Complex.ofReal_mul]
    · right; rw [h2, h, Complex.ofReal_mul (2 * ((φ k : ℝ) + 1))]; ring
  have hzeros : ∀ z : ℂ, g z = 0 ↔ ∃ i, z = x i ∨ z = -(x i : ℂ) := by
    intro z
    constructor
    · intro hz
      refine zeros_of_limit hgk hgd hlim (w := 0) (by rw [hg.1.one]; exact one_ne_zero) (s := fun i k => r (φ k) i)
        (N := φ) hφt (fun i k => hr0 _ _) (fun k i j hij hj => ?_) hrx hxt (fun R => ?_) hz
      · rw [hr _ i (by omega), hr _ j hj]
        exact pos_mono (hMpos _) ((hd (φ k)).ymono.monotone hij)
      · filter_upwards [hsmall R] with k hk z hzR hz0
        obtain ⟨i, hi⟩ := evalC_zero (by intro h; have := (hP (φ k)).one; rw [h] at this; simp at this) (hd (φ k)).deg
          (hd (φ k)).ymono.injective (fun i => ((hd (φ k)).zeros _).mpr ⟨i, rfl⟩) hz0
        have h2 := (hd (φ k)).ypos i
        refine ⟨i, i.2, ?_⟩
        rw [hr _ i i.2]
        exact hback k _ z (sin_sq_eq (hk z hzR) h2.1.le h2.2.le hi)
    · rintro ⟨i, rfl | rfl⟩
      · exact hgx i
      · rw [heven]; exact hgx i
  -- the critical points
  let F : ℕ → ℂ → ℂ := fun k z => a * Complex.cos (((2 * ((φ k : ℝ) + 1))⁻¹ : ℝ) * z) * gfun (P (φ k)) ((φ k : ℝ) + 1) z +
    (2 * ((φ k : ℝ) + 1) : ℝ) * Complex.sin (((2 * ((φ k : ℝ) + 1))⁻¹ : ℝ) * z) * deriv (gfun (P (φ k)) ((φ k : ℝ) + 1)) z
  let D : ℂ → ℂ := fun z => a * g z + z * deriv g z
  have hDd : Differentiable ℂ D := (hgd.const_mul _).add (differentiable_id.mul hgd.deriv)
  have hFd : ∀ k, Differentiable ℂ (F k) := fun k =>
    ((by fun_prop : Differentiable ℂ fun z : ℂ => (a : ℂ) * Complex.cos (((2 * ((φ k : ℝ) + 1))⁻¹ : ℝ) * z)).mul (hgk k)).add
      ((by fun_prop : Differentiable ℂ fun z : ℂ => ((2 * ((φ k : ℝ) + 1) : ℝ) : ℂ) *
        Complex.sin (((2 * ((φ k : ℝ) + 1))⁻¹ : ℝ) * z)).mul (hgk k).deriv)
  have hFlim : TendstoLocallyUniformly F D atTop := by
    refine tlu_of_joint hDd.continuous fun z₀ => ?_
    have joint : ∀ {A : ℕ → ℂ → ℂ} {B : ℂ → ℂ}, TendstoLocallyUniformly A B atTop → Continuous B →
        Tendsto (fun p : ℕ × ℂ => A p.1 p.2) (atTop ×ˢ 𝓝 z₀) (𝓝 (B z₀)) := by
      intro A B hAB hB
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨s, hs, h1⟩ := (Metric.tendstoLocallyUniformly_iff.mp hAB) (ε / 2) (half_pos hε) z₀
      have h2 := (Metric.tendsto_nhds.mp (hB.tendsto z₀)) (ε / 2) (half_pos hε)
      filter_upwards [h1.prod_mk (inter_mem hs h2)] with p hp
      have h3 := hp.1 p.2 hp.2.1
      have h4 : dist (B p.2) (B z₀) < ε / 2 := hp.2.2
      calc dist (A p.1 p.2) (B z₀) ≤ dist (A p.1 p.2) (B p.2) + dist (B p.2) (B z₀) := dist_triangle _ _ _
        _ < ε := by rw [dist_comm] at h3; linarith
    have hder : TendstoLocallyUniformly (fun k => deriv (gfun (P (φ k)) ((φ k : ℝ) + 1))) (deriv g) atTop :=
      tendstoLocallyUniformlyOn_univ.mp ((tendstoLocallyUniformlyOn_univ.mpr hlim).deriv
        (Eventually.of_forall fun k => (hgk k).differentiableOn) isOpen_univ)
    have h1 := joint (cos_scaled_tlu hMt) continuous_const
    have h2 := joint (sin_scaled_tlu hMt) continuous_id
    have h3 := joint hlim hgd.continuous
    have h4 := joint hder hgd.deriv.continuous
    have h5 := ((h1.const_mul (a : ℂ)).mul h3).add (h2.mul h4)
    rw [mul_one] at h5
    exact h5
  have hDzero : ∀ z : ℂ, D z = 0 ↔ ∃ i, z = p i ∨ z = -(p i : ℂ) := by
    have hcn : ∀ n, critPoly (a / 2) (P n) ≠ 0 ∧ (critPoly (a / 2) (P n)).natDegree = n := fun n => by
      have h1 := critPoly_ne (half_pos ha) (hP n).one
      exact ⟨h1, (zeros_exact h1 (critPoly_deg (hP n).deg) (y := fun i : Fin n => t n i.castSucc)
        (fun i j hij => Fin.castSucc_injective n ((hd n).tmono.injective hij)) fun i => ((hd n).crit _).mpr ⟨i, rfl⟩).1⟩
    have hDp : ∀ i, D (p i) = 0 := by
      intro i
      have h1 : Tendsto (fun k => F k (q (φ k) i : ℂ)) atTop (𝓝 (D (p i))) :=
        hFlim.tendsto_comp hDd.continuous.continuousAt ((Complex.continuous_ofReal.tendsto _).comp (hqp i))
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [hge i] with k hk
      have hi : i < φ k + 1 := by omega
      have ht0 := (hd (φ k)).tpos' ⟨i, hi⟩
      have ht1 := (hd (φ k)).tle ⟨i, hi⟩
      have hcr : (critPoly (a / 2) (P (φ k))).eval (t (φ k) ⟨i, hi⟩) = 0 := ((hd (φ k)).crit _).mpr ⟨⟨i, hk⟩, rfl⟩
      simp only [F]
      rw [crit_identity a _ (hMpos _), hq _ i hi, ← Complex.ofReal_mul, ← Complex.ofReal_sin, sin_pos_arg (hMpos _) ht1,
        ← Complex.ofReal_pow, Real.sq_sqrt ht0.le, evalC_ofReal, hcr]
      simp
    intro z
    constructor
    · intro hz
      refine zeros_of_limit hFd hDd hFlim (w := 0) (by simp [D, hg.1.one, ha.ne']) (s := fun i k => q (φ k) i)
        (N := φ) hφt (fun i k => hq0 _ _) (fun k i j hij hj => ?_) hqp hpt (fun R => ?_) hz
      · rw [hq _ i (by omega), hq _ j (by omega)]
        exact pos_mono (hMpos _) ((hd (φ k)).tmono.monotone hij)
      · filter_upwards [hsmall R] with k hk z hzR hz0
        simp only [F] at hz0
        rw [crit_identity a _ (hMpos _)] at hz0
        have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left (cos_ne_zero_of_small (hk z hzR)))).resolve_left two_ne_zero
        obtain ⟨i, hi⟩ := evalC_zero (hcn (φ k)).1 (hcn (φ k)).2 (f := fun i : Fin (φ k) => t (φ k) i.castSucc)
          (fun i j hij => Fin.castSucc_injective _ ((hd (φ k)).tmono.injective hij))
          (fun i => ((hd (φ k)).crit _).mpr ⟨i, rfl⟩) h1
        refine ⟨i, i.2, ?_⟩
        rw [hq _ i (by have := i.2; omega)]
        exact hback k _ z (sin_sq_eq (hk z hzR) ((hd (φ k)).tpos' _).le ((hd (φ k)).tle _) hi)
    · have hDe : ∀ z, D (-z) = D z := by
        intro z
        have h1 : deriv g (-z) = -deriv g z := by
          have h2 : g = fun w => g (-w) := funext fun w => (heven w).symm
          have h3 : deriv g z = -deriv g (-z) := by
            conv_lhs => rw [h2]
            exact deriv_comp_neg g z
          rw [h3, neg_neg]
        simp only [D, h1, heven]; ring
      rintro ⟨i, rfl | rfl⟩
      · exact hDp i
      · rw [hDe]; exact hDp i
  refine ⟨p, x, hp0 0, hpx, hpt, hzeros, fun i h => ?_, hDzero, hheight⟩
  have h1 : D (x i) = 0 := by simp only [D, h, hgx, mul_zero, add_zero]
  have hx0 : 0 < x i := (hp0 i).trans (hpx i).1
  obtain ⟨j, hj | hj⟩ := (hDzero _).mp h1
  · have h2 : x i = p j := by exact_mod_cast hj
    exact hgp j (by rw [← h2, hgx, Complex.zero_re])
  · have h2 : x i = -p j := by exact_mod_cast hj
    linarith [hp0 j]

/-- **Theorem 4.1: the extremal function has type exactly `1`.** -/
theorem extremal_type_exact {a : ℝ} (ha : 0 < a) {g : ℂ → ℂ} (hg : IsExtremal a .class1 g) {σ : ℝ} (hσ : σ < 1) :
    ¬ ExpTypeLE σ g := by
  intro h
  set τ : ℝ := max σ (1 / 2) with hτ
  have hτ0 : 0 < τ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hτ1 : τ < 1 := max_lt hσ (by norm_num)
  have h1 := (h.mono (le_max_left σ (1 / 2))).comp_mul (c := τ⁻¹) (by positivity)
  rw [← hτ, inv_mul_cancel₀ hτ0.ne'] at h1
  have hE := limitConst_pos ha .class1
  have h2 : limitConst a .class1 ≤ τ ^ a * limitConst a .class1 := by
    refine csInf_le (limitSet_bddBelow a .class1) ⟨fun z => g ((τ⁻¹ : ℝ) * z), ⟨h1, fun z => ?_, fun x => ?_, ?_⟩, fun x => ?_⟩
    · simp only [mul_neg, hg.1.even]
    · rw [← Complex.ofReal_mul]; exact hg.1.real _
    · simp only [mul_zero, hg.1.one]
    · have h3 := hg.2 (τ⁻¹ * x)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hτ0), Real.mul_rpow (by positivity) (abs_nonneg x), Real.inv_rpow hτ0.le,
        mul_assoc, inv_mul_le_iff₀ (by positivity)] at h3
      simpa using h3
  have h3 : τ ^ a < 1 := Real.rpow_lt_one hτ0.le hτ1 ha
  nlinarith

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.extremal_structure
#print axioms DiscreteSmoothing.Limit.extremal_type_exact
