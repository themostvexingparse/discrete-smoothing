import PaperA.Extremal2

/-!
# Existence, uniqueness and convergence (Theorem 4.1, first class)
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- `(n + 1)^a C_j(a, n) → E_j(a)`. -/
lemma limit_shift {a : ℝ} (ha : 0 < a) (cls : KernelClass) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ a * finiteConst a n cls) atTop (𝓝 (limitConst a cls)) := by
  have h1 := theoremA_limit ha cls
  have h2 : Tendsto (fun n : ℕ => (((n : ℝ) / ((n : ℝ) + 1)) ^ a)⁻¹) atTop (𝓝 ((1 ^ a)⁻¹)) :=
    ((tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const (Or.inl one_ne_zero)).inv₀ (by simp)
  have h3 := h2.mul h1
  rw [Real.one_rpow, inv_one, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.div_rpow hn0.le (by positivity)]
  field_simp

/-- `S_n = (2(n + 1))^a min max t^{a/2}|P| → E₁(a)`. -/
lemma scaled_const_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (2 * ((n : ℝ) + 1)) ^ a * polyConst (a / 2) n) atTop (𝓝 (limitConst a .class1)) := by
  refine (limit_shift ha .class1).congr fun n => ?_
  rw [finiteConst_class1 ha, Real.mul_rpow (by norm_num) (by positivity)]; ring

/-- `2M sin(x/2M) → x`. -/
lemma scaled_sin_tendsto {M x : ℕ → ℝ} {x₀ : ℝ} (hM : Tendsto M atTop atTop) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => 2 * M k * Real.sin ((2 * M k)⁻¹ * x k)) atTop (𝓝 x₀) := by
  have h1 : Tendsto (fun k => (2 * M k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hM.const_mul_atTop two_pos)
  have h2 := hx.mul ((Real.continuous_sinc.tendsto _).comp (h1.mul hx))
  rw [zero_mul, Real.sinc_zero, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [hM.eventually_gt_atTop 0] with k hk
  simp only [Function.comp]
  rcases eq_or_ne (x k) 0 with h0 | h0
  · simp [h0]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero (by positivity) h0)]
    field_simp

/-- Everything known about the minimizer of degree `n` and its nodes. -/
structure MinData (a : ℝ) (n : ℕ) (P : ℝ[X]) (y : Fin n → ℝ) (t : Fin (n + 1) → ℝ) : Prop where
  min : IsPolyMin (a / 2) n P
  ymono : StrictMono y
  tmono : StrictMono t
  deg : P.natDegree = n
  ypos : ∀ i, 0 < y i ∧ y i < 1
  tpos : 0 < t 0
  tlast : t (Fin.last n) = 1
  between : ∀ i : Fin n, t i.castSucc < y i ∧ y i < t i.succ
  zeros : ∀ x, P.eval x = 0 ↔ ∃ i, x = y i
  crit : ∀ x, (critPoly (a / 2) P).eval x = 0 ↔ ∃ i : Fin n, x = t i.castSucc
  height : ∀ i, t i ^ (a / 2) * |P.eval (t i)| = polyConst (a / 2) n
  sign : ∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * P.eval (t i)

lemma exists_minData {a : ℝ} (ha : 0 < a) (n : ℕ) {P : ℝ[X]} (hP : IsPolyMin (a / 2) n P) : ∃ y t, MinData a n P y t := by
  obtain ⟨y, t, h1, h2, h3, h4, h5, h6, h7, h8, _, h9, h10, h11, _⟩ := lemma_finite_real (half_pos ha) hP
  exact ⟨y, t, hP, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

namespace MinData

variable {a : ℝ} {n : ℕ} {P : ℝ[X]} {y : Fin n → ℝ} {t : Fin (n + 1) → ℝ}

lemma tpos' (h : MinData a n P y t) (i : Fin (n + 1)) : 0 < t i := h.tpos.trans_le (h.tmono.monotone (Fin.zero_le i))

lemma tle (h : MinData a n P y t) (i : Fin (n + 1)) : t i ≤ 1 := (h.tmono.monotone (Fin.le_last i)).trans h.tlast.le

lemma Lpos (h : MinData a n P y t) (ha : 0 < a) : 0 < polyConst (a / 2) n := (polyMin_contacts (half_pos ha) h.min).1

lemma height' (h : MinData a n P y t) (i : Fin (n + 1)) :
    t i ^ (a / 2) * ((-1 : ℝ) ^ (i : ℕ) * P.eval (t i)) = polyConst (a / 2) n := by
  rw [← h.height i]
  have h1 : |P.eval (t i)| = (-1 : ℝ) ^ (i : ℕ) * P.eval (t i) := by
    rw [← abs_of_pos (h.sign i), abs_mul, abs_pow]; simp
  rw [h1]

/-- A lower bound for every node in the scaled variable. -/
lemma node_lower (h : MinData a n P y t) (ha : 0 < a) {B σ : ℝ} (hB0 : 0 < B) (hσ : 0 < σ)
    (hB : ∀ x : ℝ, ‖gfun P ((n : ℝ) + 1) x‖ ≤ B) (hS : σ ≤ (2 * ((n : ℝ) + 1)) ^ a * polyConst (a / 2) n) (i : Fin (n + 1)) :
    (σ / B) ^ (2 / a) ≤ (2 * ((n : ℝ) + 1)) ^ 2 * t i := by
  set M : ℝ := (n : ℝ) + 1 with hM
  have hM0 : 0 < M := by positivity
  have ht := h.tpos' i
  -- `|P(t_i)| ≤ B`, since `t_i` is a value of `sin²`
  have hPB : |P.eval (t i)| ≤ B := by
    have h1 := hB (2 * M * Real.arcsin (Real.sqrt (t i)))
    rw [gfun_ofReal, inv_mul_cancel_left₀ (by positivity), Complex.norm_real, Real.sin_arcsin
      (by linarith [Real.sqrt_nonneg (t i)]) (Real.sqrt_le_one.mpr (h.tle i)), Real.sq_sqrt ht.le] at h1
    exact h1
  have h2 : (2 * M) ^ a = ((2 * M) ^ 2) ^ (a / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have h3 : σ ≤ ((2 * M) ^ 2 * t i) ^ (a / 2) * B := by
    refine hS.trans ?_
    rw [← h.height i, h2, Real.mul_rpow (by positivity) ht.le, mul_assoc]
    gcongr
  rw [← div_le_iff₀ hB0] at h3
  have h4 := Real.rpow_le_rpow (by positivity) h3 (show 0 ≤ 2 / a by positivity)
  rw [← Real.rpow_mul (by positivity)] at h4
  have : a / 2 * (2 / a) = 1 := by field_simp
  rwa [this, Real.rpow_one] at h4

/-- The stability estimate with an explicit function of `x`. -/
lemma stability (h : MinData a n P y t) (ha : 0 < a) {B β : ℝ} (hβ : 0 < β) (hB : ∀ x : ℝ, ‖gfun P ((n : ℝ) + 1) x‖ ≤ B)
    (hβt : β ≤ (2 * ((n : ℝ) + 1)) ^ 2 * t 0) {R : ℝ[X]} {L' : ℝ} (hR : PolyBound (a / 2) n R L') (x : ℝ) :
    |R.eval (Real.sin ((2 * ((n : ℝ) + 1))⁻¹ * x) ^ 2) - P.eval (Real.sin ((2 * ((n : ℝ) + 1))⁻¹ * x) ^ 2)| ≤
      2 * (L' / polyConst (a / 2) n - 1) * ((1 + |x| ^ 2 * Real.exp |x| / β) * (B * Real.exp |x|)) := by
  set M : ℝ := (n : ℝ) + 1 with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL := h.Lpos ha
  have hLL : polyConst (a / 2) n ≤ L' := csInf_le (polySet_bddBelow _ n) ⟨R, hR⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 := stability_class1 (b := a / 2) h.tpos' h.tmono h.min.deg hR.deg h.min.one hR.one hL hLL h.height'
    (fun i => hR.le _ ⟨(h.tpos' i).le, h.tle i⟩) (Complex.sin (((2 * M)⁻¹ : ℝ) * (x : ℂ)) ^ 2)
  have h2 := product_bound h.min.one h.deg h.ymono (fun i => (h.ypos i).1) (fun i => (h.zeros _).mpr ⟨i, rfl⟩) h.tpos
    (fun i => (h.between i).2) hM1 (by rw [hM]; linarith) hB (x : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  have e : evalC (R - P) (Complex.sin (((2 * M)⁻¹ : ℝ) * (x : ℂ)) ^ 2) =
      ((R.eval (Real.sin ((2 * M)⁻¹ * x) ^ 2) - P.eval (Real.sin ((2 * M)⁻¹ * x) ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_pow, evalC_ofReal, eval_sub]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
  have hq : 0 ≤ 2 * (L' / polyConst (a / 2) n - 1) := by
    have : 1 ≤ L' / polyConst (a / 2) n := by rw [one_le_div hL]; exact hLL
    linarith
  refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hq)
  gcongr

end MinData

/-- The function is extremal for `E₁(a)`. -/
def IsExtremal (a : ℝ) (cls : KernelClass) (g : ℂ → ℂ) : Prop :=
  InLimitClass cls g ∧ ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ limitConst a cls

/-- The bounds that hold uniformly in `n`. -/
lemma uniform_bounds {a : ℝ} (ha : 0 < a) : ∃ B β : ℝ, 0 < B ∧ 0 < β ∧
    (∀ (n : ℕ) (P : ℝ[X]), IsPolyMin (a / 2) n P → ∀ x : ℝ, ‖gfun P ((n : ℝ) + 1) x‖ ≤ B) ∧
    ∀ᶠ n : ℕ in atTop, ∀ (P : ℝ[X]) (y : Fin n → ℝ) (t : Fin (n + 1) → ℝ), MinData a n P y t →
      ∀ i, β ≤ (2 * ((n : ℝ) + 1)) ^ 2 * t i := by
  have hE := limitConst_pos ha .class1
  have hS := scaled_const_tendsto ha
  obtain ⟨S, hSb⟩ := hS.bddAbove_range
  have hSb' : ∀ n : ℕ, (2 * ((n : ℝ) + 1)) ^ a * polyConst (a / 2) n ≤ S := fun n => hSb ⟨n, rfl⟩
  have hB : ∀ (n : ℕ) (P : ℝ[X]), IsPolyMin (a / 2) n P → ∀ x : ℝ, ‖gfun P ((n : ℝ) + 1) x‖ ≤ bigB a S := fun n P hP =>
    gfun_bounded ha (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith) hP (hSb' n)
  have hB0 : 0 < bigB a S := by
    obtain ⟨P, hP⟩ := exists_polyMin (half_pos ha) 0
    have h1 := hB 0 P hP 0
    rw [Complex.ofReal_zero, gfun_zero _ _ hP.one, norm_one] at h1
    linarith
  refine ⟨bigB a S, (limitConst a .class1 / 2 / bigB a S) ^ (2 / a), hB0, by positivity, hB, ?_⟩
  filter_upwards [hS.eventually (lt_mem_nhds (half_lt_self hE))] with n hn P y t h i
  exact h.node_lower ha hB0 (half_pos hE) (hB n P h.min) hn.le i

/-- A subsequential limit of the finite extremal functions is extremal, and every extremal function is equal to it. -/
lemma limit_is_unique_extremal {a : ℝ} (ha : 0 < a) {P : ℕ → ℝ[X]} (hP : ∀ n, IsPolyMin (a / 2) n (P n)) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) {G : ℂ → ℂ} (hG : ExpTypeLE 1 G)
    (hlim : TendstoLocallyUniformly (fun k => gfun (P (ψ k)) ((ψ k : ℝ) + 1)) G atTop) :
    IsExtremal a .class1 G ∧ ∀ f, IsExtremal a .class1 f → f = G := by
  obtain ⟨B, β, hB0, hβ0, hB, hβ⟩ := uniform_bounds ha
  have hpt : ∀ z, Tendsto (fun k => gfun (P (ψ k)) ((ψ k : ℝ) + 1) z) atTop (𝓝 (G z)) := fun z =>
    (tendstoLocallyUniformlyOn_univ.mpr hlim).tendsto_at (Set.mem_univ z)
  have hMt : Tendsto (fun k => (ψ k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hψ)
  have hGr : ∀ x : ℝ, (G x).im = 0 := fun x => by
    have h1 := (Complex.continuous_im.tendsto _).comp (hpt x)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
    simp only [Function.comp, gfun_ofReal, Complex.ofReal_im]
  have hGc : LimitClass1 G := by
    refine ⟨hG, fun z => ?_, hGr, ?_⟩
    · refine tendsto_nhds_unique (hpt (-z)) ((hpt z).congr fun k => ?_)
      rw [gfun_neg]
    · refine tendsto_nhds_unique (hpt 0) (tendsto_const_nhds.congr fun k => ?_)
      rw [gfun_zero _ _ (hP _).one]
  have hSψ := (scaled_const_tendsto ha).comp hψ
  refine ⟨⟨hGc, fun x => ?_⟩, fun f hf => ?_⟩
  · have h1 := ((scaled_sin_tendsto hMt (tendsto_const_nhds (x := x))).abs.rpow_const (p := a) (Or.inr ha.le)).mul (hpt x).norm
    exact le_of_tendsto_of_tendsto' h1 hSψ fun k => gfun_weight (by positivity) (hP (ψ k)) x
  · refine eq_of_real hf.1.type.diff hG.diff fun x => ?_
    have h1 := unique_of_stability (cls := .class1) ha (limitConst_pos ha .class1) hψ (P := fun k => P (ψ k))
      (L := fun k => polyConst (a / 2) (ψ k)) hSψ
      (C := fun x => (1 + |x| ^ 2 * Real.exp |x| / β) * (B * Real.exp |x|)) (by
        filter_upwards [hψ.eventually hβ] with k hk R L' hR _ x
        obtain ⟨y, t, hd⟩ := exists_minData ha (ψ k) (hP (ψ k))
        exact hd.stability ha hβ0 (hB _ _ (hP _)) (hk _ y t hd 0) hR x) (G := fun x => (G x).re) (fun x => by
        have h2 := (Complex.continuous_re.tendsto _).comp (hpt x)
        refine h2.congr fun k => ?_
        simp only [Function.comp, gfun_ofReal, Complex.ofReal_re]) hf.1 hf.2 x
    apply Complex.ext
    · exact h1
    · rw [hf.1.real x, hGr x]

/-- Convergence of a whole sequence from subsequences, locally uniformly. -/
lemma tlu_of_subseq {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hF : ∀ n, Continuous (F n)) (hG : Continuous G)
    (h : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∃ φ : ℕ → ℕ, TendstoLocallyUniformly (fun k => F (ψ (φ k))) G atTop) :
    TendstoLocallyUniformly F G atTop := by
  have key : ∀ r : ℝ, Tendsto (fun n => ⨆ z : Metric.closedBall (0 : ℂ) r, ‖F n z - G z‖) atTop (𝓝 0) := by
    intro r
    refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
    obtain ⟨φ, hφ⟩ := h ψ hψ
    refine ⟨φ, ?_⟩
    have h1 : TendstoUniformlyOn (fun k => F (ψ (φ k))) G atTop (Metric.closedBall 0 r) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).mp hφ.tendstoLocallyUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff] at h1
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h1 (ε / 2) (half_pos hε)] with k hk
    have h2 : (⨆ z : Metric.closedBall (0 : ℂ) r, ‖F (ψ (φ k)) z - G z‖) ≤ ε / 2 := by
      refine Real.iSup_le (fun z => ?_) (by linarith)
      have := hk z z.2
      rw [dist_comm, dist_eq_norm] at this; exact this.le
    have h3 : 0 ≤ ⨆ z : Metric.closedBall (0 : ℂ) r, ‖F (ψ (φ k)) z - G z‖ := Real.iSup_nonneg fun z => norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]; linarith
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε z
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ?_⟩
  filter_upwards [(key (‖z‖ + 1)).eventually (gt_mem_nhds hε)] with n hn w hw
  have hw' : w ∈ Metric.closedBall (0 : ℂ) (‖z‖ + 1) := by
    have h1 := norm_sub_norm_le w z
    have h2 := mem_ball_iff_norm.mp hw
    rw [mem_closedBall_zero_iff]; linarith
  have hbdd : BddAbove (Set.range fun z : Metric.closedBall (0 : ℂ) (‖z‖ + 1) => ‖F n z - G z‖) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (‖z‖ + 1)).exists_bound_of_continuousOn ((hF n).sub hG).continuousOn
    exact ⟨C, by rintro _ ⟨u, rfl⟩; exact hC u u.2⟩
  rw [dist_comm, dist_eq_norm]
  exact (le_ciSup hbdd ⟨w, hw'⟩).trans_lt hn

/-- **Theorem 4.1, first class: existence, uniqueness, convergence.** For every real `a > 0` the infimum `E₁(a)` is attained by
exactly one function `g`, and `P_n(sin²(z/2(n+1))) → g(z)` locally uniformly on `ℂ` for the minimizers `P_n` of Lemma 3.4. -/
theorem extremal_class1 {a : ℝ} (ha : 0 < a) : ∃ g : ℂ → ℂ, IsExtremal a .class1 g ∧ (∀ f, IsExtremal a .class1 f → f = g) ∧
    ∀ P : ℕ → ℝ[X], (∀ n, IsPolyMin (a / 2) n (P n)) →
      TendstoLocallyUniformly (fun n => gfun (P n) ((n : ℝ) + 1)) g atTop := by
  obtain ⟨B, β, hB0, hβ0, hB, hβ⟩ := uniform_bounds ha
  have htype : ∀ {n : ℕ} {P : ℝ[X]}, IsPolyMin (a / 2) n P → ExpTypeLE 1 (gfun P ((n : ℝ) + 1)) := fun h =>
    gfun_type h.deg (by positivity) (by linarith)
  choose P₀ hP₀ using exists_polyMin (half_pos ha)
  obtain ⟨G, φ, hφ, hG, _, hlim⟩ := montel (fun n => gfun (P₀ n) ((n : ℝ) + 1)) (fun n => htype (hP₀ n))
    (fun n => hB n _ (hP₀ n))
  obtain ⟨h1, h2⟩ := limit_is_unique_extremal ha hP₀ hφ.tendsto_atTop hG hlim
  refine ⟨G, h1, h2, fun P hP => ?_⟩
  refine tlu_of_subseq (fun n => (htype (hP n)).diff.continuous) hG.diff.continuous fun ψ hψ => ?_
  obtain ⟨G', φ', hφ', hG', _, hlim'⟩ := montel (fun k => gfun (P (ψ k)) ((ψ k : ℝ) + 1)) (fun k => htype (hP _))
    (fun k => hB _ _ (hP _))
  obtain ⟨h3, _⟩ := limit_is_unique_extremal ha hP (hψ.comp hφ'.tendsto_atTop) hG' hlim'
  rw [h2 G' h3] at hlim'
  exact ⟨φ', hlim'⟩

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.extremal_class1
