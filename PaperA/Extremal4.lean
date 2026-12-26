import PaperA.Extremal3

/-!
# Bounded nodes, and all zeros of limits (tools for Theorem 4.1)
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-! ## The nodes stay bounded in the scaled variable -/

/-- For every fixed index `i` the scaled nodes `(2M)² t_i` are bounded, `M = n + 1`. The competitor is
`∏_{j<i} (1 - t/t_j)` times the minimizer of degree `n - i` for the larger exponent `a + 2i + 2`. -/
lemma node_upper {a : ℝ} (ha : 0 < a) (i : ℕ) : ∃ T : ℝ, 0 < T ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (P : ℝ[X]) (y : Fin n → ℝ) (t : Fin (n + 1) → ℝ), MinData a n P y t →
      ∀ hi : i < n + 1, (2 * ((n : ℝ) + 1)) ^ 2 * t ⟨i, hi⟩ ≤ T := by
  classical
  obtain ⟨_, β, _, hβ0, _, hβ⟩ := uniform_bounds ha
  have hE := limitConst_pos ha .class1
  set E := limitConst a .class1 with hEdef
  set a' : ℝ := a + 2 * i + 2 with ha'
  have ha'0 : 0 < a' := by positivity
  obtain ⟨S', hS'⟩ := (scaled_const_tendsto ha'0).bddAbove_range
  have hS'' : ∀ m : ℕ, (2 * ((m : ℝ) + 1)) ^ a' * polyConst (a' / 2) m ≤ |S'| := fun m =>
    (hS' ⟨m, rfl⟩).trans (le_abs_self _)
  set S : ℝ := ((i : ℝ) + 1) ^ a' * |S'| + 1 with hS
  have hS0 : 0 < S := by positivity
  refine ⟨2 * S / β ^ i / E + 1, by positivity, ?_⟩
  filter_upwards [hβ, (scaled_const_tendsto ha).eventually (lt_mem_nhds (half_lt_self hE)), eventually_ge_atTop i]
    with n hβn hEn hin P y t h hi
  by_contra hbig
  push Not at hbig
  set M : ℝ := (n : ℝ) + 1 with hM
  have hM0 : 0 < M := by positivity
  have h2M : 0 < 2 * M := by positivity
  set L := polyConst (a / 2) n with hL
  obtain ⟨m, rfl⟩ : ∃ m, n = m + i := ⟨n - i, by omega⟩
  obtain ⟨K, hK⟩ := exists_polyMin (half_pos ha'0) m
  set L' := polyConst (a' / 2) m with hL'
  have hL'0 : 0 ≤ L' := hK.nonneg
  have hL'S : (2 * M) ^ a' * L' ≤ S := by
    have h1 := hS'' m
    have h2 : 2 * M ≤ ((i : ℝ) + 1) * (2 * ((m : ℝ) + 1)) := by
      rw [hM]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) m)]
    calc (2 * M) ^ a' * L' ≤ (((i : ℝ) + 1) * (2 * ((m : ℝ) + 1))) ^ a' * L' := by gcongr
      _ = ((i : ℝ) + 1) ^ a' * ((2 * ((m : ℝ) + 1)) ^ a' * L') := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      _ ≤ ((i : ℝ) + 1) ^ a' * |S'| := by gcongr
      _ ≤ S := by rw [hS]; linarith
  -- the competitor
  let node : Fin i → ℝ := fun j => t ⟨j, by have := j.2; omega⟩
  have hnode : ∀ j, 0 < node j := fun j => h.tpos' _
  let Z : ℝ[X] := ∏ j : Fin i, (1 - Polynomial.C (node j)⁻¹ * X)
  have hZe : ∀ s, Z.eval s = ∏ j : Fin i, (1 - s / node j) := fun s => by
    simp only [Z, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    exact Finset.prod_congr rfl fun j _ => by rw [inv_mul_eq_div]
  have hZd : Z.natDegree ≤ i := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans (by simp)
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  let Q : ℝ[X] := Z * K
  have hQd : Q.natDegree ≤ m + i := natDegree_mul_le.trans (by have := hK.deg; omega)
  have hQ1 : Q.eval 0 = 1 := by simp only [Q, eval_mul, hK.one, hZe]; simp
  have hQ0 : ∀ j : Fin (m + i + 1), (j : ℕ) < i → Q.eval (t j) = 0 := by
    intro j hj
    simp only [Q, eval_mul, hZe]
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin i)), zero_mul]
    simp only [node]
    rw [div_self (h.tpos' _).ne', sub_self]
  have hQsmall : ∀ j : Fin (m + i + 1), i ≤ (j : ℕ) → t j ^ (a / 2) * |Q.eval (t j)| < L := by
    intro j hj
    set s := t j with hs
    have hs0 : 0 < s := h.tpos' j
    set σ : ℝ := (2 * M) ^ 2 * s with hσ
    have hσ0 : 0 < σ := by positivity
    have hσbig : 2 * S / β ^ i / E < σ := by
      have h1 : t ⟨i, hi⟩ ≤ s := h.tmono.monotone hj
      have : (2 * M) ^ 2 * t ⟨i, hi⟩ ≤ σ := by rw [hσ]; gcongr
      linarith
    have hZb : |Z.eval s| ≤ (σ / β) ^ i := by
      rw [hZe, Finset.abs_prod]
      calc _ ≤ ∏ _j : Fin i, σ / β := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
            have h1 : node k ≤ s := h.tmono.monotone (by
              show (⟨(k : ℕ), _⟩ : Fin (m + i + 1)) ≤ j
              exact (show (k : ℕ) ≤ (j : ℕ) by have := k.2; omega))
            have h2 : 1 ≤ s / node k := by rw [one_le_div (hnode k)]; exact h1
            have h3 : s / node k ≤ σ / β := by
              have h4 := hβn P y t h ⟨k, by have := k.2; omega⟩
              rw [div_le_div_iff₀ (hnode k) hβ0, hσ]
              calc s * β ≤ s * ((2 * M) ^ 2 * node k) := by gcongr
                _ = _ := by ring
            rw [abs_of_nonpos (by linarith)]; linarith
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hKb : s ^ (a' / 2) * |K.eval s| ≤ L' := hK.le s ⟨hs0.le, h.tle j⟩
    have hsplit : s ^ (a' / 2) = s ^ (a / 2) * s ^ (i + 1) := by
      rw [← Real.rpow_natCast s (i + 1), ← Real.rpow_add hs0]; congr 1; rw [ha']; push_cast; ring
    have hMsplit : (2 * M) ^ a' = (2 * M) ^ a * ((2 * M) ^ 2) ^ (i + 1) := by
      rw [← pow_mul, ← Real.rpow_natCast (2 * M) (2 * (i + 1)), ← Real.rpow_add h2M]; congr 1; rw [ha']; push_cast; ring
    have h1 : (2 * M) ^ a * (s ^ (a / 2) * |Q.eval s|) * σ ≤ S / β ^ i := by
      have e : |Q.eval s| = |Z.eval s| * |K.eval s| := by simp only [Q, eval_mul, abs_mul]
      rw [e, le_div_iff₀ (by positivity)]
      calc (2 * M) ^ a * (s ^ (a / 2) * (|Z.eval s| * |K.eval s|)) * σ * β ^ i
          ≤ (2 * M) ^ a * (s ^ (a / 2) * ((σ / β) ^ i * |K.eval s|)) * σ * β ^ i := by gcongr
        _ = (2 * M) ^ a' * (s ^ (a' / 2) * |K.eval s|) := by
            have e2 : (σ / β) ^ i * β ^ i = σ ^ i := by rw [← mul_pow, div_mul_cancel₀ _ hβ0.ne']
            have e3 : σ ^ (i + 1) = ((2 * M) ^ 2) ^ (i + 1) * s ^ (i + 1) := by rw [hσ, mul_pow]
            rw [hsplit, hMsplit]
            calc _ = (2 * M) ^ a * s ^ (a / 2) * |K.eval s| * (((σ / β) ^ i * β ^ i) * σ) := by ring
              _ = (2 * M) ^ a * s ^ (a / 2) * |K.eval s| * σ ^ (i + 1) := by rw [e2, pow_succ]
              _ = _ := by rw [e3]; ring
        _ ≤ (2 * M) ^ a' * L' := by gcongr
        _ ≤ S := hL'S
    have h2 : (2 * M) ^ a * (s ^ (a / 2) * |Q.eval s|) < E / 2 := by
      rw [div_lt_iff₀ hE] at hσbig
      have h3 : S / β ^ i < E / 2 * σ := by
        have : 2 * S / β ^ i = 2 * (S / β ^ i) := by ring
        linarith
      exact lt_of_mul_lt_mul_right (h1.trans_lt h3) hσ0.le
    exact lt_of_mul_lt_mul_left (h2.trans hEn) (by positivity)
  -- `V = P - Q` has the sign of the Lagrange weights at every node, but `V(0) = 0`
  have hV := SmoothProof.lagrange_interp_zero (U := P - Q) ((natDegree_sub_le _ _).trans (max_le h.min.deg hQd))
    h.tmono.injective
  rw [eval_sub, h.min.one, hQ1, sub_self] at hV
  have hpos : ∀ j : Fin (m + i + 1), 0 < (P - Q).eval (t j) * SmoothProof.lagrangeWeight0 t j := by
    intro j
    have hw := SmoothProof.lagrangeWeight0_sign h.tpos' h.tmono j
    have hsg : 0 < (-1 : ℝ) ^ (j : ℕ) * (P - Q).eval (t j) := by
      rw [eval_sub, mul_sub]
      rcases lt_or_ge (j : ℕ) i with hj | hj
      · rw [hQ0 j hj, mul_zero, sub_zero]; exact h.sign j
      · have h1 := hQsmall j hj
        have hh := h.height' j
        rw [← hL] at hh
        rw [← hh] at h1
        have h2 := lt_of_mul_lt_mul_left h1 (Real.rpow_nonneg (h.tpos' j).le _)
        have h3 : (-1 : ℝ) ^ (j : ℕ) * Q.eval (t j) ≤ |Q.eval (t j)| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_pow]; simp
        linarith
    have hsq : ((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ)) = 1 := by rw [← mul_pow]; norm_num
    have := mul_pos hsg hw
    calc (0 : ℝ) < _ := this
      _ = ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ)) * ((P - Q).eval (t j) * SmoothProof.lagrangeWeight0 t j) := by ring
      _ = _ := by rw [hsq, one_mul]
  have := Finset.sum_pos (fun j _ => hpos j) ⟨(0 : Fin (m + i + 1)), Finset.mem_univ _⟩
  rw [← hV] at this
  exact lt_irrefl _ this

/-! ## Joint limits and locally uniform limits -/

lemma tlu_of_joint {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hf : Continuous f)
    (h : ∀ x, Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) : TendstoLocallyUniformly F f atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have h1 : Tendsto (fun p : ℕ × ℂ => f p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := (hf.tendsto x).comp tendsto_snd
  exact ((h1.prodMk_nhds (h x))).mono_right (nhds_le_uniformity (f x))

lemma cos_scaled_tlu {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    TendstoLocallyUniformly (fun k (z : ℂ) => Complex.cos (((2 * M k)⁻¹ : ℝ) * z)) (fun _ => 1) atTop := by
  refine tlu_of_joint continuous_const fun x => ?_
  have h1 : Tendsto (fun k => (((2 * M k)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp (hM.const_mul_atTop two_pos))
  have h2 : Tendsto (fun p : ℕ × ℂ => (((2 * M p.1)⁻¹ : ℝ) : ℂ) * p.2) (atTop ×ˢ 𝓝 x) (𝓝 (((0 : ℝ) : ℂ) * x)) :=
    (h1.comp tendsto_fst).mul tendsto_snd
  have h3 := (Complex.continuous_cos.tendsto _).comp h2
  rw [Complex.ofReal_zero, zero_mul, Complex.cos_zero] at h3
  exact h3

lemma sin_scaled_tlu {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    TendstoLocallyUniformly (fun k (z : ℂ) => (2 * M k : ℝ) * Complex.sin (((2 * M k)⁻¹ : ℝ) * z)) (fun z => z) atTop := by
  refine tlu_of_joint continuous_id fun x => ?_
  have h1 : Tendsto (fun k => (((2 * M k)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp (hM.const_mul_atTop two_pos))
  have h2 : Tendsto (fun p : ℕ × ℂ => (((2 * M p.1)⁻¹ : ℝ) : ℂ) * p.2) (atTop ×ˢ 𝓝 x) (𝓝 (((0 : ℝ) : ℂ) * x)) :=
    (h1.comp tendsto_fst).mul tendsto_snd
  have h3 := (tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 x)).mul ((sincC_differentiable.continuous.tendsto _).comp h2)
  rw [Complex.ofReal_zero, zero_mul, sincC_zero, mul_one] at h3
  refine h3.congr' ?_
  have h4 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 x, 0 < M p.1 := tendsto_fst.eventually (hM.eventually_gt_atTop 0)
  filter_upwards [h4] with p hp
  simp only [Function.comp]
  have hc : (((2 * M p.1)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (2 * M p.1)⁻¹).ne'
  rcases eq_or_ne p.2 0 with h0 | h0
  · simp [h0]
  · rw [sincC_of_ne (mul_ne_zero hc h0)]
    push_cast at hc ⊢
    have h5 : (M p.1 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp

/-! ## All zeros of a limit -/

/-- If the zeros of `F k` in every fixed disc are, for large `k`, among `± s i k`, with `s i k` increasing in `i` and
`s i k → σ i`, `σ i → ∞`, then every zero of the limit is one of `± σ i`. -/
lemma zeros_of_limit {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hF : ∀ m, Differentiable ℂ (F m)) (hG : Differentiable ℂ G)
    (hlim : TendstoLocallyUniformly F G atTop) {w : ℂ} (hw : G w ≠ 0) {s : ℕ → ℕ → ℝ} {σ : ℕ → ℝ} {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hs0 : ∀ i k, 0 ≤ s i k) (hmono : ∀ k i j, i ≤ j → j < N k → s i k ≤ s j k)
    (hs : ∀ i, Tendsto (fun k => s i k) atTop (𝓝 (σ i))) (hσ : Tendsto σ atTop atTop)
    (hz : ∀ R : ℝ, ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ < R → F k z = 0 → ∃ i < N k, z = s i k ∨ z = -(s i k : ℂ))
    {z : ℂ} (h0 : G z = 0) : ∃ i, z = σ i ∨ z = -(σ i : ℂ) := by
  by_contra hno
  push Not at hno
  obtain ⟨J, hJ⟩ := (hσ.eventually_gt_atTop (‖z‖ + 1)).exists
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ i ∈ Finset.range (J + 1), ρ ≤ ‖z - σ i‖ ∧ ρ ≤ ‖z + σ i‖ := by
    have hne : (Finset.range (J + 1)).Nonempty := ⟨0, by simp⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image (Finset.range (J + 1)) (fun i => min ‖z - σ i‖ ‖z + σ i‖) hne
    have hpos : 0 < min ‖z - σ i₀‖ ‖z + σ i₀‖ := by
      refine lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr (hno i₀).1)) (norm_pos_iff.mpr fun h1 => (hno i₀).2 ?_)
      exact eq_neg_of_add_eq_zero_left h1
    refine ⟨min 1 (min ‖z - σ i₀‖ ‖z + σ i₀‖), lt_min one_pos hpos, min_le_left _ _, fun i hi => ?_⟩
    have h1 := (min_le_right 1 _).trans (hi₀ i hi)
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩
  have hclose : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (J + 1), |s i k - σ i| < ρ / 2 := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact (Metric.tendsto_nhds.mp (hs i)) (ρ / 2) (half_pos hρ0)
  obtain ⟨k, ⟨y, hy, hy0⟩, h1, h2, h3, h4⟩ := ((hurwitz hF hG hlim hw h0 (half_pos hρ0)).and
    ((hz (‖z‖ + 1)).and (hclose.and (((hs J).eventually (lt_mem_nhds hJ)).and (hN.eventually_gt_atTop J))))).exists
  have hyn := mem_ball_iff_norm.mp hy
  have hyR : ‖y‖ < ‖z‖ + 1 := by have := norm_sub_norm_le y z; linarith
  obtain ⟨i, hi, hor⟩ := h1 y hyR hy0
  have hnorm : ‖y‖ = s i k := by
    rcases hor with h5 | h5 <;> rw [h5] <;> simp [abs_of_nonneg (hs0 i k)]
  have hiJ : i < J := by
    by_contra h5; push Not at h5
    have := hmono k J i h5 hi
    linarith
  have hmem : i ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
  have h6 := h2 i hmem
  have h7 : ‖((s i k : ℂ)) - σ i‖ < ρ / 2 := by rw [← Complex.ofReal_sub, Complex.norm_real]; exact h6
  rcases hor with h5 | h5
  · have h8 : ‖z - σ i‖ ≤ ‖y - z‖ + ‖(s i k : ℂ) - σ i‖ := by
      rw [show z - σ i = -(y - z) + ((s i k : ℂ) - σ i) by rw [h5]; ring]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith [(hρ i hmem).1]
  · have h8 : ‖z + σ i‖ ≤ ‖y - z‖ + ‖(s i k : ℂ) - σ i‖ := by
      rw [show z + σ i = -(y - z) + -((s i k : ℂ) - σ i) by rw [h5]; ring]
      exact (norm_add_le _ _).trans (by rw [norm_neg, norm_neg])
    linarith [(hρ i hmem).2]

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.node_upper
#print axioms DiscreteSmoothing.Limit.zeros_of_limit
