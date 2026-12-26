import PaperA.Extremal5

/-!
# The second class (Theorem 4.1, last sentence)

The infimum `E₂(a)` is attained by exactly one function, `g_{a/2}(x/2)²`.
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- The `2m + 1` nodes of `P²`: peaks and zeros of `P` in turn. -/
lemma nodes_square {a : ℝ} {m : ℕ} {P : ℝ[X]} {y : Fin m → ℝ} {t : Fin (m + 1) → ℝ} (h : MinData a m P y t) :
    ∃ x : Fin (2 * m + 1) → ℝ, StrictMono x ∧ (∀ i, 0 < x i ∧ x i ≤ 1) ∧
      (∀ i : Fin (2 * m + 1), (i : ℕ) % 2 = 0 → x i = t ⟨(i : ℕ) / 2, by omega⟩) ∧
      (∀ i : Fin (2 * m + 1), (i : ℕ) % 2 ≠ 0 → P.eval (x i) = 0) ∧
      (∀ i : Fin (2 * m + 1), t ⟨(i : ℕ) / 2, by omega⟩ ≤ x i) := by
  let x : Fin (2 * m + 1) → ℝ := fun i =>
    if hi : (i : ℕ) % 2 = 0 then t ⟨(i : ℕ) / 2, by omega⟩ else y ⟨(i : ℕ) / 2, by omega⟩
  have hxe : ∀ i : Fin (2 * m + 1), (hi : (i : ℕ) % 2 = 0) → x i = t ⟨(i : ℕ) / 2, by omega⟩ := fun i hi => dite_eq_left hi
  have hxo : ∀ i : Fin (2 * m + 1), (hi : ¬ (i : ℕ) % 2 = 0) → x i = y ⟨(i : ℕ) / 2, by omega⟩ := fun i hi => dite_eq_right hi
  refine ⟨x, ?_, fun i => ?_, hxe, fun i hi => ?_, fun i => ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    by_cases hi : (i : ℕ) % 2 = 0
    · rw [hxe _ (by simpa using hi), hxo _ (by rw [Fin.val_succ]; omega)]
      have h1 := (h.between ⟨(i : ℕ) / 2, by omega⟩).1
      have e1 : (⟨((i.castSucc : Fin (2 * m + 1)) : ℕ) / 2, by omega⟩ : Fin (m + 1)) =
          Fin.castSucc ⟨(i : ℕ) / 2, by omega⟩ := Fin.ext (by simp)
      have e2 : (⟨((i.succ : Fin (2 * m + 1)) : ℕ) / 2, by rw [Fin.val_succ]; omega⟩ : Fin m) = ⟨(i : ℕ) / 2, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [e1, e2]; exact h1
    · rw [hxo _ (by simpa using hi), hxe _ (by rw [Fin.val_succ]; omega)]
      have h1 := (h.between ⟨(i : ℕ) / 2, by omega⟩).2
      have e1 : (⟨((i.castSucc : Fin (2 * m + 1)) : ℕ) / 2, by rw [Fin.val_castSucc]; omega⟩ : Fin m) =
          ⟨(i : ℕ) / 2, by omega⟩ := Fin.ext (by simp)
      have e2 : (⟨((i.succ : Fin (2 * m + 1)) : ℕ) / 2, by omega⟩ : Fin (m + 1)) =
          Fin.succ ⟨(i : ℕ) / 2, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [e1, e2]; exact h1
  · by_cases hi : (i : ℕ) % 2 = 0
    · rw [hxe i hi]; exact ⟨h.tpos' _, h.tle _⟩
    · rw [hxo i hi]; exact ⟨(h.ypos _).1, (h.ypos _).2.le⟩
  · rw [hxo i hi]; exact (h.zeros _).mpr ⟨_, rfl⟩
  · by_cases hi : (i : ℕ) % 2 = 0
    · rw [hxe i hi]
    · rw [hxo i hi]; exact (h.between ⟨(i : ℕ) / 2, by omega⟩).1.le

lemma prod_half (F : ℕ → ℝ) (m : ℕ) : ∏ j ∈ Finset.range (2 * m), F (j / 2) = (∏ j ∈ Finset.range m, F j) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ,
      show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
    ring

lemma prod_nodes_square {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : ∀ i, 0 < t i) {x : Fin (2 * m + 1) → ℝ}
    (hx : ∀ i : Fin (2 * m + 1), t ⟨(i : ℕ) / 2, by omega⟩ ≤ x i) {s : ℝ} (hs : 0 ≤ s) :
    ∏ j, (1 + s / x j) ≤ (∏ i, (1 + s / t i)) ^ 2 := by
  let F : ℕ → ℝ := fun i => if h : i < m + 1 then 1 + s / t ⟨i, h⟩ else 1
  have hF : ∀ i (h : i < m + 1), F i = 1 + s / t ⟨i, h⟩ := fun i h => dite_eq_left h
  have hF1 : ∀ i, 1 ≤ F i := fun i => by
    by_cases h : i < m + 1
    · rw [hF i h]
      have := ht ⟨i, h⟩
      have : 0 ≤ s / t ⟨i, h⟩ := by positivity
      linarith
    · simp only [F, h, dite_false]; exact le_rfl
  have h1 : ∏ i, (1 + s / t i) = ∏ i ∈ Finset.range (m + 1), F i := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => (hF i i.2).symm
  have h2 : ∏ j, (1 + s / x j) ≤ ∏ j ∈ Finset.range (2 * m + 1), F (j / 2) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => F (j / 2))]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have := (ht _).trans_le (hx i); positivity
    · rw [hF _ (by omega)]
      have h3 := ht ⟨(i : ℕ) / 2, by omega⟩
      have h4 := hx i
      gcongr
  refine h2.trans ?_
  rw [Finset.prod_range_succ, prod_half, h1, Finset.prod_range_succ, show 2 * m / 2 = m by omega, mul_pow]
  have h3 := hF1 m
  have h4 : 0 ≤ (∏ j ∈ Finset.range m, F j) ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_left (by nlinarith) h4

/-- **Theorem 4.1, second class.** If `g` is the extremal function for `E₁(a/2)`, then `g(z/2)²` is extremal for `E₂(a)`, and it
is the only extremal function for `E₂(a)`. -/
theorem extremal_class2 {a : ℝ} (ha : 0 < a) {g : ℂ → ℂ} (hg : IsExtremal (a / 2) .class1 g) :
    IsExtremal a .class2 (fun z => g ((2⁻¹ : ℝ) * z) ^ 2) ∧
      ∀ f, IsExtremal a .class2 f → f = fun z => g ((2⁻¹ : ℝ) * z) ^ 2 := by
  have hb : 0 < a / 2 := half_pos ha
  have hgr : ∀ x : ℝ, g x = (((g x).re : ℝ) : ℂ) := fun x => by apply Complex.ext <;> simp [hg.1.real x]
  have hval : ∀ x : ℝ, g ((2⁻¹ : ℝ) * (x : ℂ)) ^ 2 = (((g ((2⁻¹ * x : ℝ) : ℂ)).re ^ 2 : ℝ) : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, hgr (2⁻¹ * x), Complex.ofReal_re, ← Complex.ofReal_pow]
  have hG1 : LimitClass1 (fun z => g ((2⁻¹ : ℝ) * z) ^ 2) := by
    refine ⟨?_, fun z => by simp only [mul_neg, hg.1.even], fun x => ?_, by simp only [mul_zero, hg.1.one, one_pow]⟩
    · exact ((hg.1.type.comp_mul (c := 2⁻¹) (by norm_num)).pow 2).mono (by norm_num)
    · rw [hval]; exact Complex.ofReal_im _
  have hGE : IsExtremal a .class2 (fun z => g ((2⁻¹ : ℝ) * z) ^ 2) := by
    refine ⟨⟨hG1, fun x => by
      change 0 ≤ (g ((2⁻¹ : ℝ) * (x : ℂ)) ^ 2).re
      rw [hval, Complex.ofReal_re]; positivity⟩, fun x => ?_⟩
    have h1 := hg.2 (2⁻¹ * x)
    rw [theoremB_limit ha, norm_pow, ← Complex.ofReal_mul]
    have h2 : |x| ^ a = 2 ^ a * (|2⁻¹ * x| ^ (a / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), show a / 2 * ((2 : ℕ) : ℝ) = a by push_cast; ring,
        ← Real.mul_rpow (by norm_num) (abs_nonneg _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      congr 1; ring
    rw [h2, mul_assoc, ← mul_pow]
    gcongr
  refine ⟨hGE, fun f hf => ?_⟩
  -- the finite extremal polynomials for the exponent `a/2`
  obtain ⟨g₀, _, huniq, hconv⟩ := extremal_class1 hb
  obtain rfl : g = g₀ := huniq g hg
  choose q hq using exists_polyMin (half_pos hb)
  have hlim := hconv q hq
  obtain ⟨B, β, hB0, hβ0, hB, hβ⟩ := uniform_bounds hb
  have hψ : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have hL : Tendsto (fun m : ℕ => (2 * (((2 * m : ℕ) : ℝ) + 1)) ^ a * polyConst (a / 2 / 2) m ^ 2) atTop
      (𝓝 (limitConst a .class2)) := by
    refine ((limit_shift ha .class2).comp hψ).congr fun m => ?_
    simp only [Function.comp]
    rw [theoremB_finite ha, finiteConst_class1 hb, Real.mul_rpow (by norm_num) (by positivity), mul_pow,
      ← Real.rpow_natCast ((2 : ℝ) ^ (a / 2)), ← Real.rpow_mul (by norm_num), show a / 2 * ((2 : ℕ) : ℝ) = a by push_cast; ring]
    ring
  -- the scale `2m + 1` against the scale `m + 1`
  let z : ℕ → ℝ → ℝ := fun m x => ((m : ℝ) + 1) / (((2 * m : ℕ) : ℝ) + 1) * x
  have hzs : ∀ (m : ℕ) (x : ℝ), (2 * ((m : ℝ) + 1))⁻¹ * z m x = (2 * (((2 * m : ℕ) : ℝ) + 1))⁻¹ * x := fun m x => by
    simp only [z]; field_simp
  have hzx : ∀ (m : ℕ) (x : ℝ), |z m x| ≤ |x| := fun m x => by
    simp only [z]
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_of_le_one_left (abs_nonneg x) ?_
    rw [div_le_one (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hzt : ∀ x, Tendsto (fun m => z m x) atTop (𝓝 (2⁻¹ * x)) := fun x => by
    refine Tendsto.mul_const x ?_
    have h1 : Tendsto (fun m : ℕ => 2⁻¹ + 2⁻¹ * (1 / (((2 * m : ℕ) : ℝ) + 1))) atTop (𝓝 (2⁻¹ + 2⁻¹ * 0)) :=
      tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ).const_mul _)
    rw [mul_zero, add_zero] at h1
    refine h1.congr fun m => ?_
    push_cast; field_simp; ring
  refine eq_of_real hf.1.1.type.diff hG1.type.diff fun x => ?_
  have h1 := unique_of_stability (cls := .class2) ha (limitConst_pos ha .class2) hψ (P := fun m => q m ^ 2)
    (L := fun m => polyConst (a / 2 / 2) m ^ 2) hL
    (C := fun x => ((1 + |x| ^ 2 * Real.exp |x| / β) * (B * Real.exp |x|)) ^ 2) (by
      filter_upwards [hβ] with m hm R L' hR hR0 x
      obtain ⟨y, t, hd⟩ := exists_minData hb m (hq m)
      obtain ⟨X, hXm, hX1, hXe, hXo, hXt⟩ := nodes_square hd
      have hLp := hd.Lpos hb
      set L := polyConst (a / 2 / 2) m with hLdef
      have hsq : ∀ i, X i ^ (a / 2) = (X i ^ (a / 2 / 2)) ^ 2 := fun i => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hX1 i).1.le]; congr 1; push_cast; ring
      have hpk : ∀ i : Fin (2 * m + 1), (i : ℕ) % 2 = 0 → X i ^ (a / 2) * (q m ^ 2).eval (X i) = L ^ 2 := fun i hi => by
        rw [hsq, eval_pow, ← sq_abs ((q m).eval (X i)), ← mul_pow, hXe i hi, hd.height]
      have hd2 : (q m ^ 2).natDegree ≤ 2 * m := by rw [natDegree_pow, hd.deg]
      have h01 : (q m ^ 2).eval 0 = 1 := by rw [eval_pow, (hq m).one, one_pow]
      -- `L² ≤ L'`, because `L²` is the least constant of the second class
      have hLL : L ^ 2 ≤ L' := by
        obtain ⟨u, hu, hup⟩ := exists_kernel hR.deg hR.one .class2 (fun _ => hR0 rfl)
        have h2a : (0 : ℝ) < 2 ^ a := by positivity
        have h2 : finiteConst a (2 * m) .class2 ≤ 2 ^ a * L' :=
          csInf_le (finiteSet_bddBelow a _ _) ⟨u, hu, (trigValue_le_iff _ u).mpr fun s hs => by
            rw [hup, mul_div_cancel_left₀ _ h2a.ne']; exact hR.le s hs⟩
        rw [theoremB_finite ha, finiteConst_class1 hb, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (a / 2)),
          ← Real.rpow_mul (by norm_num), show a / 2 * ((2 : ℕ) : ℝ) = a by push_cast; ring] at h2
        exact le_of_mul_le_mul_left h2 h2a
      have h2 := stability_class2 (b := a / 2) (fun i => (hX1 i).1) hXm hd2 hR.deg h01 hR.one (by positivity) hLL hpk
        (fun i hi => by rw [eval_pow, hXo i hi]; simp) (fun i _ => hR0 rfl _ ⟨(hX1 i).1.le, (hX1 i).2⟩)
        (fun i _ => (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg (hX1 i).1.le _)).trans
          (hR.le _ ⟨(hX1 i).1.le, (hX1 i).2⟩)) (Complex.sin (((2 * ((m : ℝ) + 1))⁻¹ : ℝ) * (z m x : ℂ)) ^ 2)
      have h3 := prod_nodes_square hd.tpos' hXt (norm_nonneg (Complex.sin (((2 * ((m : ℝ) + 1))⁻¹ : ℝ) * (z m x : ℂ)) ^ 2))
      have h4 := product_bound hd.min.one hd.deg hd.ymono (fun i => (hd.ypos i).1) (fun i => (hd.zeros _).mpr ⟨i, rfl⟩) hd.tpos
        (fun i => (hd.between i).2) (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ (m : ℝ) + 1) (by linarith)
        (hB m _ (hq m)) (z m x : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h4
      have h5 : (1 + |z m x| ^ 2 * Real.exp |z m x| / ((2 * ((m : ℝ) + 1)) ^ 2 * t 0)) * (B * Real.exp |z m x|) ≤
          (1 + |x| ^ 2 * Real.exp |x| / β) * (B * Real.exp |x|) := by
        have h6 := hzx m x
        have h7 := hm _ y t hd 0
        gcongr
      have hprod0 : 0 ≤ ∏ i, (1 + ‖Complex.sin (((2 * ((m : ℝ) + 1))⁻¹ : ℝ) * (z m x : ℂ)) ^ 2‖ / t i) :=
        Finset.prod_nonneg fun i _ => by have := hd.tpos' i; positivity
      have h8 := h3.trans (pow_le_pow_left₀ hprod0 (h4.trans h5) 2)
      have hqn : 0 ≤ 2 * (L' / L ^ 2 - 1) := by
        have : 1 ≤ L' / L ^ 2 := by rw [one_le_div (by positivity)]; exact hLL
        linarith
      have h9 := h2.trans (mul_le_mul_of_nonneg_left h8 hqn)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_pow, evalC_ofReal, eval_sub, Complex.norm_real,
        Real.norm_eq_abs, hzs] at h9
      exact h9) (G := fun x => (g ((2⁻¹ * x : ℝ) : ℂ)).re ^ 2) (fun x => by
      have h2 : Tendsto (fun m => gfun (q m) ((m : ℝ) + 1) (z m x : ℂ)) atTop (𝓝 (g ((2⁻¹ * x : ℝ) : ℂ))) :=
        hlim.tendsto_comp hg.1.type.diff.continuous.continuousAt ((Complex.continuous_ofReal.tendsto _).comp (hzt x))
      have h3 := ((Complex.continuous_re.tendsto _).comp h2).pow 2
      refine h3.congr fun m => ?_
      simp only [Function.comp, gfun_ofReal, Complex.ofReal_re, hzs, eval_pow]) hf.1 hf.2 x
  rw [hval]
  apply Complex.ext
  · rw [Complex.ofReal_re]; exact h1
  · rw [hf.1.1.real x, Complex.ofReal_im]

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.extremal_class2
