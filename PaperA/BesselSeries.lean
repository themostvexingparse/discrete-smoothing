import PaperA.Sonine
import PaperA.SeriesQuotient
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The limit of the hypergeometric polynomials (for Theorem 4.3)

`F(s) = ∑ (-s/4)^m/(m! (b)_m)` with `b = a + 1/2`, `G = (a/2) F + s F'`; `P_n(s/λ_n) → F(s)` and `D_n(s/λ_n) → G(s)` for `λ_n = 4 n (n + a)`,
uniformly on bounded sets.
-/

open Filter Topology Set

namespace DiscreteSmoothing.Limit

/-- The coefficients of `F`. -/
noncomputable def fc (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => fc b m * (-(1 / 4) / ((m + 1) * (m + b)))

lemma fc_bound {b : ℝ} (hb : 0 < b) (m : ℕ) : |fc b m| ≤ (1 / (4 * b)) ^ m / m.factorial := by
  induction m with
  | zero => simp [fc]
  | succ m ih =>
    rw [fc, abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (by positivity : (0 : ℝ) < (m + 1) * (m + b))]
    have h1 : (1 / 4 : ℝ) / ((m + 1) * (m + b)) ≤ 1 / (4 * b) / (m + 1) := by
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [mul_nonneg this (by positivity : (0 : ℝ) ≤ m + 1)]
    calc _ ≤ (1 / (4 * b)) ^ m / m.factorial * (1 / (4 * b) / (m + 1)) := mul_le_mul ih h1 (by positivity) (by positivity)
      _ = _ := by rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

/-- Every weight `w m ≤ K (m + 1)` is allowed. -/
lemma fc_summable {b : ℝ} (hb : 0 < b) {w : ℕ → ℝ} {K : ℝ} (hw : ∀ m, |w m| ≤ K * 2 ^ m) (S : ℝ) :
    Summable fun m => |w m| * |fc b m| * |S| ^ m := by
  have h := (Real.summable_pow_div_factorial (2 * (1 / (4 * b)) * |S|)).mul_left K
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h
  have hK : 0 ≤ K * 2 ^ m := (abs_nonneg _).trans (hw m)
  calc |w m| * |fc b m| * |S| ^ m ≤ (K * 2 ^ m) * ((1 / (4 * b)) ^ m / m.factorial) * |S| ^ m := by gcongr; exacts [hw m, fc_bound hb m]
    _ = _ := by rw [mul_pow, mul_pow]; ring

lemma w_two (β : ℝ) (m : ℕ) : |β + m| ≤ (|β| + 1) * 2 ^ m := by
  have h3 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have h4 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  calc |β + m| ≤ |β| + |(m : ℝ)| := abs_add_le _ _
    _ = |β| + m := by rw [Nat.abs_cast]
    _ ≤ _ := by nlinarith [abs_nonneg β]

/-- `∑ w_m f_m s^m`. -/
noncomputable def Fw (b : ℝ) (w : ℕ → ℝ) (s : ℝ) : ℝ := ∑' m, w m * fc b m * s ^ m

lemma Fw_summable {b : ℝ} (hb : 0 < b) {w : ℕ → ℝ} {K : ℝ} (hw : ∀ m, |w m| ≤ K * 2 ^ m) (s : ℝ) : Summable fun m => w m * fc b m * s ^ m := by
  refine Summable.of_norm ((fc_summable hb hw s).congr fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]

lemma Fw_deriv {b : ℝ} (hb : 0 < b) {w : ℕ → ℝ} {K : ℝ} (hw : ∀ m, |w m| ≤ K * 2 ^ m) (s : ℝ) :
    HasDerivAt (Fw b w) (∑' m : ℕ, (m : ℝ) * (w m * fc b m) * s ^ (m - 1)) s := by
  set r : ℝ := |s| + 1 with hr
  have hr0 : 0 < r := by positivity
  have hs : Summable fun j : ℕ => (j : ℝ) * ‖((w j * fc b j : ℝ) : ℂ)‖ * r ^ (j - 1) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (fc_summable hb hw (2 * (r + 1)))
    have h3 : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    have h4 : r ^ (j - 1) ≤ (r + 1) ^ j :=
      (pow_le_pow_left₀ hr0.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * (r + 1)), mul_pow]
    calc (j : ℝ) * (|w j| * |fc b j|) * r ^ (j - 1) ≤ 2 ^ j * (|w j| * |fc b j|) * (r + 1) ^ j := by gcongr
      _ = _ := by ring
  have h := (hasDerivAt_seq (fun j => ((w j * fc b j : ℝ) : ℂ)) hr0 hs (x := (s : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, hr]; linarith)).real_of_complex
  have e1 : (fun x : ℝ => (∑' j, ((w j * fc b j : ℝ) : ℂ) * (x : ℂ) ^ j).re) = Fw b w := funext fun x => by
    have : (∑' j, ((w j * fc b j : ℝ) : ℂ) * (x : ℂ) ^ j) = ((Fw b w x : ℝ) : ℂ) := by
      rw [Fw, Complex.ofReal_tsum]; exact tsum_congr fun j => by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [e1] at h
  refine h.congr_deriv ?_
  have : (∑' j : ℕ, ((w j * fc b j : ℝ) : ℂ) * ((j : ℂ) * (s : ℂ) ^ (j - 1))) = ((∑' m : ℕ, (m : ℝ) * (w m * fc b m) * s ^ (m - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun j => by push_cast; ring
  rw [this, Complex.ofReal_re]

/-- `F`. -/
noncomputable def FF (a : ℝ) : ℝ → ℝ := Fw (a + 1 / 2) fun _ => 1

/-- `G = (a/2) F + s F'`. -/
noncomputable def GG (a : ℝ) : ℝ → ℝ := Fw (a + 1 / 2) fun m => a / 2 + m

lemma one_two (m : ℕ) : |(fun _ : ℕ => (1 : ℝ)) m| ≤ 1 * 2 ^ m := by simpa using one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2)

lemma FF_zero (a : ℝ) : FF a 0 = 1 := by
  unfold FF Fw
  rw [tsum_eq_single 0 fun m hm => by rw [zero_pow hm, mul_zero]]; simp [fc]

lemma GG_zero (a : ℝ) : GG a 0 = a / 2 := by
  unfold GG Fw
  rw [tsum_eq_single 0 fun m hm => by rw [zero_pow hm, mul_zero]]; simp [fc]

/-- The system with `ε = 0`, `ν = 1`. -/
lemma FG_sys {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 < s) : Sys a 0 1 (FF a) (GG a) s := by
  have hb : 0 < a + 1 / 2 := by linarith
  have hF := (Fw_summable hb one_two s)
  have hG := (Fw_summable hb (w_two (a / 2)) s)
  have hpw : ∀ m : ℕ, (m : ℝ) * s ^ (m - 1) * s = m * s ^ m := fun m => by
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, pow_succ]; ring
  constructor
  · refine (Fw_deriv hb one_two s).congr_deriv ?_
    rw [eq_div_iff hs.ne', ← tsum_mul_right]
    unfold GG FF Fw
    rw [← tsum_mul_left, ← hG.tsum_sub (hF.mul_left _)]
    refine tsum_congr fun m => ?_
    linear_combination (fc (a + 1 / 2) m) * hpw m
  · refine (Fw_deriv hb (w_two (a / 2)) s).congr_deriv ?_
    have e0 : s * (1 - 0 * s) = s := by ring
    rw [e0, eq_div_iff hs.ne', ← tsum_mul_right]
    -- the terms of `s F`, shifted
    have hsF : ∑' m : ℕ, (m : ℝ) * (m + a - 1 / 2) * fc (a + 1 / 2) m * s ^ m = -(1 / 4) * (s * FF a s) := by
      have h1 : HasSum (fun m => (((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) + a - 1 / 2) * fc (a + 1 / 2) (m + 1) * s ^ (m + 1)) (-(1 / 4) * (s * FF a s)) := by
        have h2 := (hF.hasSum.mul_left s).mul_left (-(1 / 4))
        refine h2.congr_fun fun m => ?_
        have h3 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have h4 : ((m : ℝ) + (a + 1 / 2)) ≠ 0 := by positivity
        rw [fc, pow_succ]; push_cast
        have h5 : ((m : ℝ) + 1 + a - 1 / 2) = m + (a + 1 / 2) := by ring
        rw [h5]; field_simp
      have h6 := (hasSum_nat_add_iff' (f := fun m : ℕ => (m : ℝ) * (m + a - 1 / 2) * fc (a + 1 / 2) m * s ^ m) 1).mp (by simpa using h1)
      simpa using h6.tsum_eq
    have h7 : Summable fun m : ℕ => (m : ℝ) * (m + a - 1 / 2) * fc (a + 1 / 2) m * s ^ m := by
      refine Summable.of_norm ((fc_summable hb (w := fun m : ℕ => (m : ℝ) * (m + a - 1 / 2)) (K := |a - 1 / 2| + 2) (fun m => ?_) s).congr fun m => ?_)
      · have h3 : (m : ℝ) * (m + 1) ≤ 2 * 2 ^ m := by
          induction m with
          | zero => simp
          | succ m ih =>
            rcases Nat.lt_or_ge m 4 with h | h
            · interval_cases m <;> norm_num
            · have : (4 : ℝ) ≤ m := by exact_mod_cast h
              push_cast; rw [pow_succ]; nlinarith
        have h4 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
        have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [abs_mul, abs_of_nonneg h0]
        have h5 : |(m : ℝ) + a - 1 / 2| ≤ m + |a - 1 / 2| := by
          have : (m : ℝ) + a - 1 / 2 = m + (a - 1 / 2) := by ring
          rw [this]; refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg h0]
        nlinarith [mul_le_mul_of_nonneg_left h5 h0, abs_nonneg (a - 1 / 2), mul_le_mul_of_nonneg_right h4 (abs_nonneg (a - 1 / 2))]
      · simp only [Real.norm_eq_abs, abs_mul, abs_pow]
    have e1 : (1 - a + a * 0 * s) / 2 * GG a s - (1 * s - a * (a - 1)) / 4 * FF a s =
        (1 - a) / 2 * GG a s + a * (a - 1) / 4 * FF a s + -(1 / 4) * (s * FF a s) := by ring
    rw [e1, ← hsF]
    unfold GG FF Fw
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hG.mul_left _).tsum_add (hF.mul_left _),
      ← ((hG.mul_left _).add (hF.mul_left _)).tsum_add h7]
    refine tsum_congr fun m => ?_
    linear_combination ((a / 2 + m) * fc (a + 1 / 2) m) * hpw m

/-! ## Convergence -/

/-- The scale. -/
noncomputable def lam (a : ℝ) (n : ℕ) : ℝ := 4 * (n * (n + a))

lemma jc_scaled {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : |jc n a (a + 1 / 2) m / lam a n ^ m| ≤ |fc (a + 1 / 2) m| := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < lam a n := by unfold lam; positivity
  induction m with
  | zero => simp [jc, fc]
  | succ m ih =>
    have e : jc n a (a + 1 / 2) (m + 1) / lam a n ^ (m + 1) = jc n a (a + 1 / 2) m / lam a n ^ m *
        (((m : ℝ) - n) * (m + n + a) / lam a n / ((m + 1) * (m + (a + 1 / 2)))) := by
      rw [jc, pow_succ]; field_simp
    rcases Nat.lt_or_ge n (m + 1) with h | h
    · rw [jc_zero _ _ _ _ h, zero_div, abs_zero]; exact abs_nonneg _
    · rw [e, fc, abs_mul, abs_mul]
      refine mul_le_mul ih ?_ (abs_nonneg _) (abs_nonneg _)
      rw [abs_div, abs_div _ (((m : ℝ) + 1) * _)]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      have hm : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [abs_div, abs_of_pos hl, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), div_le_iff₀ hl, abs_mul, abs_of_nonpos (by linarith),
        abs_of_pos (by positivity : (0 : ℝ) < m + n + a)]
      unfold lam
      nlinarith [mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ m + a)]

lemma jc_limit {a : ℝ} (ha : 0 < a) (m : ℕ) : Tendsto (fun n : ℕ => jc n a (a + 1 / 2) m / lam a n ^ m) atTop (𝓝 (fc (a + 1 / 2) m)) := by
  induction m with
  | zero => simp [jc, fc]
  | succ m ih =>
    have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (n + a)) atTop atTop := hc.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ hc)
    have h2 : Tendsto (fun n : ℕ => -(1 / 4) + (m : ℝ) * (m + a) / 4 * ((n : ℝ) * (n + a))⁻¹) atTop (𝓝 (-(1 / 4) + (m : ℝ) * (m + a) / 4 * 0)) :=
      ((tendsto_inv_atTop_zero.comp h1).const_mul _).const_add _
    rw [mul_zero, add_zero] at h2
    rw [fc]
    refine (ih.mul (h2.div_const (((m : ℝ) + 1) * (m + (a + 1 / 2))))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (n : ℝ) + a ≠ 0 := by positivity
    have h4 : (n : ℝ) ≠ 0 := by positivity
    have h5 : ((m : ℝ) + (a + 1 / 2)) ≠ 0 := by positivity
    rw [jc, pow_succ]
    unfold lam
    field_simp
    ring

/-- Uniform convergence of the weighted polynomials. -/
lemma uniform_series {a : ℝ} (ha : 0 < a) {w : ℕ → ℝ} {K : ℝ} (hw : ∀ m, |w m| ≤ K * 2 ^ m) {S : ℝ} (hS : 0 ≤ S) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 S, |(∑ m ∈ Finset.range (n + 1), w m * jc n a (a + 1 / 2) m * (s / lam a n) ^ m) - Fw (a + 1 / 2) w s| < δ := by
  have hb : 0 < a + 1 / 2 := by linarith
  have hsum := fc_summable hb hw S
  rw [abs_of_nonneg hS] at hsum
  have ht : Tendsto (fun n : ℕ => ∑' m, |w m| * |jc n a (a + 1 / 2) m / lam a n ^ m - fc (a + 1 / 2) m| * S ^ m) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (n : ℕ) m => |w m| * |jc n a (a + 1 / 2) m / lam a n ^ m - fc (a + 1 / 2) m| * S ^ m) (g := fun _ => (0 : ℝ))
      (bound := fun m => 2 * (|w m| * |fc (a + 1 / 2) m| * S ^ m)) (hsum.mul_left 2) (fun m => by
        have h1 := (((jc_limit ha m).sub_const (fc (a + 1 / 2) m)).abs.const_mul |w m|).mul_const (S ^ m)
        simpa using h1) (by
        filter_upwards [eventually_ge_atTop 1] with n hn m
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 := (abs_sub (jc n a (a + 1 / 2) m / lam a n ^ m) (fc (a + 1 / 2) m)).trans (add_le_add_left (jc_scaled ha hn m) _)
        calc _ ≤ |w m| * (|fc (a + 1 / 2) m| + |fc (a + 1 / 2) m|) * S ^ m := by gcongr
          _ = _ := by ring)
    simpa using h
  filter_upwards [ht.eventually_lt_const hδ, eventually_ge_atTop 1] with n hn hn1 s hs
  have hdom : Summable fun m => |w m| * |jc n a (a + 1 / 2) m / lam a n ^ m - fc (a + 1 / 2) m| * S ^ m := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hsum.mul_left 2)
    have h1 := (abs_sub (jc n a (a + 1 / 2) m / lam a n ^ m) (fc (a + 1 / 2) m)).trans (add_le_add_left (jc_scaled ha hn1 m) _)
    calc _ ≤ |w m| * (|fc (a + 1 / 2) m| + |fc (a + 1 / 2) m|) * S ^ m := by gcongr
      _ = _ := by ring
  have h1 : HasSum (fun m => w m * jc n a (a + 1 / 2) m * (s / lam a n) ^ m)
      (∑ m ∈ Finset.range (n + 1), w m * jc n a (a + 1 / 2) m * (s / lam a n) ^ m) :=
    hasSum_sum_of_ne_finset_zero fun m hm => by
      rw [jc_zero _ _ _ _ (by have := Finset.mem_range.not.mp hm; omega)]; ring
  have h2 := h1.sub (Fw_summable hb hw s).hasSum
  refine lt_of_le_of_lt ?_ hn
  rw [Fw, ← h2.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hdom.hasSum fun m => ?_
  have e : w m * jc n a (a + 1 / 2) m * (s / lam a n) ^ m - w m * fc (a + 1 / 2) m * s ^ m =
      w m * (jc n a (a + 1 / 2) m / lam a n ^ m - fc (a + 1 / 2) m) * s ^ m := by rw [div_pow]; ring
  rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hs.1]
  have := pow_le_pow_left₀ hs.1 hs.2 m
  gcongr

/-- `P_n(s/λ_n) → F(s)` uniformly on `[0, S]`. -/
lemma P_uniform {a : ℝ} (ha : 0 < a) {S : ℝ} (hS : 0 ≤ S) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 S, |(jp n a (a + 1 / 2)).eval (s / lam a n) - FF a s| < δ := by
  filter_upwards [uniform_series ha one_two hS hδ] with n hn s hs
  have h := hn s hs
  have e : (jp n a (a + 1 / 2)).eval (s / lam a n) = ∑ m ∈ Finset.range (n + 1), (fun _ => 1 : ℕ → ℝ) m * jc n a (a + 1 / 2) m * (s / lam a n) ^ m := by
    rw [jp, Polynomial.eval_finsetSum]; exact Finset.sum_congr rfl fun m _ => by simp
  rw [e]; exact h

lemma D_uniform {a : ℝ} (ha : 0 < a) {S : ℝ} (hS : 0 ≤ S) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 S, |(critPoly (a / 2) (jp n a (a + 1 / 2))).eval (s / lam a n) - GG a s| < δ := by
  filter_upwards [uniform_series ha (w_two (a / 2)) hS hδ] with n hn s hs
  have h := hn s hs
  have e : (critPoly (a / 2) (jp n a (a + 1 / 2))).eval (s / lam a n) =
      ∑ m ∈ Finset.range (n + 1), (a / 2 + m) * jc n a (a + 1 / 2) m * (s / lam a n) ^ m := by
    rw [critPoly_eval, jp, Polynomial.derivative_sum, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  rw [e]; exact h

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.FG_sys
#print axioms DiscreteSmoothing.Limit.P_uniform
#print axioms DiscreteSmoothing.Limit.D_uniform
