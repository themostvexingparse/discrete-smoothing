import PaperA.BesselZero
import PaperA.Extremal3

/-!
# The peaks of the hypergeometric polynomials and the finite constants (for Theorem 4.3)
-/

open Filter Topology Set

namespace DiscreteSmoothing.Limit

/-- **Lower bound from peaks, finite form** (de la Vallée-Poussin), with the gain from the first peak: if `(-1)^i P(t_i) > 0` at
`0 < t_0 < ... < t_n ≤ 1` and all heights `t_i^b |P(t_i)|` are at least `m ≥ 0`, then every `R` of degree at most `n` with `R(0) = 1` and
weighted maximum at most `S` has `m + S (h_0 - m) t_0^{-b} ≤ S`. -/
lemma peak_bound {n : ℕ} {b m S : ℝ} {P R : Polynomial ℝ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0) (ht1 : ∀ i, t i ≤ 1)
    (hPd : P.natDegree ≤ n) (hP1 : P.eval 0 = 1) (hsg : ∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * P.eval (t i)) (hm : 0 ≤ m)
    (hh : ∀ i, m ≤ t i ^ b * |P.eval (t i)|) (hR : PolyBound b n R S) :
    m + S * ((t 0 ^ b * |P.eval (t 0)| - m) * (t 0 ^ b)⁻¹) ≤ S := by
  have htp : ∀ i, 0 < t i := fun i => ht0.trans_le (ht.monotone (Fin.zero_le i))
  set w := SmoothProof.lagrangeWeight0 t with hw
  have hws : ∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * w i := fun i => SmoothProof.lagrangeWeight0_sign htp ht i
  have hsq : ∀ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ)) = 1 := fun i => by rw [← mul_pow]; norm_num
  have habs1 : ∀ i : Fin (n + 1), |((-1 : ℝ) ^ (i : ℕ))| = 1 := fun i => by rw [abs_pow]; simp
  have hwa : ∀ i : Fin (n + 1), |w i| = (-1 : ℝ) ^ (i : ℕ) * w i := fun i => by
    rw [← abs_of_pos (hws i), abs_mul, habs1, one_mul]
  have hPa : ∀ i : Fin (n + 1), |P.eval (t i)| = (-1 : ℝ) ^ (i : ℕ) * P.eval (t i) := fun i => by
    rw [← abs_of_pos (hsg i), abs_mul, habs1, one_mul]
  have hpw : ∀ i, 0 < t i ^ b := fun i => Real.rpow_pos_of_pos (htp i) b
  let ω : Fin (n + 1) → ℝ := fun i => |w i| * (t i ^ b)⁻¹
  have hω : ∀ i, 0 ≤ ω i := fun i => mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (hpw i).le)
  have h1 : 1 = ∑ i, (t i ^ b * |P.eval (t i)|) * ω i := by
    have h := SmoothProof.lagrange_interp_zero hPd ht.injective
    rw [hP1] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ω]
    have := (hpw i).ne'
    rw [hwa, hPa]
    field_simp
    linear_combination (-(P.eval (t i) * w i)) * hsq i
  have h2 : 1 ≤ S * ∑ i, ω i := by
    have h := SmoothProof.lagrange_interp_zero hR.deg ht.injective
    rw [hR.one] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := hR.le (t i) ⟨(htp i).le, ht1 i⟩
    have h4 : |R.eval (t i)| ≤ S * (t i ^ b)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ (hpw i), mul_comm]; exact h3
    calc R.eval (t i) * w i ≤ |R.eval (t i) * w i| := le_abs_self _
      _ = |R.eval (t i)| * |w i| := abs_mul _ _
      _ ≤ (S * (t i ^ b)⁻¹) * |w i| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
      _ = S * ω i := by simp only [ω]; ring
  -- the first weight is at least `1`
  have hw0 : 1 ≤ |w 0| := by
    rw [hw]; unfold SmoothProof.lagrangeWeight0
    rw [Finset.abs_prod]
    refine Finset.one_le_prod₀ fun j hj => ?_
    have hj0 : t 0 < t j := ht (Fin.pos_of_ne_zero (Finset.ne_of_mem_erase hj))
    rw [abs_div, abs_neg, abs_of_pos (htp j), abs_sub_comm, abs_of_pos (sub_pos.mpr hj0), le_div_iff₀ (sub_pos.mpr hj0)]
    linarith
  have hω0 : (t 0 ^ b)⁻¹ ≤ ω 0 := le_mul_of_one_le_left (inv_nonneg.mpr (hpw 0).le) hw0
  have hg : 0 ≤ t 0 ^ b * |P.eval (t 0)| - m := sub_nonneg.mpr (hh 0)
  have h5 : m * ∑ i, ω i + (t 0 ^ b * |P.eval (t 0)| - m) * (t 0 ^ b)⁻¹ ≤ 1 := by
    have h6 : m * ∑ i, ω i + (t 0 ^ b * |P.eval (t 0)| - m) * ω 0 ≤ 1 := by
      rw [h1, Finset.mul_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h7 : ∑ i : Fin n, m * ω i.succ ≤ ∑ i : Fin n, (t i.succ ^ b * |P.eval (t i.succ)|) * ω i.succ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh _) (hω _)
      linarith
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hω0 hg) _).trans h6
  have hS : 0 ≤ S := hR.nonneg
  nlinarith [mul_le_mul_of_nonneg_left h5 hS, mul_le_mul_of_nonneg_left h2 hm]

/-- The extremal polynomial candidates. -/
noncomputable def BP (a : ℝ) (n : ℕ) : Polynomial ℝ := jp n a (a + 1 / 2)

/-- The energy on the finite level. -/
noncomputable def Efin (a : ℝ) (n : ℕ) : ℝ → ℝ := En a 1 ((2 * n + a) ^ 2) (fun x => (BP a n).eval x) fun x => (critPoly (a / 2) (BP a n)).eval x

lemma BP_peaks {a : ℝ} (ha : 0 < a) (n : ℕ) : ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ 0 < t 0 ∧ t (Fin.last n) = 1 ∧
    (∀ i : Fin n, (critPoly (a / 2) (BP a n)).eval (t i.castSucc) = 0) ∧
    (∀ x, (critPoly (a / 2) (BP a n)).eval x = 0 → ∃ i : Fin n, x = t i.castSucc) ∧
    (∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * (BP a n).eval (t i)) ∧
    (∀ x, 0 ≤ x → x < t 0 → x < 1 → 0 < (critPoly (a / 2) (BP a n)).eval x) := by
  obtain ⟨y, hy, hy01, hz⟩ := jp_zeros n a (a + 1 / 2) (by linarith) (by linarith)
  exact peaks (half_pos ha) (jp_natDegree _ _ _) (jp_eval_zero _ _ _) hy hy01 hz

section
variable {a : ℝ} (ha : 0 < a) {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hq : a * (a - 1) < (2 * n + a) ^ 2 * τ)
include ha hτ hq

lemma q_pos {t : ℝ} (ht : τ ≤ t) : 0 < (2 * (n : ℝ) + a) ^ 2 * t - a * (a - 1) := by
  have := mul_le_mul_of_nonneg_left ht (sq_nonneg (2 * (n : ℝ) + a)); linarith

lemma Efin_cont : ContinuousOn (Efin a n) (Icc τ 1) := by
  unfold Efin En
  refine (Real.continuous_rpow_const ha.le).continuousOn.mul (((BP a n).continuous.pow 2).continuousOn.add ?_)
  refine ContinuousOn.div (Continuous.continuousOn ?_) ((continuous_const.mul continuous_id).sub continuous_const).continuousOn fun t ht => (q_pos ha hτ hq ht.1).ne'
  exact (by fun_prop : Continuous fun t : ℝ => 4 * (1 - 1 * t)).mul ((critPoly (a / 2) (BP a n)).continuous.pow 2)

lemma Efin_deriv {t : ℝ} (ht : t ∈ Ioo τ 1) : HasDerivAt (Efin a n)
    (-(4 * (a * (a - 1)) * (1 - 1 * t) * t ^ (a - 1) * (critPoly (a / 2) (BP a n)).eval t ^ 2 / ((2 * (n : ℝ) + a) ^ 2 * t - a * (a - 1)) ^ 2)) t :=
  En_deriv (jp_sys ha n (hτ.trans ht.1) ht.2) (hτ.trans ht.1) (by linarith [ht.2]) (q_pos ha hτ hq ht.1.le).ne'

lemma Efin_anti (h1 : 1 ≤ a) : AntitoneOn (Efin a n) (Icc τ 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (Efin_cont ha hτ hq) (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Icc] at ht; exact (Efin_deriv ha hτ hq ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    rw [(Efin_deriv ha hτ hq ht).deriv, neg_nonpos]
    have h2 : 0 ≤ a * (a - 1) := mul_nonneg ha.le (by linarith)
    have h3 : 0 ≤ 1 - 1 * t := by linarith [ht.2]
    have h4 := Real.rpow_nonneg (hτ.trans ht.1).le (a - 1)
    positivity

lemma Efin_mono (h1 : a ≤ 1) : MonotoneOn (Efin a n) (Icc τ 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (Efin_cont ha hτ hq) (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Icc] at ht; exact (Efin_deriv ha hτ hq ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    rw [(Efin_deriv ha hτ hq ht).deriv]
    have h2 : a * (a - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
    have h3 : 0 ≤ 1 - 1 * t := by linarith [ht.2]
    have h4 := Real.rpow_nonneg (hτ.trans ht.1).le (a - 1)
    rw [← neg_div]
    refine div_nonneg ?_ (sq_nonneg _)
    have : 0 ≤ -(a * (a - 1)) := by linarith
    have h5 : -(4 * (a * (a - 1)) * (1 - 1 * t) * t ^ (a - 1) * (critPoly (a / 2) (BP a n)).eval t ^ 2) =
        4 * (-(a * (a - 1))) * (1 - 1 * t) * t ^ (a - 1) * (critPoly (a / 2) (BP a n)).eval t ^ 2 := by ring
    rw [h5]; positivity

end

lemma Efin_one (a : ℝ) (n : ℕ) : Efin a n 1 = |(BP a n).eval 1| ^ 2 := by unfold Efin En; rw [Real.one_rpow, sq_abs]; ring

lemma Efin_crit {a : ℝ} {n : ℕ} {t : ℝ} (ht : 0 < t) (h : (critPoly (a / 2) (BP a n)).eval t = 0) :
    Efin a n t = (t ^ (a / 2) * |(BP a n).eval t|) ^ 2 := En_crit h ht

lemma h_nonneg (a : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t ^ (a / 2) * |(BP a n).eval t| :=
  mul_nonneg (Real.rpow_nonneg ht _) (abs_nonneg _)

/-- The maximum of `t^{a/2} |P|` is attained at one of the `t_i`. -/
lemma BP_bound {a : ℝ} (ha : 0 < a) {n : ℕ} {t : Fin (n + 1) → ℝ} (htl : t (Fin.last n) = 1)
    (hz : ∀ x, (critPoly (a / 2) (BP a n)).eval x = 0 → ∃ i : Fin n, x = t i.castSucc) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, t i ^ (a / 2) * |(BP a n).eval (t i)| ≤ M) : polyConst (a / 2) n ≤ M := by
  have hc : Continuous fun t : ℝ => t ^ (a / 2) * |(BP a n).eval t| := (Real.continuous_rpow_const (by positivity)).mul (BP a n).continuous.abs
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one' ℝ)) hc.continuousOn
  refine csInf_le (polySet_bddBelow _ n) ⟨BP a n, jp_natDegree _ _ _, jp_eval_zero _ _ _, fun s hs => (hmax hs).trans ?_⟩
  change x ^ (a / 2) * |(BP a n).eval x| ≤ M
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by positivity), zero_mul]; exact hM0
  rcases hx.2.eq_or_lt with h1 | h1
  · rw [h1, ← htl]; exact hM _
  · obtain ⟨i, hi⟩ := hz x (contact_crit (fun s hs => hmax hs) h0 h1 rfl)
    rw [hi]; exact hM _

/-- `a ≥ 1`: the peaks decrease to `|P(1)|`. -/
lemma finite_ge {a : ℝ} (ha : 1 ≤ a) {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0) (htl : t (Fin.last n) = 1)
    (hz : ∀ i : Fin n, (critPoly (a / 2) (BP a n)).eval (t i.castSucc) = 0)
    (hz' : ∀ x, (critPoly (a / 2) (BP a n)).eval x = 0 → ∃ i : Fin n, x = t i.castSucc)
    (hsg : ∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * (BP a n).eval (t i)) (hq : a * (a - 1) < (2 * n + a) ^ 2 * t 0) :
    polyConst (a / 2) n ≤ t 0 ^ (a / 2) * |(BP a n).eval (t 0)| ∧
      |(BP a n).eval 1| + polyConst (a / 2) n * ((t 0 ^ (a / 2) * |(BP a n).eval (t 0)| - |(BP a n).eval 1|) * (t 0 ^ (a / 2))⁻¹) ≤ polyConst (a / 2) n := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have htp : ∀ i, 0 < t i := fun i => ht0.trans_le (ht.monotone (Fin.zero_le i))
  have ht1 : ∀ i, t i ≤ 1 := fun i => by rw [← htl]; exact ht.monotone (Fin.le_last i)
  have hE : ∀ i, Efin a n (t i) = (t i ^ (a / 2) * |(BP a n).eval (t i)|) ^ 2 := fun i => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · exact Efin_crit (htp _) (hz i)
    · rw [htl, Efin_one, Real.one_rpow, one_mul]
  have hanti := Efin_anti ha0 ht0 hq ha
  have hmem : ∀ i, t i ∈ Icc (t 0) 1 := fun i => ⟨ht.monotone (Fin.zero_le i), ht1 i⟩
  have hup : ∀ i, t i ^ (a / 2) * |(BP a n).eval (t i)| ≤ t 0 ^ (a / 2) * |(BP a n).eval (t 0)| := fun i => by
    have h := hanti (hmem 0) (hmem i) (hmem i).1
    rw [hE, hE] at h
    exact (sq_le_sq₀ (h_nonneg a n (htp i).le) (h_nonneg a n ht0.le)).mp h
  have hlo : ∀ i, |(BP a n).eval 1| ≤ t i ^ (a / 2) * |(BP a n).eval (t i)| := fun i => by
    have h := hanti (hmem i) ⟨ht1 0, le_rfl⟩ (ht1 i)
    rw [hE, Efin_one] at h
    exact (sq_le_sq₀ (abs_nonneg _) (h_nonneg a n (htp i).le)).mp h
  obtain ⟨R, hR⟩ := exists_polyMin (half_pos ha0) n
  exact ⟨BP_bound ha0 htl hz' (h_nonneg a n ht0.le) hup,
    peak_bound ht ht0 ht1 (jp_natDegree _ _ _) (jp_eval_zero _ _ _) hsg (abs_nonneg _) hlo hR⟩

/-- `a ≤ 1`: the peaks increase to `|P(1)|`. -/
lemma finite_le {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1) {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0)
    (htl : t (Fin.last n) = 1) (hz : ∀ i : Fin n, (critPoly (a / 2) (BP a n)).eval (t i.castSucc) = 0)
    (hz' : ∀ x, (critPoly (a / 2) (BP a n)).eval x = 0 → ∃ i : Fin n, x = t i.castSucc)
    (hsg : ∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * (BP a n).eval (t i)) :
    t 0 ^ (a / 2) * |(BP a n).eval (t 0)| ≤ polyConst (a / 2) n ∧ polyConst (a / 2) n ≤ |(BP a n).eval 1| := by
  have hq : a * (a - 1) < (2 * n + a) ^ 2 * t 0 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha0.le (by linarith)) (by positivity)
  have htp : ∀ i, 0 < t i := fun i => ht0.trans_le (ht.monotone (Fin.zero_le i))
  have ht1 : ∀ i, t i ≤ 1 := fun i => by rw [← htl]; exact ht.monotone (Fin.le_last i)
  have hE : ∀ i, Efin a n (t i) = (t i ^ (a / 2) * |(BP a n).eval (t i)|) ^ 2 := fun i => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · exact Efin_crit (htp _) (hz i)
    · rw [htl, Efin_one, Real.one_rpow, one_mul]
  have hmono := Efin_mono ha0 ht0 hq ha
  have hmem : ∀ i, t i ∈ Icc (t 0) 1 := fun i => ⟨ht.monotone (Fin.zero_le i), ht1 i⟩
  have hup : ∀ i, t i ^ (a / 2) * |(BP a n).eval (t i)| ≤ |(BP a n).eval 1| := fun i => by
    have h := hmono (hmem i) ⟨ht1 0, le_rfl⟩ (ht1 i)
    rw [hE, Efin_one] at h
    exact (sq_le_sq₀ (h_nonneg a n (htp i).le) (abs_nonneg _)).mp h
  have hlo : ∀ i, t 0 ^ (a / 2) * |(BP a n).eval (t 0)| ≤ t i ^ (a / 2) * |(BP a n).eval (t i)| := fun i => by
    have h := hmono (hmem 0) (hmem i) (hmem i).1
    rw [hE, hE] at h
    exact (sq_le_sq₀ (h_nonneg a n ht0.le) (h_nonneg a n (htp i).le)).mp h
  obtain ⟨R, hR⟩ := exists_polyMin (half_pos ha0) n
  refine ⟨?_, BP_bound ha0 htl hz' (abs_nonneg _) hup⟩
  have h := peak_bound ht ht0 ht1 (jp_natDegree _ _ _) (jp_eval_zero _ _ _) hsg (h_nonneg a n ht0.le) hlo hR
  change t 0 ^ (a / 2) * |(BP a n).eval (t 0)| + _ * ((t 0 ^ (a / 2) * |(BP a n).eval (t 0)| - t 0 ^ (a / 2) * |(BP a n).eval (t 0)|) * _) ≤ _ at h
  rwa [sub_self, zero_mul, mul_zero, add_zero] at h

/-- `|P_n(1)| = ∏ (1/2 + i)/(a + 1/2 + i)`. -/
lemma BP_one {a : ℝ} (ha : 0 < a) (n : ℕ) : |(BP a n).eval 1| = ∏ i ∈ Finset.range n, (1 / 2 + (i : ℝ)) / (a + 1 / 2 + i) := by
  rw [BP, jp_one n a (a + 1 / 2) (by linarith) (by linarith), Finset.abs_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : a + 1 / 2 - a - 1 - (i : ℝ) = -(1 / 2 + i) := by ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.finite_ge
#print axioms DiscreteSmoothing.Limit.finite_le
#print axioms DiscreteSmoothing.Limit.BP_one
