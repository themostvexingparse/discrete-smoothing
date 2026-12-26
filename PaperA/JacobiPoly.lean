import PaperA.FiniteReal
import PaperA.Stability

/-!
# The hypergeometric polynomials `₂F₁(-n, n + A; b; t)` (for Theorem 4.3)

Differential equation, derivative, value at `1`, and `n` zeros in `(0, 1)` for `0 < b < A + 1`.
-/

open Polynomial Set

namespace DiscreteSmoothing.Limit

/-- The coefficients of `₂F₁(-n, n + A; b; t)`. -/
noncomputable def jc (n : ℕ) (A b : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => jc n A b m * (((m : ℝ) - n) * (m + n + A) / ((m + 1) * (m + b)))

lemma jc_zero (n : ℕ) (A b : ℝ) : ∀ m, n < m → jc n A b m = 0 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro h
    rcases Nat.lt_or_ge n m with h1 | h1
    · rw [jc, ih h1, zero_mul]
    · have : m = n := by omega
      subst this; rw [jc, sub_self]; simp

/-- The polynomial `₂F₁(-n, n + A; b; t)`. -/
noncomputable def jp (n : ℕ) (A b : ℝ) : ℝ[X] := ∑ m ∈ Finset.range (n + 1), C (jc n A b m) * X ^ m

lemma jp_coeff (n : ℕ) (A b : ℝ) (m : ℕ) : (jp n A b).coeff m = jc n A b m := by
  rw [jp, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rcases Nat.lt_or_ge m (n + 1) with h | h
  · rw [Finset.sum_eq_single m (fun i _ hi => ite_eq_right (Ne.symm hi)) (fun h' => absurd (Finset.mem_range.mpr h) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right (by have := Finset.mem_range.mp hi; omega), jc_zero _ _ _ _ (by omega)]

lemma jp_natDegree (n : ℕ) (A b : ℝ) : (jp n A b).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by rw [jp_coeff, jc_zero _ _ _ _ hm]

lemma jp_eval_zero (n : ℕ) (A b : ℝ) : (jp n A b).eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, jp_coeff, jc]

/-- The differential equation. -/
lemma jp_ode (n : ℕ) (A : ℝ) {b : ℝ} (hb : 0 < b) : X * (1 - X) * derivative (derivative (jp n A b)) +
    (C b - C (A + 1) * X) * derivative (jp n A b) + C ((n : ℝ) * (n + A)) * jp n A b = 0 := by
  have e : X * (1 - X) * derivative (derivative (jp n A b)) + (C b - C (A + 1) * X) * derivative (jp n A b) + C ((n : ℝ) * (n + A)) * jp n A b =
      X * derivative (derivative (jp n A b)) - X * (X * derivative (derivative (jp n A b))) + C b * derivative (jp n A b) -
        C (A + 1) * (X * derivative (jp n A b)) + C ((n : ℝ) * (n + A)) * jp n A b := by ring
  rw [e]
  ext m
  have hX : ∀ (P : ℝ[X]) (j : ℕ), (X * derivative P).coeff j = j * P.coeff j := fun P j => by
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have hXX : (X * (X * derivative (derivative (jp n A b)))).coeff m = m * (m - 1) * jc n A b m := by
    cases m with
    | zero => simp
    | succ m => rw [coeff_X_mul, hX, coeff_derivative, jp_coeff]; push_cast; ring
  rw [coeff_add, coeff_sub, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, hX, hXX, hX, coeff_derivative, jp_coeff, jp_coeff, jc,
    coeff_zero]
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((m : ℝ) + b) ≠ 0 := by positivity
  field_simp
  ring

lemma jp_derivative (n : ℕ) (A : ℝ) {b : ℝ} (hb : 0 < b) :
    derivative (jp (n + 1) A b) = C (-(((n : ℝ) + 1) * (n + 1 + A)) / b) * jp n (A + 2) (b + 1) := by
  ext m
  rw [coeff_derivative, coeff_C_mul, jp_coeff, jp_coeff]
  induction m with
  | zero => simp only [jc]; push_cast; field_simp; ring
  | succ m ih =>
    have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
    have h3 : ((m : ℝ) + 1 + b) ≠ 0 := by positivity
    have h4 : ((m : ℝ) + (b + 1)) ≠ 0 := by positivity
    have e1 : jc (n + 1) A b (m + 1 + 1) * (((m + 1 : ℕ) : ℝ) + 1) =
        (jc (n + 1) A b (m + 1) * ((m : ℝ) + 1)) * (((m : ℝ) - n) * (m + n + (A + 2)) / ((m + 1) * (m + (b + 1)))) := by
      rw [jc]; push_cast; field_simp; ring
    rw [e1, ih, jc]; ring

/-- The value at `1`. -/
lemma jp_one : ∀ (n : ℕ) (A b : ℝ), 0 < b → 0 < A + 1 → (jp n A b).eval 1 = ∏ i ∈ Finset.range n, (b - A - 1 - i) / (b + i) := by
  intro n
  induction n with
  | zero => intro A b _ _; simp [jp, jc]
  | succ n ih =>
    intro A b hb hA
    have h1 := congrArg (eval 1) (jp_ode (n + 1) A hb)
    rw [jp_derivative n A hb] at h1
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_self, mul_zero, zero_mul, zero_add, mul_one, eval_zero] at h1
    rw [ih (A + 2) (b + 1) (by linarith) (by linarith)] at h1
    rw [Finset.prod_range_succ']
    have hN : (((n : ℝ) + 1) * (n + 1 + A)) ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact mul_ne_zero (by positivity) (by linarith)
    have e2 : ∏ i ∈ Finset.range n, (b + 1 - (A + 2) - 1 - (i : ℝ)) / (b + 1 + i) =
        ∏ i ∈ Finset.range n, (b - A - 1 - ((i + 1 : ℕ) : ℝ)) / (b + ((i + 1 : ℕ) : ℝ)) :=
      Finset.prod_congr rfl fun i _ => by push_cast; congr 1 <;> ring
    rw [e2] at h1
    refine mul_left_cancel₀ hN ?_
    generalize (∏ i ∈ Finset.range n, (b - A - 1 - ((i + 1 : ℕ) : ℝ)) / (b + ((i + 1 : ℕ) : ℝ))) = q at h1 ⊢
    push_cast at h1 ⊢
    simp only [add_zero, sub_zero]
    field_simp at h1
    have h5 := (mul_eq_zero.mp (h1.trans (mul_zero b))).resolve_left hN
    field_simp
    linear_combination ((n : ℝ) + 1 + A) * h5

/-- `n` zeros in `(0, 1)`, by Rolle's theorem. -/
lemma jp_zeros : ∀ (n : ℕ) (A b : ℝ), 0 < b → b < A + 1 →
    ∃ y : Fin n → ℝ, StrictMono y ∧ (∀ i, 0 < y i ∧ y i < 1) ∧ ∀ i, (jp n A b).eval (y i) = 0 := by
  intro n
  induction n with
  | zero => intro A b _ _; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro A b hb hbA
    obtain ⟨z, hz, hz01, hz0⟩ := ih (A + 2) (b + 1) (by linarith) (by linarith)
    set P := jp (n + 1) A b with hP
    set β : ℝ := A + 1 - b with hβ
    have hβ0 : 0 < β := by rw [hβ]; linarith
    let W : ℝ → ℝ := fun t => t ^ b * (1 - t) ^ β * (derivative P).eval t
    have hWc : Continuous W :=
      ((Real.continuous_rpow_const hb.le).mul ((Real.continuous_rpow_const hβ0.le).comp (continuous_const.sub continuous_id))).mul
        (derivative P).continuous
    have hWd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt W (-(t ^ (b - 1) * (1 - t) ^ (β - 1) * (((n : ℝ) + 1) * (n + 1 + A)) * P.eval t)) t := by
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have d1 : HasDerivAt (fun t : ℝ => t ^ b) (b * t ^ (b - 1)) t := Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
      have d2 : HasDerivAt (fun t : ℝ => (1 - t) ^ β) (-1 * β * (1 - t) ^ (β - 1)) t :=
        ((hasDerivAt_id t).const_sub 1).rpow_const (Or.inl h1t.ne')
      refine ((d1.mul d2).mul ((derivative P).hasDerivAt t)).congr_deriv ?_
      have hode := congrArg (eval t) (jp_ode (n + 1) A hb)
      rw [← hP] at hode
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_zero] at hode
      have e1 : t ^ b = t ^ (b - 1) * t := by rw [← Real.rpow_add_one ht.1.ne']; congr 1; ring
      have e2 : (1 - t) ^ β = (1 - t) ^ (β - 1) * (1 - t) := by rw [← Real.rpow_add_one h1t.ne']; congr 1; ring
      push_cast at hode
      simp only [Pi.mul_apply]
      rw [e1, e2, hβ]
      linear_combination (t ^ (b - 1) * (1 - t) ^ (A + 1 - b - 1)) * hode
    -- the points `0, z, 1`
    let e : Fin (n + 2) → ℝ := fun i => if h : i.val = 0 then 0 else if h' : i.val - 1 < n then z ⟨i.val - 1, h'⟩ else 1
    have he : StrictMono e := by
      intro i j hij
      have hij' : i.val < j.val := hij
      simp only [e]
      by_cases hi : i.val = 0
      · rw [dite_eq_left hi, dite_eq_right (by omega)]
        split_ifs
        · exact (hz01 _).1
        · exact one_pos
      · rw [dite_eq_right hi, dite_eq_right (by omega : ¬ j.val = 0), dite_eq_left (by omega : i.val - 1 < n)]
        split_ifs
        · exact hz (by simp only [Fin.mk_lt_mk]; omega)
        · exact (hz01 _).2
    have he01 : ∀ i, 0 ≤ e i ∧ e i ≤ 1 := fun i => by
      simp only [e]; split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨(hz01 _).1.le, (hz01 _).2.le⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have heW : ∀ i, W (e i) = 0 := fun i => by
      simp only [e]; split_ifs
      · simp only [W]; rw [Real.zero_rpow hb.ne']; ring
      · simp only [W]; rw [hP, jp_derivative n A hb, eval_mul, hz0]; ring
      · simp only [W]; rw [sub_self, Real.zero_rpow hβ0.ne']; ring
    have hroll : ∀ i : Fin (n + 1), ∃ s ∈ Ioo (e i.castSucc) (e i.succ), P.eval s = 0 := fun i => by
      have hlt : e i.castSucc < e i.succ := he Fin.castSucc_lt_succ
      obtain ⟨s, hs, h0⟩ := exists_deriv_eq_zero hlt hWc.continuousOn ((heW _).trans (heW _).symm)
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨(he01 _).1.trans_lt hs.1, hs.2.trans_le (he01 _).2⟩
      refine ⟨s, hs, ?_⟩
      rw [(hWd s hs01).deriv, neg_eq_zero] at h0
      refine (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero (by positivity) ?_))
      · exact (Real.rpow_pos_of_pos hs01.1 _).ne'
      · exact (Real.rpow_pos_of_pos (by linarith [hs01.2]) _).ne'
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    choose y hy hy0 using hroll
    refine ⟨y, fun i j hij => ?_, fun i => ⟨(he01 _).1.trans_lt (hy i).1, (hy i).2.trans_le (he01 _).2⟩, hy0⟩
    exact ((hy i).2.trans_le (he.monotone (by rw [Fin.le_def]; simp; omega))).trans (hy j).1

/-! ## The peaks of `t^β P(t)` for a polynomial with all zeros in `(0, 1)` -/

lemma eq_prod {n : ℕ} {P : ℝ[X]} (hd : P.natDegree ≤ n) (h1 : P.eval 0 = 1) {y : Fin n → ℝ} (hy : Function.Injective y) (hy0 : ∀ i, 0 < y i)
    (hz : ∀ i, P.eval (y i) = 0) (x : ℝ) : P.eval x = ∏ i, (1 - x / y i) := by
  let R : ℝ[X] := ∏ i : Fin n, (1 - C ((y i)⁻¹) * X)
  have hRe : ∀ x, R.eval x = ∏ i, (1 - x / y i) := fun x => by
    simp only [R, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    exact Finset.prod_congr rfl fun i _ => by ring
  have hRd : R.natDegree ≤ n := by
    refine (natDegree_prod_le _ _).trans ?_
    calc _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
          refine (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
      _ = n := by simp
  have h : P - R = 0 := by
    refine SmoothProof.poly_eq_zero_of_roots (n := n) ((natDegree_sub_le _ _).trans (max_le hd hRd))
      (x := (Fin.cons 0 y : Fin (n + 1) → ℝ)) ?_ fun k => ?_
    · rw [Fin.cons_injective_iff]
      exact ⟨fun ⟨i, hi⟩ => (hy0 i).ne' hi, hy⟩
    · refine Fin.cases ?_ (fun i => ?_) k
      · rw [Fin.cons_zero, eval_sub, h1, hRe]; simp
      · rw [Fin.cons_succ, eval_sub, hz, hRe, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [div_self (hy0 i).ne', sub_self]), sub_self]
  rw [sub_eq_zero.mp h, hRe]

/-- The sign of the product between the zeros. -/
lemma prod_sign {n : ℕ} {y : Fin n → ℝ} (hy0 : ∀ i, 0 < y i) {j : ℕ} (hj : j ≤ n) {x : ℝ} (h1 : ∀ i : Fin n, i.val < j → y i < x)
    (h2 : ∀ i : Fin n, j ≤ i.val → x < y i) : 0 < (-1 : ℝ) ^ j * ∏ i, (1 - x / y i) := by
  have h3 : ∏ i : Fin n, (if i.val < j then (-1 : ℝ) else 1) = (-1) ^ j := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [Fin.card_filter_val_lt]; omega
  rw [← h3, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun i _ => ?_
  split_ifs with h
  · have : 1 < x / y i := by rw [one_lt_div (hy0 i)]; exact h1 i h
    linarith
  · have : x / y i < 1 := by rw [div_lt_one (hy0 i)]; exact h2 i (not_lt.mp h)
    linarith

/-- The peaks. -/
lemma peaks {β : ℝ} (hβ : 0 < β) {n : ℕ} {P : ℝ[X]} (hd : P.natDegree ≤ n) (h1 : P.eval 0 = 1) {y : Fin n → ℝ} (hy : StrictMono y)
    (hy01 : ∀ i, 0 < y i ∧ y i < 1) (hz : ∀ i, P.eval (y i) = 0) :
    ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ 0 < t 0 ∧ t (Fin.last n) = 1 ∧ (∀ i : Fin n, (critPoly β P).eval (t i.castSucc) = 0) ∧
      (∀ x, (critPoly β P).eval x = 0 → ∃ i : Fin n, x = t i.castSucc) ∧ (∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * P.eval (t i)) ∧
      (∀ x, 0 ≤ x → x < t 0 → x < 1 → 0 < (critPoly β P).eval x) := by
  have hy0 := fun i => (hy01 i).1
  have hPe := eq_prod hd h1 hy.injective hy0 hz
  set D := critPoly β P with hD
  have hDe : ∀ x, D.eval x = β * P.eval x + x * (derivative P).eval x := fun x => critPoly_eval β P x
  have hDc : Continuous fun x => D.eval x := D.continuous
  -- the left neighbours
  let lo : Fin n → ℝ := fun j => if h : j.val = 0 then 0 else y ⟨j.val - 1, by omega⟩
  have hDy : ∀ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * D.eval (y j) < 0 := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.2; omega⟩
    have hR : (derivative P).eval (y j) = -(1 / y j) * ∏ i ∈ Finset.univ.erase j, (1 - y j / y i) := by
      let F : ℝ → ℝ := fun x => ∏ i ∈ Finset.univ.erase j, (1 - x / y i)
      have hF : DifferentiableAt ℝ F (y j) := by
        simp only [F]; fun_prop
      have h3 : (fun x => P.eval x) = fun x => (1 - x / y j) * F x := funext fun x => by
        rw [hPe]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
      have h4 : HasDerivAt (fun x => (1 - x / y j) * F x) (-(1 / y j) * F (y j) + (1 - y j / y j) * deriv F (y j)) (y j) :=
        (((hasDerivAt_id (y j)).div_const _).const_sub 1).mul hF.hasDerivAt
      have h5 := P.hasDerivAt (y j)
      rw [h3] at h5
      rw [h5.unique h4, div_self (hy0 j).ne', sub_self, zero_mul, add_zero]
    have hw := SmoothProof.lagrangeWeight0_sign hy0 hy j
    have e1 : SmoothProof.lagrangeWeight0 y j * ∏ i ∈ Finset.univ.erase j, (1 - y j / y i) = 1 := by
      unfold SmoothProof.lagrangeWeight0
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i hi => ?_
      have h6 := (hy0 i).ne'
      have h7 : y j - y i ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hi) (hy.injective h).symm
      field_simp; ring
    have hyj := (hy0 j).ne'
    have e2 : D.eval (y j) = -∏ i ∈ Finset.univ.erase j, (1 - y j / y i) := by
      rw [hDe, hz, hR]; field_simp; ring
    rw [e2]
    set Pr := ∏ i ∈ Finset.univ.erase j, (1 - y j / y i)
    have h8 : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ) = 1 := by rw [← mul_pow]; norm_num
    have h9 : ((-1 : ℝ) ^ (j : ℕ) * SmoothProof.lagrangeWeight0 y j) * ((-1 : ℝ) ^ (j : ℕ) * Pr) = 1 := by
      linear_combination (SmoothProof.lagrangeWeight0 y j * Pr) * h8 + e1
    have h10 : 0 < (-1 : ℝ) ^ (j : ℕ) * Pr := by
      by_contra h
      push Not at h
      nlinarith
    linarith
  have hD0 : D.eval 0 = β := by rw [hDe, h1]; ring
  have hlo : ∀ j : Fin n, 0 ≤ lo j ∧ lo j < y j ∧ 0 < (-1 : ℝ) ^ (j : ℕ) * D.eval (lo j) := fun j => by
    simp only [lo]
    split_ifs with h
    · refine ⟨le_rfl, hy0 j, ?_⟩
      rw [h, pow_zero, one_mul, hD0]; exact hβ
    · refine ⟨(hy0 _).le, hy (by rw [Fin.lt_def]; simp only; omega), ?_⟩
      have h3 := hDy ⟨j.val - 1, by omega⟩
      have h4 : (-1 : ℝ) ^ (j : ℕ) = -(-1 : ℝ) ^ (j.val - 1) := by
        have : j.val = (j.val - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ]; ring
      rw [h4]; simp only at h3; linarith
  have hex : ∀ j : Fin n, ∃ s ∈ Ioo (lo j) (y j), D.eval s = 0 := fun j => by
    obtain ⟨_, h3, h4⟩ := hlo j
    have hc : ContinuousOn (fun x => -((-1 : ℝ) ^ (j : ℕ) * D.eval x)) (Icc (lo j) (y j)) := (continuous_const.mul hDc).neg.continuousOn
    obtain ⟨s, hs, h5⟩ := intermediate_value_Ioo h3.le hc (show (0 : ℝ) ∈ Ioo _ _ from ⟨by linarith, by linarith [hDy j]⟩)
    refine ⟨s, hs, ?_⟩
    have h6 : (-1 : ℝ) ^ (j : ℕ) * D.eval s = 0 := by simpa using h5
    exact (mul_eq_zero.mp h6).resolve_left (pow_ne_zero _ (by norm_num))
  choose s hs hs0 using hex
  have hsy : ∀ i j : Fin n, i < j → y i < s j := fun i j hij => by
    refine lt_of_le_of_lt ?_ (hs j).1
    have hij' : i.val < j.val := hij
    simp only [lo]
    rw [dite_eq_right (by omega)]
    exact hy.monotone (by rw [Fin.le_def]; simp only; omega)
  have hsm : StrictMono s := fun i j hij => (hs i).2.trans (hsy i j hij)
  have hspos : ∀ i, 0 < s i := fun i => (hlo i).1.trans_lt (hs i).1
  have hs1 : ∀ i, s i < 1 := fun i => (hs i).2.trans (hy01 i).2
  -- `D` as a product
  have hDd : (C β⁻¹ * D).natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    have h3 : D = C β * P + X * derivative P := Polynomial.funext fun x => by rw [hDe]; simp
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [h3, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega)]; ring
  have hDp : ∀ x, D.eval x = β * ∏ i, (1 - x / s i) := fun x => by
    have h3 := eq_prod hDd (by rw [eval_mul, eval_C, hD0, inv_mul_cancel₀ hβ.ne']) hsm.injective hspos
      (fun i => by rw [eval_mul, hs0, mul_zero]) x
    rw [← h3, eval_mul, eval_C, mul_inv_cancel_left₀ hβ.ne']
  let t : Fin (n + 1) → ℝ := Fin.snoc s 1
  have htc : ∀ i : Fin n, t i.castSucc = s i := fun i => by simp [t]
  have htl : t (Fin.last n) = 1 := by simp [t]
  have htm : StrictMono t := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · rw [htc, htc]; exact hsm (by simpa using hij)
      · rw [htc, htl]; exact hs1 i
    · exact absurd hij (not_lt.mpr (Fin.le_last j))
  have htp : ∀ i, 0 < t i := fun i => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [htc]; exact hspos i
    · rw [htl]; exact one_pos
  refine ⟨t, htm, htp 0, htl, fun i => by rw [htc]; exact hs0 i, fun x hx => ?_, fun i => ?_, fun x hx0 hx hx1 => ?_⟩
  · rw [hDp] at hx
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hβ.ne')
    refine ⟨i, ?_⟩
    rw [htc]
    have := (hspos i).ne'
    field_simp at hi; linarith
  · rw [hPe]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [htc]
      refine prod_sign hy0 (by simp only [Fin.val_castSucc]; omega) (fun l hl => hsy l i hl) fun l hl => (hs i).2.trans_le (hy.monotone hl)
    · rw [htl]
      exact prod_sign hy0 (by simp) (fun l _ => (hy01 l).2) fun l hl => absurd l.2 (not_lt.mpr hl)
  · rw [hDp]
    refine mul_pos hβ (Finset.prod_pos fun i _ => ?_)
    have h3 : x < s i := by
      refine hx.trans_le ?_
      rw [← htc]; exact htm.monotone (Fin.zero_le _)
    have : x / s i < 1 := by rw [div_lt_one (hspos i)]; exact h3
    linarith

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.jp_zeros
#print axioms DiscreteSmoothing.Limit.jp_one
#print axioms DiscreteSmoothing.Limit.peaks
