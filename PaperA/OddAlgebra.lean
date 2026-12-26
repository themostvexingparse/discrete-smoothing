import PaperA.Expansion
import PaperA.OddShape

/-!
# The odd widths of the second class: algebra (Theorem 6.1)

`odd_data` gives, for `n = 2m + 1`, the extremal polynomial `(1 - t) q(t)²` of the second class and the identity
`E² - X^a (1 - ε X) q(ε X)² = T² W` with `T = (a (1 - ε X) - ε X) q(ε X) + 2 X (1 - ε X) (q(ε X))'`. With the power series
`r = √(1 - ε X)` and `G = r q(ε X)` this is the identity of the first class for the order `a` (`solves_odd`).
-/

open Filter Topology

namespace DiscreteSmoothing.Limit

/-! ## The series of `√(1 - X)` -/

/-- The coefficients of `√(1 - X)`. -/
noncomputable def sq : ℕ → ℝ
  | 0 => 1
  | j + 1 => sq j * ((j : ℝ) - 1 / 2) / (j + 1)

lemma sq_le (j : ℕ) : |sq j| ≤ 1 := by
  induction j with
  | zero => simp [sq]
  | succ j ih =>
    have h1 : |((j : ℝ) - 1 / 2)| ≤ (j : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [sq, abs_div, abs_mul, abs_of_pos h2, div_le_one h2]
    calc _ ≤ 1 * ((j : ℝ) + 1) := mul_le_mul ih h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _

section
open PowerSeries

lemma coeff_X_deriv (f : ℂ⟦X⟧) (i : ℕ) : coeff i (X * d⁄dX f) = i * coeff i f := by
  cases i with
  | zero => simp
  | succ i => rw [mul_comm, coeff_succ_mul_X, coeff_derivative]; push_cast; ring

lemma sqrt_ode (ε : ℝ) : 2 * (1 - C (ε : ℂ) * X) * d⁄dX (ser fun j => sq j * ε ^ j) = -(C (ε : ℂ) * ser fun j => sq j * ε ^ j) := by
  ext j
  have h : 2 * (1 - C (ε : ℂ) * X) * d⁄dX (ser fun j => sq j * ε ^ j) =
      C 2 * d⁄dX (ser fun j => sq j * ε ^ j) - C (2 * ε : ℂ) * (X * d⁄dX (ser fun j => sq j * ε ^ j)) := by
    rw [map_mul, C_two]; ring
  rw [h, map_sub, coeff_C_mul, coeff_C_mul, coeff_X_deriv, coeff_derivative, map_neg, coeff_C_mul, coeff_ser, coeff_ser, sq]
  have : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
  push_cast; field_simp; ring

lemma sqrt_sq (ε : ℝ) : (ser fun j => sq j * ε ^ j) ^ 2 = 1 - C (ε : ℂ) * X := by
  set r := ser fun j => sq j * ε ^ j with hr
  set y : ℂ⟦X⟧ := r ^ 2 - (1 - C (ε : ℂ) * X) with hy
  have hode := sqrt_ode ε
  rw [← hr] at hode
  have hdv : d⁄dX (1 - C (ε : ℂ) * X) = -C (ε : ℂ) := by
    rw [map_sub, dmul, derivative_X, derivative_C]
    have : d⁄dX (1 : ℂ⟦X⟧) = 0 := by rw [← map_one C, derivative_C]
    rw [this]; ring
  have h1 : (1 - C (ε : ℂ) * X) * d⁄dX y = -(C (ε : ℂ) * y) := by
    rw [hy, map_sub, dsq, hdv]
    linear_combination r * hode
  have h0 : ∀ j, coeff j y = 0 := by
    intro j
    induction j with
    | zero =>
      rw [hy, map_sub, map_sub]
      have e1 : coeff 0 (r ^ 2) = 1 := by
        rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, hr, coeff_ser]; simp [sq]
      have e2 : coeff 0 (C (ε : ℂ) * X) = 0 := by rw [coeff_zero_mul_X]
      rw [e1, e2]; simp
    | succ j ih =>
      have h2 := congrArg (coeff j) h1
      have h3 : (1 - C (ε : ℂ) * X) * d⁄dX y = d⁄dX y - C (ε : ℂ) * (X * d⁄dX y) := by ring
      rw [h3, map_sub, coeff_C_mul, coeff_X_deriv, coeff_derivative, map_neg, coeff_C_mul, ih] at h2
      have h4 : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
      have h5 : coeff (j + 1) y * ((j : ℂ) + 1) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp h5).resolve_right h4
  have : y = 0 := by ext j; rw [h0 j, map_zero]
  rw [hy] at this; exact sub_eq_zero.mp this

/-- The Cauchy product of two coefficient sequences. -/
noncomputable def conv (a b : ℕ → ℝ) (j : ℕ) : ℝ := ∑ p ∈ Finset.antidiagonal j, a p.1 * b p.2

lemma ser_conv (a b : ℕ → ℝ) : ser (conv a b) = ser a * ser b := by
  ext j; rw [coeff_ser, coeff_mul, conv]; push_cast
  exact Finset.sum_congr rfl fun p _ => by rw [coeff_ser, coeff_ser]

lemma ser_weight (q : ℕ) (g : ℕ → ℝ) : ser (fun j => ((q : ℝ) + 1 + 2 * j) * g j) = C ((q : ℂ) + 1) * ser g + 2 * X * d⁄dX (ser g) := by
  ext j
  have h : (2 : ℂ⟦X⟧) * X * d⁄dX (ser g) = C 2 * (X * d⁄dX (ser g)) := by rw [C_two]; ring
  rw [h, map_add, coeff_C_mul, coeff_C_mul, coeff_X_deriv, coeff_ser, coeff_ser]; push_cast; ring

/-- The identity with the square root is the identity of the first class. -/
lemma solves_odd {a : ℕ} (ha : 1 ≤ a) {ε E2 : ℝ} {q W : Polynomial ℝ} (hW : W.Monic) (hWd : W.natDegree = a - 1) (h1 : q.eval 0 = 1)
    (hid : Polynomial.C E2 - Polynomial.X ^ a * (1 - Polynomial.C ε * Polynomial.X) * q ^ 2 =
      ((Polynomial.C (a : ℝ) * (1 - Polynomial.C ε * Polynomial.X) - Polynomial.C ε * Polynomial.X) * q +
        2 * Polynomial.X * (1 - Polynomial.C ε * Polynomial.X) * Polynomial.derivative q) ^ 2 * W) :
    Solves (a - 1) ε E2 (fun i => W.coeff i) (conv (fun j => sq j * ε ^ j) fun j => q.coeff j) := by
  have hkq : a - 1 + 1 = a := by omega
  have hkc : (((a - 1 : ℕ) : ℂ) + 1) = a := by exact_mod_cast hkq
  refine ⟨by rw [← hWd]; exact hW, fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ?_, ?_⟩
  · rw [conv]; simp [sq, Polynomial.coeff_zero_eq_eval_zero, h1]
  · rw [ser_weight, ser_conv, hkq, hkc]
    have hq2 := sqrt_sq ε
    set r := ser fun j => sq j * ε ^ j with hr
    have hder : 2 * r * d⁄dX r = -C (ε : ℂ) := by
      have hdv : d⁄dX (1 - C (ε : ℂ) * X) = -C (ε : ℂ) := by
        rw [map_sub, dmul, derivative_X, derivative_C]
        have : d⁄dX (1 : ℂ⟦X⟧) = 0 := by rw [← map_one C, derivative_C]
        rw [this]; ring
      rw [← dsq, hq2, hdv]
    have hdq : d⁄dX (ser fun j => q.coeff j) = ser fun j => (Polynomial.derivative q).coeff j := by
      ext j; rw [coeff_derivative, coeff_ser, coeff_ser, Polynomial.coeff_derivative]; push_cast; ring
    have h2 := congrArg (fun p : Polynomial ℝ => ((p.map Complex.ofRealHom : Polynomial ℂ) : ℂ⟦X⟧)) hid
    have h22 : ((Polynomial.map Complex.ofRealHom 2 : Polynomial ℂ) : ℂ⟦X⟧) = 2 := by
      have : (2 : Polynomial ℝ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
      rw [this, Polynomial.map_C, Polynomial.coe_C]; exact map_ofNat C 2
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_X, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_one, Polynomial.coe_add,
      Polynomial.coe_C, Polynomial.coe_X, h22, Complex.ofRealHom_eq_coe, ← ser_poly, Complex.ofReal_natCast] at h2
    rw [← hdq] at h2
    rw [dmul]
    generalize d⁄dX (ser fun j => q.coeff j) = Q' at h2 ⊢
    generalize (ser fun j => q.coeff j) = Q at h2 ⊢
    generalize d⁄dX r = r' at hder ⊢
    have hT : r * (C (a : ℂ) * (r * Q) + 2 * X * (r * Q' + Q * r')) =
        (C (a : ℂ) * (1 - C (ε : ℂ) * X) - C (ε : ℂ) * X) * Q + 2 * X * (1 - C (ε : ℂ) * X) * Q' := by
      linear_combination (C (a : ℂ) * Q + 2 * X * Q') * hq2 + X * Q * hder
    calc _ = C (E2 : ℂ) - X ^ a * (1 - C (ε : ℂ) * X) * Q ^ 2 := by rw [← hq2]; ring
      _ = (r * (C (a : ℂ) * (r * Q) + 2 * X * (r * Q' + Q * r'))) ^ 2 * ser (fun i => W.coeff i) := by rw [h2, hT]
      _ = _ := by rw [← hq2]; ring

end

section
open Polynomial

/-- The extremal polynomial of the second class for `n = 2m + 1`, and its identity. -/
lemma odd_data {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) : ∃ (q W : ℝ[X]) (y : Fin m → ℝ), Function.Injective y ∧ (∀ i, 0 < y i) ∧
    (∀ i, q.eval (y i) = 0) ∧ q.natDegree = m ∧ q.eval 0 = 1 ∧ W.Monic ∧ W.natDegree = a - 1 ∧
    PolyBound (a : ℝ) (2 * m + 1) ((1 - X) * q ^ 2) (finiteConst ((2 * a : ℕ) : ℝ) (2 * m + 1) .class2 / 2 ^ (2 * a)) ∧
    C ((((2 * m + 1 + a : ℝ)) / 2) ^ (2 * a) * finiteConst ((2 * a : ℕ) : ℝ) (2 * m + 1) .class2) -
        X ^ a * (1 - C (((2 * m + 1 + a : ℝ) ^ 2)⁻¹) * X) * (q.comp (C (((2 * m + 1 + a : ℝ) ^ 2)⁻¹) * X)) ^ 2 =
      ((C (a : ℝ) * (1 - C (((2 * m + 1 + a : ℝ) ^ 2)⁻¹) * X) - C (((2 * m + 1 + a : ℝ) ^ 2)⁻¹) * X) *
          q.comp (C (((2 * m + 1 + a : ℝ) ^ 2)⁻¹) * X) +
        2 * X * (1 - C (((2 * m + 1 + a : ℝ) ^ 2)⁻¹) * X) * derivative (q.comp (C (((2 * m + 1 + a : ℝ) ^ 2)⁻¹) * X))) ^ 2 * W := by
  obtain ⟨⟨Q, ⟨hQm, hQd, hroots, H, L, heq⟩, _⟩, hall⟩ := ruleset_class2_odd (2 * a) (by omega) m hm
  obtain ⟨hL, hin, hlb, hiff⟩ := hall Q H L hQm hQd hroots heq
  obtain ⟨y, hy, hy01, hQ⟩ := id hroots
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [hQ, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [(hy01 i).1.ne']
  have hconst : finiteConst ((2 * a : ℕ) : ℝ) (2 * m + 1) .class2 = (2 : ℝ) ^ (2 * a) * Real.sqrt L / |Q.eval 0| ^ 2 := by
    rw [finiteConst_eq_smoothing (2 * a) (by omega)]
    have hbdd : BddBelow {r : ℝ | ∃ u : ℤ → ℝ, InKernelClass (2 * m + 1) .class2 u ∧ r = smoothingRatio (2 * a) (2 * m + 1) u} := by
      refine ⟨(2 : ℝ) ^ (2 * a) * Real.sqrt L / |Q.eval 0| ^ 2, ?_⟩
      rintro r ⟨u, hu, rfl⟩; exact hlb u hu
    refine le_antisymm (csInf_le hbdd ⟨_, hin, ((hiff _ hin).mpr rfl).symm⟩)
      (le_csInf ⟨smoothingRatio (2 * a) (2 * m + 1) _, _, hin, rfl⟩ ?_)
    rintro r ⟨u, hu, rfl⟩; exact hlb u hu
  set K := finiteConst ((2 * a : ℕ) : ℝ) (2 * m + 1) .class2 with hK
  have hK0 : 0 ≤ K := by rw [hconst]; positivity
  set q : ℝ[X] := C (Q.eval 0)⁻¹ * Q with hq
  have hqd : q.natDegree = m := by rw [hq, natDegree_C_mul (inv_ne_zero hQ0), hQd]
  have hq1 : q.eval 0 = 1 := by rw [hq, eval_mul, eval_C, inv_mul_cancel₀ hQ0]
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hPd : ((1 - X) * q ^ 2).natDegree ≤ 2 * m + 1 := by
    refine natDegree_mul_le.trans ?_
    have := natDegree_pow_le (p := q) (n := 2)
    omega
  have hDe : ((C ((2 * a + 2 : ℕ) : ℝ) * X - C ((2 * a : ℕ) : ℝ)) * Q + C 4 * X * (X - 1) * derivative Q) =
      SmoothProof.Dpoly (2 * a) 1 4 Q := by
    unfold SmoothProof.Dpoly; simp
  have heq' := heq
  rw [hDe] at heq'
  obtain ⟨V, hV, hVd, hVl⟩ := odd_division ha hm hroots hL heq'
  set N : ℝ := 2 * m + 1 + a with hN
  have hN0 : 0 < N := by positivity
  set ε : ℝ := (N ^ 2)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hlin : (C ε * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X _ hε0.ne'
  have hs0 : (4 : ℝ) * N ^ (2 * a) ≠ 0 := by positivity
  refine ⟨q, C (4 * N ^ (2 * a)) * V.comp (C ε * X), y, hy.injective, fun i => (hy01 i).1, fun i => ?_, hqd, hq1, ?_, ?_, ?_, ?_⟩
  · have hQy : Q.eval (y i) = 0 := by rw [hQ, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
    rw [hq, eval_mul, hQy, mul_zero]
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hlin]; exact one_ne_zero), hVd, hVl]
    have h1 : (C ε * X : ℝ[X]).leadingCoeff = ε := by simp
    have h2 : (2 * a + 4 * m + 2 : ℝ) = 2 * N := by simp only [hN]; ring
    have h3 : N ^ (2 * a) = (N ^ 2) ^ (a - 1) * N ^ 2 := by rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [h1, h2, hε, inv_pow, h3]
    field_simp
    norm_num
  · rw [natDegree_C_mul hs0, natDegree_comp, hlin, mul_one, hVd]
  · refine ⟨hPd, by simp [hq1], fun t ht => ?_⟩
    have hle := (SmoothProof.smoothingRatio_le_iff (2 * a) (by omega) (2 * m + 1) _ hin.toIsClass1Kernel.symm hK0).mp
      (by have := (hiff _ hin).mpr rfl
          rw [hconst]; exact this.le) t ht
    have hpk : SmoothProof.polyOfKernel (2 * m + 1) (kernelFromPoly (2 * m + 1) ((1 - X) * q ^ 2)) = (1 - X) * q ^ 2 :=
      SmoothProof.polyOfKernel_kernelFromPolyAux _ _ hPd
    rw [hpk] at hle
    rw [Real.rpow_natCast, le_div_iff₀ (by positivity)]
    refine (sq_le_sq₀ (mul_nonneg (mul_nonneg (pow_nonneg ht.1 a) (abs_nonneg _)) (by positivity)) hK0).mp ?_
    refine le_trans (le_of_eq ?_) hle
    have e4 : (4 : ℝ) ^ (2 * a) = (2 ^ (2 * a)) ^ 2 := by rw [← pow_mul, mul_comm (2 * a) 2, pow_mul 2 2]; norm_num
    have e5 : t ^ (2 * a) = (t ^ a) ^ 2 := by rw [← pow_mul, mul_comm a 2]
    rw [mul_pow, mul_pow, sq_abs, e4, e5]; ring
  · -- the identity, evaluated at every real point
    refine Polynomial.funext fun x => ?_
    have h1 := congrArg (eval (ε * x)) hV
    have hDeval : ∀ t, (SmoothProof.Dpoly (2 * a) 1 4 Q).eval t =
        ((2 * a + 2) * t - 2 * a) * Q.eval t + 4 * t * (t - 1) * (derivative Q).eval t := fun t => by
      unfold SmoothProof.Dpoly; simp
    simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X, eval_one, hDeval] at h1
    have h2 : N ^ (2 * a) * ε ^ a = 1 := by rw [hε, inv_pow, ← pow_mul]; exact mul_inv_cancel₀ (by positivity)
    have h3 : (N / 2) ^ (2 * a) * K = N ^ (2 * a) * Real.sqrt L / Q.eval 0 ^ 2 := by
      rw [hconst, sq_abs, div_pow]; field_simp
    have h4 : (2 : ℝ[X]).eval x = 2 := by simp
    rw [h3]
    simp only [derivative_comp, derivative_mul, derivative_C, derivative_X, eval_sub, eval_C, eval_mul, eval_pow, eval_X, eval_one,
      eval_add, eval_comp, hq, h4, eval_zero]
    rw [mul_pow] at h1
    field_simp
    linear_combination (N ^ (2 * a)) * h1 + (-(x ^ a * (1 - ε * x) * Q.eval (ε * x) ^ 2)) * (1 - h2)

end

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.solves_odd
#print axioms DiscreteSmoothing.Limit.odd_data
