import PaperB.EvenClass2Odd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Paper B, Theorem 4.4 (Order four), the case `e = 1`: the solutions in `U` and their values `Y`

Paper B, Theorem 4.4, `e = 1`: `k = 4`, `n = 2m + 1`, `b = n + 2 = 2m + 3`. *The solutions in `U` correspond to the
odd `ℓ ∈ (0, b)`, with `P = (1 - T_b(c + (1 - c)t))/2`, `c = -cos(ℓπ/b)` and
`Y = (64(1 + c)/(b²(1 - c)))²`.* Writing `ℓ = b - 2i`, `c = cos(2iπ/b)` with `1 ≤ i ≤ m + 1`.

* `one_sub_T_eq`: `1 - T_b = κ (x - 1) ∏_{i=1}^{m+1} (x - x_i)²` with `x_i = cos(2iπ/b)` (the double roots are the
  points where `T_b = 1` and `T_b' = 0`, by `(1 - x²)T_b'² = b²(1 - T_b²)`);
* `order_four_odd`: for each `i`, the monic polynomial `Q_i` of degree `m` with
  `t²(t - 1)Q_i² = κ'(1 - T_b(c_i + (1 - c_i)t))` is a solution in `U` (over `ℂ`), with
  `A - μ = D₁² H₁`, `L = μ²` and `Y = (64(1 + c_i)/(b²(1 - c_i)))²`;
* `Y_odd_injective`: different `i` give different `Y`, so the `m + 1` solutions are pairwise different.

The proof of the division property does not use Theorem 4.1: from `(1 - x²)T_b'² = b²(1 - T_b)(1 + T_b)` in the
variable `t`, and `A' = t Q D₁`, the common factor `t²(t - 1)Q²` cancels, which leaves
`1 + T_b(x) = const · (1 + x) D₁²`.

That these are all the solutions in `U` is `order_four_odd_U` in `Order4OddForward.lean`. Not in Lean: the
identification of the extremal solution (`ℓ = 1`), and the orbits and fields.
-/

open Polynomial Real
open Polynomial.Chebyshev (T T_eval_one natDegree_T T_real_cos)

namespace PaperB.Order4Odd

/-- `x_i = cos(2iπ/b)`. -/
noncomputable def xr (b i : ℕ) : ℝ := Real.cos (2 * i * π / b)

lemma angle_mem {b i : ℕ} (hi : 2 * i < b) : 2 * i * π / b ∈ Set.Icc 0 π := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hb]
  have : (2 * i : ℝ) ≤ b := by exact_mod_cast hi.le
  nlinarith [Real.pi_pos]

lemma angle_pos {b i : ℕ} (hi0 : 0 < i) (hi : 2 * i < b) : 0 < 2 * i * π / b ∧ 2 * i * π / b < π := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hb]
  have : (2 * i : ℝ) < b := by exact_mod_cast hi
  nlinarith [Real.pi_pos]

lemma xr_bounds {b i : ℕ} (hi0 : 0 < i) (hi : 2 * i < b) : -1 < xr b i ∧ xr b i < 1 := by
  obtain ⟨h0, hπ⟩ := angle_pos hi0 hi
  constructor
  · rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0

lemma xr_zero (b : ℕ) : xr b 0 = 1 := by simp [xr]

lemma xr_inj {b i i' : ℕ} (hi : 2 * i < b) (hi' : 2 * i' < b) (h : xr b i = xr b i') : i = i' := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have := Real.injOn_cos (angle_mem hi) (angle_mem hi') h
  field_simp at this
  have : (i : ℝ) = i' := by nlinarith [Real.pi_pos]
  exact_mod_cast this

lemma T_xr {b : ℕ} (hb : b ≠ 0) (i : ℕ) : (T ℝ b).eval (xr b i) = 1 := by
  rw [xr, T_real_cos]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have : ((b : ℤ) : ℝ) * (2 * i * π / b) = (i : ℕ) * (2 * π) := by push_cast; field_simp
  rw [this, Real.cos_nat_mul_two_pi]

lemma dT_xr {b i : ℕ} (hi0 : 0 < i) (hi : 2 * i < b) : (derivative (T ℝ b)).eval (xr b i) = 0 := by
  have h := congrArg (eval (xr b i)) (one_sub_X_sq_mul_derivative_T_sq (K := ℝ) b)
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, T_xr (show b ≠ 0 by omega)] at h
  have hx := xr_bounds hi0 hi
  have h1 : 1 - xr b i ^ 2 ≠ 0 := by nlinarith
  have : (derivative (T ℝ b)).eval (xr b i) ^ 2 = 0 := by
    have := h.trans (by ring : (b : ℝ) ^ 2 * (1 - 1 ^ 2) = 0)
    exact (mul_eq_zero.mp this).resolve_left h1
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

/-- The product `∏_{i=1}^{m+1} (x - x_i)²`. -/
noncomputable def Pi (b m : ℕ) : ℝ[X] := ∏ i ∈ Finset.Icc 1 (m + 1), (X - C (xr b i)) ^ 2

lemma sq_dvd_one_sub_T {b i : ℕ} (hi0 : 0 < i) (hi : 2 * i < b) : (X - C (xr b i)) ^ 2 ∣ 1 - T ℝ b := by
  apply sq_dvd_of_dvd_derivative (irreducible_X_sub_C _)
  · rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_one, T_xr (by omega), sub_self]
  · rw [dvd_iff_isRoot, IsRoot, derivative_sub, derivative_one, zero_sub, eval_neg, dT_xr hi0 hi, neg_zero]

lemma Pi_dvd {m : ℕ} : Pi (2 * m + 3) m ∣ 1 - T ℝ (2 * m + 3 : ℕ) := by
  apply Finset.prod_dvd_of_coprime
  · intro i hi i' hi' hne
    simp only [Function.onFun]
    apply IsCoprime.pow
    apply isCoprime_X_sub_C_of_isUnit_sub
    refine (sub_ne_zero.mpr fun h => hne ?_).isUnit
    rw [Finset.coe_Icc, Set.mem_Icc] at hi hi'
    exact xr_inj (by omega) (by omega) h
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact sq_dvd_one_sub_T (by omega) (by omega)

lemma full_dvd {m : ℕ} : (X - C 1) * Pi (2 * m + 3) m ∣ 1 - T ℝ (2 * m + 3 : ℕ) := by
  apply IsCoprime.mul_dvd
  · apply IsCoprime.prod_right
    intro i hi
    rw [Finset.mem_Icc] at hi
    apply IsCoprime.pow_right
    apply isCoprime_X_sub_C_of_isUnit_sub
    refine (sub_ne_zero.mpr fun h => ?_).isUnit
    rw [← xr_zero (2 * m + 3)] at h
    have := xr_inj (by omega) (by omega) h
    omega
  · rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_one, T_eval_one, sub_self]
  · exact Pi_dvd

lemma monic_Pi (b m : ℕ) : (Pi b m).Monic :=
  monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow 2

lemma natDegree_Pi (b m : ℕ) : (Pi b m).natDegree = 2 * (m + 1) := by
  rw [Pi, natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow 2]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  omega

lemma natDegree_one_sub_T (b : ℕ) (hb : 1 ≤ b) : (1 - T ℝ b).natDegree = b := by
  rw [natDegree_sub_eq_right_of_natDegree_lt] <;> rw [natDegree_T] <;> simp
  omega

/-- **The factorization** `1 - T_b = κ (x - 1) ∏ (x - x_i)²`, `κ ≠ 0`. -/
theorem one_sub_T_eq (m : ℕ) : ∃ κ : ℝ, κ ≠ 0 ∧
    1 - T ℝ (2 * m + 3 : ℕ) = C κ * ((X - C 1) * Pi (2 * m + 3) m) := by
  have hmon : ((X - C (1 : ℝ)) * Pi (2 * m + 3) m).Monic := (monic_X_sub_C 1).mul (monic_Pi _ _)
  have hdeg : ((X - C (1 : ℝ)) * Pi (2 * m + 3) m).natDegree = 2 * m + 3 := by
    rw [natDegree_mul (X_sub_C_ne_zero 1) (monic_Pi _ _).ne_zero, natDegree_X_sub_C, natDegree_Pi]
    ring
  have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hmon full_dvd
    (by rw [hdeg, natDegree_one_sub_T _ (by omega)])
  refine ⟨_, ?_, h⟩
  intro h0
  rw [h0, map_zero, zero_mul] at h
  have := natDegree_one_sub_T (2 * m + 3) (by omega)
  rw [h, natDegree_zero] at this
  omega

/-- The affine map `t ↦ c + (1 - c)t`, over `ℝ`. -/
noncomputable def linR (c : ℝ) : ℝ[X] := C c + C (1 - c) * X

/-- `τ_j = (x_j - c)/(1 - c)`, the root of `x(t) = x_j`. -/
noncomputable def tau (b : ℕ) (c : ℝ) (j : ℕ) : ℝ := (xr b j - c) / (1 - c)

/-- **The solution `Q_i`**: `∏_{j ≠ i} (t - τ_j)`, `c = x_i`. -/
noncomputable def Qodd (m i : ℕ) : ℝ[X] :=
  ∏ j ∈ (Finset.Icc 1 (m + 1)).erase i, (X - C (tau (2 * m + 3) (xr (2 * m + 3) i) j))

lemma X_sub_C_comp_linR {c : ℝ} (hc : c ≠ 1) (a : ℝ) :
    (X - C a).comp (linR c) = C (1 - c) * (X - C ((a - c) / (1 - c))) := by
  have h1 : (1 : ℝ) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  have h2 : C (1 - c) * C ((a - c) / (1 - c)) = C a - C c := by
    rw [← C_mul, mul_div_cancel₀ _ h1, map_sub]
  simp only [sub_comp, X_comp, C_comp, linR]
  linear_combination h2

lemma monic_Qodd (m i : ℕ) : (Qodd m i).Monic :=
  monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _

lemma natDegree_Qodd {m i : ℕ} (hi : i ∈ Finset.Icc 1 (m + 1)) : (Qodd m i).natDegree = m := by
  rw [Qodd, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hi, Nat.card_Icc]
  omega

lemma G_eq (m : ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 (m + 1)) {κ : ℝ}
    (hκ : 1 - T ℝ (2 * m + 3 : ℕ) = C κ * ((X - C 1) * Pi (2 * m + 3) m)) :
    (1 - T ℝ (2 * m + 3 : ℕ)).comp (linR (xr (2 * m + 3) i)) =
      C (κ * (1 - xr (2 * m + 3) i) ^ (2 * m + 3)) * Ahalf 2 (Qodd m i) := by
  set b := 2 * m + 3 with hb
  set c := xr b i with hc
  have hi' := Finset.mem_Icc.mp hi
  have hc1 : c ≠ 1 := ne_of_lt (xr_bounds (by omega) (by omega)).2
  have h1c : (1 : ℝ) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have hcomp : (Pi b m).comp (linR c) =
      C ((1 - c) ^ (2 * (m + 1))) * ∏ j ∈ Finset.Icc 1 (m + 1), (X - C (tau b c j)) ^ 2 := by
    rw [Pi, prod_comp]
    simp only [pow_comp, X_sub_C_comp_linR hc1, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      ← C_pow, ← pow_mul, tau, Nat.add_sub_cancel]
  have hsplit := Finset.mul_prod_erase (Finset.Icc 1 (m + 1)) (fun j => (X - C (tau b c j)) ^ 2) hi
  have hτ : tau b c i = 0 := by simp [tau, hc]
  rw [hκ, mul_comp, C_comp, mul_comp, X_sub_C_comp_linR hc1, hcomp, ← hsplit, hτ, map_zero, sub_zero,
    div_self h1c, Ahalf, Qodd, ← hc, ← hb, ← Finset.prod_pow, map_mul, map_pow, map_pow, map_one]
  rw [hb]
  ring

/-- `1 - x(t)² = (1 - c)(1 - t)(1 + x(t))`, in the form `1 - x = (1 - c)(1 - t)`. -/
lemma one_sub_linR (c : ℝ) : 1 - linR c = C (1 - c) * (1 - X) := by
  simp only [linR, map_sub, map_one]
  ring

lemma cheb_identity_linR (b : ℕ) (c : ℝ) :
    (1 - linR c ^ 2) * ((derivative (T ℝ b)).comp (linR c)) ^ 2 =
      C ((b : ℝ) ^ 2) * (1 - ((T ℝ b).comp (linR c)) ^ 2) := by
  have h := congrArg (fun q => q.comp (linR c)) (one_sub_X_sq_mul_derivative_T_sq (K := ℝ) b)
  simp only [mul_comp, sub_comp, one_comp, pow_comp, X_comp, C_comp] at h
  exact h

lemma derivative_linR (c : ℝ) : derivative (linR c) = C (1 - c) := by simp [linR]

lemma eval_linR (c x : ℝ) : (linR c).eval x = c + (1 - c) * x := by simp [linR]

lemma inUOdd_of_half {K : Type*} [Field K] [CharZero K] {a : ℕ} {Q H₁ : K[X]} {μ : K}
    (h : Ahalf a Q - C μ = Dhalf a Q ^ 2 * H₁) : InUOdd a Q := by
  refine ⟨μ, fun ρ hρ => ?_⟩
  rw [Dpoly_odd, eval_mul, eval_C, mul_eq_zero] at hρ
  have hρ' : (Dhalf a Q).eval ρ = 0 := hρ.resolve_left two_ne_zero
  have h' := congrArg (eval ρ) h
  rw [eval_sub, eval_C, eval_mul, eval_pow, hρ'] at h'
  linear_combination h'

/-- **Theorem 4.4, `e = 1`, over `ℝ`**: `Q_i` solves the half system `A - μ = D₁² H₁` with
`A = (μ/2)(1 - T_b(c + (1 - c)t))`, and `Y = 4⁴ μ²/Q_i(0)⁴ = (64(1 + c)/(b²(1 - c)))²`. -/
theorem order_four_odd_real (m : ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 (m + 1)) :
    ∃ μ : ℝ, μ ≠ 0 ∧ ∃ H₁ : ℝ[X],
      Ahalf 2 (Qodd m i) - C μ = Dhalf 2 (Qodd m i) ^ 2 * H₁ ∧
      Ahalf 2 (Qodd m i) = C (μ / 2) * (1 - (T ℝ (2 * m + 3 : ℕ)).comp (linR (xr (2 * m + 3) i))) ∧
      Yval 4 4 (Qodd m i) (μ ^ 2) =
        (64 * (1 + xr (2 * m + 3) i) / (((2 * m + 3 : ℕ) : ℝ) ^ 2 * (1 - xr (2 * m + 3) i))) ^ 2 := by
  set b := 2 * m + 3 with hb
  set c := xr b i with hc
  set Q := Qodd m i with hQ
  have hi' := Finset.mem_Icc.mp hi
  have hxb := xr_bounds (b := b) (i := i) (by omega) (by omega)
  rw [← hc] at hxb
  have h1c : (1 : ℝ) - c ≠ 0 := by linarith [hxb.2]
  have h1c' : (1 : ℝ) + c ≠ 0 := by linarith [hxb.1]
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  obtain ⟨κ, hκ0, hκ⟩ := one_sub_T_eq m
  set κ' := κ * (1 - c) ^ (2 * m + 3) with hκ'
  have hκ'0 : κ' ≠ 0 := mul_ne_zero hκ0 (pow_ne_zero _ h1c)
  set lin := linR c with hlin
  set p := (T ℝ b).comp lin with hp
  set w := (derivative (T ℝ b)).comp lin with hw
  set D₁ := Dhalf 2 Q with hD₁
  set A := Ahalf 2 Q with hA
  have f1 : C κ' * A = 1 - p := by
    rw [hA, hQ, ← G_eq m hi hκ, sub_comp, one_comp]
  have f2 : C κ' * (X * Q * D₁) = -(C (1 - c) * w) := by
    have h := congrArg derivative f1
    rw [derivative_mul, derivative_C, zero_mul, zero_add, hA, derivative_Ahalf (by norm_num), derivative_sub,
      derivative_one, zero_sub, hp, derivative_comp, hlin, derivative_linR] at h
    simpa using h
  have f3 : (1 - lin ^ 2) * w ^ 2 = C ((b : ℝ) ^ 2) * (1 - p ^ 2) := cheb_identity_linR b c
  have f4 : 1 - lin = C (1 - c) * (1 - X) := one_sub_linR c
  have hAX : A = X ^ 2 * (X - 1) * Q ^ 2 := rfl
  rw [hAX] at f1
  have key : (C (1 - c) * C κ' * (X ^ 2 * (X - 1) * Q ^ 2)) *
      (C κ' * (1 + lin) * D₁ ^ 2 - C ((b : ℝ) ^ 2) * C (1 - c) * (C κ' * (X ^ 2 * (X - 1) * Q ^ 2) - 2)) = 0 := by
    linear_combination ((1 + lin) * C κ' ^ 2 * X ^ 2 * Q ^ 2 * D₁ ^ 2) * f4 -
      ((1 - lin ^ 2) * (C κ' * (X * Q * D₁) - C (1 - c) * w)) * f2 - C (1 - c) ^ 2 * f3 -
      (C ((b : ℝ) ^ 2) * C (1 - c) ^ 2 * (C κ' * (X ^ 2 * (X - 1) * Q ^ 2) - 1 - p)) * f1
  have hQ0 : Q ≠ 0 := (monic_Qodd m i).ne_zero
  have hne : C (1 - c) * C κ' * (X ^ 2 * (X - 1) * Q ^ 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (C_ne_zero.mpr h1c) (C_ne_zero.mpr hκ'0)) ?_
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero 1)) (pow_ne_zero _ hQ0)
  have key' := (mul_eq_zero.mp key).resolve_left hne
  refine ⟨2 / κ', div_ne_zero two_ne_zero hκ'0, C (1 / ((b : ℝ) ^ 2 * (1 - c))) * (1 + lin), ?_, ?_, ?_⟩
  · have hK : C (κ' * (b : ℝ) ^ 2 * (1 - c)) ≠ 0 :=
      C_ne_zero.mpr (mul_ne_zero (mul_ne_zero hκ'0 (pow_ne_zero _ hb0)) h1c)
    apply mul_left_cancel₀ hK
    have hC2 : C κ' * C (2 / κ') = 2 := by
      rw [← C_mul, mul_div_cancel₀ _ hκ'0]; rfl
    have hC3 : C (κ' * (b : ℝ) ^ 2 * (1 - c)) * C (1 / ((b : ℝ) ^ 2 * (1 - c))) = C κ' := by
      rw [← C_mul]; congr 1; field_simp
    have hC1 : C (κ' * (b : ℝ) ^ 2 * (1 - c)) = C κ' * C ((b : ℝ) ^ 2) * C (1 - c) := by
      rw [map_mul, map_mul]
    rw [hAX]
    linear_combination (X ^ 2 * (X - 1) * Q ^ 2 - C (2 / κ')) * hC1 - (C ((b : ℝ) ^ 2) * C (1 - c)) * hC2 -
      (D₁ ^ 2 * (1 + lin)) * hC3 - key'
  · rw [hAX]
    have hC : C (2 / κ' / 2) * C κ' = 1 := by
      rw [← C_mul, show 2 / κ' / 2 * κ' = 1 by field_simp, C_1]
    linear_combination C (2 / κ' / 2) * f1 - (X ^ 2 * (X - 1) * Q ^ 2) * hC
  · -- the value `Y`, from the coefficient of `t²`
    have hT1 : (T ℝ b).eval c = 1 := T_xr (by omega) i
    have hT2 : (derivative (T ℝ b)).eval c = 0 := dT_xr (by omega) (by omega)
    have hT3 : (1 - c ^ 2) * (derivative (derivative (T ℝ b))).eval c = -((b : ℝ) ^ 2) := by
      have h := congrArg (eval c) (chebOp_T (K := ℝ) b)
      simp only [chebOp, eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, hT1, hT2,
        eval_zero] at h
      linear_combination h
    have hc2 : 2 * p.coeff 2 = (1 - c) ^ 2 * (derivative (derivative (T ℝ b))).eval c := by
      have e1 : (derivative (derivative p)).coeff 0 = (derivative p).coeff 1 := by
        rw [coeff_derivative]; simp
      have e2 : (derivative p).coeff 1 = p.coeff 2 * 2 := by
        rw [coeff_derivative]; norm_num
      have hd : derivative (derivative p) = C (1 - c) * (C (1 - c) * (derivative (derivative (T ℝ b))).comp lin) := by
        rw [hp, derivative_comp, hlin, derivative_linR, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_comp, derivative_linR]
      rw [hd, coeff_zero_eq_eval_zero] at e1
      simp only [eval_mul, eval_C, eval_comp, hlin, eval_linR, mul_zero, add_zero] at e1
      linear_combination -e1 - e2
    have hA2 : (X ^ 2 * (X - 1) * Q ^ 2 : ℝ[X]).coeff 2 = -(Q.eval 0 ^ 2) := by
      rw [show (X ^ 2 * (X - 1) * Q ^ 2 : ℝ[X]) = (X - 1) * Q ^ 2 * X ^ 2 by ring,
        show (2 : ℕ) = 0 + 2 from rfl, coeff_mul_X_pow, coeff_zero_eq_eval_zero]
      simp
    have h2 := congrArg (fun q => q.coeff 2) f1
    simp only [coeff_C_mul, coeff_sub, hA2, coeff_one] at h2
    norm_num at h2
    -- `κ' Q(0)² = (1 - c)² T''(c)/2`, so `κ' Q(0)² (1 + c) = -b²(1 - c)/2`
    have hq : κ' * Q.eval 0 ^ 2 * (1 + c) = -((b : ℝ) ^ 2 * (1 - c)) / 2 := by
      have e : κ' * Q.eval 0 ^ 2 * (1 - c ^ 2) = (1 - c) ^ 2 * -((b : ℝ) ^ 2) / 2 := by
        rw [← hT3]
        linear_combination ((1 - c ^ 2) / 2) * hc2 + (1 - c ^ 2) * h2
      refine mul_left_cancel₀ h1c ?_
      linear_combination e
    have hQe : Q.eval 0 ≠ 0 := by
      intro h0
      rw [h0] at hq
      have : (b : ℝ) ^ 2 * (1 - c) = 0 := by linarith
      exact mul_ne_zero (pow_ne_zero _ hb0) h1c this
    have hsq : Q.eval 0 ^ 2 = -((b : ℝ) ^ 2 * (1 - c)) / (2 * (1 + c) * κ') := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero h1c') hκ'0)]
      linear_combination 2 * hq
    rw [Yval, show Q.eval 0 ^ 4 = (Q.eval 0 ^ 2) ^ 2 by ring, hsq]
    field_simp
    ring

/-- `y(c) = 64(1 + c)/(b²(1 - c))` is injective on `(-1, 1)`, and positive. -/
lemma yfun_inj {b : ℝ} (hb : b ≠ 0) {c c' : ℝ} (hc : -1 < c ∧ c < 1) (hc' : -1 < c' ∧ c' < 1)
    (h : (64 * (1 + c) / (b ^ 2 * (1 - c))) ^ 2 = (64 * (1 + c') / (b ^ 2 * (1 - c'))) ^ 2) : c = c' := by
  have hb2 : 0 < b ^ 2 := by positivity
  have p1 : 0 < 64 * (1 + c) / (b ^ 2 * (1 - c)) := div_pos (by linarith) (mul_pos hb2 (by linarith))
  have p2 : 0 < 64 * (1 + c') / (b ^ 2 * (1 - c')) := div_pos (by linarith) (mul_pos hb2 (by linarith))
  have h' := (sq_eq_sq₀ p1.le p2.le).mp h
  rw [div_eq_div_iff (mul_pos hb2 (by linarith)).ne' (mul_pos hb2 (by linarith)).ne'] at h'
  have : 128 * b ^ 2 * (c - c') = 0 := by linear_combination h'
  have := (mul_eq_zero.mp this).resolve_left (by positivity)
  linarith

/-- Different `i` give different values `Y`. -/
theorem Y_odd_injective (m : ℕ) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 (m + 1)) (hi' : i' ∈ Finset.Icc 1 (m + 1))
    (h : (64 * (1 + xr (2 * m + 3) i) / (((2 * m + 3 : ℕ) : ℝ) ^ 2 * (1 - xr (2 * m + 3) i))) ^ 2 =
      (64 * (1 + xr (2 * m + 3) i') / (((2 * m + 3 : ℕ) : ℝ) ^ 2 * (1 - xr (2 * m + 3) i'))) ^ 2) : i = i' := by
  have h1 := Finset.mem_Icc.mp hi
  have h2 := Finset.mem_Icc.mp hi'
  have hc := yfun_inj (by positivity) (xr_bounds (by omega) (by omega)) (xr_bounds (by omega) (by omega)) h
  exact xr_inj (by omega) (by omega) hc

/-- **Paper B, Theorem 4.4, `e = 1`** (`n = 2m + 1`, `b = 2m + 3`, `c = cos(2iπ/b) = -cos(ℓπ/b)` with
`ℓ = b - 2i`): for each `1 ≤ i ≤ m + 1`, `Q_i` (with complex coefficients) is a solution in `U` with level `L = μ²`,
`t²(t - 1)Q_i² = (μ/2)(1 - T_b(c + (1 - c)t))`, and `Y = (64(1 + c)/(b²(1 - c)))²`. -/
theorem order_four_odd (m : ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 (m + 1)) :
    IsSolution 4 4 1 m ((Qodd m i).map (algebraMap ℝ ℂ)) ∧ InUOdd 2 ((Qodd m i).map (algebraMap ℝ ℂ)) ∧
      ∃ μ : ℝ, μ ≠ 0 ∧ (∃ H : ℂ[X], SolvesWith 4 4 1 ((Qodd m i).map (algebraMap ℝ ℂ)) H ((μ : ℂ) ^ 2)) ∧
        Ahalf 2 (Qodd m i) = C (μ / 2) * (1 - (T ℝ (2 * m + 3 : ℕ)).comp (linR (xr (2 * m + 3) i))) ∧
        Yval 4 4 ((Qodd m i).map (algebraMap ℝ ℂ)) ((μ : ℂ) ^ 2) =
          (((64 * (1 + xr (2 * m + 3) i) / (((2 * m + 3 : ℕ) : ℝ) ^ 2 * (1 - xr (2 * m + 3) i))) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨μ, hμ, H₁, hH, hA, hY⟩ := order_four_odd_real m hi
  set φ := algebraMap ℝ ℂ
  have hHc := congrArg (Polynomial.map φ) hH
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, Ahalf_map, Dhalf_map] at hHc
  have hs := class2_odd_of_half (a := 2) hHc
  have hφ : ∀ x : ℝ, φ x = (x : ℂ) := fun x => rfl
  rw [hφ] at hs
  refine ⟨⟨(monic_Qodd m i).map φ, by rw [natDegree_map, natDegree_Qodd hi], _, _, hs⟩, inUOdd_of_half hHc, μ, hμ,
    ⟨_, hs⟩, hA, ?_⟩
  rw [← hY, Yval, Yval, eval_zero_map, hφ]
  push_cast
  ring

end PaperB.Order4Odd

#print axioms PaperB.Order4Odd.one_sub_T_eq
#print axioms PaperB.Order4Odd.order_four_odd_real
#print axioms PaperB.Order4Odd.Y_odd_injective
#print axioms PaperB.Order4Odd.order_four_odd
