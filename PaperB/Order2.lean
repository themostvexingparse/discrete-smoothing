import PaperB.Setup
import PaperB.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Paper B, Theorem 3.3 (Order two), the algebraic part

Paper B, Theorem 3.3: *Let `k = 2`, `n ≥ 0` and `b = n + 1`. The `b` solutions correspond to the odd `ℓ₁ ∈ (0, 2b)`,
with `Φ = T_b(c + (1 - c)t)²`, `c = cos(π ℓ₁ / 2b)`, `K_Q = ℚ(c)`, `Y(Q) = 16(1 + c) / (b²(1 - c))`. The Galois orbits
correspond to the odd divisors `δ` of `b` ... The squared values `Y` separate all solutions.*

Here `Φ = F/L` (Paper B, Section 3). We prove over `ℂ`, for Class 1 at order `k = 2` (so `h = 2`, `e = 0`, `m = n`):

* `order_two_classification`: the solutions are exactly the polynomials `Qtwo n j`, `j < b`, one for each
  `ℓ₁ = 2j + 1`; for each solution with its `H` and `L`, `L ≠ 0` and `F = L · T_b(c + (1 - c)t)²` with
  `c = cos((2j + 1)π / 2b)`, and `Y = 16(1 + c) / (b²(1 - c))`;
* `Qtwo_injective`, `Y_two_injective`: different `j` give different solutions and different values of `Y`.

Not proved here: `K_Q = ℚ(c)`, the degrees and Galois orbits, and the identification of the extremal solution
(`ℓ₁ = 2n + 1`); they are in `Order2Field.lean`, `Order2Galois.lean`, `Order2Orbits.lean` and `Order2Extremal.lean`
(the Galois groups and the orbit sizes only by hand). The paper's proof goes through plane trees; this
proof does not use them: it uses Lemma 2.7 (`PaperB.chebyshev_path`) directly, as the paper does at order four.
-/

open Polynomial
open Polynomial.Chebyshev (T T_eval_one natDegree_T leadingCoeff_T map_T roots_T_real roots_T_real_nodup)

namespace PaperB

/-- `c_j = cos((2j + 1)π / 2b)`, as a real number. -/
noncomputable def cR (b j : ℕ) : ℝ := Real.cos ((2 * j + 1) * Real.pi / (2 * b))

/-- `c_j` as a complex number. -/
noncomputable def cC (b j : ℕ) : ℂ := (cR b j : ℂ)

/-- The affine map `t ↦ c + (1 - c) t`. -/
noncomputable def lin (c : ℂ) : ℂ[X] := C c + C (1 - c) * X

lemma cR_bounds {b j : ℕ} (hj : j < b) : -1 < cR b j ∧ cR b j < 1 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hx0 : 0 < (2 * (j : ℝ) + 1) * Real.pi / (2 * b) := by positivity
  have hxπ : (2 * (j : ℝ) + 1) * Real.pi / (2 * b) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have : (2 * (j : ℝ) + 1) < 2 * b := by
      have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
      linarith
    nlinarith [Real.pi_pos]
  constructor
  · rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hx0.le le_rfl hxπ
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hxπ.le hx0

lemma cC_ne_one {b j : ℕ} (hj : j < b) : cC b j ≠ 1 := by
  intro h
  have : cR b j = 1 := by rw [cC] at h; exact_mod_cast h
  linarith [(cR_bounds hj).2]

lemma cC_ne_neg_one {b j : ℕ} (hj : j < b) : cC b j ≠ -1 := by
  intro h
  have : cR b j = -1 := by rw [cC] at h; exact_mod_cast h
  linarith [(cR_bounds hj).1]

/-- The complex roots of `T_b` are the numbers `cos((2j + 1)π / 2b)`, `j < b`. -/
lemma roots_T_complex {b : ℕ} {z : ℂ} (hz : (T ℂ b).eval z = 0) : ∃ j < b, z = cC b j := by
  have hcard : Multiset.card (T ℝ b).roots = (T ℝ b).natDegree := by
    rw [roots_T_real, Finset.card_val, Finset.card_image_of_injOn, Finset.card_range, natDegree_T,
      Int.natAbs_natCast]
    exact (Finset.range b).nodup_map_iff_injOn.mp (roots_T_real_nodup b)
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hmap : T ℂ b = (T ℝ b).map (algebraMap ℝ ℂ) := (map_T (algebraMap ℝ ℂ) b).symm
  rw [hmap, ← hprod, eval_map, eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map] at hz
  have hlc : (algebraMap ℝ ℂ) (T ℝ b).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_T]
    simp
  have h0 := (mul_eq_zero.mp hz).resolve_left hlc
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨a, ha, haz⟩ := h0
  simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C] at haz
  rw [roots_T_real, Finset.mem_val, Finset.mem_image] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  refine ⟨j, Finset.mem_range.mp hj, ?_⟩
  rw [cC, cR]
  have := sub_eq_zero.mp haz
  rw [this]
  simp

lemma natDegree_lin {c : ℂ} (hc : c ≠ 1) : (lin c).natDegree = 1 := by
  rw [lin, add_comm, natDegree_add_C, natDegree_C_mul_X _ (sub_ne_zero.mpr (Ne.symm hc))]

lemma eval_lin (c x : ℂ) : (lin c).eval x = c + (1 - c) * x := by simp [lin]

lemma derivative_lin (c : ℂ) : derivative (lin c) = C (1 - c) := by simp [lin]

/-- The polynomial `p_j = T_b(c_j + (1 - c_j) t)`. -/
noncomputable def ptwo (b j : ℕ) : ℂ[X] := (T ℂ b).comp (lin (cC b j))

lemma ptwo_eval_zero {b j : ℕ} (hj : j < b) : (ptwo b j).eval 0 = 0 := by
  rw [ptwo, eval_comp, eval_lin, mul_zero, add_zero, cC, cR]
  have h := Polynomial.Chebyshev.T_complex_cos (((2 * j + 1) * Real.pi / (2 * b) : ℝ) : ℂ) b
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [← Complex.ofReal_cos] at h
  rw [h]
  have : (b : ℂ) * (((2 * j + 1) * Real.pi / (2 * b) : ℝ) : ℂ) = (((2 * j + 1 : ℝ) * (Real.pi / 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [Int.cast_natCast, this, ← Complex.ofReal_cos]
  have hz : Real.cos ((2 * j + 1 : ℝ) * (Real.pi / 2)) = 0 := by
    rw [Real.cos_eq_zero_iff]
    exact ⟨j, by push_cast; ring⟩
  rw [hz, Complex.ofReal_zero]

lemma natDegree_ptwo {b j : ℕ} (hj : j < b) : (ptwo b j).natDegree = b := by
  rw [ptwo, natDegree_comp, natDegree_lin (cC_ne_one hj), natDegree_T]
  simp

/-- The quotient `p_j / t`. -/
noncomputable def Vtwo (b j : ℕ) : ℂ[X] := (ptwo b j).divX

lemma X_mul_Vtwo {b j : ℕ} (hj : j < b) : X * Vtwo b j = ptwo b j := by
  have h := X_mul_divX_add (ptwo b j)
  rw [coeff_zero_eq_eval_zero, ptwo_eval_zero hj, map_zero, add_zero] at h
  exact h

lemma Vtwo_ne_zero {b j : ℕ} (hj : j < b) : Vtwo b j ≠ 0 := by
  intro h
  have := X_mul_Vtwo hj
  rw [h, mul_zero] at this
  have hd := natDegree_ptwo hj
  rw [← this, natDegree_zero] at hd
  omega

lemma natDegree_Vtwo {b j : ℕ} (hj : j < b) : (Vtwo b j).natDegree = b - 1 := by
  rw [Vtwo, natDegree_divX_eq_natDegree_tsub_one, natDegree_ptwo hj]

/-- **The solution with `ℓ₁ = 2j + 1`**: the monic polynomial `Q` with `t Q = κ T_b(c_j + (1 - c_j)t)`. -/
noncomputable def Qtwo (n j : ℕ) : ℂ[X] := C (Vtwo (n + 1) j).leadingCoeff⁻¹ * Vtwo (n + 1) j

lemma Fpoly_two (Q : ℂ[X]) : Fpoly 2 2 0 Q = (X * Q) ^ 2 := by
  simp only [Fpoly, mul_zero, pow_zero, mul_one]
  ring

lemma Dpoly_two (Q : ℂ[X]) : Dpoly 2 2 0 Q = C 2 * derivative (X * Q) := by
  unfold Dpoly
  simp only [↓reduceIte, derivative_mul, derivative_X, one_mul, Nat.cast_ofNat]
  ring

/-- The Chebyshev identity in the variable `t`: `(1 - ℓ²) (T_b' ∘ ℓ)² = b² (1 - (T_b ∘ ℓ)²)`. -/
lemma cheb_identity_comp (b : ℕ) (c : ℂ) :
    (1 - lin c ^ 2) * ((derivative (T ℂ b)).comp (lin c)) ^ 2 =
      C ((b : ℂ) ^ 2) * (1 - ((T ℂ b).comp (lin c)) ^ 2) := by
  have h := congrArg (fun q => q.comp (lin c)) (one_sub_X_sq_mul_derivative_T_sq (K := ℂ) b)
  simp only [mul_comp, sub_comp, one_comp, pow_comp, X_comp, C_comp] at h
  exact h

/-- **Existence.** For `j < b`, `Qtwo n j` is a solution; its level is `L = κ²` with `κ` the inverse leading
coefficient of `p_j / t`. -/
theorem Qtwo_isSolution (n j : ℕ) (hj : j < n + 1) : IsSolution 2 2 0 n (Qtwo n j) := by
  set b := n + 1 with hb
  set c := cC b j with hc
  set V := Vtwo b j with hV
  set κ := V.leadingCoeff⁻¹ with hκ
  have hV0 : V ≠ 0 := Vtwo_ne_zero hj
  have hlc : V.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hV0
  have hc1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm (cC_ne_one hj))
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [Monic, Qtwo, leadingCoeff_mul, leadingCoeff_C]
    exact inv_mul_cancel₀ hlc
  · rw [Qtwo, natDegree_C_mul (inv_ne_zero hlc), natDegree_Vtwo hj]
    omega
  · have hXQ : X * Qtwo n j = C κ * ptwo b j := by
      rw [Qtwo, ← X_mul_Vtwo hj]
      ring
    have hdp : derivative (ptwo b j) = C (1 - c) * (derivative (T ℂ b)).comp (lin c) := by
      rw [ptwo, derivative_comp, derivative_lin]
    set A : ℂ := 1 / (4 * (b : ℂ) ^ 2 * (1 - c) ^ 2) with hAdef
    have hA : A * (4 * (b : ℂ) ^ 2 * (1 - c) ^ 2) = 1 := by
      rw [hAdef, one_div, inv_mul_cancel₀]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb0)) (pow_ne_zero 2 hc1)
    refine ⟨C A * (lin c ^ 2 - 1), κ ^ 2, ?_, ?_⟩
    · rw [Fpoly_two, Dpoly_two, hXQ, derivative_mul, derivative_C, zero_mul, zero_add, hdp]
      have hid := cheb_identity_comp b c
      have hfold : (T ℂ b).comp (lin c) = ptwo b j := rfl
      rw [hfold] at hid
      have hAC := congrArg C hA
      simp only [map_pow, map_sub, map_one, map_mul, map_ofNat] at hid hAC ⊢
      linear_combination (4 * C κ ^ 2 * (1 - C c) ^ 2 * C A) * hid + (C κ ^ 2 * (1 - ptwo b j ^ 2)) * hAC
    · intro _
      simp [eval_lin]

/-- `(p_j'(0))² = b² (1 - c) / (1 + c)`. -/
lemma coeff_one_ptwo_sq {b j : ℕ} (hj : j < b) :
    (ptwo b j).coeff 1 ^ 2 = (b : ℂ) ^ 2 * (1 - cC b j) / (1 + cC b j) := by
  set c := cC b j with hc
  have hc1 : (1 : ℂ) + c ≠ 0 := by
    intro h
    exact cC_ne_neg_one hj (by linear_combination h)
  have hcoeff : (ptwo b j).coeff 1 = (1 - c) * (derivative (T ℂ b)).eval c := by
    have h := coeff_derivative (ptwo b j) 0
    rw [coeff_zero_eq_eval_zero, ptwo, derivative_comp, derivative_lin, eval_mul, eval_C, eval_comp,
      eval_lin] at h
    simp only [mul_zero, add_zero, zero_add, Nat.cast_zero, mul_one] at h
    rw [ptwo]
    exact h.symm
  have hT : (T ℂ b).eval c = 0 := by
    have := ptwo_eval_zero hj
    rwa [ptwo, eval_comp, eval_lin, mul_zero, add_zero] at this
  have hid := congrArg (fun q => q.eval c) (one_sub_X_sq_mul_derivative_T_sq (K := ℂ) b)
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, hT] at hid
  rw [hcoeff, eq_div_iff hc1]
  linear_combination (1 - c) * hid

/-- **The value `Y`.** If `F = L · T_b(c + (1 - c)t)²` with `L ≠ 0` and `c = cos((2j + 1)π / 2b)`, then
`Y = 4² L / Q(0)² = 16(1 + c) / (b²(1 - c))`. -/
theorem Y_two (n j : ℕ) (hj : j < n + 1) (Q : ℂ[X]) (L : ℂ) (hL : L ≠ 0)
    (hF : Fpoly 2 2 0 Q = C L * ptwo (n + 1) j ^ 2) :
    Yval 2 2 Q L = 16 * (1 + cC (n + 1) j) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j)) := by
  set b := n + 1 with hb
  set c := cC b j with hc
  have hc1 : (1 : ℂ) + c ≠ 0 := by
    intro h
    exact cC_ne_neg_one hj (by linear_combination h)
  have hc1' : (1 : ℂ) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm (cC_ne_one hj))
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have h2 := congrArg (fun q => q.coeff 2) hF
  simp only [Fpoly_two] at h2
  have eL : (X * Q) ^ 2 = Q ^ 2 * X ^ 2 := by ring
  have eR : ptwo b j ^ 2 = Vtwo b j ^ 2 * X ^ 2 := by rw [← X_mul_Vtwo hj]; ring
  rw [eL, eR, coeff_C_mul, show (2 : ℕ) = 0 + 2 from rfl, coeff_mul_X_pow, coeff_mul_X_pow,
    coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow, eval_pow] at h2
  have hV0 : (Vtwo b j).eval 0 = (ptwo b j).coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, ← X_mul_Vtwo hj, coeff_X_mul]
  rw [hV0, coeff_one_ptwo_sq hj, ← hc, zero_add] at h2
  rw [Yval, h2]
  field_simp
  ring

lemma cC_injective {b j j' : ℕ} (hj : j < b) (hj' : j' < b) (h : cC b j = cC b j') : j = j' := by
  have hR : cR b j = cR b j' := by
    rw [cC, cC] at h
    exact_mod_cast h
  have hinj := (Finset.range b).nodup_map_iff_injOn.mp (roots_T_real_nodup b)
  exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) (Finset.mem_coe.mpr (Finset.mem_range.mpr hj')) hR

/-- The map `c ↦ 16(1 + c) / (b²(1 - c))` is injective on the `c_j`: **the values `Y` separate the solutions**. -/
theorem Y_two_injective (n : ℕ) {j j' : ℕ} (hj : j < n + 1) (hj' : j' < n + 1)
    (h : 16 * (1 + cC (n + 1) j) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j)) =
      16 * (1 + cC (n + 1) j') / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j'))) : j = j' := by
  have hb0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have h1 : (1 : ℂ) - cC (n + 1) j ≠ 0 := sub_ne_zero.mpr (Ne.symm (cC_ne_one hj))
  have h1' : (1 : ℂ) - cC (n + 1) j' ≠ 0 := sub_ne_zero.mpr (Ne.symm (cC_ne_one hj'))
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hb0) h1) (mul_ne_zero (pow_ne_zero 2 hb0) h1')] at h
  have : 32 * ((n + 1 : ℕ) : ℂ) ^ 2 * (cC (n + 1) j - cC (n + 1) j') = 0 := by linear_combination h
  have hc : cC (n + 1) j - cC (n + 1) j' = 0 := by
    rcases mul_eq_zero.mp this with h0 | h0
    · exfalso
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hb0) h0
    · exact h0
  exact cC_injective hj hj' (sub_eq_zero.mp hc)

/-- **Different `j` give different solutions.** -/
theorem Qtwo_injective (n : ℕ) {j j' : ℕ} (hj : j < n + 1) (hj' : j' < n + 1) (h : Qtwo n j = Qtwo n j') :
    j = j' := by
  set b := n + 1 with hb
  -- `t Q_j = κ_j p_j` and `p_j(1) = T_b(1) = 1`, so `p_j = t Q_j / (t Q_j)(1)` is determined by `Q_j`
  have hp1 : ∀ i, i < b → (ptwo b i).eval 1 = 1 := by
    intro i _
    rw [ptwo, eval_comp, eval_lin, mul_one, add_sub_cancel, T_eval_one]
  have hXQ : ∀ i, i < b → X * Qtwo n i = C (Vtwo b i).leadingCoeff⁻¹ * ptwo b i := by
    intro i hi
    rw [Qtwo, ← X_mul_Vtwo hi]
    ring
  have hκ : ∀ i, i < b → (X * Qtwo n i).eval 1 = (Vtwo b i).leadingCoeff⁻¹ := by
    intro i hi
    rw [hXQ i hi, eval_mul, eval_C, hp1 i hi, mul_one]
  have hκ0 : ∀ i, i < b → (Vtwo b i).leadingCoeff⁻¹ ≠ 0 := fun i hi =>
    inv_ne_zero (leadingCoeff_ne_zero.mpr (Vtwo_ne_zero hi))
  have hp : ptwo b j = ptwo b j' := by
    have e1 := hXQ j hj
    have e2 := hXQ j' hj'
    have k1 := hκ j hj
    have k2 := hκ j' hj'
    rw [h] at e1 k1
    rw [k1] at k2
    rw [k2] at e1
    rw [e1] at e2
    exact mul_left_cancel₀ (by simpa using hκ0 j' hj') e2
  have hsq := coeff_one_ptwo_sq hj
  rw [hp, coeff_one_ptwo_sq hj'] at hsq
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have h1 : (1 : ℂ) + cC b j ≠ 0 := fun h0 => cC_ne_neg_one hj (by linear_combination h0)
  have h1' : (1 : ℂ) + cC b j' ≠ 0 := fun h0 => cC_ne_neg_one hj' (by linear_combination h0)
  rw [div_eq_div_iff h1' h1] at hsq
  have : 2 * (b : ℂ) ^ 2 * (cC b j - cC b j') = 0 := by linear_combination hsq
  have hc : cC b j - cC b j' = 0 := by
    rcases mul_eq_zero.mp this with h0 | h0
    · exfalso
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hb0) h0
    · exact h0
  exact cC_injective hj hj' (sub_eq_zero.mp hc)

/-- **Every solution is of this form**, and `L ≠ 0`, `F = L · T_b(c + (1 - c) t)²`. -/
theorem order_two_forward (n : ℕ) (Q H : ℂ[X]) (L : ℂ) (hQ : Q.Monic) (hdeg : Q.natDegree = n)
    (hs : SolvesWith 2 2 0 Q H L) :
    L ≠ 0 ∧ ∃ j < n + 1, Fpoly 2 2 0 Q = C L * ptwo (n + 1) j ^ 2 := by
  classical
  obtain ⟨heq, hH1⟩ := hs
  have hH1 := hH1 rfl
  rw [Fpoly_two, Dpoly_two] at heq
  set b := n + 1 with hb
  set G := X * Q with hGdef
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hG0 : G ≠ 0 := mul_ne_zero X_ne_zero hQ0
  have hGdeg : G.natDegree = b := by
    rw [hGdef, natDegree_mul X_ne_zero hQ0, natDegree_X, hdeg]
    omega
  have hG00 : G.eval 0 = 0 := by simp [hGdef]
  set G' := derivative G with hG'def
  have hG'deg : G'.natDegree = n := by
    rw [hG'def, natDegree_derivative, hGdeg]
    omega
  have hG'0 : G' ≠ 0 := by
    rw [hG'def, Ne, derivative_eq_zero, hGdeg]
    omega
  have hC2G : C (2 : ℂ) * G' ≠ 0 := mul_ne_zero (by simp) hG'0
  -- `H` has degree `2` and the root `1`: `H = (X - 1) γ (X - β)`
  have hH0 : H ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_add] at heq
    have := congrArg natDegree heq
    rw [natDegree_pow, hGdeg, natDegree_C] at this
    omega
  have hHdeg : H.natDegree = 2 := by
    have h1 : G ^ 2 - C L = (C 2 * G') ^ 2 * H := by rw [heq]; ring
    have := congrArg natDegree h1
    rw [natDegree_sub_C, natDegree_pow, hGdeg, natDegree_mul (pow_ne_zero 2 hC2G) hH0, natDegree_pow,
      natDegree_C_mul (two_ne_zero), hG'deg] at this
    omega
  set W := H /ₘ (X - C 1) with hW
  have hHW : (X - C 1) * W = H := mul_divByMonic_eq_iff_isRoot.mpr hH1
  have hW0 : W ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hHW
    exact hH0 hHW.symm
  have hWdeg : W.natDegree = 1 := by
    have := congrArg natDegree hHW
    rw [natDegree_mul (X_sub_C_ne_zero 1) hW0, natDegree_X_sub_C, hHdeg] at this
    omega
  set γ := W.coeff 1 with hγdef
  have hγ : γ ≠ 0 := by
    have : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW0
    rwa [leadingCoeff, hWdeg] at this
  set β := -(W.coeff 0) / γ with hβdef
  have hWform : W = C γ * (X - C β) := by
    have e : γ * β = -(W.coeff 0) := by rw [hβdef]; field_simp
    rw [mul_sub, ← map_mul, e, map_neg, sub_neg_eq_add]
    exact eq_X_add_C_of_natDegree_le_one hWdeg.le
  have hH' : H = (X - C 1) * (C γ * (X - C β)) := by rw [← hWform, hHW]
  -- `L ≠ 0`, by the multiplicity of the root `0` of `G = tQ`
  have hL : L ≠ 0 := by
    intro hL0
    rw [hL0, map_zero, add_zero] at heq
    have hroot : G.IsRoot 0 := hG00
    have hm := derivative_rootMultiplicity_of_root hroot
    have hpos : 0 < G.rootMultiplicity 0 := (rootMultiplicity_pos hG0).mpr hroot
    have rmA : (C (2 : ℂ) * G').rootMultiplicity 0 = G.rootMultiplicity 0 - 1 := by
      rw [rootMultiplicity_mul hC2G, rootMultiplicity_C, zero_add, hG'def, hm]
    have rmH : H.rootMultiplicity 0 ≤ 1 := by
      have hne : (X - C (1 : ℂ)) * (C γ * (X - C β)) ≠ 0 := by rw [← hH']; exact hH0
      rw [hH', rootMultiplicity_mul hne, rootMultiplicity_X_sub_C,
        rootMultiplicity_mul (mul_ne_zero (by simpa using hγ) (X_sub_C_ne_zero β)), rootMultiplicity_C,
        rootMultiplicity_X_sub_C]
      simp only [zero_ne_one, ite_false, zero_add]
      split_ifs <;> omega
    have h1 := congrArg (rootMultiplicity 0) heq
    rw [pow_two, pow_two, rootMultiplicity_mul (mul_ne_zero hG0 hG0),
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hC2G hC2G) hH0), rootMultiplicity_mul (mul_ne_zero hC2G hC2G),
      rmA] at h1
    omega
  -- `P = G / √L`
  obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq L (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hs2
    exact hL hs2.symm
  set P := C s⁻¹ * G with hPdef
  have hPdeg : P.natDegree = b := by rw [hPdef, natDegree_C_mul (inv_ne_zero hs0), hGdeg]
  set γ' := 4 * γ / L with hγ'def
  have hP : P ^ 2 - 1 = C γ' * (X - C 1) * (X - C β) * G' ^ 2 := by
    have e1 : s⁻¹ ^ 2 * L = 1 := by rw [← hs2]; field_simp
    have e2 : γ' = s⁻¹ ^ 2 * 4 * γ := by rw [hγ'def, ← hs2]; field_simp
    rw [hPdef, e2]
    have heq' : G ^ 2 = (C 2 * G') ^ 2 * ((X - C 1) * (C γ * (X - C β))) + C L := by rw [← hH']; exact heq
    have e1C := congrArg C e1
    simp only [map_mul, map_pow, map_one, map_ofNat] at e1C heq' ⊢
    linear_combination (C s⁻¹ ^ 2) * heq' + e1C
  by_cases hβ : β = 1
  · -- then `P² - R² = 1`, impossible for `deg P ≥ 1`
    exfalso
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq γ' (by norm_num : 0 < 2)
    set R := C μ * (X - C 1) * G' with hR
    have h1 : (P - R) * (P + R) = 1 := by
      have : P ^ 2 - 1 = R ^ 2 := by
        rw [hP, hβ, hR, ← hμ, map_pow]
        ring
      linear_combination this
    have d1 := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ h1)
    have d2 := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ h1)
    have e : (C (1 / 2 : ℂ) : ℂ[X]) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    have hPe : P = C (1 / 2 : ℂ) * ((P - R) + (P + R)) := by linear_combination (-P) * e
    have : P.natDegree = 0 := by
      rw [hPe]
      refine Nat.eq_zero_of_le_zero (le_trans (natDegree_C_mul_le _ _) ?_)
      exact le_trans (natDegree_add_le _ _) (by rw [d1, d2]; rfl)
    omega
  · have hcp := chebyshev_path P G' γ' 1 β (by omega) (Ne.symm hβ) (by rw [hG'deg, hPdeg]; omega) hP
    rw [hPdeg] at hcp
    set c := -((1 + β) / (1 - β)) with hcdef
    have h1β : (1 : ℂ) - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
    have hell : ell (1 : ℂ) β = lin c := by
      have e : (2 : ℂ) / (1 - β) = 1 - c := by rw [hcdef]; field_simp; ring
      rw [ell, lin, e, hcdef, map_neg]
      ring
    rw [hell] at hcp
    have hTc : (T ℂ b).eval c = 0 := by
      have hP0 : P.eval 0 = 0 := by simp [hPdef, hG00]
      rcases hcp with h | h <;> rw [h] at hP0 <;> simpa [eval_comp, eval_lin] using hP0
    obtain ⟨j, hj, hcj⟩ := roots_T_complex hTc
    refine ⟨hL, j, hj, ?_⟩
    rw [Fpoly_two]
    have hG : G = C s * P := by
      rw [hPdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hs0, map_one, one_mul]
    have hp : ptwo b j = (T ℂ b).comp (lin c) := by rw [ptwo, hcj]
    change G ^ 2 = _
    rw [hG, hp, ← hs2, map_pow]
    rcases hcp with h | h <;> rw [h] <;> ring

/-- **Paper B, Theorem 3.3, algebraic part.** Class 1, order `k = 2`, width `n`, `b = n + 1`, over `ℂ`:
the solutions are exactly the `b` polynomials `Qtwo n j`, `j < b` (the paper's `ℓ₁ = 2j + 1`); they are distinct; for
each of them and every `H`, `L` with `F = D² H + L`, `H(1) = 0`, one has `L ≠ 0`,
`Φ = F / L = T_b(c + (1 - c)t)²` with `c = cos(π ℓ₁ / 2b)`, and `Y = 16(1 + c) / (b²(1 - c))`; and the values `Y`
of different solutions are different. -/
theorem order_two (n : ℕ) :
    (∀ Q : ℂ[X], IsSolution 2 2 0 n Q ↔ ∃ j < n + 1, Q = Qtwo n j) ∧
    (∀ j j', j < n + 1 → j' < n + 1 → Qtwo n j = Qtwo n j' → j = j') ∧
    (∀ j < n + 1, ∀ (H : ℂ[X]) (L : ℂ), SolvesWith 2 2 0 (Qtwo n j) H L →
      L ≠ 0 ∧ Fpoly 2 2 0 (Qtwo n j) = C L * ((T ℂ (n + 1)).comp (lin (cC (n + 1) j))) ^ 2 ∧
      Yval 2 2 (Qtwo n j) L = 16 * (1 + cC (n + 1) j) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j))) ∧
    (∀ j j', j < n + 1 → j' < n + 1 →
      16 * (1 + cC (n + 1) j) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j)) =
        16 * (1 + cC (n + 1) j') / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j')) → j = j') := by
  refine ⟨?_, fun j j' hj hj' h => Qtwo_injective n hj hj' h, ?_,
    fun j j' hj hj' h => Y_two_injective n hj hj' h⟩
  · intro Q
    constructor
    · rintro ⟨hmon, hdeg, H, L, hs⟩
      obtain ⟨hL, j, hj, hF⟩ := order_two_forward n Q H L hmon hdeg hs
      refine ⟨j, hj, ?_⟩
      rw [Fpoly_two] at hF
      obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, X * Q = C σ * ptwo (n + 1) j := by
        obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq L (by norm_num : 0 < 2)
        rw [← hs2, map_pow] at hF
        have : (X * Q - C s * ptwo (n + 1) j) * (X * Q + C s * ptwo (n + 1) j) = 0 := by
          linear_combination hF
        rcases mul_eq_zero.mp this with h | h
        · exact ⟨s, sub_eq_zero.mp h⟩
        · exact ⟨-s, by rw [map_neg]; linear_combination h⟩
      have hQV : Q = C σ * Vtwo (n + 1) j := by
        apply mul_left_cancel₀ (X_ne_zero : (X : ℂ[X]) ≠ 0)
        rw [hσ, ← X_mul_Vtwo hj]
        ring
      have hσv : σ * (Vtwo (n + 1) j).leadingCoeff = 1 := by
        have := hmon.leadingCoeff
        rwa [hQV, leadingCoeff_mul, leadingCoeff_C] at this
      rw [hQV, Qtwo, eq_inv_of_mul_eq_one_left hσv]
    · rintro ⟨j, hj, rfl⟩
      exact Qtwo_isSolution n j hj
  · intro j hj H L hs
    have hsol := Qtwo_isSolution n j hj
    obtain ⟨hL, j', hj', hF⟩ := order_two_forward n (Qtwo n j) H L hsol.1 hsol.2.1 hs
    -- the `j'` found is `j`
    have hjj : j' = j := by
      -- from `F = L p_{j'}²` and `F = κ_j² p_j²`, the polynomials `p_j`, `p_{j'}` agree up to sign
      have hF2 : Fpoly 2 2 0 (Qtwo n j) = C ((Vtwo (n + 1) j).leadingCoeff⁻¹ ^ 2) * ptwo (n + 1) j ^ 2 := by
        rw [Fpoly_two, Qtwo, ← mul_assoc, mul_comm X, mul_assoc, X_mul_Vtwo hj, map_pow]
        ring
      have hY1 := Y_two n j' hj' (Qtwo n j) L hL hF
      have hκ0 : (Vtwo (n + 1) j).leadingCoeff⁻¹ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (inv_ne_zero (leadingCoeff_ne_zero.mpr (Vtwo_ne_zero hj)))
      have hY2 := Y_two n j hj (Qtwo n j) _ hκ0 hF2
      -- the two levels agree, since both give `F` with the same leading coefficient structure:
      -- compare the values at `t = 1`, where `p_i(1) = 1`
      have hp1 : ∀ i, i < n + 1 → (ptwo (n + 1) i).eval 1 = 1 := by
        intro i _
        rw [ptwo, eval_comp, eval_lin, mul_one, add_sub_cancel, T_eval_one]
      have hLL : L = (Vtwo (n + 1) j).leadingCoeff⁻¹ ^ 2 := by
        have a1 := congrArg (fun q => q.eval 1) hF
        have a2 := congrArg (fun q => q.eval 1) hF2
        simp only [eval_mul, eval_C, eval_pow, hp1 j' hj', hp1 j hj, one_pow, mul_one] at a1 a2
        rw [← a1, ← a2]
      rw [hLL] at hY1
      rw [hY1] at hY2
      exact Y_two_injective n hj' hj hY2
    rw [hjj] at hF
    exact ⟨hL, hF, Y_two n j hj (Qtwo n j) L hL hF⟩

end PaperB

#print axioms PaperB.order_two
#print axioms PaperB.Qtwo_isSolution
#print axioms PaperB.order_two_forward
