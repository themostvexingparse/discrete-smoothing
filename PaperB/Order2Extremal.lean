import PaperB.Order2
import PaperB.A2Level

/-!
# Paper B, Theorem 3.3 (Order two): which solution is the extremal one

Paper B, Theorem 3.3 says that the extremal solution `Q_*` is the one with `ℓ₁ = 2n + 1`. By Paper A, Theorem 2.1,
`Q_*` is the unique solution whose `m` roots are distinct real numbers in `(0, 1)` (in Lean: Paper A's
`DiscreteSmoothing.ruleset`, over `ℝ`). Here we prove, over `ℂ`, for Class 1 at order `k = 2` (`h = 2`, `e = 0`,
`m = n`, `b = n + 1`):

* `roots_Qtwo`: the roots of `Qtwo n j` are the numbers `(c_i - c_j) / (1 - c_j)`, `i < b`, `i ≠ j`, with
  `c_i = cos((2i + 1)π / 2b)`;
* `order_two_extremal`: all roots of `Qtwo n j` are real and lie in `(0, 1)` if and only if `j = n`, that is
  `ℓ₁ = 2j + 1 = 2n + 1`; and `Qtwo n n` is separable, so its `n` roots are distinct.

Together with `order_two_classification` (every solution is some `Qtwo n j`) this identifies `Q_*` among the
solutions. Not in Lean: the passage from this statement over `ℂ` to Paper A's statement over `ℝ` (a monic complex
polynomial whose roots are all real has real coefficients); it is not done because Paper A's Lean files and these
files are separate libraries.
-/

open Polynomial
open Polynomial.Chebyshev (T)

namespace PaperB

/-- The numbers `c_i` decrease with `i`. -/
lemma cR_lt_of_lt {b i i' : ℕ} (hii' : i < i') (hi' : i' < b) : cR b i' < cR b i := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h0 : 0 ≤ (2 * (i : ℝ) + 1) * Real.pi / (2 * b) := by positivity
  have hπ : (2 * (i' : ℝ) + 1) * Real.pi / (2 * b) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 * (i' : ℝ) + 1) ≤ 2 * b := by
      have : (i' : ℝ) + 1 ≤ b := by exact_mod_cast hi'
      linarith
    nlinarith [Real.pi_pos]
  have hlt : (2 * (i : ℝ) + 1) * Real.pi / (2 * b) < (2 * (i' : ℝ) + 1) * Real.pi / (2 * b) := by
    apply div_lt_div_of_pos_right _ (by positivity)
    have : (i : ℝ) < i' := by exact_mod_cast hii'
    nlinarith [Real.pi_pos]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 hπ hlt

/-- `T_b(c_i) = 0`. -/
lemma T_eval_cC {b i : ℕ} (hi : i < b) : (T ℂ b).eval (cC b i) = 0 := by
  have := ptwo_eval_zero hi
  rwa [ptwo, eval_comp, eval_lin, mul_zero, add_zero] at this

lemma Vtwo_eval_zero_ne {b j : ℕ} (hj : j < b) : (Vtwo b j).eval 0 ≠ 0 := by
  have hV0 : (Vtwo b j).eval 0 = (ptwo b j).coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, ← X_mul_Vtwo hj, coeff_X_mul]
  rw [hV0]
  intro h
  have hsq := coeff_one_ptwo_sq hj
  rw [h] at hsq
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hc1 : (1 : ℂ) - cC b j ≠ 0 := sub_ne_zero.mpr (Ne.symm (cC_ne_one hj))
  have hc2 : (1 : ℂ) + cC b j ≠ 0 := by
    intro h'
    exact cC_ne_neg_one hj (by linear_combination h')
  have : (b : ℂ) ^ 2 * (1 - cC b j) / (1 + cC b j) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hb0) hc1) hc2
  exact this (by rw [← hsq]; ring)

lemma Qtwo_eval (n j : ℕ) (z : ℂ) :
    (Qtwo n j).eval z = (Vtwo (n + 1) j).leadingCoeff⁻¹ * (Vtwo (n + 1) j).eval z := by
  rw [Qtwo, eval_mul, eval_C]

lemma Qtwo_eval_eq_zero_iff {n j : ℕ} (hj : j < n + 1) (z : ℂ) :
    (Qtwo n j).eval z = 0 ↔ (Vtwo (n + 1) j).eval z = 0 := by
  have hlc : (Vtwo (n + 1) j).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (Vtwo_ne_zero hj)
  rw [Qtwo_eval, mul_eq_zero, or_iff_right (inv_ne_zero hlc)]

/-- **The roots of the solution with `ℓ₁ = 2j + 1`**: `z` is a root of `Qtwo n j` if and only if
`z = (c_i - c_j) / (1 - c_j)` for some `i < b`, `i ≠ j`. -/
theorem roots_Qtwo {n j : ℕ} (hj : j < n + 1) (z : ℂ) :
    (Qtwo n j).eval z = 0 ↔
      ∃ i < n + 1, i ≠ j ∧ z = (cC (n + 1) i - cC (n + 1) j) / (1 - cC (n + 1) j) := by
  set b := n + 1 with hb
  set c := cC b j with hc
  have hc1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm (cC_ne_one hj))
  rw [Qtwo_eval_eq_zero_iff hj]
  constructor
  · intro hz
    have hp : (ptwo b j).eval z = 0 := by
      rw [← X_mul_Vtwo hj, eval_mul, hz, mul_zero]
    rw [ptwo, eval_comp, eval_lin] at hp
    obtain ⟨i, hi, hci⟩ := roots_T_complex hp
    have hzi : z = (cC b i - c) / (1 - c) := by
      rw [eq_div_iff hc1, ← hci]
      ring
    refine ⟨i, hi, ?_, hzi⟩
    rintro rfl
    rw [hzi, ← hc, sub_self, zero_div] at hz
    exact Vtwo_eval_zero_ne hj hz
  · rintro ⟨i, hi, hij, hzi⟩
    have hp : (ptwo b j).eval z = 0 := by
      rw [ptwo, eval_comp, eval_lin, hzi]
      have : c + (1 - c) * ((cC b i - c) / (1 - c)) = cC b i := by
        field_simp
        ring
      rw [this]
      exact T_eval_cC hi
    have hz0 : z ≠ 0 := by
      rw [hzi]
      refine div_ne_zero ?_ hc1
      intro h
      exact hij (cC_injective hi hj (sub_eq_zero.mp h))
    rw [← X_mul_Vtwo hj, eval_mul, eval_X] at hp
    exact (mul_eq_zero.mp hp).resolve_left hz0

/-- **The extremal solution at order two** (Paper B, Theorem 3.3, with Paper A, Theorem 2.1): the roots of the
solution `Qtwo n j` are all real and in `(0, 1)` if and only if `j = n`, that is `ℓ₁ = 2n + 1`; this solution is
separable, so it has `n` distinct roots. -/
theorem order_two_extremal (n j : ℕ) (hj : j < n + 1) :
    ((∀ z : ℂ, (Qtwo n j).eval z = 0 → ∃ r : ℝ, z = r ∧ 0 < r ∧ r < 1) ↔ j = n) ∧
      (Qtwo n n).Separable := by
  set b := n + 1 with hb
  have hreal : ∀ i, (cC b i - cC b j) / (1 - cC b j) =
      (((cR b i - cR b j) / (1 - cR b j) : ℝ) : ℂ) := by
    intro i
    rw [cC, cC]
    push_cast
    rfl
  refine ⟨⟨fun hall => ?_, ?_⟩, ?_⟩
  · -- if `j < n`, the root with `i = n` is negative
    by_contra hjn
    have hjn' : j < n := by omega
    obtain ⟨r, hr, hr0, -⟩ := hall _ ((roots_Qtwo hj _).mpr ⟨n, by omega, Ne.symm hjn, rfl⟩)
    rw [hreal] at hr
    have hr' := Complex.ofReal_injective hr
    have hlt := cR_lt_of_lt hjn' (show n < b by omega)
    have hden : 0 < 1 - cR b j := by linarith [(cR_bounds hj).2]
    have : (cR b n - cR b j) / (1 - cR b j) < 0 := div_neg_of_neg_of_pos (by linarith) hden
    linarith
  · rintro rfl z hz
    obtain ⟨i, hi, hij, rfl⟩ := (roots_Qtwo hj z).mp hz
    refine ⟨(cR b i - cR b j) / (1 - cR b j), hreal i, ?_, ?_⟩
    · have hlt := cR_lt_of_lt (show i < j by omega) hj
      have hden : 0 < 1 - cR b j := by linarith [(cR_bounds hj).2]
      exact div_pos (by linarith) hden
    · have hden : 0 < 1 - cR b j := by linarith [(cR_bounds hj).2]
      rw [div_lt_one hden]
      linarith [(cR_bounds hi).2]
  · obtain ⟨hmon, hdeg, H, L, hs⟩ := Qtwo_isSolution n n (by omega)
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      rw [Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg]
      exact separable_one
    · exact (a2 (k := 2) (h := 2) (e := 0) (m := n) (by norm_num) (by norm_num) (by norm_num) hpos hmon hdeg hs).2.2.2.1

end PaperB

#print axioms PaperB.roots_Qtwo
#print axioms PaperB.order_two_extremal
