import PaperB.Order4Degree
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Paper B, Theorem 5.1(1), (2), for `h = 4` and `k = 1`: the degree of `C²_{1,2,2}`

Paper B, Theorem 5.1(2) for `h = 4`, `k = 1` (Class 2, width `n = 2`, `m = 1`): the three solutions form one Galois
orbit, and by part (1) `[ℚ(C²_{1,2,2}) : ℚ] = 3`. Here, joined to Paper A's Theorem 2.1 for Class 2 (from
`DiscreteSmoothing.ruleset_class2_even`):

* `C2_one_two`: `C²_{1,2,2} = 1024 r / 3125`, where `r ∈ (0, 1)` is the root of `Q` and
  `256 r³ - 565 r² + 450 r - 125 = 0` (this is `(t - 5)⁻² (256 t⁵ - 3125 (1 - t)⁴)`, equation (5.1) in `c = r`);
* `cubic_irreducible`: this cubic is irreducible over `ℚ` (no rational root; the paper uses Eisenstein at `5` in
  another coordinate);
* `degree_C_one_four`: `[ℚ(C²_{1,2,2}) : ℚ] = 3`.

The relation `Y = 1024 r / 3125` (from `Y = 4 w⁴` and `w⁴ (1 - w) = 4⁴/5⁵`, `w = 1 - 1/r`) makes part (1) unnecessary
in this case. Not in Lean: the other odd `k` for `h = 4` (the paper's proof uses a Newton polygon).
-/

open Polynomial
open scoped IntermediateField

namespace PaperB

/-- The cubic `u³ - 18u² + 113u - 256` has no rational root. -/
lemma cubic_no_rat_root (u : ℚ) : u ^ 3 - 18 * u ^ 2 + 113 * u - 256 ≠ 0 := by
  intro hu
  have hmon : (X ^ 3 - C 18 * X ^ 2 + C 113 * X - C 256 : ℤ[X]).Monic := by monicity!
  have hroot : aeval u (X ^ 3 - C 18 * X ^ 2 + C 113 * X - C 256 : ℤ[X]) = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
    push_cast
    linear_combination hu
  obtain ⟨n, rfl, -⟩ := exists_integer_of_is_root_of_monic hmon hroot
  have hn : n ^ 3 - 18 * n ^ 2 + 113 * n - 256 = 0 := by
    have : ((n ^ 3 - 18 * n ^ 2 + 113 * n - 256 : ℤ) : ℚ) = 0 := by
      push_cast
      simpa using hu
    exact_mod_cast this
  have key : n * (n - 9) ^ 2 + 32 * (n - 8) = 0 := by linear_combination hn
  rcases le_or_gt n 0 with h | h
  · nlinarith [sq_nonneg (n - 9)]
  rcases le_or_gt 8 n with h' | h'
  · have h0 : 0 ≤ n * (n - 9) ^ 2 := mul_nonneg h.le (sq_nonneg _)
    have h8 : n = 8 := by linarith
    subst h8
    norm_num at key
  · interval_cases n <;> norm_num at key

/-- The cubic `256 t³ - 565 t² + 450 t - 125` over `ℚ`. -/
noncomputable def cubic : ℚ[X] := C 256 * X ^ 3 - C 565 * X ^ 2 + C 450 * X - C 125

lemma natDegree_cubic : cubic.natDegree = 3 := by
  unfold cubic
  compute_degree!

lemma cubic_irreducible : Irreducible cubic := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_cubic]; decide)
  intro x hx
  simp only [cubic, IsRoot, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  apply cubic_no_rat_root (5 / x)
  have e : (5 / x) ^ 3 - 18 * (5 / x) ^ 2 + 113 * (5 / x) - 256 =
      -(256 * x ^ 3 - 565 * x ^ 2 + 450 * x - 125) / x ^ 3 := by
    field_simp
    ring
  rw [e, hx, neg_zero, zero_div]

/-- **`C²_{1,2,2} = 1024 r / 3125`** with `r` the root of the extremal `Q` and a root of the cubic. -/
lemma C2_one_two : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 256 * r ^ 3 - 565 * r ^ 2 + 450 * r - 125 = 0 ∧
    C2 1 2 ^ 2 = 1024 * r / 3125 := by
  obtain ⟨⟨Q, ⟨hmon, hdeg, hroots, H, L, heq, h1⟩, -⟩, hall⟩ :=
    DiscreteSmoothing.ruleset_class2_even 1 le_rfl 1 le_rfl
  obtain ⟨hpos, hin, hlb, hiff⟩ := hall Q H L hmon hdeg hroots heq h1
  have hval : C2 1 2 = (2 : ℝ) ^ 1 * Real.sqrt L / |Q.eval 0| ^ 2 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨_, hin, ((hiff _ hin).mpr rfl).symm⟩, ?_⟩
    rintro c ⟨u, hu, rfl⟩
    exact hlb u hu
  obtain ⟨r, -, hr, hQ⟩ := hroots
  rw [Fin.prod_univ_one] at hQ
  obtain ⟨hr0, hr1⟩ := hr 0
  rw [hQ] at heq hval
  have hL : L = (1 - r 0) ^ 4 := by
    have := congrArg (eval 1) heq
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_add, h1, mul_zero, zero_add, one_mul, one_pow, pow_one] at this
    exact this.symm
  have hx : (r 0 / 5) * (r 0 / 5 - r 0) ^ 4 = L := by
    have := congrArg (eval (r 0 / 5)) heq
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_add, derivative_sub, derivative_X,
      derivative_C, sub_zero, eval_one, mul_one, Nat.cast_one, one_mul, pow_one] at this
    have hD : r 0 / 5 - r 0 + 4 * (r 0 / 5) = 0 := by ring
    rw [hD] at this
    simpa using this
  have h5 : 256 * r 0 ^ 5 = 3125 * (1 - r 0) ^ 4 := by
    rw [hL] at hx
    linear_combination 3125 * hx
  refine ⟨r 0, hr0, hr1, ?_, ?_⟩
  · have hfac : (r 0 - 5) ^ 2 * (256 * r 0 ^ 3 - 565 * r 0 ^ 2 + 450 * r 0 - 125) = 0 := by
      linear_combination h5
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (by linarith))
  · have e : C2 1 2 ^ 2 = 4 * (1 - r 0) ^ 4 / r 0 ^ 4 := by
      rw [hval, div_pow, mul_pow, Real.sq_sqrt hpos.le, eval_sub, eval_X, eval_C, zero_sub, abs_neg,
        abs_of_pos hr0, hL]
      ring
    rw [e, div_eq_div_iff (pow_ne_zero 4 hr0.ne') (by norm_num)]
    linear_combination -4 * h5

/-- **Paper B, Theorem 5.1(1), (2), for `h = 4`, `k = 1`**: `[ℚ(C²_{1,2,2}) : ℚ] = 3`. -/
theorem degree_C_one_four : (minpoly ℚ (C2 1 2 ^ 2)).natDegree = 3 := by
  obtain ⟨r, -, -, hr, hC⟩ := C2_one_two
  have hrc : aeval (r : ℂ) cubic = 0 := by
    have : ((256 * r ^ 3 - 565 * r ^ 2 + 450 * r - 125 : ℝ) : ℂ) = 0 := by rw [hr, Complex.ofReal_zero]
    simp only [cubic, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
    push_cast at this ⊢
    linear_combination this
  have hmin : (minpoly ℚ (r : ℂ)).natDegree = 3 := by
    rw [← minpoly.eq_of_irreducible cubic_irreducible hrc, natDegree_mul_C, natDegree_cubic]
    exact inv_ne_zero (leadingCoeff_ne_zero.mpr cubic_irreducible.ne_zero)
  have hint : IsIntegral ℚ (r : ℂ) := by
    by_contra h
    rw [minpoly.eq_zero h, natDegree_zero] at hmin
    exact absurd hmin (by norm_num)
  rw [← minpoly_real, hC, ← hmin]
  apply natDegree_minpoly_eq_of_mem hint
  · have : ((1024 * r / 3125 : ℝ) : ℂ) = algebraMap ℚ ℂ (1024 / 3125) * (r : ℂ) := by
      rw [map_div₀, map_ofNat, map_ofNat]
      push_cast
      ring
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self ℚ _)
  · have : (r : ℂ) = algebraMap ℚ ℂ (3125 / 1024) * ((1024 * r / 3125 : ℝ) : ℂ) := by
      rw [map_div₀, map_ofNat, map_ofNat]
      push_cast
      ring
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self ℚ _)

end PaperB

#print axioms PaperB.cubic_irreducible
#print axioms PaperB.C2_one_two
#print axioms PaperB.degree_C_one_four
