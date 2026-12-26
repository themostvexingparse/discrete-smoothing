import PaperB.Order4Degree

/-!
# Paper B, Theorem 4.3 at the level of the sharp constants, and Theorem 5.1(3) for the orbit of `Q_*`

* `C2_double`: `C_{2a,2m,2} = C²_{a,m,1}` for all `a, m ≥ 1` (Paper A's identity, here from the converse step of
  Paper B, Theorem 4.3 for `e = 0` (`class2_of_class1`) joined to Paper A's Theorem 2.1 for both classes);
* `natDegree_minpoly_sq_odd`: if `x` has odd degree over `ℚ`, then `x²` has the same degree;
* `degree_C_class2_one_zero` (Paper B, Theorem 5.1(1), (3), the orbit of `Q_*`): `[ℚ(C²_{2a,2,2}) : ℚ] = a` for odd
  `a`.

Not in Lean: the second orbit of size `a + 2` in Theorem 5.1(3) (the paper's proof uses Eisenstein and Newton
polygon arguments).
-/

open Polynomial
open scoped IntermediateField

namespace PaperB

/-- **`C_{2a,2m,2} = C²_{a,m,1}`.** -/
theorem C2_double (a m : ℕ) (ha : 1 ≤ a) (hm : 1 ≤ m) : C2 (2 * a) (2 * m) = C1 a m ^ 2 := by
  obtain ⟨Q, H, L, hmon, hdeg, hroots, heq, h1, hL, hC⟩ := C1_eq a m ha hm
  have hs : SolvesWith a 2 0 Q H L := by
    refine ⟨?_, fun _ => h1⟩
    simp only [Fpoly, Dpoly, if_pos rfl, mul_zero, pow_zero, mul_one]
    rw [heq]
    norm_num
  obtain ⟨hs2, -⟩ := class2_of_class1 hs
  have heq2 : X ^ (2 * a) * Q ^ 4 = (C ((2 * a : ℕ) : ℝ) * Q + C 4 * X * derivative Q) ^ 2 *
      (C (1 / 4 : ℝ) * H * (Fpoly a 2 0 Q + C L)) + C (L ^ 2) := by
    have h := hs2.1
    simp only [Fpoly, Dpoly, if_pos rfl, mul_zero, pow_zero, mul_one] at h ⊢
    rw [h]
    norm_num
  obtain ⟨-, hin, hlb, hiff⟩ := (DiscreteSmoothing.ruleset_class2_even (2 * a) (by omega) m hm).2 Q _ (L ^ 2)
    hmon hdeg hroots heq2 (hs2.2 rfl)
  have hval : C2 (2 * a) (2 * m) = (2 : ℝ) ^ (2 * a) * Real.sqrt (L ^ 2) / |Q.eval 0| ^ 2 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨_, hin, ((hiff _ hin).mpr rfl).symm⟩, ?_⟩
    rintro c ⟨u, hu, rfl⟩
    exact hlb u hu
  rw [hval, C1_sq hL hC, Real.sqrt_sq hL.le, sq_abs, pow_mul]
  norm_num

/-- If `x` has odd degree over `ℚ`, then `x²` has the same degree. -/
lemma natDegree_minpoly_sq_odd {x : ℂ} (hx : IsIntegral ℚ x) (hodd : Odd (minpoly ℚ x).natDegree) :
    (minpoly ℚ (x ^ 2)).natDegree = (minpoly ℚ x).natDegree := by
  set k := (minpoly ℚ x).natDegree with hk
  set d := (minpoly ℚ (x ^ 2)).natDegree with hd
  have hx2 : IsIntegral ℚ (x ^ 2) := hx.pow 2
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  set y : ℚ⟮x⟯ := ⟨x ^ 2, pow_mem (IntermediateField.mem_adjoin_simple_self ℚ x) 2⟩ with hy
  have hyint : IsIntegral ℚ y := IntermediateField.isIntegral_iff.mpr hx2
  have hdvd : d ∣ k := by
    have h := minpoly.degree_dvd hyint
    rwa [IntermediateField.minpoly_eq y, IntermediateField.adjoin.finrank hx] at h
  have hd0 : 0 < d := minpoly.natDegree_pos hx2
  have hle : k ≤ 2 * d := by
    set p := (minpoly ℚ (x ^ 2)).comp (X ^ 2 : ℚ[X]) with hp
    have hpdeg : p.natDegree = d * 2 := by rw [hp, natDegree_comp, natDegree_X_pow]
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hpdeg
      omega
    have hpx : aeval x p = 0 := by rw [hp, aeval_comp, map_pow, aeval_X, minpoly.aeval]
    have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ x hp0 hpx)
    omega
  obtain ⟨t, ht⟩ := hdvd
  have ht2 : t ≤ 2 := by
    by_contra h
    have : d * 3 ≤ d * t := Nat.mul_le_mul_left d (by omega)
    omega
  interval_cases t
  · rw [mul_zero] at ht
    rw [ht] at hodd
    exact absurd hodd (by decide)
  · rw [ht, mul_one]
  · rw [ht] at hodd
    rw [mul_comm] at hodd
    exact absurd hodd (Nat.not_odd_iff_even.mpr (even_two_mul d))

/-- **Paper B, Theorem 5.1(1), (3), the orbit of `Q_*`**: `[ℚ(C²_{2a,2,2}) : ℚ] = a` for every odd `a`. -/
theorem degree_C_class2_one_zero (a : ℕ) (ha : Odd a) : (minpoly ℚ (C2 (2 * a) 2 ^ 2)).natDegree = a := by
  have h1 := degree_C_one_zero a ha
  rw [← minpoly_real] at h1
  have hint : IsIntegral ℚ ((C1 a 1 ^ 2 : ℝ) : ℂ) := by
    by_contra h
    rw [minpoly.eq_zero h, natDegree_zero] at h1
    rw [← h1] at ha
    exact absurd ha (by decide)
  rw [show (2 : ℕ) = 2 * 1 from rfl, C2_double a 1 ha.pos le_rfl, ← minpoly_real, Complex.ofReal_pow,
    natDegree_minpoly_sq_odd hint (by rw [h1]; exact ha), h1]

end PaperB

#print axioms PaperB.C2_double
#print axioms PaperB.natDegree_minpoly_sq_odd
#print axioms PaperB.degree_C_class2_one_zero
