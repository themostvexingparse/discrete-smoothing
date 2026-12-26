import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Lagrange Interpolation, Sharp Bound, and Uniqueness

For real polynomials `Polynomial ℝ` (Lemmas L2.1–L2.4):
1. `lagrange_interp_zero` (L2.1): `U.eval 0 = ∑ i, U.eval (x i) * w i` for `U.natDegree ≤ n`.
2. `lagrangeWeight_sign` (L2.2): for `0 < x 0 < ... < x n`, `(-1)^i * w i > 0`.
3. `equioscillation_uniqueness` (L2.3): alternating weak inequalities at `n + 1`
   positive nodes force `P = P_*`.
4. `class1_sharp_bound_and_uniqueness` & `class2_sharp_bound_and_uniqueness`.
5. `root_recovery_class1` & `root_recovery_class2` (L2.4).
-/

open scoped BigOperators
open Polynomial

namespace SmoothProof

/-- Lagrange basis polynomial `L_i(t) = ∏_{j ≠ i} (t - x j) / (x i - x j)`. -/
noncomputable def lagrangeBasisPoly {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i, C ((x i - x j)⁻¹) * (X - C (x j))

/-- Lagrange interpolation weight at `0`: `w_i = ∏_{j ≠ i} (-x j) / (x i - x j)`. -/
noncomputable def lagrangeWeight0 {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (-x j) / (x i - x j)

lemma lagrangeBasisPoly_natDegree_le {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (lagrangeBasisPoly x i).natDegree ≤ n := by
  unfold lagrangeBasisPoly
  refine (natDegree_prod_le _ _).trans ?_
  have hle : ∑ j ∈ Finset.univ.erase i, (C (x i - x j)⁻¹ * (X - C (x j))).natDegree ≤
      ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact (natDegree_C_mul_le _ _).trans (by simp)
  refine hle.trans ?_
  simp

lemma lagrangeBasisPoly_eval_self {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (i : Fin (n + 1)) : (lagrangeBasisPoly x i).eval (x i) = 1 := by
  unfold lagrangeBasisPoly
  rw [eval_prod]
  refine Finset.prod_eq_one fun j hj => ?_
  have hne : x i - x j ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hx h).symm
  simp [inv_mul_cancel₀ hne]

lemma lagrangeBasisPoly_eval_other {n : ℕ} (x : Fin (n + 1) → ℝ) {i k : Fin (n + 1)} (hki : k ≠ i) :
    (lagrangeBasisPoly x i).eval (x k) = 0 := by
  unfold lagrangeBasisPoly
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) (by simp)

lemma lagrangeBasisPoly_eval_zero {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (lagrangeBasisPoly x i).eval 0 = lagrangeWeight0 x i := by
  unfold lagrangeBasisPoly lagrangeWeight0
  rw [eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [div_eq_mul_inv, mul_comm]

/-- A real polynomial of degree `≤ n` vanishing at `n + 1` distinct points is identically `0`. -/
lemma poly_eq_zero_of_roots {n : ℕ} {U : ℝ[X]} (hdeg : U.natDegree ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (hroots : ∀ i : Fin (n + 1), U.eval (x i) = 0) : U = 0 := by
  by_contra hU
  have hsub : Finset.image x Finset.univ ⊆ U.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hU, IsRoot]
    exact hroots i
  have hcard1 : (Finset.image x Finset.univ).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
  have hcard2 : U.roots.toFinset.card ≤ U.natDegree :=
    (Multiset.toFinset_card_le U.roots).trans (Polynomial.card_roots' U)
  have hle := Finset.card_le_card hsub
  omega

/-- **Lemma L2.1 (Lagrange interpolation identity at `0`).** -/
theorem lagrange_interp_zero {n : ℕ} {U : ℝ[X]} (hU : U.natDegree ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : Function.Injective x) :
    U.eval 0 = ∑ i : Fin (n + 1), U.eval (x i) * lagrangeWeight0 x i := by
  let L : ℝ[X] := ∑ i : Fin (n + 1), C (U.eval (x i)) * lagrangeBasisPoly x i
  have hLdeg : L.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (lagrangeBasisPoly_natDegree_le x i)
  have hdiff : U - L = 0 := by
    refine poly_eq_zero_of_roots ((natDegree_sub_le_of_le hU hLdeg).trans (by simp)) hx fun k => ?_
    rw [eval_sub, eval_finsetSum]
    have hLk : ∑ i : Fin (n + 1), (C (U.eval (x i)) * lagrangeBasisPoly x i).eval (x k) =
        U.eval (x k) := by
      rw [Finset.sum_eq_single k]
      · rw [eval_mul, eval_C, lagrangeBasisPoly_eval_self hx k, mul_one]
      · intro i _ hik
        rw [eval_mul, eval_C, lagrangeBasisPoly_eval_other x hik.symm, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hLk, sub_self]
  have hUL : U = L := sub_eq_zero.mp hdiff
  conv_lhs => rw [hUL]
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, lagrangeBasisPoly_eval_zero]

/-- **Lemma L2.2 (Sign alternation of Lagrange weights at `0`).**
    If `0 < x 0 < x 1 < ... < x n`, then `(-1)^i * w_i > 0`. -/
theorem lagrangeWeight0_sign {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hpos : ∀ j, 0 < x j) (hmono : StrictMono x) (i : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (i : ℕ) * lagrangeWeight0 x i := by
  unfold lagrangeWeight0
  -- Split univ.erase i into {j | j < i} (card i, each factor < 0) and {j | i < j} (each factor > 0)
  let sLt : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => j < i)
  let sGt : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => i < j)
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; exact lt_asymm h1 h2
  have hunion : sLt ∪ sGt = Finset.univ.erase i := by
    ext j
    simp only [sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_erase, and_true]
    exact ne_iff_lt_or_gt.symm
  have hcard : sLt.card = (i : ℕ) := by
    have hbij : sLt = Finset.image (fun k : Fin (i : ℕ) => (⟨k.1, by omega⟩ : Fin (n + 1))) Finset.univ := by
      ext j
      simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def]
      constructor
      · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact k.2
    rw [hbij, Finset.card_image_of_injective, Finset.card_fin]
    intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
  rw [← hunion, Finset.prod_union hdisj, ← mul_assoc]
  -- First factor: (-1)^i * ∏_{j < i} (-x j)/(x i - x j) = ∏_{j < i} x j / (x i - x j) > 0
  have h1 : 0 < (-1 : ℝ) ^ (i : ℕ) * ∏ j ∈ sLt, (-x j) / (x i - x j) := by
    have heq : (-1 : ℝ) ^ (i : ℕ) * ∏ j ∈ sLt, (-x j) / (x i - x j) =
        ∏ j ∈ sLt, x j / (x i - x j) := by
      rw [← hcard, ← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      ring
    rw [heq]
    refine Finset.prod_pos fun j hj => ?_
    have hji : j < i := (Finset.mem_filter.mp hj).2
    exact div_pos (hpos j) (sub_pos.mpr (hmono hji))
  -- Second factor: ∏_{j > i} (-x j)/(x i - x j) = ∏_{j > i} x j / (x j - x i) > 0
  have h2 : 0 < ∏ j ∈ sGt, (-x j) / (x i - x j) := by
    refine Finset.prod_pos fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hrew : (-x j) / (x i - x j) = x j / (x j - x i) := by
      rw [← neg_sub (x j) (x i), neg_div_neg_eq]
    rw [hrew]
    exact div_pos (hpos j) (sub_pos.mpr (hmono hij))
  exact mul_pos h1 h2

/-- **Lemma L2.3 (Equioscillation uniqueness).** -/
theorem equioscillation_uniqueness {n : ℕ} {P Pstar : ℝ[X]}
    (hP : P.natDegree ≤ n) (hPstar : Pstar.natDegree ≤ n)
    (h0 : P.eval 0 = Pstar.eval 0)
    {x : Fin (n + 1) → ℝ} (hpos : ∀ j, 0 < x j) (hmono : StrictMono x)
    (hsign : ∀ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * (P.eval (x i) - Pstar.eval (x i)) ≤ 0) :
    P = Pstar := by
  let U := P - Pstar
  have hUdeg : U.natDegree ≤ n := (natDegree_sub_le_of_le hP hPstar).trans (by simp)
  have hU0 : U.eval 0 = 0 := by simp [U, h0]
  have hinterp := lagrange_interp_zero hUdeg hmono.injective
  rw [hU0] at hinterp
  have hterm_le : ∀ i : Fin (n + 1), U.eval (x i) * lagrangeWeight0 x i ≤ 0 := by
    intro i
    have hw := lagrangeWeight0_sign hpos hmono i
    have hs : (-1 : ℝ) ^ (i : ℕ) * U.eval (x i) ≤ 0 := by simpa [U] using hsign i
    have hprod := mul_nonpos_of_nonpos_of_nonneg hs (le_of_lt hw)
    have hsq : ((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ)) = 1 := by
      rw [← mul_pow]; norm_num
    have hrew : ((-1 : ℝ) ^ (i : ℕ) * U.eval (x i)) * ((-1 : ℝ) ^ (i : ℕ) * lagrangeWeight0 x i) =
        U.eval (x i) * lagrangeWeight0 x i := by
      calc ((-1 : ℝ) ^ (i : ℕ) * U.eval (x i)) * ((-1 : ℝ) ^ (i : ℕ) * lagrangeWeight0 x i)
          = ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) * (U.eval (x i) * lagrangeWeight0 x i) := by ring
        _ = U.eval (x i) * lagrangeWeight0 x i := by rw [hsq, one_mul]
    rwa [hrew] at hprod
  have hall0 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), U.eval (x i) * lagrangeWeight0 x i = 0 := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ -(U.eval (x i) * lagrangeWeight0 x i) :=
      fun i _ => neg_nonneg.mpr (hterm_le i)
    have hsum0 : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))), -(U.eval (x i) * lagrangeWeight0 x i) = 0 := by
      rw [Finset.sum_neg_distrib, ← hinterp, neg_zero]
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i hi
    linarith
  have hUroots : ∀ i : Fin (n + 1), U.eval (x i) = 0 := by
    intro i
    have hw_ne : lagrangeWeight0 x i ≠ 0 := by
      intro hw0
      have hw := lagrangeWeight0_sign hpos hmono i
      rw [hw0, mul_zero] at hw
      exact lt_irrefl 0 hw
    exact (mul_eq_zero.mp (hall0 i (Finset.mem_univ i))).resolve_right hw_ne
  exact sub_eq_zero.mp (poly_eq_zero_of_roots hUdeg hmono.injective hUroots)

/-- **Class 1 Sharp Bound and Strict Uniqueness.** -/
theorem class1_sharp_bound_and_uniqueness {n : ℕ} {P Pstar : ℝ[X]} {M : ℝ}
    (hP : P.natDegree ≤ n) (hPstar : Pstar.natDegree ≤ n)
    (hP0 : P.eval 0 = 1) (hPstar0 : Pstar.eval 0 = 1)
    {x wt : Fin (n + 1) → ℝ}
    (hpos : ∀ j, 0 < x j) (hmono : StrictMono x) (hwt : ∀ i, 0 < wt i)
    (hequi : ∀ i : Fin (n + 1), wt i * Pstar.eval (x i) = (-1 : ℝ) ^ (i : ℕ) * M)
    (hle : ∀ i : Fin (n + 1), |wt i * P.eval (x i)| ≤ M) :
    P = Pstar := by
  refine equioscillation_uniqueness hP hPstar (hP0.trans hPstar0.symm) hpos hmono fun i => ?_
  have hwt_pos := hwt i
  suffices hmul : wt i * ((-1 : ℝ) ^ (i : ℕ) * (P.eval (x i) - Pstar.eval (x i))) ≤ 0 by
    exact nonpos_of_mul_nonpos_right hmul hwt_pos
  have hsq : ((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ)) = 1 := by
    rw [← mul_pow]; norm_num
  have hrew : wt i * ((-1 : ℝ) ^ (i : ℕ) * (P.eval (x i) - Pstar.eval (x i))) =
      (-1 : ℝ) ^ (i : ℕ) * (wt i * P.eval (x i)) - M := by
    calc wt i * ((-1 : ℝ) ^ (i : ℕ) * (P.eval (x i) - Pstar.eval (x i)))
        = (-1 : ℝ) ^ (i : ℕ) * (wt i * P.eval (x i)) -
            (-1 : ℝ) ^ (i : ℕ) * (wt i * Pstar.eval (x i)) := by ring
      _ = (-1 : ℝ) ^ (i : ℕ) * (wt i * P.eval (x i)) -
            ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) * M := by rw [hequi i]; ring
      _ = (-1 : ℝ) ^ (i : ℕ) * (wt i * P.eval (x i)) - M := by rw [hsq, one_mul]
  rw [hrew]
  have habs := abs_le.mp (hle i)
  rcases neg_one_pow_eq_or ℝ (i : ℕ) with h1 | h1 <;> rw [h1] <;> linarith

/-- **Class 2 Sharp Bound and Strict Uniqueness** (even for non-square competitors `P ≥ 0`). -/
theorem class2_sharp_bound_and_uniqueness {n : ℕ} {P Pstar : ℝ[X]} {M : ℝ}
    (hP : P.natDegree ≤ n) (hPstar : Pstar.natDegree ≤ n)
    (hP0 : P.eval 0 = 1) (hPstar0 : Pstar.eval 0 = 1)
    {x wt : Fin (n + 1) → ℝ}
    (hpos : ∀ j, 0 < x j) (hmono : StrictMono x) (hwt : ∀ i, 0 < wt i)
    (hpeaks : ∀ i : Fin (n + 1), (i : ℕ) % 2 = 0 → wt i * Pstar.eval (x i) = M)
    (hzeros : ∀ i : Fin (n + 1), (i : ℕ) % 2 ≠ 0 → Pstar.eval (x i) = 0)
    (hnonneg : ∀ i : Fin (n + 1), (i : ℕ) % 2 ≠ 0 → 0 ≤ P.eval (x i))
    (hle : ∀ i : Fin (n + 1), (i : ℕ) % 2 = 0 → wt i * P.eval (x i) ≤ M) :
    P = Pstar := by
  refine equioscillation_uniqueness hP hPstar (hP0.trans hPstar0.symm) hpos hmono fun i => ?_
  by_cases hev : (i : ℕ) % 2 = 0
  · have hpow : (-1 : ℝ) ^ (i : ℕ) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
    rw [hpow, one_mul]
    suffices hmul : wt i * (P.eval (x i) - Pstar.eval (x i)) ≤ 0 by
      exact nonpos_of_mul_nonpos_right hmul (hwt i)
    rw [mul_sub, hpeaks i hev]
    linarith [hle i hev]
  · have hpow : (-1 : ℝ) ^ (i : ℕ) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    rw [hpow, hzeros i hev]
    linarith [hnonneg i hev]

/-- **Lemma L2.4 (Root recovery of monic `Q` from `P_*`, both classes).** -/
theorem root_recovery_monic {m e h2 : ℕ} (hh : h2 = 1 ∨ h2 = 2) {Q1 Q2 : ℝ[X]}
    (h1 : Q1.Monic) (h2m : Q2.Monic) (hd1 : Q1.natDegree = m) (hd2 : Q2.natDegree = m)
    (h01 : Q1.eval 0 ≠ 0) (h02 : Q2.eval 0 ≠ 0)
    (heq : (1 - X) ^ e * (C (Q1.eval 0)⁻¹ * Q1) ^ h2 =
           (1 - X) ^ e * (C (Q2.eval 0)⁻¹ * Q2) ^ h2) :
    Q1 = Q2 := by
  have h1mX_ne : (1 - X : ℝ[X]) ^ e ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp at this
  have hpow_eq : (C (Q1.eval 0)⁻¹ * Q1) ^ h2 = (C (Q2.eval 0)⁻¹ * Q2) ^ h2 :=
    mul_left_cancel₀ h1mX_ne heq
  have hnorm_eq : C (Q1.eval 0)⁻¹ * Q1 = C (Q2.eval 0)⁻¹ * Q2 := by
    rcases hh with rfl | rfl
    · simpa using hpow_eq
    · have hfac : (C (Q1.eval 0)⁻¹ * Q1 - C (Q2.eval 0)⁻¹ * Q2) *
          (C (Q1.eval 0)⁻¹ * Q1 + C (Q2.eval 0)⁻¹ * Q2) = 0 := by
        calc (C (Q1.eval 0)⁻¹ * Q1 - C (Q2.eval 0)⁻¹ * Q2) *
              (C (Q1.eval 0)⁻¹ * Q1 + C (Q2.eval 0)⁻¹ * Q2)
            = (C (Q1.eval 0)⁻¹ * Q1) ^ 2 - (C (Q2.eval 0)⁻¹ * Q2) ^ 2 := by ring
          _ = 0 := by rw [hpow_eq, sub_self]
      rcases mul_eq_zero.mp hfac with hminus | hplus
      · exact sub_eq_zero.mp hminus
      · exfalso
        have := congrArg (eval 0) hplus
        simp [inv_mul_cancel₀ h01, inv_mul_cancel₀ h02] at this
  have hcoeff := congrArg (fun p => p.coeff m) hnorm_eq
  simp only [coeff_C_mul] at hcoeff
  have hm1 : Q1.coeff m = 1 := by rw [← hd1]; exact h1.leadingCoeff
  have hm2 : Q2.coeff m = 1 := by rw [← hd2]; exact h2m.leadingCoeff
  rw [hm1, hm2, mul_one, mul_one] at hcoeff
  have hinv_ne : C (Q1.eval 0)⁻¹ ≠ (0 : ℝ[X]) := by
    simp [inv_ne_zero h01]
  rw [← hcoeff] at hnorm_eq
  exact mul_left_cancel₀ hinv_ne hnorm_eq

end SmoothProof
