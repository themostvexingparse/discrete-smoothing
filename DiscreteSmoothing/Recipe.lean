import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import DiscreteSmoothing.Chebyshev
import DiscreteSmoothing.Fourier
import DiscreteSmoothing.Interpolation
import DiscreteSmoothing.Minimax

/-!
# Algebraic Squared-Division Recipe, Unified Optimality, and Class 1 Recurrence

Lemmas L3.1–L3.4 and L5.1–L5.3:
1. Exact Euclidean division `F = D^2 * H + R`, `R' = D * S`, `deg S ≤ d - 2`,
   `S = 0 ↔ R = C (R.eval 0)`, and double-root divisibility `D^2 ∣ F - C L`.
2. Equivalence `recipe_iff_equal_peaks` for any monic `Q` with `m` distinct roots in `(0, 1)`.
3. Sharp lower bound, strict uniqueness, and existence for ALL `k ≥ 1`, `n ≥ 0`, both classes
   (Theorem C).
4. Fixed-dimension `(k - 1)`-unknown recurrence equivalence for Class 1, `k ≥ 1`, `n ≥ 1`
   (Corollary D).
-/

open scoped BigOperators
open Polynomial Real Set

namespace SmoothProof

/-! ## 1. Squared-Division Algebra (Lemmas L3.1, L3.2, L3.3) -/

/-- Euclidean quotient `H_Q = F_Q / D_Q^2`. -/
noncomputable def Hpoly (k e h : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  Fpoly k e h Q / (Dpoly k e h Q) ^ 2

/-- Euclidean remainder `R_Q = F_Q % D_Q^2`. -/
noncomputable def Rpoly (k e h : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  Fpoly k e h Q % (Dpoly k e h Q) ^ 2

/-- `S_Q = R_Q' / D_Q`. -/
noncomputable def Spoly (k e h : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  derivative (Rpoly k e h Q) / Dpoly k e h Q

lemma Dpoly_ne_zero {k e h m : ℕ} (hk : 1 ≤ k) (he : e = 0 ∨ e = 1)
    {Q : ℝ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = m) :
    Dpoly k e h Q ≠ 0 := by
  have hlc := (Dpoly_natDegree_leadingCoeff (k := k) (e := e) (h := h) hk he hmon hdeg).2
  intro h0
  rw [h0, leadingCoeff_zero] at hlc
  have hpos : (0 : ℝ) < ((k + h * m + 2 * e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith

/-- **Lemma L3.1:** Exact divisibility `R' = D * S` with `S = W - (2 D' H + D H')`. -/
theorem deriv_Rpoly_factor {k e h m : ℕ} (hk : 1 ≤ k) (he : e = 0 ∨ e = 1) (hh : 1 ≤ h)
    {Q : ℝ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = m) :
    let D := Dpoly k e h Q
    let H := Hpoly k e h Q
    let R := Rpoly k e h Q
    let S := Spoly k e h Q
    let W := Wpoly k e h Q
    D ^ 2 * H + R = Fpoly k e h Q ∧
    S = W - (2 * derivative D * H + D * derivative H) ∧
    derivative R = D * S := by
  intro D H R S W
  have hD_ne : D ≠ 0 := Dpoly_ne_zero hk he hmon hdeg
  have hdiv : D ^ 2 * H + R = Fpoly k e h Q := EuclideanDomain.div_add_mod (Fpoly k e h Q) (D ^ 2)
  have hF' := derivative_Fpoly hk he hh Q
  have hd : derivative (D ^ 2 * H + R) = W * D := by rw [hdiv, hF']
  rw [derivative_add, derivative_mul, derivative_pow] at hd
  have hR' : derivative R = D * (W - (2 * derivative D * H + D * derivative H)) := by
    have hD2 : D ^ 2 = D * D := sq D
    have h21 : (2 : ℕ) - 1 = 1 := rfl
    rw [hD2, h21, pow_one] at hd
    have hC2 : (C ((2 : ℕ) : ℝ) : ℝ[X]) = 2 := by rw [Nat.cast_ofNat, map_ofNat]
    rw [hC2] at hd
    have hsub : derivative R = W * D - (2 * D * derivative D * H + D * D * derivative H) :=
      eq_sub_of_add_eq' hd
    rw [hsub]; ring
  have hS : S = W - (2 * derivative D * H + D * derivative H) := by
    show derivative R / D = _
    rw [hR', mul_div_cancel_left₀ _ hD_ne]
  exact ⟨hdiv, hS, hS ▸ hR'⟩

/-- **Lemma L3.2a:** `Spoly = 0 ↔ ∀ r, r + 2 ≤ m + e → (Spoly).coeff r = 0` when `m ≥ 1`. -/
theorem Spoly_eq_zero_iff_coeffs {k e h m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (he : e = 0 ∨ e = 1) (hh : 1 ≤ h)
    {Q : ℝ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = m) :
    Spoly k e h Q = 0 ↔ ∀ r : ℕ, r + 2 ≤ m + e → (Spoly k e h Q).coeff r = 0 := by
  constructor
  · intro h0 r _; rw [h0, coeff_zero]
  · intro hcoeffs
    by_contra hSne
    have hDdeg := (Dpoly_natDegree_leadingCoeff (k := k) (e := e) (h := h) hk he hmon hdeg).1
    have hD_ne : Dpoly k e h Q ≠ 0 := Dpoly_ne_zero hk he hmon hdeg
    have hRS := (deriv_Rpoly_factor hk he hh hmon hdeg).2.2
    -- R = F % D^2 has degree < 2 * (m + e)
    have hD2_ne : (Dpoly k e h Q) ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
    have hD2_deg : ((Dpoly k e h Q) ^ 2).natDegree = 2 * (m + e) := by
      rw [natDegree_pow, hDdeg]
    have hR_lt : (Rpoly k e h Q).degree < ((Dpoly k e h Q) ^ 2).degree :=
      Polynomial.degree_mod_lt (Fpoly k e h Q) hD2_ne
    have hR'_lt : (derivative (Rpoly k e h Q)).natDegree + 1 < 2 * (m + e) ∨
        derivative (Rpoly k e h Q) = 0 := by
      by_cases hR0 : Rpoly k e h Q = 0
      · right; rw [hR0, derivative_zero]
      · by_cases hR'0 : derivative (Rpoly k e h Q) = 0
        · exact Or.inr hR'0
        · left
          have hRdeg_lt : (Rpoly k e h Q).natDegree < 2 * (m + e) := by
            rw [← hD2_deg]
            rw [degree_eq_natDegree hR0, degree_eq_natDegree hD2_ne] at hR_lt
            exact WithBot.coe_lt_coe.mp hR_lt
          have hRpos : 1 ≤ (Rpoly k e h Q).natDegree := by
            by_contra h0; push Not at h0
            have hRc : Rpoly k e h Q = C ((Rpoly k e h Q).coeff 0) :=
              eq_C_of_natDegree_eq_zero (by omega)
            rw [hRc, derivative_C] at hR'0; exact hR'0 rfl
          have hlt_der : (derivative (Rpoly k e h Q)).natDegree < (Rpoly k e h Q).natDegree :=
            Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hRpos)
          omega
    rcases hR'_lt with hlt | h0
    · have hDS_deg : (Dpoly k e h Q * Spoly k e h Q).natDegree =
          (m + e) + (Spoly k e h Q).natDegree := by
        rw [natDegree_mul hD_ne hSne, hDdeg]
      rw [hRS, hDS_deg] at hlt
      -- So (Spoly).natDegree + 2 ≤ m + e, contradicting hcoeffs on leadingCoeff!
      have hlead0 : (Spoly k e h Q).coeff (Spoly k e h Q).natDegree = 0 :=
        hcoeffs (Spoly k e h Q).natDegree (by omega)
      exact hSne (leadingCoeff_eq_zero.mp hlead0)
    · rw [h0] at hRS
      rcases mul_eq_zero.mp hRS.symm with hD0 | hS0
      · exact hD_ne hD0
      · exact hSne hS0

/-- **Lemma L3.2b:** `Spoly = 0 ↔ Rpoly = C ((Rpoly).eval 0)`. -/
theorem Spoly_eq_zero_iff_Rpoly_const {k e h m : ℕ} (hk : 1 ≤ k)
    (he : e = 0 ∨ e = 1) (hh : 1 ≤ h)
    {Q : ℝ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = m) :
    Spoly k e h Q = 0 ↔ Rpoly k e h Q = C ((Rpoly k e h Q).eval 0) := by
  have hD_ne : Dpoly k e h Q ≠ 0 := Dpoly_ne_zero hk he hmon hdeg
  have hRS := (deriv_Rpoly_factor hk he hh hmon hdeg).2.2
  constructor
  · intro hS0
    have hR'0 : derivative (Rpoly k e h Q) = 0 := by rw [hRS, hS0, mul_zero]
    have hdeg0 : (Rpoly k e h Q).natDegree = 0 :=
      Polynomial.derivative_eq_zero.mp hR'0
    have hC := eq_C_of_natDegree_eq_zero hdeg0
    have hev : (Rpoly k e h Q).eval 0 = (Rpoly k e h Q).coeff 0 := (coeff_zero_eq_eval_zero _).symm
    rw [← hev] at hC
    exact hC
  · intro hRC
    have hR'0 : derivative (Rpoly k e h Q) = 0 := by rw [hRC, derivative_C]
    rw [hR'0] at hRS
    exact (mul_eq_zero.mp hRS.symm).resolve_left hD_ne

/-- Single double root: `P(a) = 0 ∧ P'(a) = 0 → (X - C a)^2 ∣ P`. -/
lemma double_root_dvd {P : ℝ[X]} {a : ℝ}
    (h0 : P.eval a = 0) (h1 : (derivative P).eval a = 0) :
    (X - C a) ^ 2 ∣ P := by
  obtain ⟨Q1, hQ1⟩ := dvd_iff_isRoot.mpr h0
  have hd : (derivative P).eval a = Q1.eval a := by
    rw [hQ1, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    simp
  have hQ10 : Q1.eval a = 0 := by linarith
  obtain ⟨Q2, hQ2⟩ := dvd_iff_isRoot.mpr hQ10
  refine ⟨Q2, ?_⟩
  rw [hQ1, hQ2]; ring

/-- **Lemma L3.3 (Multiple double-root divisibility):**
    If `p : Fin d → ℝ` is injective and `P(p j) = 0` and `P'(p j) = 0` for all `j`,
    then `(∏ j, (X - C (p j)))^2 ∣ P`. -/
theorem double_roots_prod_dvd : ∀ (d : ℕ) (P : ℝ[X]) (p : Fin d → ℝ),
    Function.Injective p →
    (∀ j : Fin d, P.eval (p j) = 0) →
    (∀ j : Fin d, (derivative P).eval (p j) = 0) →
    (∏ j : Fin d, (X - C (p j))) ^ 2 ∣ P := by
  intro d
  induction d with
  | zero => intro P _ _ _ _; simp
  | succ m ih =>
    intro P p hp h0 h1
    let a := p (Fin.last m)
    obtain ⟨Q1, hQ1⟩ := double_root_dvd (h0 (Fin.last m)) (h1 (Fin.last m))
    let p' : Fin m → ℝ := fun j => p j.castSucc
    have hp' : Function.Injective p' := fun i j h =>
      Fin.castSucc_injective m (hp h)
    have hcancel : ∀ j : Fin m, Q1.eval (p' j) = 0 ∧ (derivative Q1).eval (p' j) = 0 := by
      intro j
      have hne : p' j - a ≠ 0 := sub_ne_zero.mpr fun heq =>
        Fin.castSucc_ne_last j (hp heq)
      have hne2 : (p' j - a) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have hQ10 : Q1.eval (p' j) = 0 := by
        have hP0 := h0 j.castSucc
        rw [hQ1, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hP0
        exact (mul_eq_zero.mp hP0).resolve_left hne2
      refine ⟨hQ10, ?_⟩
      have hP1 := h1 j.castSucc
      rw [hQ1, derivative_mul, eval_add, eval_mul, hQ10, mul_zero, zero_add,
          eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hP1
      exact (mul_eq_zero.mp hP1).resolve_left hne2
    obtain ⟨Q2, hQ2⟩ := ih Q1 p' hp' (fun j => (hcancel j).1) (fun j => (hcancel j).2)
    refine ⟨Q2, ?_⟩
    rw [Fin.prod_univ_castSucc, hQ1, hQ2]
    ring

/-- **Equivalence between algebraic recipe (`SolvesRecipe`) and equal peaks**
    for any monic `Q = ∏ (X - C (y i))` with `m ≥ 1` strictly increasing roots in `(0, 1)`. -/
theorem recipe_iff_equal_peaks {k e h m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (he : e = 0 ∨ e = 1) (hh : h = 2 ∨ h = 4)
    {y : Fin m → ℝ} (_hy_mono : StrictMono y) (_hy_Ioo : ∀ i : Fin m, 0 < y i ∧ y i < 1)
    {p : Fin (m + e) → ℝ} (_hp_mono : StrictMono p) (hp_Ioo : ∀ j, 0 < p j ∧ p j < 1)
    (hD_fac : Dpoly k e h (∏ i : Fin m, (X - C (y i))) =
      C ((k + h * m + 2 * e : ℕ) : ℝ) * ∏ j : Fin (m + e), (X - C (p j))) :
    let Q := ∏ i : Fin m, (X - C (y i))
    ((∀ r : ℕ, r + 2 ≤ m + e → (Spoly k e h Q).coeff r = 0) ∧
     (e = 0 → (Hpoly k e h Q).eval 1 = 0)) ↔
    ∃ L : ℝ,
      Rpoly k e h Q = C L ∧
      (∀ j : Fin (m + e), (Fpoly k e h Q).eval (p j) = L) ∧
      (e = 0 → (Fpoly k e h Q).eval 1 = L) := by
  intro Q
  have hQmon : Q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hQdeg : Q.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]; simp
  have hh1 : 1 ≤ h := by omega
  have hD_ne : Dpoly k e h Q ≠ 0 := Dpoly_ne_zero hk he hQmon hQdeg
  have hD2_ne : (Dpoly k e h Q) ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
  have hDdeg := (Dpoly_natDegree_leadingCoeff (k := k) (e := e) (h := h) hk he hQmon hQdeg).1
  have hN_ne : ((k + h * m + 2 * e : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDp0 : ∀ j : Fin (m + e), (Dpoly k e h Q).eval (p j) = 0 := by
    intro j
    rw [hD_fac, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
  have hD1_ne : (Dpoly k e h Q).eval 1 ≠ 0 := by
    rw [hD_fac, eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hN_ne (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    simp only [eval_sub, eval_X, eval_C]
    linarith [(hp_Ioo j).2]
  have hdiv := (deriv_Rpoly_factor hk he hh1 hQmon hQdeg).1
  constructor
  · rintro ⟨hScoeff, hH1⟩
    have hS0 : Spoly k e h Q = 0 := (Spoly_eq_zero_iff_coeffs hk hm he hh1 hQmon hQdeg).mpr hScoeff
    have hRC : Rpoly k e h Q = C ((Rpoly k e h Q).eval 0) :=
      (Spoly_eq_zero_iff_Rpoly_const hk he hh1 hQmon hQdeg).mp hS0
    refine ⟨(Rpoly k e h Q).eval 0, hRC, fun j => ?_, fun he0 => ?_⟩
    · have hev := congrArg (eval (p j)) hdiv
      rw [hRC] at hev
      simp [hDp0 j] at hev
      exact hev.symm
    · have hev := congrArg (eval 1) hdiv
      rw [hRC] at hev
      simp [hH1 he0] at hev
      exact hev.symm
  · rintro ⟨L, hRL, hFp, hF1⟩
    have hRC : Rpoly k e h Q = C ((Rpoly k e h Q).eval 0) := by
      rw [hRL, eval_C]
    have hS0 : Spoly k e h Q = 0 :=
      (Spoly_eq_zero_iff_Rpoly_const hk he hh1 hQmon hQdeg).mpr hRC
    refine ⟨(Spoly_eq_zero_iff_coeffs hk hm he hh1 hQmon hQdeg).mp hS0, fun he0 => ?_⟩
    have hev := congrArg (eval 1) hdiv
    rw [hRL] at hev
    simp only [eval_add, eval_mul, eval_pow, eval_C] at hev
    rw [hF1 he0] at hev
    have h0 : ((Dpoly k e h Q).eval 1) ^ 2 * (Hpoly k e h Q).eval 1 = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hD1_ne)

/-- From equal peaks on a monic `Q` with `m` distinct roots in `(0, 1)`, deduce `Rpoly = C L`. -/
theorem Rpoly_eq_C_of_equal_peaks {k e h m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (he : e = 0 ∨ e = 1) (hh : 1 ≤ h)
    {y : Fin m → ℝ} {p : Fin (m + e) → ℝ} (hp_mono : StrictMono p)
    (hD_fac : Dpoly k e h (∏ i : Fin m, (X - C (y i))) =
      C ((k + h * m + 2 * e : ℕ) : ℝ) * ∏ j : Fin (m + e), (X - C (p j)))
    {L : ℝ} (hFp : ∀ j : Fin (m + e), (Fpoly k e h (∏ i : Fin m, (X - C (y i)))).eval (p j) = L) :
    Rpoly k e h (∏ i : Fin m, (X - C (y i))) = C L := by
  let Q : ℝ[X] := ∏ i : Fin m, (X - C (y i))
  have hQmon : Q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hQdeg : Q.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]; simp
  have hDdeg := (Dpoly_natDegree_leadingCoeff (k := k) (e := e) (h := h) hk he hQmon hQdeg).1
  have hN_ne : ((k + h * m + 2 * e : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDp0 : ∀ j : Fin (m + e), (Dpoly k e h Q).eval (p j) = 0 := by
    intro j
    rw [hD_fac, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
  have hF' := derivative_Fpoly hk he hh Q
  have hdvd_prod : (∏ j : Fin (m + e), (X - C (p j))) ^ 2 ∣ Fpoly k e h Q - C L := by
    refine double_roots_prod_dvd (m + e) (Fpoly k e h Q - C L) p hp_mono.injective ?_ ?_
    · intro j; simp only [eval_sub, eval_C]; rw [hFp j, sub_self]
    · intro j; rw [derivative_sub, derivative_C, sub_zero, hF', eval_mul, hDp0 j, mul_zero]
  obtain ⟨H0, hH0⟩ := hdvd_prod
  -- Scale H0 by (1/N^2) so F = D^2 * H1 + C L
  let N : ℝ := ((k + h * m + 2 * e : ℕ) : ℝ)
  let H1 : ℝ[X] := C (N⁻¹ ^ 2) * H0
  have hF_eq : Fpoly k e h Q = (Dpoly k e h Q) ^ 2 * H1 + C L := by
    have hD2 : (Dpoly k e h Q) ^ 2 * H1 = (∏ j : Fin (m + e), (X - C (p j))) ^ 2 * H0 := by
      rw [hD_fac, mul_pow]
      have hCN : (C N) ^ 2 * C (N⁻¹ ^ 2) = (1 : ℝ[X]) := by
        rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hN_ne, one_pow, map_one]
      calc (C N) ^ 2 * (∏ j : Fin (m + e), (X - C (p j))) ^ 2 * (C (N⁻¹ ^ 2) * H0)
          = ((C N) ^ 2 * C (N⁻¹ ^ 2)) * ((∏ j : Fin (m + e), (X - C (p j))) ^ 2 * H0) := by ring
        _ = (∏ j : Fin (m + e), (X - C (p j))) ^ 2 * H0 := by rw [hCN, one_mul]
    rw [hD2, ← hH0, sub_add_cancel]
  -- Deduce Rpoly = C L from degree bound on Rpoly and C L
  have hD_ne : Dpoly k e h Q ≠ 0 := Dpoly_ne_zero hk he hQmon hQdeg
  have hD2_ne : (Dpoly k e h Q) ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
  have hD2_deg : ((Dpoly k e h Q) ^ 2).degree = ((2 * (m + e) : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hD2_ne, natDegree_pow, hDdeg]
  have hCL_lt : (C L).degree < ((Dpoly k e h Q) ^ 2).degree := by
    rw [hD2_deg]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (show (0 : ℕ) < 2 * (m + e) by omega))
  have hR_lt : (Rpoly k e h Q).degree < ((Dpoly k e h Q) ^ 2).degree :=
    Polynomial.degree_mod_lt (Fpoly k e h Q) hD2_ne
  have hdiv : (Dpoly k e h Q) ^ 2 * Hpoly k e h Q + Rpoly k e h Q = Fpoly k e h Q :=
    EuclideanDomain.div_add_mod (Fpoly k e h Q) ((Dpoly k e h Q) ^ 2)
  have hdiff : (Dpoly k e h Q) ^ 2 * (Hpoly k e h Q - H1) = C L - Rpoly k e h Q := by
    rw [mul_sub]; linear_combination hdiv + hF_eq
  have hH_eq : Hpoly k e h Q - H1 = 0 := by
    by_contra hne
    have hdeg_lhs : ((Dpoly k e h Q) ^ 2).degree ≤ ((Dpoly k e h Q) ^ 2 * (Hpoly k e h Q - H1)).degree := by
      rw [degree_mul]
      have hnn : (0 : WithBot ℕ) ≤ (Hpoly k e h Q - H1).degree :=
        Polynomial.zero_le_degree_iff.mpr hne
      calc ((Dpoly k e h Q) ^ 2).degree = ((Dpoly k e h Q) ^ 2).degree + 0 := (add_zero _).symm
        _ ≤ ((Dpoly k e h Q) ^ 2).degree + (Hpoly k e h Q - H1).degree := by gcongr
    have hdeg_rhs : (C L - Rpoly k e h Q).degree < ((Dpoly k e h Q) ^ 2).degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt hCL_lt hR_lt)
    rw [hdiff] at hdeg_lhs
    exact not_lt_of_ge hdeg_lhs hdeg_rhs
  rw [hH_eq, mul_zero] at hdiff
  exact (sub_eq_zero.mp hdiff.symm).symm

/-! ## 2. Sharp Bound & Strict Uniqueness for Both Classes (Theorem C Core) -/

/-- For Class 1 (`e = 0, h = 2`, `n ≥ 1`): any `Q` with `n` distinct roots in `(0, 1)`
    solving the recipe gives the sharp lower bound and strict uniqueness. -/
theorem class1_optimality_of_recipe {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {Q : ℝ[X]} {y : Fin n → ℝ} (hy_mono : StrictMono y) (hy_Ioo : ∀ i, 0 < y i ∧ y i < 1)
    (hQ_fac : Q = ∏ i : Fin n, (X - C (y i)))
    (hScoeff : ∀ r : ℕ, r + 2 ≤ n → (Spoly k 0 2 Q).coeff r = 0)
    (hH1 : (Hpoly k 0 2 Q).eval 1 = 0) :
    let L := (Rpoly k 0 2 Q).eval 0
    let Cval := (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0|
    let Pstar := C (Q.eval 0)⁻¹ * Q
    0 < L ∧ Q.eval 0 ≠ 0 ∧
    Pstar.natDegree ≤ n ∧ Pstar.eval 0 = 1 ∧
    (∀ u : ℤ → ℝ, (∀ r : ℤ, n < r.natAbs → u r = 0) → (∀ r : ℤ, u (-r) = u r) →
      (∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), u r = 1) →
      Cval ≤ smoothingRatio' k n u ∧
      (smoothingRatio' k n u = Cval ↔ u = kernelFromPolyAux n Pstar)) := by
  intro L Cval Pstar
  obtain ⟨p, hp_mono, hp_Ioo, _, _, hD_fac,
          hx_mono, hx_Ioc, _, hx_e0, hFxi_pos, hQ_sign, hcover, _, _, _⟩ :=
    rolle_peak_structure (k := k) (e := 0) (h := 2) hk hn (Or.inl rfl) (Or.inl rfl) hy_mono hy_Ioo
  rw [← hQ_fac] at hD_fac hFxi_pos hQ_sign hcover
  have hQmon : Q.Monic := by
    rw [hQ_fac]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hQdeg : Q.natDegree = n := by
    rw [hQ_fac, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]; simp
  have hQ0_ne : Q.eval 0 ≠ 0 := by
    rw [hQ_fac, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [(hy_Ioo i).1.ne']
  -- Equal peaks at L
  have hrec := (recipe_iff_equal_peaks (k := k) (e := 0) (h := 2) hk hn (Or.inl rfl) (Or.inl rfl)
    hy_mono hy_Ioo hp_mono hp_Ioo (hQ_fac ▸ hD_fac)).mp ⟨by simpa [hQ_fac] using hScoeff, fun _ => by simpa [hQ_fac] using hH1⟩
  obtain ⟨L', hRL', hFp', hF1'⟩ := hrec
  rw [← hQ_fac] at hRL' hFp' hF1'
  have hLL' : L = L' := by dsimp [L]; rw [hRL', eval_C]
  rw [← hLL'] at hRL' hFp' hF1'
  let x : Fin (n + 1) → ℝ := fun i => if hi : i.1 < n + 0 then p ⟨i.1, hi⟩ else 1
  have hFx_eq : ∀ i : Fin (n + 1), (Fpoly k 0 2 Q).eval (x i) = L := by
    intro i
    by_cases hi : i.1 < n + 0
    · simp only [x, hi, ↓reduceDIte]; exact hFp' ⟨i.1, hi⟩
    · simp only [x, hi, ↓reduceDIte]; exact hF1' rfl
  have hL_pos : 0 < L := by
    have := hFxi_pos ⟨0, Nat.zero_lt_succ n⟩
    rwa [hFx_eq ⟨0, Nat.zero_lt_succ n⟩] at this
  have hPstar_deg : Pstar.natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans (le_of_eq hQdeg)
  have hPstar_0 : Pstar.eval 0 = 1 := by
    simp [Pstar, inv_mul_cancel₀ hQ0_ne]
  have hCval_nn : 0 ≤ Cval := by dsimp [Cval]; positivity
  -- Compute smoothingRatio' of ustar := kernelFromPolyAux n Pstar = Cval
  have hF_Pstar : ∀ t : ℝ, (4 : ℝ) ^ k * t ^ k * (Pstar.eval t) ^ 2 =
      ((4 : ℝ) ^ k / (Q.eval 0) ^ 2) * (Fpoly k 0 2 Q).eval t := by
    intro t
    simp only [Pstar, Fpoly, eval_mul, eval_C, eval_pow, eval_X, mul_zero, pow_zero, mul_one]
    field_simp [hQ0_ne]
  have hCval_sq : Cval ^ 2 = ((4 : ℝ) ^ k / (Q.eval 0) ^ 2) * L := by
    dsimp [Cval]
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hL_pos), sq_abs, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num; ring
  have hustar_ratio : smoothingRatio' k n (kernelFromPolyAux n Pstar) = Cval := by
    have hpoly_eq : polyOfKernel n (kernelFromPolyAux n Pstar) = Pstar :=
      polyOfKernel_kernelFromPolyAux n Pstar hPstar_deg
    refine le_antisymm ?_ ?_
    · refine (smoothingRatio_le_iff k hk n _ (kernelFromPolyAux_symm n Pstar) hCval_nn).mpr fun t ht => ?_
      rw [hpoly_eq, hF_Pstar t, hCval_sq]
      obtain ⟨i, hi⟩ := hcover t ht
      rw [hFx_eq i] at hi
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    · have hpt := poly_val_le_smoothingRatio k hk n (kernelFromPolyAux n Pstar)
        (kernelFromPolyAux_symm n Pstar) (x ⟨0, Nat.zero_lt_succ n⟩)
        ⟨le_of_lt (hx_Ioc _).1, (hx_Ioc _).2⟩
      rw [hpoly_eq, hF_Pstar, hFx_eq, ← hCval_sq, Real.sqrt_sq hCval_nn] at hpt
      exact hpt
  -- Now prove Cval ≤ smoothingRatio' k n u and equality iff u = kernelFromPolyAux n Pstar
  refine ⟨hL_pos, hQ0_ne, hPstar_deg, hPstar_0, fun u hsupp hsymm hsum1 => ?_⟩
  -- Key implication: smoothingRatio' k n u ≤ Cval → u = kernelFromPolyAux n Pstar
  have hle_imp_eq : smoothingRatio' k n u ≤ Cval → u = kernelFromPolyAux n Pstar := by
    intro hle
    let P := polyOfKernel n u
    have hPdeg : P.natDegree ≤ n := polyOfKernel_natDegree_le n u
    have hP0 : P.eval 0 = 1 := by
      rw [← sum_symm_eq_polyOfKernel_eval_zero n u hsymm, hsum1]
    have hbound := (smoothingRatio_le_iff k hk n u hsymm hCval_nn).mp hle
    let wt : Fin (n + 1) → ℝ := fun i => Real.sqrt ((4 : ℝ) ^ k * (x i) ^ k)
    have hwt_pos : ∀ i : Fin (n + 1), 0 < wt i := fun i =>
      Real.sqrt_pos.mpr (mul_pos (by positivity) (pow_pos (hx_Ioc i).1 k))
    have hequi : ∀ i : Fin (n + 1), wt i * Pstar.eval (x i) = (-1 : ℝ) ^ (i : ℕ) * Cval := by
      intro i
      have hsign : 0 < (-1 : ℝ) ^ (i : ℕ) * Pstar.eval (x i) := by
        have hs := hQ_sign i
        simpa [Pstar, x, div_eq_inv_mul] using hs
      have hsq : (wt i * Pstar.eval (x i)) ^ 2 = Cval ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by have := (hx_Ioc i).1; positivity), hF_Pstar, hFx_eq, hCval_sq]
      have habs : |wt i * Pstar.eval (x i)| = Cval := by
        rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq hCval_nn]
      have hprod_pos : 0 < (-1 : ℝ) ^ (i : ℕ) * (wt i * Pstar.eval (x i)) := by
        have : (-1 : ℝ) ^ (i : ℕ) * (wt i * Pstar.eval (x i)) =
            wt i * ((-1 : ℝ) ^ (i : ℕ) * Pstar.eval (x i)) := by ring
        rw [this]; exact mul_pos (hwt_pos i) hsign
      rcases neg_one_pow_eq_or ℝ (i : ℕ) with h1 | h1
      · rw [h1, one_mul] at hprod_pos ⊢
        rwa [abs_of_pos hprod_pos] at habs
      · rw [h1] at hprod_pos ⊢
        have hneg : wt i * Pstar.eval (x i) < 0 := by linarith
        rw [abs_of_neg hneg] at habs
        linarith
    have hP_le : ∀ i : Fin (n + 1), |wt i * P.eval (x i)| ≤ Cval := by
      intro i
      have hb := hbound (x i) ⟨le_of_lt (hx_Ioc i).1, (hx_Ioc i).2⟩
      have hsq : (wt i * P.eval (x i)) ^ 2 ≤ Cval ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by have := (hx_Ioc i).1; positivity)]
        exact hb
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hCval_nn]
      exact Real.sqrt_le_sqrt hsq
    have hPPstar : P = Pstar :=
      class1_sharp_bound_and_uniqueness hPdeg hPstar_deg hP0 hPstar_0
        (fun i => (hx_Ioc i).1) hx_mono hwt_pos hequi hP_le
    rw [← kernelFromPolyAux_polyOfKernel n u hsupp hsymm]
    change kernelFromPolyAux n P = kernelFromPolyAux n Pstar
    rw [hPPstar]
  constructor
  · by_contra hlt; push Not at hlt
    have heq := hle_imp_eq (le_of_lt hlt)
    rw [heq, hustar_ratio] at hlt
    exact lt_irrefl _ hlt
  · constructor
    · intro heq; exact hle_imp_eq (le_of_eq heq)
    · intro heq; rw [heq, hustar_ratio]

/-- For Class 2 (`h = 4`, `n ≥ 2`, `m = n / 2 ≥ 1`, `e = n % 2`):
    any `Q` with `m` distinct roots in `(0, 1)` solving the recipe gives the sharp bound
    and strict uniqueness among all `P` with `P ≥ 0` on `[0, 1]`. -/
theorem class2_optimality_of_recipe {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    {Q : ℝ[X]} {y : Fin (n / 2) → ℝ} (hy_mono : StrictMono y) (hy_Ioo : ∀ i, 0 < y i ∧ y i < 1)
    (hQ_fac : Q = ∏ i : Fin (n / 2), (X - C (y i)))
    (hScoeff : ∀ r : ℕ, r + 2 ≤ n / 2 + n % 2 → (Spoly k (n % 2) 4 Q).coeff r = 0)
    (hH1 : n % 2 = 0 → (Hpoly k (n % 2) 4 Q).eval 1 = 0) :
    let m := n / 2
    let e := n % 2
    let L := (Rpoly k e 4 Q).eval 0
    let Cval := (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| ^ 2
    let Pstar := (1 - X) ^ e * (C (Q.eval 0)⁻¹ * Q) ^ 2
    0 < L ∧ Q.eval 0 ≠ 0 ∧
    Pstar.natDegree ≤ n ∧ Pstar.eval 0 = 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Pstar.eval t) ∧
    (∀ u : ℤ → ℝ, (∀ r : ℤ, n < r.natAbs → u r = 0) → (∀ r : ℤ, u (-r) = u r) →
      (∑ r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), u r = 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (polyOfKernel n u).eval t) →
      Cval ≤ smoothingRatio' k n u ∧
      (smoothingRatio' k n u = Cval ↔ u = kernelFromPolyAux n Pstar)) := by
  intro m e L Cval Pstar
  have hm : 1 ≤ m := by omega
  have he : e = 0 ∨ e = 1 := Nat.mod_two_eq_zero_or_one n
  have hn_eq : 2 * m + e = n := by omega
  obtain ⟨p, hp_mono, hp_Ioo, _, _, hD_fac,
          hx_mono, hx_Ioc, hxy, hx_e0, hFxi_pos, _, hcover, _, _, _⟩ :=
    rolle_peak_structure (k := k) (e := e) (h := 4) hk hm he (Or.inr rfl) hy_mono hy_Ioo
  rw [← hQ_fac] at hD_fac hFxi_pos hcover
  have hQmon : Q.Monic := by
    rw [hQ_fac]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hQdeg : Q.natDegree = m := by
    rw [hQ_fac, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]; simp [m]
  have hQ0_ne : Q.eval 0 ≠ 0 := by
    rw [hQ_fac, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [(hy_Ioo i).1.ne']
  have hrec := (recipe_iff_equal_peaks (k := k) (e := e) (h := 4) hk hm he (Or.inr rfl)
    hy_mono hy_Ioo hp_mono hp_Ioo (hQ_fac ▸ hD_fac)).mp
    ⟨by simpa [hQ_fac] using hScoeff, fun he0 => by simpa [hQ_fac] using hH1 he0⟩
  obtain ⟨L', hRL', hFp', hF1'⟩ := hrec
  rw [← hQ_fac] at hRL' hFp' hF1'
  have hLL' : L = L' := by dsimp [L]; rw [hRL', eval_C]
  rw [← hLL'] at hRL' hFp' hF1'
  let x : Fin (m + 1) → ℝ := fun i => if hi : i.1 < m + e then p ⟨i.1, hi⟩ else 1
  have hFx_eq : ∀ i : Fin (m + 1), (Fpoly k e 4 Q).eval (x i) = L := by
    intro i
    by_cases hi : i.1 < m + e
    · simp only [x, hi, ↓reduceDIte]; exact hFp' ⟨i.1, hi⟩
    · have he0 : e = 0 := by have := i.2; omega
      simp only [x, hi, ↓reduceDIte]; exact hF1' he0
  have hL_pos : 0 < L := by
    have := hFxi_pos ⟨0, Nat.zero_lt_succ m⟩
    rwa [hFx_eq ⟨0, Nat.zero_lt_succ m⟩] at this
  have hPstar_deg : Pstar.natDegree ≤ n := by
    dsimp [Pstar]
    refine (natDegree_mul_le).trans ?_
    have h1 : ((1 - X : ℝ[X]) ^ e).natDegree ≤ e := by
      refine (natDegree_pow_le).trans ?_
      have h1mX : (1 - X : ℝ[X]).natDegree ≤ 1 := by
        have h : (1 - X : ℝ[X]) = -(X - C 1) := by simp
        rw [h, natDegree_neg, natDegree_X_sub_C]
      calc e * (1 - X : ℝ[X]).natDegree ≤ e * 1 := Nat.mul_le_mul_left e h1mX
        _ = e := mul_one e
    have h2 : ((C (Q.eval 0)⁻¹ * Q) ^ 2).natDegree ≤ 2 * m := by
      refine (natDegree_pow_le).trans ?_
      have hdeg1 : (C (Q.eval 0)⁻¹ * Q).natDegree ≤ m :=
        (natDegree_C_mul_le _ _).trans (le_of_eq hQdeg)
      exact Nat.mul_le_mul_left 2 hdeg1
    omega
  have hPstar_0 : Pstar.eval 0 = 1 := by
    simp [Pstar, inv_mul_cancel₀ hQ0_ne]
  have hPstar_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Pstar.eval t := by
    intro t ht
    simp only [Pstar, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C]
    have h1 : 0 ≤ (1 - t) ^ e := pow_nonneg (by linarith [ht.2]) e
    exact mul_nonneg h1 (sq_nonneg _)
  have hCval_nn : 0 ≤ Cval := by dsimp [Cval]; positivity
  -- Exact identity: 4^k t^k Pstar(t)^2 = (4^k / Q(0)^4) * Fpoly k e 4 Q (t)
  have hF_Pstar : ∀ t : ℝ, (4 : ℝ) ^ k * t ^ k * (Pstar.eval t) ^ 2 =
      ((4 : ℝ) ^ k / (Q.eval 0) ^ 4) * (Fpoly k e 4 Q).eval t := by
    intro t
    simp only [Pstar, Fpoly, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    have h1m : ((1 - t) ^ e) ^ 2 = (t - 1) ^ (2 * e) := by
      rw [← pow_mul, mul_comm e 2, pow_mul, pow_mul]; congr 1; ring
    rw [mul_pow, h1m]
    field_simp [hQ0_ne]
  have hCval_sq : Cval ^ 2 = ((4 : ℝ) ^ k / (Q.eval 0) ^ 4) * L := by
    dsimp [Cval]
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hL_pos), ← pow_mul (|Q.eval 0|),
        show 2 * 2 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul (2 : ℝ), mul_comm k 2, pow_mul]
    norm_num; ring
  have hustar_ratio : smoothingRatio' k n (kernelFromPolyAux n Pstar) = Cval := by
    have hpoly_eq : polyOfKernel n (kernelFromPolyAux n Pstar) = Pstar :=
      polyOfKernel_kernelFromPolyAux n Pstar hPstar_deg
    refine le_antisymm ?_ ?_
    · refine (smoothingRatio_le_iff k hk n _ (kernelFromPolyAux_symm n Pstar) hCval_nn).mpr fun t ht => ?_
      rw [hpoly_eq, hF_Pstar t, hCval_sq]
      obtain ⟨i, hi⟩ := hcover t ht
      rw [hFx_eq i] at hi
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    · have hpt := poly_val_le_smoothingRatio k hk n (kernelFromPolyAux n Pstar)
        (kernelFromPolyAux_symm n Pstar) (x ⟨0, Nat.zero_lt_succ m⟩)
        ⟨le_of_lt (hx_Ioc _).1, (hx_Ioc _).2⟩
      rw [hpoly_eq, hF_Pstar, hFx_eq, ← hCval_sq, Real.sqrt_sq hCval_nn] at hpt
      exact hpt
  -- Construct the n + 1 = 2m + e + 1 interlaced nodes z : Fin (n + 1) → ℝ:
  -- z (2j) = x j (for 0 ≤ j ≤ m); z (2j + 1) = y j (for 0 ≤ j < m); and z (2m + 1) = 1 (when e = 1)!
  let z : Fin (n + 1) → ℝ := fun i =>
    if hi : i.1 % 2 = 0 then x ⟨i.1 / 2, by have := i.2; omega⟩
    else if hlt : i.1 / 2 < m then y ⟨i.1 / 2, hlt⟩
    else 1
  have hz_pos : ∀ i : Fin (n + 1), 0 < z i := by
    intro i; simp only [z]
    split_ifs
    · exact (hx_Ioc _).1
    · exact (hy_Ioo _).1
    · exact zero_lt_one
  have hz_le1 : ∀ i : Fin (n + 1), z i ≤ 1 := by
    intro i; simp only [z]
    split_ifs
    · exact (hx_Ioc _).2
    · exact le_of_lt (hy_Ioo _).2
    · exact le_rfl
  have hz_step : ∀ (i : Fin (n + 1)) (hi : i.1 + 1 < n + 1), z i < z ⟨i.1 + 1, hi⟩ := by
    intro i hi
    simp only [z]
    by_cases hev : i.1 % 2 = 0
    · have hodd : ¬ ((i.1 + 1) % 2 = 0) := by omega
      simp only [hev, hodd, ↓reduceDIte]
      have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
      split_ifs with hlt
      · have hlt' : i.1 / 2 < m := by omega
        have h := (hxy ⟨i.1 / 2, hlt'⟩).1
        convert h using 2 <;> exact Fin.ext (by simp [hdiv])
      · -- Here i.1 / 2 = m (so e = 1 since i.1 + 1 < 2m + e + 1 = n + 1)
        have he1 : e = 1 := by omega
        have him : i.1 / 2 < m + e := by omega
        simp only [x, him, ↓reduceDIte]
        exact (hp_Ioo _).2
    · have hev' : (i.1 + 1) % 2 = 0 := by omega
      have hlt : i.1 / 2 < m := by omega
      simp only [hev, hlt, hev', ↓reduceDIte]
      have h := (hxy ⟨i.1 / 2, hlt⟩).2
      convert h using 2; exact Fin.ext (by simp; omega)
  have hz_mono : StrictMono z := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + d + 1 := ⟨b.1 - a.1 - 1, by simp only [Fin.lt_def] at hab; omega⟩
    induction d generalizing b with
    | zero =>
      have hb_eq : b = ⟨a.1 + 1, by have := b.2; omega⟩ := Fin.ext (by omega)
      rw [hb_eq]; exact hz_step a (by have := b.2; omega)
    | succ d' ih =>
      let b' : Fin (n + 1) := ⟨a.1 + d' + 1, by have := b.2; omega⟩
      have h1 : z a < z b' := ih (b := b') (by change a.1 < b'.1; dsimp [b']; omega) rfl
      have h2 : z b' < z b := by
        have hb'_lt : b'.1 + 1 < n + 1 := by dsimp [b']; have := b.2; omega
        have hb_eq : b = ⟨b'.1 + 1, hb'_lt⟩ := Fin.ext (by change b.1 = b'.1 + 1; dsimp [b']; omega)
        rw [hb_eq]; exact hz_step b' hb'_lt
      exact lt_trans h1 h2
  -- Prove optimality & strict uniqueness using class2_sharp_bound_and_uniqueness!
  refine ⟨hL_pos, hQ0_ne, hPstar_deg, hPstar_0, hPstar_nn, fun u hsupp hsymm hsum1 hPnn => ?_⟩
  have hle_imp_eq : smoothingRatio' k n u ≤ Cval → u = kernelFromPolyAux n Pstar := by
    intro hle
    let P := polyOfKernel n u
    have hPdeg : P.natDegree ≤ n := polyOfKernel_natDegree_le n u
    have hP0 : P.eval 0 = 1 := by rw [← sum_symm_eq_polyOfKernel_eval_zero n u hsymm, hsum1]
    have hbound := (smoothingRatio_le_iff k hk n u hsymm hCval_nn).mp hle
    let wt : Fin (n + 1) → ℝ := fun i => Real.sqrt ((4 : ℝ) ^ k * (z i) ^ k)
    have hwt_pos : ∀ i : Fin (n + 1), 0 < wt i := fun i =>
      Real.sqrt_pos.mpr (mul_pos (by positivity) (pow_pos (hz_pos i) k))
    have hpeaks : ∀ i : Fin (n + 1), (i : ℕ) % 2 = 0 → wt i * Pstar.eval (z i) = Cval := by
      intro i hev
      have hzi : z i = x ⟨i.1 / 2, by have := i.2; omega⟩ := by simp [z, hev]
      have hnn : 0 ≤ wt i * Pstar.eval (z i) :=
        mul_nonneg (le_of_lt (hwt_pos i)) (hPstar_nn (z i) ⟨le_of_lt (hz_pos i), hz_le1 i⟩)
      have hsq : (wt i * Pstar.eval (z i)) ^ 2 = Cval ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by have := hz_pos i; positivity), hF_Pstar, hzi, hFx_eq, hCval_sq]
      rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq hCval_nn]
    have hzeros : ∀ i : Fin (n + 1), (i : ℕ) % 2 ≠ 0 → Pstar.eval (z i) = 0 := by
      intro i hodd
      simp only [z, hodd, ↓reduceDIte]
      split_ifs with hlt
      · have hQy : Q.eval (y ⟨i.1 / 2, hlt⟩) = 0 := by
          rw [hQ_fac, eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ (⟨i.1 / 2, hlt⟩ : Fin m)) (by simp)
        simp [Pstar, hQy]
      · have he1 : e = 1 := by have := i.2; omega
        simp [Pstar, he1]
    have hP_le : ∀ i : Fin (n + 1), (i : ℕ) % 2 = 0 → wt i * P.eval (z i) ≤ Cval := by
      intro i _
      have hnn : 0 ≤ wt i * P.eval (z i) :=
        mul_nonneg (le_of_lt (hwt_pos i)) (hPnn (z i) ⟨le_of_lt (hz_pos i), hz_le1 i⟩)
      have hb := hbound (z i) ⟨le_of_lt (hz_pos i), hz_le1 i⟩
      have hsq : (wt i * P.eval (z i)) ^ 2 ≤ Cval ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by have := hz_pos i; positivity)]
        exact hb
      rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq hCval_nn]
      exact Real.sqrt_le_sqrt hsq
    have hPPstar : P = Pstar :=
      class2_sharp_bound_and_uniqueness hPdeg hPstar_deg hP0 hPstar_0
        hz_pos hz_mono hwt_pos hpeaks hzeros
        (fun i _ => hPnn (z i) ⟨le_of_lt (hz_pos i), hz_le1 i⟩) hP_le
    rw [← kernelFromPolyAux_polyOfKernel n u hsupp hsymm]
    change kernelFromPolyAux n P = kernelFromPolyAux n Pstar
    rw [hPPstar]
  constructor
  · by_contra hlt; push Not at hlt
    have heq := hle_imp_eq (le_of_lt hlt)
    rw [heq, hustar_ratio] at hlt
    exact lt_irrefl _ hlt
  · constructor
    · intro heq; exact hle_imp_eq (le_of_eq heq)
    · intro heq; rw [heq, hustar_ratio]

/-- Special case `n = 0` (both classes): `Q = 1`, `P_* = 1`, `C = 2^k`. -/
theorem case_n0_optimality {k : ℕ} (hk : 1 ≤ k) :
    ∀ u : ℤ → ℝ, (∀ r : ℤ, 0 < r.natAbs → u r = 0) → (∀ r : ℤ, u (-r) = u r) →
      (∑ r ∈ Finset.Icc (-(0 : ℤ)) (0 : ℤ), u r = 1) →
      u = kernelFromPolyAux 0 1 ∧ smoothingRatio' k 0 u = (2 : ℝ) ^ k := by
  intro u hsupp hsymm hsum1
  have hu0 : u 0 = 1 := by simpa using hsum1
  have hPu : polyOfKernel 0 u = 1 := by
    unfold polyOfKernel; simp [hu0]
  have hu_eq : u = kernelFromPolyAux 0 1 := by
    rw [← kernelFromPolyAux_polyOfKernel 0 u hsupp hsymm, hPu]
  refine ⟨hu_eq, ?_⟩
  have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  refine le_antisymm ?_ ?_
  · refine (smoothingRatio_le_iff k hk 0 u hsymm h2k_nn).mpr fun t ht => ?_
    rw [hPu, eval_one, one_pow, mul_one, ← pow_mul, mul_comm k 2, pow_mul]
    have h4 : ((2 : ℝ) ^ 2) ^ k = (4 : ℝ) ^ k := by norm_num
    rw [h4]
    have htk : t ^ k ≤ 1 := pow_le_one₀ ht.1 ht.2
    have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
    nlinarith
  · have hpt := poly_val_le_smoothingRatio k hk 0 u hsymm 1 ⟨zero_le_one, le_rfl⟩
    rw [hPu, eval_one, one_pow, one_pow, mul_one, mul_one] at hpt
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rwa [h4, Real.sqrt_sq h2k_nn] at hpt

/-- Special case `n = 1`, Class 2 (`m = 0, e = 1`): `Q = 1`, `P_* = 1 - X`,
    `L = (k/(k+2))^k * (2/(k+2))^2`, `C = 2^k * √L`. -/
theorem case_class2_n1_optimality {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := ((k : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ k * ((2 : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2
    let Cval : ℝ := (2 : ℝ) ^ k * Real.sqrt L
    0 < L ∧
    (∀ u : ℤ → ℝ, (∀ r : ℤ, 1 < r.natAbs → u r = 0) → (∀ r : ℤ, u (-r) = u r) →
      (∑ r ∈ Finset.Icc (-(1 : ℤ)) (1 : ℤ), u r = 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (polyOfKernel 1 u).eval t) →
      Cval ≤ smoothingRatio' k 1 u ∧
      (smoothingRatio' k 1 u = Cval ↔ u = kernelFromPolyAux 1 (1 - X))) := by
  intro L Cval
  have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := mul_pos (pow_pos (div_pos hk_pos hk2_pos) k) (sq_pos_of_pos (div_pos two_pos hk2_pos))
  have hCval_nn : 0 ≤ Cval := by dsimp [Cval]; positivity
  let t0 : ℝ := (k : ℝ) / ((k + 2 : ℕ) : ℝ)
  have ht0_Ioo : t0 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hk_pos hk2_pos, (div_lt_one hk2_pos).mpr ?_⟩
    exact_mod_cast (show k < k + 2 by omega)
  have h1mt0 : 1 - t0 = (2 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
    dsimp [t0]; field_simp [hk2_pos.ne']; push_cast; ring
  have hFt0 : (Fpoly k 1 4 1).eval t0 = L := by
    simp only [Fpoly, eval_mul, eval_pow, eval_X, eval_sub, eval_one, one_pow, mul_one]
    have hsq : (t0 - 1) ^ 2 = (1 - t0) ^ 2 := by ring
    rw [hsq, h1mt0]
  -- Maximum of F(t) = t^k (t - 1)^2 on [0, 1] is attained at t0 (unique interior root of F' = t^{k-1}(t-1)((k+2)t - k))
  have hF_le_L : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Fpoly k 1 4 1).eval t ≤ L := by
    obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      (poly_continuous (Fpoly k 1 4 1)).continuousOn
    have hFt0_pos : 0 < (Fpoly k 1 4 1).eval t0 := by rw [hFt0]; exact hL_pos
    have hFtm_pos : 0 < (Fpoly k 1 4 1).eval tm :=
      lt_of_lt_of_le hFt0_pos (hmax ⟨le_of_lt ht0_Ioo.1, le_of_lt ht0_Ioo.2⟩)
    have htm_Ioo : tm ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne htm.1 ?_, lt_of_le_of_ne htm.2 ?_⟩
      · intro h0; rw [← h0] at hFtm_pos
        simp [Fpoly, zero_pow (show k ≠ 0 by omega)] at hFtm_pos
      · intro h1; rw [h1] at hFtm_pos; simp [Fpoly] at hFtm_pos
    have hder : deriv (fun x => (Fpoly k 1 4 1).eval x) tm = 0 :=
      (hmax.isLocalMax (Icc_mem_nhds htm_Ioo.1 htm_Ioo.2)).deriv_eq_zero
    rw [deriv_poly_eval, derivative_Fpoly hk (Or.inr rfl) (by norm_num), eval_mul] at hder
    have hWne : (Wpoly k 1 4 1).eval tm ≠ 0 := by
      simp only [Wpoly, eval_mul, eval_pow, eval_X, eval_sub, eval_one, one_pow, mul_one, pow_one]
      exact mul_ne_zero (pow_ne_zero _ htm_Ioo.1.ne') (by linarith [htm_Ioo.2])
    have hD0 : (Dpoly k 1 4 1).eval tm = 0 := (mul_eq_zero.mp hder).resolve_left hWne
    simp only [Dpoly, one_ne_zero, ite_false, derivative_one, mul_zero, add_zero, mul_one,
               eval_sub, eval_mul, eval_C, eval_X] at hD0
    have htm_eq : tm = t0 := by
      dsimp [t0]; rw [eq_div_iff hk2_pos.ne']; linarith
    intro t ht
    rw [← hFt0, ← htm_eq]; exact hmax ht
  have h1mX_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := by
    have : (1 - X : ℝ[X]) = -(X - C 1) := by simp
    rw [this, natDegree_neg, natDegree_X_sub_C]
  have hCval_sq : Cval ^ 2 = (4 : ℝ) ^ k * L := by
    dsimp [Cval]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hL_pos), ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hF_1mX : ∀ t : ℝ, (4 : ℝ) ^ k * t ^ k * ((1 - X : ℝ[X]).eval t) ^ 2 =
      (4 : ℝ) ^ k * (Fpoly k 1 4 1).eval t := by
    intro t; simp [Fpoly]; ring
  have hustar_ratio : smoothingRatio' k 1 (kernelFromPolyAux 1 (1 - X)) = Cval := by
    have hpoly := polyOfKernel_kernelFromPolyAux 1 (1 - X) h1mX_deg
    refine le_antisymm ?_ ?_
    · refine (smoothingRatio_le_iff k hk 1 _ (kernelFromPolyAux_symm 1 _) hCval_nn).mpr fun t ht => ?_
      rw [hpoly, hF_1mX, hCval_sq]
      exact mul_le_mul_of_nonneg_left (hF_le_L t ht) (by positivity)
    · have hpt := poly_val_le_smoothingRatio k hk 1 (kernelFromPolyAux 1 (1 - X))
        (kernelFromPolyAux_symm 1 _) t0 ⟨le_of_lt ht0_Ioo.1, le_of_lt ht0_Ioo.2⟩
      rw [hpoly, hF_1mX, hFt0, ← hCval_sq, Real.sqrt_sq hCval_nn] at hpt
      exact hpt
  refine ⟨hL_pos, fun u hsupp hsymm hsum1 hPnn => ?_⟩
  have hle_imp_eq : smoothingRatio' k 1 u ≤ Cval → u = kernelFromPolyAux 1 (1 - X) := by
    intro hle
    let P := polyOfKernel 1 u
    have hPdeg : P.natDegree ≤ 1 := polyOfKernel_natDegree_le 1 u
    have hP0 : P.eval 0 = 1 := by rw [← sum_symm_eq_polyOfKernel_eval_zero 1 u hsymm]; simpa using hsum1
    have hbound := (smoothingRatio_le_iff k hk 1 u hsymm hCval_nn).mp hle
    let z : Fin 2 → ℝ := fun i => if i.1 = 0 then t0 else 1
    have hz_pos : ∀ i : Fin 2, 0 < z i := fun i => by fin_cases i <;> simp [z, ht0_Ioo.1]
    have hz_mono : StrictMono z := fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all [z, ht0_Ioo.2]
    let wt : Fin 2 → ℝ := fun i => Real.sqrt ((4 : ℝ) ^ k * (z i) ^ k)
    have hwt_pos : ∀ i : Fin 2, 0 < wt i := fun i =>
      Real.sqrt_pos.mpr (mul_pos (by positivity) (pow_pos (hz_pos i) k))
    have hPPstar : P = 1 - X :=
      class2_sharp_bound_and_uniqueness (n := 1) hPdeg h1mX_deg hP0 (by simp)
        hz_pos hz_mono hwt_pos
        (fun i hev => by
          fin_cases i
          · simp only [z, wt, ite_true]
            have hnn : 0 ≤ Real.sqrt ((4 : ℝ) ^ k * t0 ^ k) * (1 - X : ℝ[X]).eval t0 :=
              mul_nonneg (Real.sqrt_nonneg _) (by simp; linarith [ht0_Ioo.2])
            have hsq : (Real.sqrt ((4 : ℝ) ^ k * t0 ^ k) * (1 - X : ℝ[X]).eval t0) ^ 2 = Cval ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by have := ht0_Ioo.1; positivity), hF_1mX, hFt0, hCval_sq]
            rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq hCval_nn]
          · simp at hev)
        (fun i hodd => by fin_cases i <;> simp_all [z])
        (fun i _ => hPnn (z i) (by fin_cases i <;> simp [z, le_of_lt ht0_Ioo.1, le_of_lt ht0_Ioo.2]))
        (fun i hev => by
          fin_cases i
          · simp only [z, wt, ite_true]
            have hnn : 0 ≤ Real.sqrt ((4 : ℝ) ^ k * t0 ^ k) * P.eval t0 :=
              mul_nonneg (Real.sqrt_nonneg _) (hPnn t0 ⟨le_of_lt ht0_Ioo.1, le_of_lt ht0_Ioo.2⟩)
            have hsq : (Real.sqrt ((4 : ℝ) ^ k * t0 ^ k) * P.eval t0) ^ 2 ≤ Cval ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by have := ht0_Ioo.1; positivity)]
              exact hbound t0 ⟨le_of_lt ht0_Ioo.1, le_of_lt ht0_Ioo.2⟩
            rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq hCval_nn]
            exact Real.sqrt_le_sqrt hsq
          · simp at hev)
    rw [← kernelFromPolyAux_polyOfKernel 1 u hsupp hsymm]
    change kernelFromPolyAux 1 P = kernelFromPolyAux 1 (1 - X)
    rw [hPPstar]
  constructor
  · by_contra hlt; push Not at hlt
    have heq := hle_imp_eq (le_of_lt hlt)
    rw [heq, hustar_ratio] at hlt
    exact lt_irrefl _ hlt
  · constructor
    · intro heq; exact hle_imp_eq (le_of_eq heq)
    · intro heq; rw [heq, hustar_ratio]

/-! ## 3. Class 1 Width-Independent `(k - 1)`-Unknown Recurrence (Lemmas L5.1–L5.3) -/

/-- Exact copy of `vExtend` from `Main.lean` (definitionally identical). -/
def vExtend' (k : ℕ) (v : Fin (k - 1) → ℝ) (j : ℕ) : ℝ :=
  if h0 : j = 0 then 1
  else if h : j < k then v ⟨j - 1, by omega⟩
  else if j = k then -(1 + ∑ i : Fin (k - 1), v i)
  else 0

/-- Exact copy of `qCoeff` from `Main.lean` (definitionally identical). -/
noncomputable def qCoeff' (k n : ℕ) (v : Fin (k - 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 =>
    let N : ℤ := 2 * (n : ℤ) + (k : ℤ)
    let Tr : ℝ :=
      ∑ j ∈ (Finset.Icc 1 (min (r + 1) k)).attach,
        let i := r + 1 - j.1
        ((N - 2 * (i : ℤ) - (j.1 : ℤ)) : ℝ) * ((N - 2 * (i : ℤ)) : ℝ) *
          qCoeff' k n v i * vExtend' k v j.1
    Tr / (4 * ((r + 1 : ℕ) : ℝ) * ((2 * n + k - (r + 1) : ℕ) : ℝ))
  termination_by r => r
  decreasing_by
    have hj : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
    omega

/-- Exact copy of `recT` from `Main.lean` (definitionally identical). -/
noncomputable def recT' (k n : ℕ) (v : Fin (k - 1) → ℝ) (r : ℕ) : ℝ :=
  let N : ℤ := 2 * (n : ℤ) + (k : ℤ)
  ∑ j ∈ Finset.Icc 1 k,
    if j ≤ r ∧ r - j ≤ n then
      let i := r - j
      ((N - 2 * (i : ℤ) - (j : ℤ)) : ℝ) * ((N - 2 * (i : ℤ)) : ℝ) *
        qCoeff' k n v i * vExtend' k v j
    else 0

/-- Exact copy of `Q_from_v` from `Main.lean` (definitionally identical). -/
noncomputable def Q_from_v' (k n : ℕ) (v : Fin (k - 1) → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (qCoeff' k n v i) * X ^ (n - i)

/-- Monic degree-`k` polynomial `V_v(t) = ∑_{j=0}^k v_j t^{k - j}` with `V_v(1) = 0`. -/
noncomputable def V_from_v (k : ℕ) (v : Fin (k - 1) → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1), C (vExtend' k v j) * X ^ (k - j)

lemma desc_poly_coeff {d : ℕ} (a : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (d + 1), C (a i) * X ^ (d - i)).coeff m =
      if m ≤ d then a (d - m) else 0 := by
  have hsum : (∑ i ∈ Finset.range (d + 1), C (a i) * X ^ (d - i)).coeff m =
      ∑ i ∈ Finset.range (d + 1), (C (a i) * X ^ (d - i)).coeff m :=
    map_sum (Polynomial.lcoeff ℝ m) _ _
  rw [hsum]
  by_cases hm : m ≤ d
  · simp only [hm, ite_true]
    rw [Finset.sum_eq_single (d - m)]
    · simp [coeff_C_mul, coeff_X_pow, show d - (d - m) = m by omega]
    · intro i hi hne
      have hi_le : i ≤ d := by have := Finset.mem_range.mp hi; omega
      simp [coeff_C_mul, coeff_X_pow, show m ≠ d - i by omega]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hm, ite_false]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ d := by have := Finset.mem_range.mp hi; omega
    simp [coeff_C_mul, coeff_X_pow, show m ≠ d - i by omega]

lemma desc_poly_monic_deg {d : ℕ} (a : ℕ → ℝ) (ha0 : a 0 = 1) :
    (∑ i ∈ Finset.range (d + 1), C (a i) * X ^ (d - i)).Monic ∧
    (∑ i ∈ Finset.range (d + 1), C (a i) * X ^ (d - i)).natDegree = d := by
  have hle : (∑ i ∈ Finset.range (d + 1), C (a i) * X ^ (d - i)).natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [desc_poly_coeff]
    simp [show ¬ (m ≤ d) by omega]
  have htop : (∑ i ∈ Finset.range (d + 1), C (a i) * X ^ (d - i)).coeff d = 1 := by
    rw [desc_poly_coeff]; simp [ha0]
  have hdeg : (∑ i ∈ Finset.range (d + 1), C (a i) * X ^ (d - i)).natDegree = d :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdeg, htop], hdeg⟩

lemma V_from_v_eval_one {k : ℕ} (hk : 1 ≤ k) (v : Fin (k - 1) → ℝ) :
    (V_from_v k v).eval 1 = 0 := by
  unfold V_from_v
  rw [eval_finsetSum]
  have hterms : ∑ j ∈ Finset.range (k + 1), (C (vExtend' k v j) * X ^ (k - j)).eval 1 =
      ∑ j ∈ Finset.range (k + 1), vExtend' k v j :=
    Finset.sum_congr rfl fun j _ => by simp
  rw [hterms, Finset.sum_range_succ]
  have h0 : vExtend' k v 0 = 1 := by simp [vExtend']
  have hk_val : vExtend' k v k = -(1 + ∑ i : Fin (k - 1), v i) := by
    simp [vExtend', show k ≠ 0 by omega]
  have hmid : ∑ j ∈ Finset.range (k - 1), vExtend' k v (j + 1) = ∑ i : Fin (k - 1), v i := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => vExtend' k v (j + 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.1 + 1 < k := by have := i.2; omega
    simp [vExtend', hi]
  have hsplit : ∑ j ∈ Finset.range k, vExtend' k v j =
      vExtend' k v 0 + ∑ j ∈ Finset.range (k - 1), vExtend' k v (j + 1) := by
    have hset : Finset.range k = insert 0 ((Finset.range (k - 1)).image (· + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hj
        by_cases h0 : j = 0
        · exact Or.inl h0
        · exact Or.inr ⟨j - 1, by omega, by omega⟩
      · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => by omega)]
  rw [hsplit, h0, hmid, hk_val]
  ring

/-- **Lemma L5.1:** Differential ODE equivalence for Class 1 (`k ≥ 1`, `n ≥ 1`):
    `2 D' V + D V' = N^2 X^{k-1} Q ↔ ∃ L, C (N^2) * F - C L = D^2 * V`. -/
theorem ode_iff_const_remainder {k n : ℕ} (hk : 1 ≤ k) {Q V : ℝ[X]}
    (hQmon : Q.Monic) (hQdeg : Q.natDegree = n) :
    let N : ℝ := ((2 * n + k : ℕ) : ℝ)
    let D := Dpoly k 0 2 Q
    let F := Fpoly k 0 2 Q
    2 * derivative D * V + D * derivative V = C (N ^ 2) * X ^ (k - 1) * Q ↔
      ∃ L : ℝ, C (N ^ 2) * F - C L = D ^ 2 * V := by
  intro N D F
  have hD_ne : D ≠ 0 := Dpoly_ne_zero hk (Or.inl rfl) hQmon hQdeg
  have hD2V' : derivative (D ^ 2 * V) = D * (2 * derivative D * V + D * derivative V) := by
    rw [derivative_mul, derivative_pow]
    have h2 : (C ((2 : ℕ) : ℝ) : ℝ[X]) = 2 := by rw [Nat.cast_ofNat, map_ofNat]
    rw [h2]; ring
  have hF' : derivative (C (N ^ 2) * F) = D * (C (N ^ 2) * X ^ (k - 1) * Q) := by
    rw [derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_Fpoly hk (Or.inl rfl) (by norm_num)]
    unfold Wpoly; simp only [pow_zero, mul_one, show 2 - 1 = 1 from rfl, pow_one]
    ring
  constructor
  · intro hODE
    have hd0 : derivative (C (N ^ 2) * F - D ^ 2 * V) = 0 := by
      rw [derivative_sub, hF', hD2V', hODE, sub_self]
    have hdeg0 := Polynomial.derivative_eq_zero.mp hd0
    have hC := eq_C_of_natDegree_eq_zero hdeg0
    refine ⟨(C (N ^ 2) * F - D ^ 2 * V).coeff 0, ?_⟩
    rw [← hC]; ring
  · rintro ⟨L, hEq⟩
    have hd := congrArg derivative hEq
    rw [derivative_sub, derivative_C, sub_zero, hF', hD2V'] at hd
    have hmul0 : D * (2 * derivative D * V + D * derivative V - C (N ^ 2) * X ^ (k - 1) * Q) = 0 := by
      rw [mul_sub, ← hd, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hD_ne)

/-- Descending recurrence sum for arbitrary polynomials `Q, V`. -/
noncomputable def recT_poly (k n : ℕ) (Q V : ℝ[X]) (r : ℕ) : ℝ :=
  let N : ℤ := 2 * (n : ℤ) + (k : ℤ)
  ∑ j ∈ Finset.Icc 1 k,
    if j ≤ r ∧ r - j ≤ n then
      let i := r - j
      ((N - 2 * (i : ℤ) - (j : ℤ)) : ℝ) * ((N - 2 * (i : ℤ)) : ℝ) *
        Q.coeff (n - i) * V.coeff (k - j)
    else 0

/-- Exact coefficient of `X^m` in `2 D' V + D V'`. -/
lemma deriv_prod_coeff (D V : ℝ[X]) (m : ℕ) :
    (2 * derivative D * V + D * derivative V).coeff m =
      ∑ p ∈ Finset.range (m + 2), ((m + 1 + p : ℕ) : ℝ) * D.coeff p * V.coeff (m + 1 - p) := by
  have h1 : (2 * derivative D * V).coeff m =
      ∑ p ∈ Finset.range (m + 2), ((2 * p : ℕ) : ℝ) * D.coeff p * V.coeff (m + 1 - p) := by
    rw [mul_assoc, coeff_ofNat_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (derivative D).coeff a * V.coeff b),
        Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_derivative, show m + 1 - (a + 1) = m - a by omega]
    push_cast; ring
  have h2 : (D * derivative V).coeff m =
      ∑ p ∈ Finset.range (m + 2), ((m + 1 - p : ℕ) : ℝ) * D.coeff p * V.coeff (m + 1 - p) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => D.coeff a * (derivative V).coeff b)]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpm : p ≤ m := by have := Finset.mem_range.mp hp; omega
    rw [coeff_derivative, show m + 1 - p = m - p + 1 by omega]
    push_cast; ring
  rw [coeff_add, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpm : p ≤ m + 1 := by have := Finset.mem_range.mp hp; omega
  have hsum_nat : (2 * p : ℕ) + (m + 1 - p) = m + 1 + p := by omega
  have hsum_r : ((2 * p : ℕ) : ℝ) + ((m + 1 - p : ℕ) : ℝ) = ((m + 1 + p : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  rw [← add_mul, ← add_mul, hsum_r]

/-- Exact coefficient of `X^{n + k - 1 - r}` in `2 D' V + D V'`. -/
lemma ode_lhs_coeff_desc {k n : ℕ} (hk : 1 ≤ k) {Q V : ℝ[X]}
    (_hQmon : Q.Monic) (hQdeg : Q.natDegree = n)
    (hVmon : V.Monic) (hVdeg : V.natDegree = k)
    (r : ℕ) (hr : r < n + k) :
    let N : ℤ := 2 * (n : ℤ) + (k : ℤ)
    let D := Dpoly k 0 2 Q
    (2 * derivative D * V + D * derivative V).coeff (n + k - 1 - r) =
      (if r ≤ n then (((N - 2 * (r : ℤ)) : ℝ) ^ 2) * Q.coeff (n - r) else 0) +
      recT_poly k n Q V r := by
  intro N D
  have hDcoeff : ∀ p : ℕ, D.coeff p = ((k + 2 * p : ℕ) : ℝ) * Q.coeff p := by
    intro p; unfold D Dpoly
    simp only [ite_true, coeff_add, mul_assoc, coeff_C_mul]
    cases p with
    | zero => simp
    | succ q => simp [coeff_X_mul, coeff_derivative]; ring
  have hQgt : ∀ p, n < p → Q.coeff p = 0 := fun p hp => coeff_eq_zero_of_natDegree_lt (by omega)
  have hVgt : ∀ q, k < q → V.coeff q = 0 := fun q hq => coeff_eq_zero_of_natDegree_lt (by omega)
  have hVk : V.coeff k = 1 := by simpa [leadingCoeff, hVdeg] using hVmon.leadingCoeff
  let m := n + k - 1 - r
  have hm1 : m + 1 = n + k - r := by omega
  rw [deriv_prod_coeff]
  -- Define summand over j ∈ range (k + 1) where q = k - j and p = m + 1 - q = n + j - r
  let g : ℕ → ℝ := fun p => ((m + 1 + p : ℕ) : ℝ) * D.coeff p * V.coeff (m + 1 - p)
  let h : ℕ → ℝ := fun j =>
    if j ≤ r ∧ r - j ≤ n then
      let i := r - j
      ((N - 2 * (i : ℤ) - (j : ℤ)) : ℝ) * ((N - 2 * (i : ℤ)) : ℝ) *
        Q.coeff (n - i) * V.coeff (k - j)
    else 0
  have hRHS : (if r ≤ n then (((N - 2 * (r : ℤ)) : ℝ) ^ 2) * Q.coeff (n - r) else 0) +
      recT_poly k n Q V r = ∑ j ∈ Finset.range (k + 1), h j := by
    rw [Finset.sum_range_succ']
    have h0 : h 0 = if r ≤ n then (((N - 2 * (r : ℤ)) : ℝ) ^ 2) * Q.coeff (n - r) else 0 := by
      simp only [h, Nat.zero_le, Nat.sub_zero, true_and, hVk, mul_one]
      split_ifs
      · push_cast; ring
      · rfl
    have hrest : recT_poly k n Q V r = ∑ j ∈ Finset.range k, h (j + 1) := by
      unfold recT_poly
      have hset : Finset.Icc 1 k = (Finset.range k).image (fun j => j + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ => ⟨j - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ => by omega⟩
      rw [hset, Finset.sum_image (fun a _ b _ h => by omega)]
    rw [h0, hrest, add_comm]
  rw [hRHS]
  -- Match ∑_{p < m + 2} g p = ∑_{j < k + 1} h j by embedding both into the non-zero overlap
  -- Reverse p-sum via q = m + 1 - p, then match q = k - j!
  have hrev1 : ∑ p ∈ Finset.range (m + 2), g p = ∑ q ∈ Finset.range (m + 2), g (m + 1 - q) :=
    (Finset.sum_range_reflect g (m + 2)).symm
  have hrev2 : ∑ j ∈ Finset.range (k + 1), h j = ∑ q ∈ Finset.range (k + 1), h (k - q) :=
    (Finset.sum_range_reflect h (k + 1)).symm
  rw [hrev1, hrev2]
  -- Both sums over q vanish outside min (m + 2) (k + 1)!
  let M := max (m + 2) (k + 1)
  have h1 : ∑ q ∈ Finset.range (m + 2), g (m + 1 - q) =
      ∑ q ∈ Finset.range M, if q ≤ m + 1 then g (m + 1 - q) else 0 := by
    symm
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.range M).filter (fun q => q ≤ m + 1) = Finset.range (m + 2) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_range, M]; omega
    rw [hfilt]
  have h2 : ∑ q ∈ Finset.range (k + 1), h (k - q) =
      ∑ q ∈ Finset.range M, if q ≤ k then h (k - q) else 0 := by
    symm
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.range M).filter (fun q => q ≤ k) = Finset.range (k + 1) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_range, M]; omega
    rw [hfilt]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hqm : q ≤ m + 1 <;> by_cases hqk : q ≤ k
  · simp only [hqm, hqk, ite_true, g, h]
    have hq_sub : m + 1 - (m + 1 - q) = q := by omega
    have hk_sub : k - (k - q) = q := by omega
    by_cases hcond : k - q ≤ r ∧ r - (k - q) ≤ n
    · simp only [hcond, and_self, ite_true, hq_sub, hk_sub, hDcoeff]
      have hp_eq : m + 1 - q = n - (r - (k - q)) := by omega
      have hc1 : ((m + 1 + (m + 1 - q) : ℕ) : ℝ) = ((N - 2 * ((r - (k - q) : ℕ) : ℤ) - ((k - q : ℕ) : ℤ)) : ℝ) := by
        have hnat : m + 1 + (m + 1 - q) + 2 * (r - (k - q)) + (k - q) = 2 * n + k := by omega
        have hcast : ((m + 1 + (m + 1 - q) + 2 * (r - (k - q)) + (k - q) : ℕ) : ℝ) = ((2 * n + k : ℕ) : ℝ) := by
          exact_mod_cast hnat
        dsimp [N]; push_cast at hcast ⊢; linarith
      have hc2 : ((k + 2 * (m + 1 - q) : ℕ) : ℝ) = ((N - 2 * ((r - (k - q) : ℕ) : ℤ)) : ℝ) := by
        have hnat : k + 2 * (m + 1 - q) + 2 * (r - (k - q)) = 2 * n + k := by omega
        have hcast : ((k + 2 * (m + 1 - q) + 2 * (r - (k - q)) : ℕ) : ℝ) = ((2 * n + k : ℕ) : ℝ) := by
          exact_mod_cast hnat
        dsimp [N]; push_cast at hcast ⊢; linarith
      rw [hc1, hc2, hp_eq]; ring
    · simp only [hcond, ite_false, hq_sub, hDcoeff]
      -- Since q ≤ m + 1 = n + k - r, r - (k - q) ≤ n ALWAYS holds; so k - q > r, hence m + 1 - q > n!
      have hpgt : n < m + 1 - q := by omega
      rw [hQgt _ hpgt, mul_zero, mul_zero, zero_mul]
  · simp only [hqm, hqk, ite_true, ite_false, g]
    rw [show m + 1 - (m + 1 - q) = q by omega, hVgt q (by omega), mul_zero]
  · simp only [hqm, hqk, ite_true, ite_false, h]
    have hnot : ¬ (k - q ≤ r ∧ r - (k - q) ≤ n) := by omega
    simp only [hnot, ite_false]
  · simp only [hqm, hqk, ite_false]

/-- **Lemma L5.2:** Full equivalence between ODE and recurrence for monic `Q` (deg `n`), `V` (deg `k`). -/
theorem ode_iff_recurrence {k n : ℕ} (hk : 1 ≤ k) {Q V : ℝ[X]}
    (hQmon : Q.Monic) (hQdeg : Q.natDegree = n)
    (hVmon : V.Monic) (hVdeg : V.natDegree = k) :
    let N : ℕ := 2 * n + k
    let D := Dpoly k 0 2 Q
    2 * derivative D * V + D * derivative V = C ((N : ℝ) ^ 2) * X ^ (k - 1) * Q ↔
      (∀ r : ℕ, 1 ≤ r → r ≤ n →
        Q.coeff (n - r) = recT_poly k n Q V r / (4 * (r : ℝ) * ((N - r : ℕ) : ℝ))) ∧
      (∀ r ∈ Finset.Icc (n + 1) (n + k - 1), recT_poly k n Q V r = 0) := by
  intro N D
  have hQgt : ∀ p, n < p → Q.coeff p = 0 := fun p hp => coeff_eq_zero_of_natDegree_lt (by omega)
  have hVgt : ∀ q, k < q → V.coeff q = 0 := fun q hq => coeff_eq_zero_of_natDegree_lt (by omega)
  have hQn : Q.coeff n = 1 := by simpa [leadingCoeff, hQdeg] using hQmon.leadingCoeff
  have hDcoeff : ∀ p : ℕ, D.coeff p = ((k + 2 * p : ℕ) : ℝ) * Q.coeff p := by
    intro p; unfold D Dpoly
    simp only [ite_true, coeff_add, mul_assoc, coeff_C_mul]
    cases p with
    | zero => simp
    | succ q => simp [coeff_X_mul, coeff_derivative]; ring
  have hRHS_coeff : ∀ m : ℕ,
      (C ((N : ℝ) ^ 2) * X ^ (k - 1) * Q).coeff m =
        if k - 1 ≤ m then (N : ℝ) ^ 2 * Q.coeff (m - (k - 1)) else 0 := by
    intro m
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs <;> ring
  have hdiag : ∀ r : ℕ, r ≤ n →
      (N : ℝ) ^ 2 - (((((2 * (n : ℤ) + (k : ℤ)) : ℤ) : ℝ) - 2 * ((r : ℤ) : ℝ)) ^ 2) =
        4 * (r : ℝ) * ((N - r : ℕ) : ℝ) := by
    intro r hr
    have hNr : ((N - r : ℕ) : ℝ) = (2 * (n : ℝ) + (k : ℝ)) - (r : ℝ) := by
      have hcast : ((N - r + r : ℕ) : ℝ) = ((2 * n + k : ℕ) : ℝ) := by
        exact_mod_cast (show N - r + r = 2 * n + k by omega)
      push_cast at hcast ⊢; linarith
    rw [hNr]; dsimp [N]; push_cast; ring
  have hden_ne : ∀ r : ℕ, 1 ≤ r → r ≤ n → 4 * (r : ℝ) * ((N - r : ℕ) : ℝ) ≠ 0 := by
    intro r hr1 hrn
    have h1 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((N - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  constructor
  · intro hODE
    constructor
    · intro r hr1 hrn
      have hc := congrArg (fun p => p.coeff (n + k - 1 - r)) hODE
      rw [ode_lhs_coeff_desc hk hQmon hQdeg hVmon hVdeg r (by omega), hRHS_coeff] at hc
      have hkm : k - 1 ≤ n + k - 1 - r := by omega
      have hsub : n + k - 1 - r - (k - 1) = n - r := by omega
      simp only [hrn, hkm, hsub, ite_true] at hc
      have hT : recT_poly k n Q V r = (4 * (r : ℝ) * ((N - r : ℕ) : ℝ)) * Q.coeff (n - r) := by
        have hd := congrArg (· * Q.coeff (n - r)) (hdiag r hrn)
        linarith
      rw [eq_div_iff (hden_ne r hr1 hrn)]
      linarith
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      have hc := congrArg (fun p => p.coeff (n + k - 1 - r)) hODE
      rw [ode_lhs_coeff_desc hk hQmon hQdeg hVmon hVdeg r (by omega), hRHS_coeff] at hc
      have hnr : ¬ (r ≤ n) := by omega
      have hnkm : ¬ (k - 1 ≤ n + k - 1 - r) := by omega
      simp only [hnr, hnkm, ite_false, zero_add] at hc
      exact hc
  · rintro ⟨hrec, hzero⟩
    ext m
    by_cases hmlt : m < n + k
    · let r := n + k - 1 - m
      have hm_eq : m = n + k - 1 - r := by omega
      rw [hm_eq, ode_lhs_coeff_desc hk hQmon hQdeg hVmon hVdeg r (by omega), hRHS_coeff]
      by_cases hr0 : r = 0
      · rw [hr0]
        have hkm : k - 1 ≤ n + k - 1 := by omega
        have hT0 : recT_poly k n Q V 0 = 0 := by
          unfold recT_poly
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          simp [show ¬ (j ≤ 0) by omega]
        simp only [Nat.zero_le, Nat.sub_zero, hkm, ite_true, hT0, add_zero, hQn, mul_one,
                   show n + k - 1 - (k - 1) = n by omega]
        dsimp [N]; push_cast; ring
      · by_cases hrn : r ≤ n
        · have hr1 : 1 ≤ r := by omega
          have hkm : k - 1 ≤ n + k - 1 - r := by omega
          have hsub : n + k - 1 - r - (k - 1) = n - r := by omega
          simp only [hrn, hkm, hsub, ite_true]
          have hT : recT_poly k n Q V r = (4 * (r : ℝ) * ((N - r : ℕ) : ℝ)) * Q.coeff (n - r) := by
            have := hrec r hr1 hrn
            rw [eq_div_iff (hden_ne r hr1 hrn)] at this
            linarith
          have hd := congrArg (· * Q.coeff (n - r)) (hdiag r hrn)
          linarith
        · have hnkm : ¬ (k - 1 ≤ n + k - 1 - r) := by omega
          simp only [hrn, hnkm, ite_false, zero_add]
          exact hzero r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · rw [deriv_prod_coeff, hRHS_coeff]
      have hLHS0 : ∑ p ∈ Finset.range (m + 2), ((m + 1 + p : ℕ) : ℝ) * D.coeff p * V.coeff (m + 1 - p) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hpn : n < p
        · rw [hDcoeff p, hQgt p hpn, mul_zero, mul_zero, zero_mul]
        · rw [hVgt (m + 1 - p) (by omega), mul_zero]
      have hRHS0 : (if k - 1 ≤ m then (N : ℝ) ^ 2 * Q.coeff (m - (k - 1)) else 0) = 0 := by
        split_ifs
        · rw [hQgt (m - (k - 1)) (by omega), mul_zero]
        · rfl
      rw [hLHS0, hRHS0]

/-- Matching `recT_poly` on `(Q_from_v' k n v, V_from_v k v)` with `recT' k n v`. -/
lemma recT_poly_eq_recT' (k n : ℕ) (v : Fin (k - 1) → ℝ) (r : ℕ) :
    recT_poly k n (Q_from_v' k n v) (V_from_v k v) r = recT' k n v r := by
  unfold recT_poly recT'
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  split_ifs with hc
  · have hQ : (Q_from_v' k n v).coeff (n - (r - j)) = qCoeff' k n v (r - j) := by
      unfold Q_from_v'; rw [desc_poly_coeff]
      have h1 : n - (r - j) ≤ n := Nat.sub_le _ _
      simp only [h1, ite_true, show n - (n - (r - j)) = r - j by omega]
    have hV : (V_from_v k v).coeff (k - j) = vExtend' k v j := by
      unfold V_from_v; rw [desc_poly_coeff]
      have h1 : k - j ≤ k := Nat.sub_le _ _
      simp only [h1, ite_true, show k - (k - j) = j by omega]
    dsimp only; rw [hQ, hV]
  · rfl

/-- For `1 ≤ r ≤ n`, `qCoeff' k n v r = recT' k n v r / (4 r (2n + k - r))`. -/
lemma qCoeff'_eq_recT'_div (k n : ℕ) (v : Fin (k - 1) → ℝ) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    qCoeff' k n v r = recT' k n v r / (4 * (r : ℝ) * ((2 * n + k - r : ℕ) : ℝ)) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [qCoeff']
  congr 1
  unfold recT'
  rw [Finset.sum_attach (s := Finset.Icc 1 (min (r' + 1) k))
    (f := fun j =>
      let N : ℤ := 2 * (n : ℤ) + (k : ℤ)
      let i := r' + 1 - j
      ((N - 2 * (i : ℤ) - (j : ℤ)) : ℝ) * ((N - 2 * (i : ℤ)) : ℝ) *
        qCoeff' k n v i * vExtend' k v j)]
  symm
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.Icc 1 k).filter (fun j => j ≤ r' + 1 ∧ r' + 1 - j ≤ n) =
      Finset.Icc 1 (min (r' + 1) k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt]

/-- If `Q` (monic deg `n`) and `V = V_from_v k v` satisfy the recurrence for `1 ≤ r ≤ n`,
    then `Q = Q_from_v' k n v`! -/
lemma eq_Q_from_v'_of_recurrence {k n : ℕ} {Q : ℝ[X]} {v : Fin (k - 1) → ℝ}
    (hQmon : Q.Monic) (hQdeg : Q.natDegree = n)
    (hrec : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      Q.coeff (n - r) = recT_poly k n Q (V_from_v k v) r / (4 * (r : ℝ) * ((2 * n + k - r : ℕ) : ℝ))) :
    Q = Q_from_v' k n v := by
  have hcoeff : ∀ r : ℕ, r ≤ n → Q.coeff (n - r) = qCoeff' k n v r := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hrn
      cases r with
      | zero =>
        simp only [Nat.sub_zero, qCoeff']
        simpa [leadingCoeff, hQdeg] using hQmon.leadingCoeff
      | succ r' =>
        rw [hrec (r' + 1) (Nat.succ_pos r') hrn, qCoeff'_eq_recT'_div k n v (Nat.succ_pos r') hrn]
        congr 1
        unfold recT_poly recT'
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        split_ifs with hc
        · have hV : (V_from_v k v).coeff (k - j) = vExtend' k v j := by
            unfold V_from_v; rw [desc_poly_coeff]
            simp only [Nat.sub_le, ite_true, show k - (k - j) = j by omega]
          dsimp only
          rw [hV, ih (r' + 1 - j) (by omega) (by omega)]
        · rfl
  ext m
  unfold Q_from_v'
  rw [desc_poly_coeff]
  by_cases hm : m ≤ n
  · simp only [hm, ite_true]
    have h1 := hcoeff (n - m) (Nat.sub_le n m)
    rwa [show n - (n - m) = m by omega] at h1
  · simp only [hm, ite_false]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Lemma L5.3 (Constant formula at `t = 0` & strict negativity `v_k < 0`).** -/
theorem class1_const_from_vk {k n : ℕ} (hk : 1 ≤ k) {Q : ℝ[X]} {v : Fin (k - 1) → ℝ} {L : ℝ}
    (hL : 0 < L) (hQ0 : Q.eval 0 ≠ 0)
    (hEq : C (((2 * n + k : ℕ) : ℝ) ^ 2) * Fpoly k 0 2 Q - C (((2 * n + k : ℕ) : ℝ) ^ 2 * L) =
      (Dpoly k 0 2 Q) ^ 2 * V_from_v k v) :
    vExtend' k v k < 0 ∧
    (2 : ℝ) ^ k * (k : ℝ) / ((2 * n + k : ℕ) : ℝ) * Real.sqrt (-(vExtend' k v k)) =
      (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| := by
  let N : ℝ := ((2 * n + k : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hev := congrArg (eval 0) hEq
  have hF0 : (Fpoly k 0 2 Q).eval 0 = 0 := by
    simp [Fpoly, zero_pow (show k ≠ 0 by omega)]
  have hD0 : (Dpoly k 0 2 Q).eval 0 = (k : ℝ) * Q.eval 0 := by
    simp [Dpoly]
  have hV0 : (V_from_v k v).eval 0 = vExtend' k v k := by
    rw [← coeff_zero_eq_eval_zero]; unfold V_from_v; rw [desc_poly_coeff]; simp
  simp only [eval_sub, eval_mul, eval_C, eval_pow, hF0, hD0, hV0, mul_zero, zero_sub] at hev
  have hId : N ^ 2 * L = ((k : ℝ) * Q.eval 0) ^ 2 * (-(vExtend' k v k)) := by linarith
  have hvk_neg : vExtend' k v k < 0 := by
    have h1 : 0 < N ^ 2 * L := mul_pos (sq_pos_of_pos hN_pos) hL
    have h2 : 0 < ((k : ℝ) * Q.eval 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hk_pos.ne' hQ0)
    have h3 : 0 < -(vExtend' k v k) := by nlinarith
    linarith
  refine ⟨hvk_neg, ?_⟩
  -- Take square roots of hId: N * √L = k * |Q(0)| * √(-v_k)
  have hsqrt : N * Real.sqrt L = (k : ℝ) * |Q.eval 0| * Real.sqrt (-(vExtend' k v k)) := by
    have hLHS_nn : 0 ≤ N * Real.sqrt L := mul_nonneg (le_of_lt hN_pos) (Real.sqrt_nonneg L)
    have hRHS_nn : 0 ≤ (k : ℝ) * |Q.eval 0| * Real.sqrt (-(vExtend' k v k)) :=
      mul_nonneg (mul_nonneg (le_of_lt hk_pos) (abs_nonneg _)) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hLHS_nn, ← Real.sqrt_sq hRHS_nn]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hL), Real.sq_sqrt (by linarith),
        sq_abs, ← mul_pow]
    exact hId
  have hQ0_abs : |Q.eval 0| ≠ 0 := abs_ne_zero.mpr hQ0
  field_simp [hN_pos.ne', hQ0_abs]
  linarith

end SmoothProof
