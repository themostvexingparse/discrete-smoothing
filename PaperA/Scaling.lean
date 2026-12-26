import PaperA.GenericDivision

/-!
# Weights and leading forms of the equations (for Proposition 2.7)

With `x_i` of weight `m - i` and `w` of weight `1` the equation number `i` is homogeneous of weight `k + e + (h-1) m - 1 - i`.
-/

open Polynomial

namespace DiscreteSmoothing.Count

variable {K : Type*} [Field K] [CharZero K] {k h e m : ℕ}

/-- The degree of the equation number `0`, `N - d - 1`. -/
def T0 (k h e m : ℕ) : ℕ := k + e + (h - 1) * m - 1

section
variable {B : Type*} [CommRing B] [IsDomain B] [Algebra K B]

omit [CharZero K] [Algebra K B] in
lemma QQ_scale (μ : B) (x : Fin m → B) : (QQ m fun i => μ ^ (m - (i : ℕ)) * x i).comp (C μ * X) = C (μ ^ m) * QQ m x := by
  ext n
  rw [comp_C_mul_X_coeff, coeff_C_mul, QQ_coeff, QQ_coeff]
  split_ifs with h1 h2
  · simp only
    have : μ ^ m = μ ^ (m - n) * μ ^ n := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  · rw [h2]; ring
  · ring

omit [CharZero K] [Algebra K B] in
lemma deriv_comp (μ : B) (P : B[X]) : derivative (P.comp (C μ * X)) = C μ * (derivative P).comp (C μ * X) := by
  rw [derivative_comp, derivative_C_mul, derivative_X, mul_one]

omit [CharZero K] [IsDomain B] [Algebra K B] in
lemma deg_C_mul_le (c : B) (P : B[X]) : (C c * P).degree ≤ P.degree :=
  (degree_le_iff_coeff_zero _ _).mpr fun n hn => by rw [coeff_C_mul, coeff_eq_zero_of_degree_lt hn, mul_zero]

omit [CharZero K] [Algebra K B] in
lemma Fw_scale (w μ : B) (x : Fin m → B) :
    (Fw k h e (μ * w) (QQ m fun i => μ ^ (m - (i : ℕ)) * x i)).comp (C μ * X) = C (μ ^ (k + 2 * e + h * m)) * Fw k h e w (QQ m x) := by
  unfold Fw
  rw [mul_comp, mul_comp, pow_comp, pow_comp, pow_comp, QQ_scale, sub_comp, X_comp, C_comp]
  have e1 : C μ * X - C (μ * w) = C μ * (X - C w) := by rw [C_mul]; ring
  rw [e1]
  simp only [mul_pow, ← C_pow, pow_add, C_mul]
  have e2 : (μ ^ m) ^ h = μ ^ (h * m) := by rw [← pow_mul, mul_comm]
  rw [e2]; ring

omit [CharZero K] [Algebra K B] in
lemma Dw_scale {μ : B} (hμ : μ ≠ 0) (w : B) (x : Fin m → B) :
    (Dw k h e (μ * w) (QQ m fun i => μ ^ (m - (i : ℕ)) * x i)).comp (C μ * X) = C (μ ^ (m + if e = 0 then 0 else 1)) * Dw k h e w (QQ m x) := by
  have h1 : C μ * (derivative (QQ m fun i => μ ^ (m - (i : ℕ)) * x i)).comp (C μ * X) = C (μ ^ m) * derivative (QQ m x) := by
    rw [← deriv_comp, QQ_scale, derivative_C_mul]
  unfold Dw
  split_ifs with h0
  · rw [add_zero, add_comp, mul_comp, mul_comp, mul_comp, C_comp, C_comp, X_comp, QQ_scale]
    linear_combination (C (h : B) * X) * h1
  · rw [add_comp, mul_comp, mul_comp, mul_comp, mul_comp, sub_comp, sub_comp, mul_comp, C_comp, C_comp, C_comp, C_comp, X_comp, QQ_scale, pow_succ,
      C_mul, C_mul, C_mul, C_mul]
    linear_combination (C (h : B) * X * (C μ * X - C μ * C w)) * h1

/-- The equations scale. -/
lemma eqn_scale (hk : 1 ≤ k) (hh : 2 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) {μ : B} (hμ : μ ≠ 0) (w : B) (x : Fin m → B) (i : Fin m) :
    eqn K k h e m (μ * w) (fun i => μ ^ (m - (i : ℕ)) * x i) i = μ ^ (T0 k h e m - i) * eqn K k h e m w x i := by
  set x' : Fin m → B := fun i => μ ^ (m - (i : ℕ)) * x i with hx'
  set D := Dw k h e w (QQ m x) with hD
  set D' := Dw k h e (μ * w) (QQ m x') with hD'
  set H := Hw K k h e m w x with hH
  set H' := Hw K k h e m (μ * w) x' with hH'
  set R := Rw K k h e m w x with hR
  set R' := Rw K k h e m (μ * w) x' with hR'
  have hee : (if e = 0 then 0 else 1) = e := by split_ifs <;> omega
  have sD : D'.comp (C μ * X) = C (μ ^ (m + e)) * D := by rw [hD', Dw_scale hμ, hee]
  have hpow : ∀ n : ℕ, (μ ^ n : B) ≠ 0 := fun n => pow_ne_zero n hμ
  obtain ⟨hE, _⟩ := Ew_monic (K := K) (h := h) hk he hm w x
  have hEd := Ew_natDegree (K := K) (h := h) hk he hm w x
  have hEd' := Ew_natDegree (K := K) (h := h) hk he hm (μ * w) x'
  have hE2 : (Ew K k h e m w x ^ 2).degree = ((m + e) * 2 : ℕ) := by
    rw [degree_eq_natDegree (hE.pow 2).ne_zero, hE.natDegree_pow, hEd, mul_comm]
  have hmul : k + 2 * e + h * m = (k + (h - 2) * m) + 2 * (m + e) := by
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 2 := ⟨h - 2, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have hD0 : D ≠ 0 := by
    intro h0
    have h1 : Ew K k h e m w x = 0 := by unfold Ew; rw [← hD, h0, mul_zero]
    exact hE.ne_zero h1
  -- the remainder and the quotient
  have hRd : (C ((μ ^ (k + 2 * e + h * m))) * R - R'.comp (C μ * X)).degree < (Ew K k h e m w x ^ 2).degree := by
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (deg_C_mul_le _ _) (R_degree hk he hm w x)
    · have h1 : R'.degree < ((m + e) * 2 : ℕ) := by
        have := R_degree (K := K) (h := h) hk he hm (μ * w) x'
        obtain ⟨hE', _⟩ := Ew_monic (K := K) (h := h) hk he hm (μ * w) x'
        rwa [degree_eq_natDegree (hE'.pow 2).ne_zero, hE'.natDegree_pow, hEd', mul_comm 2 (m + e)] at this
      rw [hE2]
      refine (degree_lt_iff_coeff_zero _ _).mpr fun n hn => ?_
      rw [comp_C_mul_X_coeff, (degree_lt_iff_coeff_zero _ _).mp h1 n hn, zero_mul]
  have hdiv := congrArg (fun P => P.comp (C μ * X)) (division (K := K) (h := h) hk he hm (μ * w) x')
  simp only [add_comp, mul_comp, pow_comp] at hdiv
  rw [Fw_scale, sD, division (K := K) (h := h) hk he hm w x] at hdiv
  have hzero : D ^ 2 * (C (μ ^ (2 * (m + e))) * H'.comp (C μ * X) - C (μ ^ (k + 2 * e + h * m)) * H) =
      C (μ ^ (k + 2 * e + h * m)) * R - R'.comp (C μ * X) := by
    have e1 : (C (μ ^ (m + e)) : B[X]) ^ 2 = C (μ ^ (2 * (m + e))) := by rw [← C_pow, ← pow_mul, mul_comm]
    rw [mul_pow, e1] at hdiv
    linear_combination -hdiv
  have hq : C (μ ^ (2 * (m + e))) * H'.comp (C μ * X) - C (μ ^ (k + 2 * e + h * m)) * H = 0 := by
    by_contra hq0
    have h1 : (Ew K k h e m w x ^ 2).degree ≤ (D ^ 2 * (C (μ ^ (2 * (m + e))) * H'.comp (C μ * X) - C (μ ^ (k + 2 * e + h * m)) * H)).degree := by
      have h2 : (Ew K k h e m w x ^ 2).degree ≤ (D ^ 2).degree := by
        have : Ew K k h e m w x ^ 2 = C (algebraMap K B (nu K k h e m)⁻¹ ^ 2) * D ^ 2 := by unfold Ew; rw [mul_pow, C_pow]
        rw [this]; exact deg_C_mul_le _ _
      refine h2.trans (degree_le_mul_left _ hq0)
    rw [hzero] at h1
    exact absurd hRd (not_lt.mpr h1)
  have hRs : R'.comp (C μ * X) = C (μ ^ (k + 2 * e + h * m)) * R := by
    rw [hq, mul_zero] at hzero; exact (sub_eq_zero.mp hzero.symm).symm
  have hHs : H'.comp (C μ * X) = C (μ ^ (k + (h - 2) * m)) * H := by
    have h1 : (C (μ ^ (2 * (m + e))) : B[X]) ≠ 0 := C_ne_zero.mpr (hpow _)
    refine mul_left_cancel₀ h1 ?_
    rw [sub_eq_zero.mp hq, hmul, pow_add, C_mul]; ring
  unfold eqn
  split_ifs with h0
  · have h1 := congrArg (eval w) hHs
    rw [eval_comp, eval_mul, eval_mul, eval_C, eval_C, eval_X] at h1
    rw [h1]
    congr 2
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 2 := ⟨h - 2, by omega⟩
    unfold T0
    have : (j + 2 - 1) * m = j * m + m := by rw [show j + 2 - 1 = j + 1 by omega]; ring
    rw [Nat.add_sub_cancel, this]; omega
  · have hd1 := congrArg derivative hRs
    rw [deriv_comp, derivative_C_mul, R_deriv hk (by omega) he hm, R_deriv hk (by omega) he hm, mul_comp, ← hD', sD, ← hD] at hd1
    have hNT : k + 2 * e + h * m = T0 k h e m + (m + e) + 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
      unfold T0; rw [Nat.add_sub_cancel, add_mul, one_mul]; omega
    have hSs : (Sw K k h e m (μ * w) x').comp (C μ * X) = C (μ ^ T0 k h e m) * Sw K k h e m w x := by
      have h1 : (C (μ ^ (m + e + 1)) * D : B[X]) ≠ 0 := mul_ne_zero (C_ne_zero.mpr (hpow _)) hD0
      refine mul_left_cancel₀ h1 ?_
      rw [hNT] at hd1
      simp only [pow_add, pow_one, C_mul] at hd1 ⊢
      linear_combination hd1
    have h2 := congrArg (fun P => P.coeff (i : ℕ)) hSs
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at h2
    have hiT : (i : ℕ) ≤ T0 k h e m := by
      obtain ⟨j, rfl⟩ : ∃ j, h = j + 2 := ⟨h - 2, by omega⟩
      unfold T0
      have : (j + 2 - 1) * m = j * m + m := by rw [show j + 2 - 1 = j + 1 by omega]; ring
      have := i.2; omega
    refine mul_right_cancel₀ (hpow (i : ℕ)) ?_
    rw [h2]
    have : μ ^ T0 k h e m = μ ^ (T0 k h e m - i) * μ ^ (i : ℕ) := by rw [← pow_add, Nat.sub_add_cancel hiT]
    rw [this]; ring

end

/-! ## Leading forms -/

/-- The polynomial equations. -/
noncomputable def feq (K : Type*) [Field K] (k h e m : ℕ) (i : Fin m) : MvPolynomial (Fin m) K := eqn K k h e m 1 MvPolynomial.X i

/-- The leading forms. -/
noncomputable def geq (K : Type*) [Field K] (k h e m : ℕ) (i : Fin m) : MvPolynomial (Fin m) K := eqn K k h e m 0 MvPolynomial.X i

/-- The equations with the parameter `w`. -/
noncomputable def Geq (K : Type*) [Field K] (k h e m : ℕ) (i : Fin m) : (MvPolynomial (Fin m) K)[X] :=
  eqn K k h e m X (fun l => C (MvPolynomial.X l)) i

/-- `x_l ↦ λ^{a_l} x_l`. -/
noncomputable def rho (K : Type*) [Field K] (a : Fin m → ℕ) : MvPolynomial (Fin m) K →ₐ[K] (MvPolynomial (Fin m) K)[X] :=
  MvPolynomial.aeval fun l => X ^ a l * C (MvPolynomial.X l)

omit [CharZero K] in
lemma rho_coeff (a : Fin m → ℕ) (u : MvPolynomial (Fin m) K) (n : ℕ) (β : Fin m →₀ ℕ) :
    ((rho K a u).coeff n).coeff β = if wt a β = n then u.coeff β else 0 := by
  classical
  have hmo : ∀ γ : Fin m →₀ ℕ, rho K a (mo K γ) = X ^ wt a γ * C (mo K γ) := fun γ => by
    unfold rho mo
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    simp only [mul_pow]
    rw [Finset.prod_mul_distrib]
    congr 1
    · simp only [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp only [← C_pow]; rw [← map_prod, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_one, one_mul]
  have key : ∀ γ (c : K), ((rho K a (c • mo K γ)).coeff n).coeff β = if wt a β = n then (c • mo K γ).coeff β else 0 := fun γ c => by
    have h0 : rho K a (c • mo K γ) = X ^ wt a γ * C (c • mo K γ) := by rw [map_smul, hmo, ← mul_smul_comm, smul_C]
    have h1 : (c • mo K γ).coeff β = if γ = β then c else 0 := by
      unfold mo; rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]; split_ifs <;> simp
    rw [h0, coeff_X_pow_mul', coeff_C]
    by_cases h2 : γ = β
    · subst h2
      by_cases h3 : wt a γ = n
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h3]
      · rw [ite_eq_right h3]
        split_ifs with h4 h5
        · omega
        · simp
        · simp
    · rw [h1, ite_eq_right h2, ite_self]
      split_ifs with h4 h5
      · rw [h1, ite_eq_right h2]
      · simp
      · simp
  conv_lhs => rw [u.as_sum]
  conv_rhs => rw [u.as_sum]
  simp only [map_sum, finsetSum_coeff, MvPolynomial.coeff_sum, mo_smul, key]
  split_ifs <;> simp

/-- All terms of the equation have weight `T0 - i`, with `w` of weight `1`. -/
lemma Geq_weight (hk : 1 ≤ k) (hh : 2 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) (i : Fin m) (j : ℕ) (β : Fin m →₀ ℕ)
    (hne : ((Geq K k h e m i).coeff j).coeff β ≠ 0) : j + wt (fun l => m - (l : ℕ)) β = T0 k h e m - i := by
  classical
  let a : Fin m → ℕ := fun l => m - (l : ℕ)
  let Φ : (MvPolynomial (Fin m) K)[X] →+* (MvPolynomial (Fin m) K)[X] := eval₂RingHom (rho K a).toRingHom X
  have hΦC : ∀ u, Φ (C u) = rho K a u := fun u => by simp only [Φ, coe_eval₂RingHom, eval₂_C]; rfl
  have hΦX : Φ X = X := by simp only [Φ, coe_eval₂RingHom, eval₂_X]
  have h1 : Φ (Geq K k h e m i) = X ^ (T0 k h e m - i) * eqn K k h e m (1 : (MvPolynomial (Fin m) K)[X]) (fun l => C (MvPolynomial.X l)) i := by
    unfold Geq
    rw [eqn_map hk he hm Φ (fun c => ?_)]
    · have h2 := eqn_scale (K := K) hk hh he hm (B := (MvPolynomial (Fin m) K)[X]) (μ := X) X_ne_zero 1 (fun l => C (MvPolynomial.X l)) i
      rw [mul_one] at h2
      rw [← h2, hΦX]
      congr 1
      funext l
      rw [hΦC]; unfold rho; rw [MvPolynomial.aeval_X]
    · have h3 : ∀ c : K, algebraMap K (MvPolynomial (Fin m) K)[X] c = C (algebraMap K (MvPolynomial (Fin m) K) c) := fun c => rfl
      rw [h3, hΦC, AlgHom.commutes, h3]
  have h2 : eqn K k h e m (1 : (MvPolynomial (Fin m) K)[X]) (fun l => C (MvPolynomial.X l)) i = C (feq K k h e m i) := by
    unfold feq
    have := eqn_map (K := K) (h := h) hk he hm (C : MvPolynomial (Fin m) K →+* (MvPolynomial (Fin m) K)[X]) (fun c => rfl) 1 MvPolynomial.X i
    rw [map_one] at this; exact this.symm
  rw [h2] at h1
  -- compare the coefficient of `X^{j + wt β}`
  set G := Geq K k h e m i with hG
  have h3 : ((Φ G).coeff (j + wt a β)).coeff β = (G.coeff j).coeff β := by
    have h4 : Φ G = ∑ j' ∈ G.support, rho K a (G.coeff j') * X ^ j' := by
      simp only [Φ, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum]; rfl
    rw [h4, finsetSum_coeff, MvPolynomial.coeff_sum]
    have h5 : ∀ j', ((rho K a (G.coeff j') * X ^ j').coeff (j + wt a β)).coeff β = if j' = j then (G.coeff j).coeff β else 0 := fun j' => by
      rw [coeff_mul_X_pow']
      split_ifs with h6 h7 h7
      · rw [rho_coeff, h7, ite_eq_left (by omega)]
      · rw [rho_coeff, ite_eq_right (by omega)]
      · omega
      · simp
    rw [Finset.sum_congr rfl fun j' _ => h5 j', Finset.sum_ite_eq']
    split_ifs with h6
    · rfl
    · rw [notMem_support_iff.mp h6]; simp
  rw [h1, coeff_X_pow_mul', coeff_C] at h3
  by_contra hcon
  rw [← h3] at hne
  split_ifs at hne with h6 h7
  · exact hcon (by change j + wt a β = _; omega)
  · simp at hne
  · simp at hne

lemma feq_eq (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) (i : Fin m) :
    feq K k h e m i = (Geq K k h e m i).eval 1 ∧ geq K k h e m i = (Geq K k h e m i).coeff 0 := by
  have key : ∀ c : MvPolynomial (Fin m) K, eqn K k h e m c MvPolynomial.X i = (Geq K k h e m i).eval c := fun c => by
    unfold Geq
    have := eqn_map (K := K) (h := h) hk he hm (evalRingHom c) (fun r => by
      have h3 : algebraMap K (MvPolynomial (Fin m) K)[X] r = C (algebraMap K (MvPolynomial (Fin m) K) r) := rfl
      rw [h3, coe_evalRingHom, eval_C]) X (fun l => C (MvPolynomial.X l)) i
    rw [coe_evalRingHom] at this
    rw [this]; simp
  exact ⟨key 1, by rw [coeff_zero_eq_eval_zero]; exact key 0⟩

/-- The leading forms are homogeneous, and the rest has smaller weight. -/
lemma feq_leading (hk : 1 ≤ k) (hh : 2 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) (i : Fin m) :
    MvPolynomial.IsWeightedHomogeneous (fun l : Fin m => m - (l : ℕ)) (geq K k h e m i) (T0 k h e m - i) ∧
      ∀ β, (feq K k h e m i - geq K k h e m i).coeff β ≠ 0 → wt (fun l => m - (l : ℕ)) β < T0 k h e m - i := by
  obtain ⟨h1, h2⟩ := feq_eq (K := K) (h := h) hk he hm i
  constructor
  · intro β hβ
    rw [h2] at hβ
    rw [wt_eq]
    have := Geq_weight hk hh he hm i 0 β hβ
    omega
  · intro β hβ
    have h3 : feq K k h e m i - geq K k h e m i = ∑ j ∈ (Geq K k h e m i).support.erase 0, (Geq K k h e m i).coeff j := by
      have h4 : (Geq K k h e m i).eval 1 = ∑ j ∈ (Geq K k h e m i).support, (Geq K k h e m i).coeff j := by
        rw [eval_eq_sum, Polynomial.sum]; exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]
      rw [h1, h2, h4]
      by_cases h0 : 0 ∈ (Geq K k h e m i).support
      · rw [← Finset.add_sum_erase _ _ h0]; ring
      · rw [Finset.erase_eq_of_notMem h0, notMem_support_iff.mp h0, sub_zero]
    rw [h3, MvPolynomial.coeff_sum] at hβ
    obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    have := Geq_weight hk hh he hm i j β hj'
    have := Finset.ne_of_mem_erase hj
    omega

end DiscreteSmoothing.Count

#print axioms DiscreteSmoothing.Count.eqn_scale
#print axioms DiscreteSmoothing.Count.feq_leading
