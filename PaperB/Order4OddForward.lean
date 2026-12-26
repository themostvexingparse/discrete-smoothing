import PaperB.Order4Odd
import PaperB.Order2

/-!
# Paper B, Theorem 4.4 (Order four), the case `e = 1`: there are no other solutions in `U`

Paper B, Theorem 4.4, `e = 1` (`k = 4`, `n = 2m + 1`, `b = 2m + 3`): *the solutions in `U` correspond to the odd
`ℓ ∈ (0, b)`.* `Order4Odd.lean` constructs the `m + 1` solutions `Q_i` (`ℓ = b - 2i`). Here, over `ℂ`:

* `T_eq_one`: if `T_b(c) = 1` then `c = cos(2iπ/b)` for some `0 ≤ i ≤ m + 1`;
* `order_four_odd_forward`: every solution in `U` (with `m ≥ 1`) is one of the `Q_i`;
* `order_four_odd_U`: the solutions in `U` are exactly the `Q_i`, `1 ≤ i ≤ m + 1`, and they are pairwise different,
  so `|U| = m + 1` without Theorem 4.1.

The proof is the paper's: with `A = t²(t - 1)Q²` and `A - μ = D₁² H₁` (`EvenClass2Odd.lean`), `P = 2A/μ - 1` has
`P² - 1 = γ(t - 1)(t - β)(tQD₁)²`, so `P = ±T_b(ℓ(t))` by Lemma 2.7 (`chebyshev_path`); `P(1) = -1` fixes the sign,
and `P(0) = -1` gives `T_b(c) = 1` for `c = ℓ(0)`.

Not in Lean: the identification of the extremal solution (`ℓ = 1`), and the orbits and fields.
-/

open Polynomial
open Polynomial.Chebyshev (T T_eval_one natDegree_T map_T)

namespace PaperB.Order4Odd

/-- The complex solutions of `T_b(c) = 1`, `b = 2m + 3`, are the `cos(2iπ/b)`, `i ≤ m + 1`. -/
lemma T_eq_one {m : ℕ} {c : ℂ} (h : (T ℂ (2 * m + 3 : ℕ)).eval c = 1) :
    ∃ i ≤ m + 1, c = (xr (2 * m + 3) i : ℂ) := by
  set b := 2 * m + 3 with hb
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbz : (0 : ℤ) < b := by omega
  obtain ⟨θ, rfl⟩ := Complex.cos_surjective c
  rw [Polynomial.Chebyshev.T_complex_cos] at h
  obtain ⟨n, hn⟩ := Complex.cos_eq_one_iff.mp h
  have hθ : θ = n * (2 * Real.pi) / b := by
    rw [eq_div_iff hb0, hn]
    push_cast
    ring
  set r := n % (b : ℤ) with hr
  set q := n / (b : ℤ) with hq
  have hnrq : n = r + b * q := by have := Int.emod_def n (b : ℤ); rw [hr, hq]; linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
  have hrb : r < b := Int.emod_lt_of_pos n hbz
  have hcos : Complex.cos θ = Complex.cos (r * (2 * Real.pi) / b) := by
    rw [hθ, hnrq]
    have : ((r + b * q : ℤ) : ℂ) * (2 * Real.pi) / b = r * (2 * Real.pi) / b + (q : ℤ) * (2 * Real.pi) := by
      push_cast
      field_simp
    rw [this, Complex.cos_add_int_mul_two_pi]
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = r := ⟨r.toNat, Int.toNat_of_nonneg hr0⟩
  by_cases h2 : 2 * r < b
  · refine ⟨i, by omega, ?_⟩
    rw [hcos, xr, Complex.ofReal_cos, ← hi]
    congr 1
    push_cast
    ring
  · refine ⟨b - i, by omega, ?_⟩
    rw [hcos, xr, Complex.ofReal_cos, ← hi]
    have hib : i ≤ b := by omega
    have : ((i : ℤ) : ℂ) * (2 * Real.pi) / b = -(((2 * ((b - i : ℕ) : ℝ) * Real.pi / b : ℝ) : ℂ)) + 2 * Real.pi := by
      push_cast [Nat.cast_sub hib]
      field_simp
      ring
    rw [this, Complex.cos_add_two_pi, Complex.cos_neg]

/-- `linR c` over `ℂ` is `lin c`. -/
lemma linR_map (c : ℝ) : (linR c).map (algebraMap ℝ ℂ) = lin (c : ℂ) := by
  simp [linR, lin]

/-- **Every solution in `U` is one of the `Q_i`.** -/
theorem order_four_odd_forward {m : ℕ} (hm : 1 ≤ m) {Q : ℂ[X]}
    (hQ : IsSolution 4 4 1 m Q ∧ InUOdd 2 Q) :
    ∃ i ∈ Finset.Icc 1 (m + 1), Q = (Qodd m i).map (algebraMap ℝ ℂ) := by
  classical
  obtain ⟨⟨hmon, hdeg, H, L, hs⟩, hU⟩ := hQ
  obtain ⟨μ, H₁, hH, hL⟩ := half_of_class2_odd (a := 2) (by norm_num) hm hmon hdeg hs hU
  obtain ⟨hL0, -⟩ := a2 (k := 4) (h := 4) (e := 1) (m := m) (by norm_num) (by norm_num) (by norm_num) hm hmon hdeg hs
  have hμ : μ ≠ 0 := by rintro rfl; exact hL0 (by rw [hL]; ring)
  set b := 2 * m + 3 with hb
  set A := Ahalf 2 Q with hA
  set D₁ := Dhalf 2 Q with hD₁
  set S := X * Q * D₁ with hS
  have hQ0 : Q ≠ 0 := hmon.ne_zero
  have hAX : A = X ^ 2 * (X - 1) * Q ^ 2 := rfl
  have hX1 : (X - 1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ)
  have hX1d : (X - 1 : ℂ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℂ)
  have hA0 : A ≠ 0 := by
    rw [hAX]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) hX1) (pow_ne_zero _ hQ0)
  have hAdeg : A.natDegree = b := by
    rw [hAX, natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hX1) (pow_ne_zero _ hQ0),
      natDegree_mul (pow_ne_zero _ X_ne_zero) hX1, natDegree_pow, natDegree_pow, natDegree_X, hX1d, hdeg]
    omega
  have hSA : S = derivative A := by
    rw [hS, hA, derivative_Ahalf (by norm_num)]
    simp only [Nat.add_one_sub_one, pow_one]
    rfl
  have hSdeg : S.natDegree = b - 1 := by rw [hSA, natDegree_derivative, hAdeg]
  have hS0 : S ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hSdeg
    omega
  have hD0 : D₁ ≠ 0 := fun h0 => hS0 (by rw [hS, h0, mul_zero])
  have hDdeg : D₁.natDegree = m + 1 := by
    have := hSdeg
    rw [hS, natDegree_mul (mul_ne_zero X_ne_zero hQ0) hD0, natDegree_mul X_ne_zero hQ0, natDegree_X, hdeg] at this
    omega
  have hH0 : H₁ ≠ 0 := by
    rintro rfl
    rw [mul_zero, sub_eq_zero] at hH
    have := congrArg natDegree hH
    rw [hAdeg, natDegree_C] at this
    omega
  have hHdeg : H₁.natDegree = 1 := by
    have := congrArg natDegree hH
    rw [natDegree_sub_C, hAdeg, natDegree_mul (pow_ne_zero 2 hD0) hH0, natDegree_pow, hDdeg] at this
    omega
  set γ := H₁.coeff 1 with hγdef
  have hγ : γ ≠ 0 := by
    have : H₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hH0
    rwa [leadingCoeff, hHdeg] at this
  set β := -(H₁.coeff 0) / γ with hβdef
  have hHform : H₁ = C γ * (X - C β) := by
    have e : γ * β = -(H₁.coeff 0) := by rw [hβdef]; field_simp
    rw [mul_sub, ← map_mul, e, map_neg, sub_neg_eq_add]
    exact eq_X_add_C_of_natDegree_le_one hHdeg.le
  have hA1 : A.eval 1 = 0 := by simp [hAX]
  have hA00 : A.eval 0 = 0 := by simp [hAX]
  have hβ : β ≠ 1 := by
    intro h1
    have := congrArg (eval 1) hH
    rw [eval_sub, eval_C, hA1, eval_mul, eval_pow, hHform, eval_mul, eval_C, eval_sub, eval_X, eval_C, h1,
      sub_self, mul_zero, mul_zero] at this
    exact hμ (by linear_combination -this)
  -- `P = 2A/μ - 1`
  set P := C (2 / μ) * A - 1 with hPdef
  have hCA : (C (2 / μ) * A).natDegree = b := by rw [natDegree_C_mul (div_ne_zero two_ne_zero hμ), hAdeg]
  have hPdeg : P.natDegree = b := by
    rw [hPdef, natDegree_sub_eq_left_of_natDegree_lt (by rw [hCA, natDegree_one]; omega), hCA]
  set γ' := 4 * γ / μ ^ 2 with hγ'def
  have hP : P ^ 2 - 1 = C γ' * (X - C 1) * (X - C β) * S ^ 2 := by
    have e1 : C (2 / μ) * C μ = (2 : ℂ[X]) := by rw [← map_mul, div_mul_cancel₀ _ hμ]; rfl
    have e2 : C γ' = C (2 / μ) ^ 2 * C γ := by
      rw [← map_pow, ← map_mul]; congr 1; rw [hγ'def]; ring
    have hH' : A - C μ = D₁ ^ 2 * (C γ * (X - C β)) := by rw [← hHform]; exact hH
    rw [e2, hPdef, hS, map_one]
    rw [hAX] at hH' ⊢
    linear_combination (C (2 / μ) ^ 2 * (X ^ 2 * (X - 1) * Q ^ 2)) * hH' +
      (C (2 / μ) * (X ^ 2 * (X - 1) * Q ^ 2)) * e1
  have hcp := chebyshev_path P S γ' 1 β (by omega) (Ne.symm hβ) (by rw [hSdeg, hPdeg]) hP
  rw [hPdeg] at hcp
  set c := -((1 + β) / (1 - β)) with hcdef
  have h1β : (1 : ℂ) - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have hell : ell (1 : ℂ) β = lin c := by
    have e : (2 : ℂ) / (1 - β) = 1 - c := by rw [hcdef]; field_simp; ring
    rw [ell, lin, e, hcdef, map_neg]
    ring
  rw [hell] at hcp
  have hP1 : P.eval 1 = -1 := by simp [hPdef, hA1]
  have hP0 : P.eval 0 = -1 := by simp [hPdef, hA00]
  have hPm : P = -(T ℂ b).comp (lin c) := by
    rcases hcp with h | h
    · exfalso
      rw [h, eval_comp, eval_lin] at hP1
      simp only [mul_one, add_sub_cancel] at hP1
      rw [T_eval_one] at hP1
      norm_num at hP1
    · exact h
  have hTc : (T ℂ b).eval c = 1 := by
    rw [hPm, eval_neg, eval_comp, eval_lin, mul_zero, add_zero] at hP0
    linear_combination -hP0
  obtain ⟨i, hi, hci⟩ := T_eq_one hTc
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [xr_zero, Complex.ofReal_one] at hci
    have : lin c = 1 := by simp [lin, hci]
    rw [this, comp_one] at hPm
    have := hPdeg
    rw [hPm, natDegree_neg, natDegree_C] at this
    omega
  have hiI : i ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, hi⟩
  refine ⟨i, hiI, ?_⟩
  -- compare with `Q_i`
  obtain ⟨μ', hμ', H', hH', hA', -⟩ := order_four_odd_real m hiI
  set Qi := (Qodd m i).map (algebraMap ℝ ℂ) with hQi
  have hA'c : Ahalf 2 Qi = C ((μ' : ℂ) / 2) * (1 - (T ℂ b).comp (lin c)) := by
    have := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hA'
    rw [Ahalf_map, Polynomial.map_mul, map_C, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_comp,
      map_T, linR_map, ← hci] at this
    rw [this]
    simp
    exact Or.inl rfl
  have hAc : A = C (μ / 2) * (1 - (T ℂ b).comp (lin c)) := by
    have e : C (μ / 2) * C (2 / μ) = (1 : ℂ[X]) := by rw [← map_mul, show μ / 2 * (2 / μ) = 1 by field_simp, map_one]
    rw [hPm] at hPdef
    linear_combination (-(C (μ / 2))) * hPdef - A * e
  have hμ'0 : (μ' : ℂ) ≠ 0 := by exact_mod_cast hμ'
  have hrel : A = C (μ / μ') * Ahalf 2 Qi := by
    rw [hAc, hA'c, ← mul_assoc, ← map_mul]
    congr 2
    field_simp
  have hQimon : Qi.Monic := (monic_Qodd m i).map _
  -- cancel `t²(t - 1)`
  have hsq : Q ^ 2 = C (μ / μ') * Qi ^ 2 := by
    have hne : (X ^ 2 * (X - 1) : ℂ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero 1)
    apply mul_left_cancel₀ hne
    have := hrel
    rw [hAX, Ahalf] at this
    linear_combination this
  have hlc := congrArg leadingCoeff hsq
  rw [leadingCoeff_pow, hmon.leadingCoeff, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow,
    hQimon.leadingCoeff] at hlc
  simp only [one_pow, mul_one] at hlc
  rw [← hlc, map_one, one_mul] at hsq
  have hfac : (Q - Qi) * (Q + Qi) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hQe : Q = -Qi := eq_neg_of_add_eq_zero_left h
    have := hmon.leadingCoeff
    rw [hQe, leadingCoeff_neg, hQimon.leadingCoeff] at this
    norm_num at this

/-- **Paper B, Theorem 4.4, `e = 1`, the set `U`**: for `m ≥ 1`, the solutions in `U` are exactly the `m + 1`
polynomials `Q_i`, `1 ≤ i ≤ m + 1` (the odd `ℓ = b - 2i ∈ (0, b)`), and they are pairwise different. -/
theorem order_four_odd_U {m : ℕ} (hm : 1 ≤ m) :
    (∀ Q : ℂ[X], (IsSolution 4 4 1 m Q ∧ InUOdd 2 Q) ↔
      ∃ i ∈ Finset.Icc 1 (m + 1), Q = (Qodd m i).map (algebraMap ℝ ℂ)) ∧
    ∀ i ∈ Finset.Icc 1 (m + 1), ∀ i' ∈ Finset.Icc 1 (m + 1),
      (Qodd m i).map (algebraMap ℝ ℂ) = (Qodd m i').map (algebraMap ℝ ℂ) → i = i' := by
  refine ⟨fun Q => ⟨order_four_odd_forward hm, ?_⟩, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(order_four_odd m hi).1, (order_four_odd m hi).2.1⟩
  · intro i hi i' hi' h
    obtain ⟨-, -, μ, -, ⟨H, hs⟩, -, hY⟩ := order_four_odd m hi
    obtain ⟨⟨hmon', hdeg', -⟩, -, μ', -, ⟨H', hs'⟩, -, hY'⟩ := order_four_odd m hi'
    rw [← h] at hs' hY' hmon' hdeg'
    have hLL := L_unique (k := 4) (h := 4) (e := 1) (by norm_num) le_rfl hm hmon' hdeg' hs hs'
    rw [hLL, hY'] at hY
    exact Y_odd_injective m hi hi' (by exact_mod_cast hY.symm)

end PaperB.Order4Odd

#print axioms PaperB.Order4Odd.T_eq_one
#print axioms PaperB.Order4Odd.order_four_odd_forward
#print axioms PaperB.Order4Odd.order_four_odd_U
