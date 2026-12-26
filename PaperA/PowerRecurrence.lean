import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# The power series form of the equation (Theorem 4.2, part (3))

In the variable `X = x²`: `G = ∑ g_j X^j` with `g_0 = 1`, `D = k G + 2 X G' = ∑ d_j X^j`, `W = ∑_{i<k} w_i X^i`. The equation
`E² - X^k G² = D² W` is equivalent to `d_0 = k`, `E² = k² w_0`, `g_j = d_j/(k + 2j)` and the linear recurrence for the `d_j`.
-/

open PowerSeries

namespace DiscreteSmoothing.Limit

/-- `D = k G + 2 X G'`. -/
noncomputable def psD (k : ℕ) (G : ℝ⟦X⟧) : ℝ⟦X⟧ := C (k : ℝ) * G + C 2 * (X * d⁄dX G)

lemma psD_coeff (k : ℕ) (G : ℝ⟦X⟧) (j : ℕ) : coeff j (psD k G) = (k + 2 * j) * coeff j G := by
  cases j with
  | zero => simp [psD]
  | succ j => simp [psD, coeff_succ_X_mul, coeff_derivative]; ring

/-- The equation differentiated and divided by `D`. -/
lemma ps_first_order {k : ℕ} (hk : 1 ≤ k) {G W : ℝ⟦X⟧} {E : ℝ} (h0 : coeff 0 G = 1) :
    C (E ^ 2) - X ^ k * G ^ 2 = psD k G ^ 2 * W ↔
      (E ^ 2 = (k : ℝ) ^ 2 * coeff 0 W ∧ C 2 * d⁄dX (psD k G) * W + psD k G * d⁄dX W + X ^ (k - 1) * G = 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set D := psD (m + 1) G with hD
  have hD0 : coeff 0 D = (m + 1 : ℕ) := by rw [hD, psD_coeff, h0]; simp
  have hDne : D ≠ 0 := by
    intro h
    rw [h] at hD0; simp at hD0; norm_cast at hD0
  -- the derivative of the difference
  have hder : d⁄dX (C (E ^ 2) - X ^ (m + 1) * G ^ 2 - D ^ 2 * W) =
      -(D * (C 2 * d⁄dX D * W + D * d⁄dX W + X ^ m * G)) := by
    have h1 : d⁄dX (X ^ (m + 1) * G ^ 2) = X ^ m * G * D := by
      rw [hD, psD]
      simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel,
        map_natCast, map_ofNat]
      push_cast; ring
    rw [map_sub, map_sub, h1, derivative_C]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_ofNat]
    push_cast; ring
  have hc0 : coeff 0 (C (E ^ 2) - X ^ (m + 1) * G ^ 2 - D ^ 2 * W) = E ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2 * coeff 0 W := by
    have h1 : constantCoeff D = ((m + 1 : ℕ) : ℝ) := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hD0
    simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_pow, constantCoeff_C, constantCoeff_X, h1]
    simp
  rw [← sub_eq_zero]
  constructor
  · intro h
    rw [h] at hder hc0
    rw [map_zero] at hder hc0
    refine ⟨by linarith, ?_⟩
    have := neg_eq_zero.mp hder.symm
    exact (mul_eq_zero.mp this).resolve_left hDne
  · rintro ⟨h1, h2⟩
    have h3 : d⁄dX (C (E ^ 2) - X ^ (m + 1) * G ^ 2 - D ^ 2 * W) = 0 := by
      rw [hder]
      have : C 2 * d⁄dX D * W + D * d⁄dX W + X ^ m * G = 0 := by simpa using h2
      rw [this, mul_zero, neg_zero]
    refine derivative.ext (by rw [h3, map_zero]) ?_
    rw [← coeff_zero_eq_constantCoeff_apply, hc0, h1]; simp

/-- **Theorem 4.2, part (3).** Let `W = ∑_{i<k} w_i X^i`, `G = ∑ g_j X^j` with `g_0 = 1` and `d_j` the coefficients of
`D = k G + 2 X G'` (so `d_0 = k` and `g_j = d_j/(k + 2j)`). Then `E² - X^k G² = D² W` holds if and only if `E² = k² w_0` and for
every `s ≥ 1`: `∑_{i<k, i≤s} (2s - i) w_i d_{s-i} + [s ≥ k] d_{s-k}/(2s-k) = 0`. -/
theorem power_series_recurrence {k : ℕ} (hk : 1 ≤ k) {G : ℝ⟦X⟧} (h0 : coeff 0 G = 1) (w : ℕ → ℝ) (E : ℝ) :
    (coeff 0 (psD k G) = k ∧ ∀ j, coeff j G = coeff j (psD k G) / (k + 2 * j)) ∧
    (C (E ^ 2) - X ^ k * G ^ 2 = psD k G ^ 2 * mk (fun i => if i < k then w i else 0) ↔
      E ^ 2 = (k : ℝ) ^ 2 * w 0 ∧ ∀ s : ℕ, 1 ≤ s →
        ∑ i ∈ (Finset.range (s + 1)).filter (· < k), (2 * (s : ℝ) - i) * w i * coeff (s - i) (psD k G) +
          (if k ≤ s then coeff (s - k) (psD k G) / (2 * s - k) else 0) = 0) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨⟨by rw [psD_coeff, h0]; simp, fun j => ?_⟩, ?_⟩
  · rw [psD_coeff]
    have : (k : ℝ) + 2 * j ≠ 0 := by positivity
    field_simp
  rw [ps_first_order hk h0]
  have hw0 : coeff 0 (mk (fun i => if i < k then w i else 0)) = w 0 := by
    rw [coeff_mk, ite_eq_left (by omega)]
  rw [hw0]
  refine and_congr_right fun _ => ?_
  set D := psD k G with hD
  set W : ℝ⟦X⟧ := mk (fun i => if i < k then w i else 0) with hW
  have hWc : ∀ i, coeff i W = if i < k then w i else 0 := fun i => coeff_mk _ _
  -- the coefficient of `X^s` in the first-order equation is the recurrence at `s + 1`
  have key : ∀ s : ℕ, coeff s (C 2 * d⁄dX D * W + D * d⁄dX W + X ^ (k - 1) * G) =
      ∑ i ∈ (Finset.range (s + 1 + 1)).filter (· < k), (2 * ((s + 1 : ℕ) : ℝ) - i) * w i * coeff (s + 1 - i) D +
        (if k ≤ s + 1 then coeff (s + 1 - k) D / (2 * ((s + 1 : ℕ) : ℝ) - k) else 0) := by
    intro s
    have h1 : coeff s (X ^ (k - 1) * G) = if k ≤ s + 1 then coeff (s + 1 - k) D / (2 * ((s + 1 : ℕ) : ℝ) - k) else 0 := by
      rw [coeff_X_pow_mul']
      by_cases h : k ≤ s + 1
      · have h' : k - 1 ≤ s := by omega
        rw [ite_eq_left h, ite_eq_left h', hD, psD_coeff, show s - (k - 1) = s + 1 - k by omega, Nat.cast_sub h]
        have : (k : ℝ) + 2 * (((s + 1 : ℕ) : ℝ) - k) = 2 * ((s + 1 : ℕ) : ℝ) - k := by ring
        rw [this]
        have h2 : (k : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast h
        have h3 : 2 * ((s + 1 : ℕ) : ℝ) - k ≠ 0 := by linarith
        field_simp
      · have h' : ¬ k - 1 ≤ s := by omega
        rw [ite_eq_right h, ite_eq_right h']
    -- `X (2 D' W + D W')` has the coefficient `∑ (2(s+1) - i) w_i d_{s+1-i}` at `s + 1`
    have h2 : coeff s (C 2 * d⁄dX D * W + D * d⁄dX W) =
        ∑ i ∈ Finset.range (s + 1 + 1), (2 * ((s + 1 : ℕ) : ℝ) - i) * coeff i W * coeff (s + 1 - i) D := by
      have h3 : coeff s (C 2 * d⁄dX D * W) = ∑ i ∈ Finset.range (s + 1 + 1), (2 * (((s + 1 : ℕ) : ℝ) - i)) * coeff i W * coeff (s + 1 - i) D := by
        rw [mul_assoc, coeff_C_mul, mul_comm (d⁄dX D) W, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ _ (s + 1), Finset.mul_sum]
        have : (2 * (((s + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ))) * coeff (s + 1) W * coeff (s + 1 - (s + 1)) D = 0 := by ring
        rw [this, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ s := by have := Finset.mem_range.mp hi; omega
        simp only [coeff_derivative]
        rw [show s - i + 1 = s + 1 - i by omega, Nat.cast_sub hi']
        push_cast; ring
      have h4 : coeff s (D * d⁄dX W) = ∑ i ∈ Finset.range (s + 1 + 1), (i : ℝ) * coeff i W * coeff (s + 1 - i) D := by
        rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ' _ (s + 1)]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [coeff_derivative]
        rw [show s + 1 - (i + 1) = s - i by omega]
        push_cast; ring
      rw [map_add, h3, h4, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [map_add, h1, h2]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hWc]
    split_ifs <;> simp
  constructor
  · intro h s hs
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    rw [← key r, h, map_zero]
  · intro h
    ext s
    rw [key s, map_zero]
    exact h (s + 1) (by omega)

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.power_series_recurrence
