import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Paper B, Lemma 2.7 (Paths are Chebyshev)

Paper B, Lemma 2.7: *Let `P ∈ ℂ[t]` have degree `b ≥ 1`, and suppose `P² - 1 = γ (t - α)(t - β) S(t)²` with `α ≠ β`
and `deg S = b - 1`. Let `x = ℓ(t)` be the affine map with `ℓ(α) = 1`, `ℓ(β) = -1`. Then `P = ± T_b(ℓ(t))`, where
`T_b(cos θ) = cos bθ`.*

We prove it over any field `K` of characteristic zero (in particular `ℂ`). `T K b` is Mathlib's Chebyshev polynomial of
the first kind, which satisfies `T_b(cos θ) = cos bθ` (`Polynomial.Chebyshev.T_real_cos`). The affine map with
`ℓ(α) = 1` and `ℓ(β) = -1` is `ℓ(t) = (2t - (α + β)) / (α - β)`; `chebyshev_path_ell` checks the two values.

The proof follows the paper: `S ∣ P'`, so `P' = κ S`; comparing leading coefficients gives
`(t - α)(t - β) P'² = b² (P² - 1)`; in the variable `x` this is `(x² - 1) P'² = b² (P² - 1)`, whose derivative is
the Chebyshev equation; its polynomial solutions are the multiples of `T_b`.
-/

open Polynomial
open Polynomial.Chebyshev (T T_eval_one leadingCoeff_T natDegree_T
  one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T)

namespace PaperB

variable {K : Type*} [Field K] [CharZero K]

/-- The Chebyshev differential operator `(1 - X²) P'' - X P' + b² P`. -/
noncomputable def chebOp (b : ℕ) (P : K[X]) : K[X] :=
  (1 - X ^ 2) * derivative (derivative P) - X * derivative P + C ((b : K) ^ 2) * P

lemma chebOp_coeff (b : ℕ) (P : K[X]) (j : ℕ) :
    (chebOp b P).coeff j =
      ((j : K) + 2) * ((j : K) + 1) * P.coeff (j + 2) + ((b : K) ^ 2 - (j : K) ^ 2) * P.coeff j := by
  have e1 : (1 - X ^ 2) * derivative (derivative P) =
      derivative (derivative P) - derivative (derivative P) * X ^ 2 := by ring
  have e2 : X * derivative P = derivative P * X := by ring
  simp only [chebOp, e1, e2, coeff_add, coeff_sub, coeff_C_mul]
  rcases j with _ | _ | j
  · simp [coeff_derivative]
    ring
  · simp [coeff_derivative, coeff_mul_X, coeff_mul_X_pow']
    ring
  · simp only [coeff_derivative, coeff_mul_X, coeff_mul_X_pow', show 2 ≤ j + 1 + 1 by omega, ite_true,
      show j + 1 + 1 - 2 = j by omega]
    push_cast
    ring

omit [CharZero K] in
lemma chebOp_T (b : ℕ) : chebOp b (T K b) = 0 := by
  have h := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := K) (b : ℤ)
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply] at h
  simp only [chebOp, h, map_pow, map_natCast]
  push_cast
  ring

omit [CharZero K] in
lemma chebOp_sub_C_mul (b : ℕ) (P R : K[X]) (c : K) :
    chebOp b (P - C c * R) = chebOp b P - C c * chebOp b R := by
  simp only [chebOp, derivative_sub, derivative_C_mul]
  ring

/-- A nonzero polynomial solution of the Chebyshev equation of index `b` has degree `b`. -/
lemma natDegree_of_chebOp_eq_zero {b : ℕ} {R : K[X]} (hR : R ≠ 0) (h : chebOp b R = 0) :
    R.natDegree = b := by
  have hc := chebOp_coeff b R R.natDegree
  rw [h, coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < R.natDegree + 2), mul_zero,
    zero_add] at hc
  have hlc : R.coeff R.natDegree ≠ 0 := by
    rw [← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hR
  have hsq : ((b : K)) ^ 2 = ((R.natDegree : ℕ) : K) ^ 2 := by
    have := (mul_eq_zero.mp hc.symm).resolve_right hlc
    linear_combination this
  have hsq' : b ^ 2 = R.natDegree ^ 2 := by exact_mod_cast hsq
  exact ((Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0)) hsq').symm

/-- The polynomial solutions of the Chebyshev equation of index `b` are the multiples of `T_b`. -/
lemma eq_C_mul_T_of_chebOp_eq_zero {b : ℕ} {P : K[X]} (h : chebOp b P = 0) :
    ∃ c : K, P = C c * T K b := by
  have hTdeg : (T K b).natDegree = b := by
    rw [natDegree_T]
    simp
  have hT : (T K b).coeff b ≠ 0 := by
    have : (T K b).coeff b = (T K b).leadingCoeff := by rw [leadingCoeff, hTdeg]
    rw [this, leadingCoeff_T]
    exact pow_ne_zero _ two_ne_zero
  refine ⟨P.coeff b / (T K b).coeff b, ?_⟩
  set R := P - C (P.coeff b / (T K b).coeff b) * T K b with hRdef
  have hR0 : chebOp b R = 0 := by rw [hRdef, chebOp_sub_C_mul, h, chebOp_T, mul_zero, sub_zero]
  have hRb : R.coeff b = 0 := by
    rw [hRdef, coeff_sub, coeff_C_mul]
    field_simp
    ring
  by_contra hne
  have hR : R ≠ 0 := by
    intro h0
    apply hne
    exact sub_eq_zero.mp (hRdef ▸ h0)
  have hdeg := natDegree_of_chebOp_eq_zero hR hR0
  have : R.leadingCoeff = 0 := by rw [leadingCoeff, hdeg, hRb]
  exact hR (leadingCoeff_eq_zero.mp this)

/-- `(1 - x²) T_b'(x)² = b² (1 - T_b(x)²)`, used for the values `Y` at orders two and four. -/
lemma one_sub_X_sq_mul_derivative_T_sq (b : ℕ) :
    (1 - X ^ 2) * derivative (T K b) ^ 2 = C ((b : K) ^ 2) * (1 - T K b ^ 2) := by
  set g : K[X] := (1 - X ^ 2) * derivative (T K b) ^ 2 - C ((b : K) ^ 2) * (1 - T K b ^ 2) with hg
  have hd : derivative g = C 2 * derivative (T K b) * chebOp b (T K b) := by
    simp only [hg, chebOp, derivative_mul, derivative_sub, derivative_sq, derivative_one, derivative_X,
      derivative_C, zero_mul, zero_add, zero_sub, mul_one]
    ring
  rw [chebOp_T, mul_zero] at hd
  have hc := eq_C_of_derivative_eq_zero hd
  have h1 : g.eval 1 = 0 := by simp [hg, T_eval_one]
  have h0 : g = 0 := by
    rw [hc, eval_C] at h1
    rw [hc, h1, map_zero]
  exact sub_eq_zero.mp h0

/-- The affine map of Lemma 2.7. -/
noncomputable def ell (α β : K) : K[X] := C (2 / (α - β)) * X - C ((α + β) / (α - β))

omit [CharZero K] in
/-- `ℓ(α) = 1` and `ℓ(β) = -1`. -/
lemma chebyshev_path_ell {α β : K} (h : α ≠ β) : (ell α β).eval α = 1 ∧ (ell α β).eval β = -1 := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr h
  simp only [ell, eval_sub, eval_mul, eval_C, eval_X]
  constructor <;> field_simp <;> ring

/-- **Paper B, Lemma 2.7 (Paths are Chebyshev).** Over a field of characteristic zero: if `P` has degree `b ≥ 1`,
`P² - 1 = γ (X - α)(X - β) S²` with `α ≠ β` and `deg S = b - 1`, then `P = T_b ∘ ℓ` or `P = -(T_b ∘ ℓ)`, where `ℓ` is
the affine map with `ℓ(α) = 1`, `ℓ(β) = -1`. This is the statement of the paper. -/
theorem chebyshev_path (P S : K[X]) (γ α β : K) (hb : 1 ≤ P.natDegree) (hαβ : α ≠ β)
    (hS : S.natDegree = P.natDegree - 1)
    (h : P ^ 2 - 1 = C γ * (X - C α) * (X - C β) * S ^ 2) :
    P = (T K P.natDegree).comp (ell α β) ∨ P = -(T K P.natDegree).comp (ell α β) := by
  set b := P.natDegree with hbdef
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hbdef
    omega
  -- `γ ≠ 0` and `S ≠ 0`, since otherwise `P² = 1`
  have hP2deg : (P ^ 2 - 1).natDegree = 2 * b := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_pow] <;> simp <;> omega
  have hγS : γ ≠ 0 ∧ S ≠ 0 := by
    constructor <;> intro h0 <;> rw [h0] at h <;> simp at h <;> rw [h] at hP2deg <;> simp at hP2deg <;> omega
  obtain ⟨hγ, hS0⟩ := hγS
  -- Step 1: `S ∣ P'`
  have hdvd2 : S ^ 2 ∣ P ^ 2 - 1 := ⟨C γ * (X - C α) * (X - C β), by rw [h]; ring⟩
  have hdvd1 : S ∣ C 2 * P * derivative P := by
    have := pow_sub_one_dvd_derivative_of_pow_dvd hdvd2
    simpa [derivative_sq] using this
  have hcop : IsCoprime S P := by
    refine ⟨-(C γ * (X - C α) * (X - C β) * S), P, ?_⟩
    linear_combination h
  have hSd : S ∣ derivative P := by
    have h' : S ∣ P * (C 2 * derivative P) := by
      have : C 2 * P * derivative P = P * (C 2 * derivative P) := by ring
      rwa [this] at hdvd1
    have h'' := hcop.dvd_of_dvd_mul_left h'
    exact (IsUnit.dvd_mul_left (isUnit_C.mpr (IsUnit.mk0 2 two_ne_zero))).mp h''
  -- Step 2: `P' = S κ` with a constant `κ`
  obtain ⟨W, hW⟩ := hSd
  have hPd0 : derivative P ≠ 0 := by
    rw [Ne, derivative_eq_zero]
    omega
  have hW0 : W ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hW
    exact hPd0 hW
  have hWdeg : W.natDegree = 0 := by
    have := congrArg natDegree hW
    rw [natDegree_mul hS0 hW0, natDegree_derivative, hS] at this
    omega
  set κ := W.coeff 0 with hκ
  have hWC : W = C κ := eq_C_of_natDegree_eq_zero hWdeg
  -- Step 3: `(X - α)(X - β) P'² = b² (P² - 1)`
  have hE : C γ * ((X - C α) * (X - C β) * derivative P ^ 2) = C (κ ^ 2) * (P ^ 2 - 1) := by
    rw [hW, hWC, h, map_pow]
    ring
  have hlcA : ((X - C α) * (X - C β) : K[X]).leadingCoeff = 1 := by
    rw [leadingCoeff_mul, leadingCoeff_X_sub_C, leadingCoeff_X_sub_C, one_mul]
  have hlcPd : (derivative P).leadingCoeff = P.leadingCoeff * (b : K) := by
    rw [leadingCoeff, natDegree_derivative, coeff_derivative, leadingCoeff]
    rw [show P.natDegree - 1 + 1 = P.natDegree by omega]
    congr 1
    rw [← hbdef]
    push_cast [show 1 ≤ b from hb]
    ring
  have hlcP2 : (P ^ 2 - 1).leadingCoeff = P.leadingCoeff ^ 2 := by
    rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_pow]
    rw [degree_one, degree_pow, degree_eq_natDegree hP0, nsmul_eq_mul]
    exact_mod_cast (by omega : 0 < 2 * b)
  have hμ : κ ^ 2 = γ * (b : K) ^ 2 := by
    have := congrArg leadingCoeff hE
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_pow, hlcA, hlcPd, leadingCoeff_C, leadingCoeff_mul,
      leadingCoeff_C, hlcP2] at this
    have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have hl2 : P.leadingCoeff ^ 2 ≠ 0 := pow_ne_zero 2 hl
    apply mul_right_cancel₀ hl2
    linear_combination -this
  have hkey : (X - C α) * (X - C β) * derivative P ^ 2 = C ((b : K) ^ 2) * (P ^ 2 - 1) := by
    have h2 : C γ * ((X - C α) * (X - C β) * derivative P ^ 2) = C γ * (C ((b : K) ^ 2) * (P ^ 2 - 1)) := by
      rw [hE, hμ, map_mul]
      ring
    exact mul_left_cancel₀ (by simpa using hγ) h2
  -- Step 4: change of variable `t = ν(x)`
  set a := (α - β) / 2 with ha
  set c₀ := (α + β) / 2 with hc₀
  set ν : K[X] := C a * X + C c₀ with hν
  have ha0 : a ≠ 0 := div_ne_zero hab two_ne_zero
  have hνℓ : ν.comp (ell α β) = X := by
    have e1 : a * (2 / (α - β)) = 1 := by rw [ha]; field_simp
    have e2 : c₀ - a * ((α + β) / (α - β)) = 0 := by rw [ha, hc₀]; field_simp; ring
    calc ν.comp (ell α β) = C (a * (2 / (α - β))) * X + C (c₀ - a * ((α + β) / (α - β))) := by
          simp only [hν, ell, add_comp, mul_comp, C_comp, X_comp, map_mul, map_sub]
          ring
      _ = X := by rw [e1, e2]; simp
  have hAν : (X.comp ν - C α) * (X.comp ν - C β) = C (a ^ 2) * (X ^ 2 - 1) := by
    have e1 : C c₀ - C α = -C a := by rw [← map_sub, ← map_neg]; congr 1; rw [ha, hc₀]; ring
    have e2 : C c₀ - C β = C a := by rw [← map_sub]; congr 1; rw [ha, hc₀]; ring
    rw [X_comp, hν, add_sub_assoc, add_sub_assoc, e1, e2, map_pow]
    ring
  set Pt := P.comp ν with hPt
  have hνdeg : ν.natDegree = 1 := by
    rw [hν, natDegree_add_C, natDegree_C_mul_X a ha0]
  have hPtdeg : Pt.natDegree = b := by
    rw [hPt, natDegree_comp, hνdeg, mul_one]
  have hdPt : derivative Pt = C a * (derivative P).comp ν := by
    rw [hPt, derivative_comp, hν]
    simp
  have hkey' : (X ^ 2 - 1) * derivative Pt ^ 2 = C ((b : K) ^ 2) * (Pt ^ 2 - 1) := by
    have := congrArg (fun q => q.comp ν) hkey
    simp only [mul_comp, pow_comp, sub_comp, one_comp, C_comp] at this
    rw [hAν] at this
    rw [hdPt, hPt, ← this, map_pow]
    ring
  -- Step 5: the Chebyshev equation for `Pt`
  have hdiff := congrArg derivative hkey'
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_one,
    derivative_C, zero_mul, zero_add, sub_zero, mul_one, Nat.reduceSub, pow_one] at hdiff
  have hcheb0 : C (2 : K) * derivative Pt * chebOp b Pt = 0 := by
    simp only [chebOp]
    have h2 : (C ((2 : ℕ) : K) : K[X]) = C 2 := by norm_num
    simp only [Nat.cast_ofNat] at hdiff
    linear_combination (-1 : K[X]) * hdiff
  have hdPt0 : derivative Pt ≠ 0 := by
    rw [Ne, derivative_eq_zero, hPtdeg]
    omega
  have hcheb : chebOp b Pt = 0 := by
    rcases mul_eq_zero.mp hcheb0 with h0 | h0
    · exfalso
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact two_ne_zero (C_eq_zero.mp h1)
      · exact hdPt0 h1
    · exact h0
  -- Step 6: `Pt = c T_b` with `c = ± 1`
  obtain ⟨c, hc⟩ := eq_C_mul_T_of_chebOp_eq_zero hcheb
  have hc1 : c * c = 1 := by
    have := congrArg (fun q => q.eval 1) hkey'
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C] at this
    rw [hc] at this
    simp only [eval_mul, eval_C, T_eval_one, mul_one] at this
    have hb0 : ((b : K)) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    have : c ^ 2 - 1 = 0 := by
      have h3 : (b : K) ^ 2 * (c ^ 2 - 1) = 0 := by linear_combination -this
      exact (mul_eq_zero.mp h3).resolve_left hb0
    linear_combination this
  -- Step 7: back to `t`
  have hback : P = C c * (T K b).comp (ell α β) := by
    have : Pt.comp (ell α β) = P := by rw [hPt, comp_assoc, hνℓ, comp_X]
    rw [← this, hc, mul_comp, C_comp]
  rcases mul_self_eq_one_iff.mp hc1 with rfl | rfl
  · left
    rw [hback, map_one, one_mul]
  · right
    rw [hback, map_neg, map_one, neg_one_mul]

end PaperB

#print axioms PaperB.chebyshev_path
#print axioms PaperB.chebyshev_path_ell
