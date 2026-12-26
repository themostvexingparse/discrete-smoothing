import SmoothingCore.OrderedField
import SmoothingCore.Lagrange
import SmoothingCore.PolyAlg
import SmoothingCore.Recurrence
import SmoothingCore.ZolotarevAlg

/-!
# Axiom Audit for All Lean 4.36.0 Core Formalizations (`VerifyAll.lean`)

Prints the axioms depended on by every major theorem in the Lean core formalization.
Expected output: ONLY `propext`, `Classical.choice`, `Quot.sound` (or no axioms at all).
No `sorryAx`, no custom `axiom`, no `Lean.ofReduceBool` / `native_decide`.
-/

-- OrderedField & Poly foundations
#print axioms SmoothingCore.fofNat_pos
#print axioms SmoothingCore.sumRange_eq_zero_of_nonpos
#print axioms SmoothingCore.Poly.deriv_mul
#print axioms SmoothingCore.Poly.deriv_pow
#print axioms SmoothingCore.Poly.deriv_eq_zero_iff
#print axioms SmoothingCore.Poly.divMod_exists
#print axioms SmoothingCore.Poly.divMod_unique
#print axioms SmoothingCore.Poly.factor_theorem
#print axioms SmoothingCore.Poly.eq_zero_of_roots
#print axioms SmoothingCore.Poly.double_root_divides

-- Section 2: Lagrange interpolation, sharp bound & strict uniqueness (both classes)
#print axioms SmoothingCore.lagrange_interp_zero
#print axioms SmoothingCore.lagrangeWeight_sign
#print axioms SmoothingCore.equioscillation_uniqueness
#print axioms SmoothingCore.class1_sharp_bound_and_uniqueness
#print axioms SmoothingCore.class2_sharp_bound_and_uniqueness

-- Section 1 & 3: Chebyshev bijection, derivative factorization, exact division, root recovery
#print axioms SmoothingCore.chebT_hasDeg
#print axioms SmoothingCore.chebT_repr_exists
#print axioms SmoothingCore.chebT_repr_unique
#print axioms SmoothingCore.chebT_eval_zero_sum
#print axioms SmoothingCore.deriv_F_e0
#print axioms SmoothingCore.deriv_F_e1
#print axioms SmoothingCore.D_e0_hasDeg
#print axioms SmoothingCore.D_e1_hasDeg
#print axioms SmoothingCore.deriv_remainder_factor
#print axioms SmoothingCore.S_eq_zero_iff_R_const
#print axioms SmoothingCore.degLe_S
#print axioms SmoothingCore.double_roots_prod_divides
#print axioms SmoothingCore.root_recovery_class1
#print axioms SmoothingCore.root_recovery_class2

-- Section 5: Fixed-dimension (k - 1)-unknown recurrence equivalence for Class 1
#print axioms SmoothingCore.ode_iff_const_remainder
#print axioms SmoothingCore.deriv_prod_coeff
#print axioms SmoothingCore.ode_lhs_coeff_desc
#print axioms SmoothingCore.ode_iff_recurrence
#print axioms SmoothingCore.level_from_vk
#print axioms SmoothingCore.vk_neg_of_level_pos
#print axioms SmoothingCore.V_eval_one_iff

-- Theorems A & B: Zolotarev elliptic algebraic identities (k = 4 Class 1, k = 8 Class 2)
#print axioms SmoothingCore.zolotarev_double_zero_taylor
#print axioms SmoothingCore.zolotarev_quadruple_zero_taylor
#print axioms SmoothingCore.zolotarev_distance_identities
#print axioms SmoothingCore.zolotarev_modulus_recovery
