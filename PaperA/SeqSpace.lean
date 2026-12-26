import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

/-!
# Operators on the space of bounded sequences

* `compact_of_decay`: a bounded operator `U` with `(t + 1) |U x (t)| ≤ K ‖x‖` is compact.
* `isUnit_of_injective`: if `T = S + U` with `‖S - 2‖ < 2`, `U` compact and `T` injective, then `T` is invertible.
* `pull`: the operator `x ↦ (t ↦ c t * x (f t))` for a bounded sequence `c`.
-/

open BoundedContinuousFunction Filter Topology

namespace DiscreteSmoothing.Limit

/-- Bounded real sequences with the supremum norm. -/
abbrev Seq := ℕ →ᵇ ℝ

theorem isUnit_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (S U : E →L[ℝ] E)
    (hS : ‖S - (2 : ℝ) • (1 : E →L[ℝ] E)‖ < 2) (hU : IsCompactOperator U) (hinj : ∀ x, (S + U) x = 0 → x = 0) : IsUnit (S + U) := by
  -- `S` is invertible
  have hSu : IsUnit S := by
    have h2 : (1 : E →L[ℝ] E) - (1 / 2 : ℝ) • S = (-(1 / 2) : ℝ) • (S - (2 : ℝ) • (1 : E →L[ℝ] E)) := by module
    have h1 : ‖(1 : E →L[ℝ] E) - (1 / 2 : ℝ) • S‖ < 1 := by
      rw [h2, norm_smul]; norm_num; linarith
    have h3 : IsUnit ((1 / 2 : ℝ) • S) := by
      have := isUnit_one_sub_of_norm_lt_one h1
      rwa [sub_sub_cancel] at this
    have h4 : S = (2 : ℝ) • ((1 / 2 : ℝ) • S) := by module
    have h5 : IsUnit (algebraMap ℝ (E →L[ℝ] E) 2) := (isUnit_iff_ne_zero.mpr (two_ne_zero)).map _
    rw [h4, Algebra.smul_def (2 : ℝ)]
    exact h5.mul h3
  obtain ⟨u, hu⟩ := hSu
  -- the compact operator `S⁻¹ U`
  set T : E →L[ℝ] E := (↑u⁻¹ : E →L[ℝ] E) * U with hT
  have hTc : IsCompactOperator T := hU.clm_comp (↑u⁻¹ : E →L[ℝ] E)
  have hfac : S + U = S * (T - (-1 : ℝ) • 1) := by
    have h1 : S * T = U := by rw [hT, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    have h2 : S * (T - (-1 : ℝ) • 1) = S * T + S := by rw [neg_smul, one_smul, sub_neg_eq_add, mul_add, mul_one]
    rw [h2, h1, add_comm]
  rcases hTc.hasEigenvalue_or_mem_resolventSet (μ := (-1 : ℝ)) (by norm_num) with h | h
  · exfalso
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    refine hx.2 (hinj x ?_)
    have h1 : T x = (-1 : ℝ) • x := hx.apply_eq_smul
    have h2 : (T - (-1 : ℝ) • (1 : E →L[ℝ] E)) x = T x - (-1 : ℝ) • x := rfl
    rw [hfac]
    change S ((T - (-1 : ℝ) • 1) x) = 0
    rw [h2, h1, sub_self, map_zero]
  · rw [hfac]
    refine IsUnit.mul ⟨u, hu⟩ ?_
    have h1 := spectrum.mem_resolventSet_iff.mp h
    have h2 : T - (-1 : ℝ) • (1 : E →L[ℝ] E) = -(algebraMap ℝ (E →L[ℝ] E) (-1) - T) := by
      rw [Algebra.algebraMap_eq_smul_one]; abel
    rw [h2]; exact h1.neg

namespace Seq

lemma le_norm (x : Seq) (t : ℕ) : |x t| ≤ ‖x‖ := x.norm_coe_le_norm t

/-- The operator `x ↦ (t ↦ c t * x (f t))`. -/
noncomputable def pull (c : ℕ → ℝ) (f : ℕ → ℕ) (K : ℝ) (hc : ∀ t, |c t| ≤ K) : Seq →L[ℝ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun t => c t * x (f t)) (K * ‖x‖) fun t => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hc t) (le_norm x _) (abs_nonneg _) ((abs_nonneg _).trans (hc t))
      map_add' := fun x y => by ext t; simp [mul_add]
      map_smul' := fun a x => by ext t; simp; ring }
    K fun x => by
      refine (BoundedContinuousFunction.norm_le (mul_nonneg ((abs_nonneg _).trans (hc 0)) (norm_nonneg x))).mpr fun t => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hc t) (le_norm x _) (abs_nonneg _) ((abs_nonneg _).trans (hc t))

@[simp] lemma pull_apply (c : ℕ → ℝ) (f : ℕ → ℕ) (K : ℝ) (hc : ∀ t, |c t| ≤ K) (x : Seq) (t : ℕ) :
    pull c f K hc x t = c t * x (f t) := rfl

lemma compact_trunc (U : Seq →L[ℝ] Seq) (N : ℕ) : IsCompactOperator fun x => pull (fun t => if t < N then 1 else 0) id 1
    (fun t => by split_ifs <;> simp) (U x) := by
  -- the truncation factors through `Fin N → ℝ`
  let A : Seq →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.pi fun i => (BoundedContinuousFunction.evalCLM ℝ (i : ℕ))
  let B : (Fin N → ℝ) →ₗ[ℝ] Seq :=
    { toFun := fun y => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun t => if h : t < N then y ⟨t, h⟩ else 0) ‖y‖
        fun t => by
          split_ifs with h
          · exact norm_le_pi_norm y _
          · simp
      map_add' := fun x y => by ext t; by_cases h : t < N <;> simp [h]
      map_smul' := fun a x => by ext t; by_cases h : t < N <;> simp [h] }
  have hB : Continuous B := B.continuous_of_finiteDimensional
  have h1 : IsCompactOperator (fun x => A (U x)) :=
    isCompactOperator_of_locallyCompactSpace_dom (A.comp U)
  have h2 := h1.continuous_comp hB
  convert h2 using 1
  funext x
  ext t
  by_cases h : t < N <;> simp [A, B, h]

theorem compact_of_decay (U : Seq →L[ℝ] Seq) {K : ℝ} (h : ∀ (x : Seq) (t : ℕ), ((t : ℝ) + 1) * |U x t| ≤ K * ‖x‖) : IsCompactOperator U := by
  have hK : 0 ≤ K ∨ ∀ x : Seq, x = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, x, hx⟩ := hcon
    have h2 := h x 0
    have h3 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h4 : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) + 1) * |U x 0| := by positivity
    nlinarith
  have hK' : 0 ≤ K := by
    rcases hK with h1 | h1
    · exact h1
    · exfalso
      have := congrArg (fun x : Seq => x 0) (h1 (BoundedContinuousFunction.const ℕ 1))
      simp at this
  let P : ℕ → Seq →L[ℝ] Seq := fun N => (pull (fun t => if t < N then 1 else 0) id 1 (fun t => by split_ifs <;> simp)).comp U
  have hP : ∀ N, IsCompactOperator (P N) := fun N => compact_trunc U N
  refine isCompactOperator_of_tendsto (l := atTop) (F := P) ?_ (Eventually.of_forall hP)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (tendsto_const_div_atTop_nhds_zero_nat K |>.comp (tendsto_add_atTop_nat 1))
  refine ContinuousLinearMap.opNorm_le_bound _ (by simp only [Function.comp]; positivity) fun x => ?_
  refine (BoundedContinuousFunction.norm_le (by simp only [Function.comp]; positivity)).mpr fun t => ?_
  have h1 : (P N - U) x t = (if t < N then 1 else 0) * U x t - U x t := rfl
  rw [h1, Real.norm_eq_abs]
  simp only [Function.comp]
  by_cases ht : t < N
  · simp only [ht, ite_true, one_mul, sub_self, abs_zero]; positivity
  · simp only [ht, ite_false, zero_mul, zero_sub, abs_neg]
    have h2 := h x t
    have h3 : ((N : ℝ) + 1) ≤ t + 1 := by have : (N : ℝ) ≤ t := by exact_mod_cast not_lt.mp ht
                                          linarith
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc |U x t| * ((N : ℝ) + 1) ≤ |U x t| * (t + 1) := by gcongr
      _ = (t + 1) * |U x t| := by ring
      _ ≤ _ := h2

end Seq

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.Seq.compact_of_decay
#print axioms DiscreteSmoothing.Limit.isUnit_of_injective
