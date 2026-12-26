import PaperA.SeqSpace
import PaperA.Linearized
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The recurrence as an analytic map on bounded sequences (Paper A, Section 5)

A bounded sequence `b` encodes the unknowns: `b 0, …, b (q-1)` are the lower coefficients of the monic polynomial `W` of degree `q`,
and `b (j - 1 + q)`, `j ≥ 1`, are the coefficients `d_j` of `D`, with `d_0 = q + 1`. With `V = (1 - ε X) W`, the value at `t = s - 1` of
`recMap q ρ (ε, b)` is
`(1/s) (∑_i (2 s - i) v_i d_{s-i} + ρ d_{s-q-1} / (2 s - q - 1))`.
This is the recurrence of Theorem 4.2(3), divided by `s` so that it is bounded.
-/

open Filter Topology

namespace DiscreteSmoothing.Limit

/-- Evaluation at an index. -/
noncomputable def ev (i : ℕ) : Seq →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ i

/-- The coefficients of `W`. -/
noncomputable def wc (q : ℕ) (b : Seq) (i : ℕ) : ℝ := if i < q then b i else if i = q then 1 else 0

/-- The coefficients of `W` shifted by one, those of `X W`. -/
noncomputable def wc' (q : ℕ) (b : Seq) (i : ℕ) : ℝ := if i = 0 then 0 else wc q b (i - 1)

/-- The coefficients of `D`. -/
noncomputable def dc (q : ℕ) (b : Seq) (j : ℕ) : ℝ := if j = 0 then q + 1 else b (j - 1 + q)

lemma abs_two_sub_div {i s : ℕ} (h : i ≤ s) : |(2 - (i : ℝ) / s)| ≤ 2 := by
  have h1 : (i : ℝ) / s ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg s)
  have h2 : (0 : ℝ) ≤ (i : ℝ) / s := by positivity
  rw [abs_of_nonneg] <;> linarith

lemma rec_tail_bound (q : ℕ) (ρ : ℝ) (t : ℕ) (h : q + 1 ≤ t + 1) : |ρ / (((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1)))| ≤ |ρ| := by
  have h1 : (q : ℝ) ≤ t := by exact_mod_cast (by omega : q ≤ t)
  have h2 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h3 : 1 ≤ ((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1)) := by nlinarith
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < ((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1)))]
  exact div_le_self (abs_nonneg _) h3

/-- `(2 - i/s) d_{s-i}` without the constant `d_0`. -/
noncomputable def shiftOp (q i : ℕ) : Seq →L[ℝ] Seq :=
  Seq.pull (fun t => if i < t + 1 then 2 - (i : ℝ) / ((t + 1 : ℕ) : ℝ) else 0) (fun t => t + 1 - i - 1 + q) 2 fun t => by
    split_ifs with h
    · exact abs_two_sub_div h.le
    · simp

/-- The part of `(2 - i/s) d_{s-i}` with `s = i`. -/
noncomputable def shiftConst (q i : ℕ) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun t => if i = t + 1 then (q : ℝ) + 1 else 0) (q + 1) fun t => by
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · simp; positivity

/-- `ρ d_{s-q-1} / (s (2 s - q - 1))` without the constant `d_0`. -/
noncomputable def tailOp (q : ℕ) (ρ : ℝ) : Seq →L[ℝ] Seq :=
  Seq.pull (fun t => if q + 1 < t + 1 then ρ / (((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1))) else 0) (fun t => t + 1 - (q + 1) - 1 + q)
    |ρ| fun t => by
      split_ifs with h
      · exact rec_tail_bound q ρ t h.le
      · simp

noncomputable def tailConst (q : ℕ) (ρ : ℝ) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun t => if q + 1 = t + 1 then ρ / (((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1))) * (q + 1) else 0) (|ρ| * (q + 1)) fun t => by
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_right (rec_tail_bound q ρ t h.le) (by positivity)
    · simp; positivity

/-- The recurrence as a map `ℝ × Seq → Seq`. -/
noncomputable def recMap (q : ℕ) (ρ : ℝ) (x : ℝ × Seq) : Seq :=
  ∑ i ∈ Finset.range (q + 2), (wc q x.2 i - x.1 * wc' q x.2 i) • (shiftOp q i x.2 + shiftConst q i) + (tailOp q ρ x.2 + tailConst q ρ)

lemma shift_apply (q i : ℕ) (b : Seq) (t : ℕ) : (shiftOp q i b + shiftConst q i) t =
    if i ≤ t + 1 then (2 - (i : ℝ) / ((t : ℝ) + 1)) * dc q b (t + 1 - i) else 0 := by
  change (if i < t + 1 then 2 - (i : ℝ) / ((t + 1 : ℕ) : ℝ) else 0) * b (t + 1 - i - 1 + q) + (if i = t + 1 then (q : ℝ) + 1 else 0) = _
  unfold dc
  rcases lt_trichotomy i (t + 1) with h | h | h
  · have h1 : t + 1 - i ≠ 0 := by omega
    simp [h, h.le, h.ne, h1]
  · have h3 : ((t : ℝ) + 1) ≠ 0 := by positivity
    subst h; simp [h3]; norm_num
  · simp [not_lt.mpr h.le, not_le.mpr h, h.ne']

lemma tail_apply (q : ℕ) (ρ : ℝ) (b : Seq) (t : ℕ) : (tailOp q ρ b + tailConst q ρ) t =
    if q + 1 ≤ t + 1 then ρ / (((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1))) * dc q b (t + 1 - (q + 1)) else 0 := by
  change (if q + 1 < t + 1 then ρ / (((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1))) else 0) * b (t + 1 - (q + 1) - 1 + q) +
    (if q + 1 = t + 1 then ρ / (((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1))) * (q + 1) else 0) = _
  unfold dc
  rcases lt_trichotomy (q + 1) (t + 1) with h | h | h
  · have h1 : t + 1 - (q + 1) ≠ 0 := by omega
    simp only [h, h.le, h.ne, h1, ite_true, ite_false, add_zero]
  · have h1 : ¬ (q + 1 < t + 1) := by omega
    have h2 : t + 1 - (q + 1) = 0 := by omega
    simp only [h1, h.le, h, h2, ite_true, ite_false, zero_mul, zero_add, lt_irrefl, le_refl, Nat.sub_self]
  · have h1 : ¬ (q + 1 < t + 1) := by omega
    have h2 : ¬ (q + 1 ≤ t + 1) := by omega
    have h3 : ¬ (q + 1 = t + 1) := by omega
    simp only [h1, h2, h3, ite_false, zero_mul, add_zero]

lemma seq_sum_apply (s : Finset ℕ) (f : ℕ → Seq) (t : ℕ) : (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

/-- The recurrence, written out. -/
theorem recMap_apply (q : ℕ) (ρ ε : ℝ) (b : Seq) (t : ℕ) : ((t : ℝ) + 1) * recMap q ρ (ε, b) t =
    ∑ i ∈ (Finset.range (q + 2)).filter (· ≤ t + 1), (2 * ((t : ℝ) + 1) - i) * (wc q b i - ε * wc' q b i) * dc q b (t + 1 - i) +
      if q + 1 ≤ t + 1 then ρ * dc q b (t + 1 - (q + 1)) / (2 * ((t : ℝ) + 1) - (q + 1)) else 0 := by
  have h0 : ((t : ℝ) + 1) ≠ 0 := by positivity
  have h1 : recMap q ρ (ε, b) t = ∑ i ∈ Finset.range (q + 2), (wc q b i - ε * wc' q b i) * (shiftOp q i b + shiftConst q i) t +
      (tailOp q ρ b + tailConst q ρ) t := by
    change (∑ i ∈ Finset.range (q + 2), (wc q b i - ε * wc' q b i) • (shiftOp q i b + shiftConst q i)) t + _ = _
    rw [seq_sum_apply]; rfl
  rw [h1, tail_apply, mul_add, Finset.mul_sum, Finset.sum_filter]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [shift_apply]
    split_ifs
    · field_simp
    · simp
  · split_ifs with h
    · have h2 : (2 * ((t : ℝ) + 1) - (q + 1)) ≠ 0 := by
        have : (q : ℝ) ≤ t := by exact_mod_cast (by omega : q ≤ t)
        have h3 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        nlinarith
      field_simp
    · simp

lemma wc_contDiff (q i : ℕ) : ContDiff ℝ ⊤ fun x : ℝ × Seq => wc q x.2 i := by
  unfold wc
  split_ifs
  · exact ((ev i).contDiff).comp contDiff_snd
  · exact contDiff_const
  · exact contDiff_const

lemma wc'_contDiff (q i : ℕ) : ContDiff ℝ ⊤ fun x : ℝ × Seq => wc' q x.2 i := by
  unfold wc'
  split_ifs
  · exact contDiff_const
  · exact wc_contDiff q (i - 1)

theorem recMap_contDiff (q : ℕ) (ρ : ℝ) : ContDiff ℝ ⊤ (recMap q ρ) := by
  unfold recMap
  refine ContDiff.add (ContDiff.sum fun i _ => ?_) ?_
  · exact ((wc_contDiff q i).sub (contDiff_fst.mul (wc'_contDiff q i))).smul
      ((((shiftOp q i).contDiff).comp contDiff_snd).add contDiff_const)
  · exact (((tailOp q ρ).contDiff).comp contDiff_snd).add contDiff_const

/-- The derivative of `b ↦ wc q b i`. -/
noncomputable def lw (q i : ℕ) : Seq →L[ℝ] ℝ := if i < q then ev i else 0

lemma lw_apply (q i : ℕ) (x : Seq) : lw q i x = if i < q then x i else 0 := by
  unfold lw; split_ifs <;> rfl

lemma wc_hasFDerivAt (q i : ℕ) (b : Seq) : HasFDerivAt (fun b => wc q b i) (lw q i) b := by
  unfold wc lw
  split_ifs
  · exact (ev i).hasFDerivAt
  · exact hasFDerivAt_const _ _
  · exact hasFDerivAt_const _ _

/-- The derivative of `b ↦ recMap q ρ (0, b)`. -/
noncomputable def recDeriv (q : ℕ) (ρ : ℝ) (b : Seq) : Seq →L[ℝ] Seq :=
  ∑ i ∈ Finset.range (q + 2), (wc q b i • shiftOp q i + (lw q i).smulRight (shiftOp q i b + shiftConst q i)) + tailOp q ρ

lemma recMap_hasFDerivAt (q : ℕ) (ρ : ℝ) (b : Seq) : HasFDerivAt (fun b => recMap q ρ (0, b)) (recDeriv q ρ b) b := by
  have h : (fun b => recMap q ρ (0, b)) = fun b =>
      ∑ i ∈ Finset.range (q + 2), wc q b i • (shiftOp q i b + shiftConst q i) + (tailOp q ρ b + tailConst q ρ) := by
    funext b; unfold recMap; simp only [zero_mul, sub_zero]
  rw [h]
  refine HasFDerivAt.add (HasFDerivAt.fun_sum fun i _ => ?_) ((tailOp q ρ).hasFDerivAt.add_const _)
  exact (wc_hasFDerivAt q i b).smul ((shiftOp q i).hasFDerivAt.add_const _)

lemma recMap_partial (q : ℕ) (ρ : ℝ) (b : Seq) (β : Seq) (h : ℝ) :
    fderiv ℝ (recMap q ρ) (0, b) (h, β) = recDeriv q ρ b β - h • ∑ i ∈ Finset.range (q + 2), wc' q b i • (shiftOp q i b + shiftConst q i) := by
  have hF : HasFDerivAt (recMap q ρ) (fderiv ℝ (recMap q ρ) (0, b)) (0, b) :=
    ((recMap_contDiff q ρ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : fderiv ℝ (recMap q ρ) (0, b) (0, β) = recDeriv q ρ b β := by
    have h2 : HasFDerivAt (fun b : Seq => ((0 : ℝ), b)) (ContinuousLinearMap.inr ℝ ℝ Seq) b := hasFDerivAt_prodMk_right 0 b
    have h3 := (HasFDerivAt.comp b hF h2).unique (recMap_hasFDerivAt q ρ b)
    exact congrArg (fun T : Seq →L[ℝ] Seq => T β) h3
  have h4 : fderiv ℝ (recMap q ρ) (0, b) (1, 0) = -∑ i ∈ Finset.range (q + 2), wc' q b i • (shiftOp q i b + shiftConst q i) := by
    have h2 : HasFDerivAt (fun e : ℝ => (e, b)) (ContinuousLinearMap.inl ℝ ℝ Seq) 0 := hasFDerivAt_prodMk_left 0 b
    have h3 := (HasFDerivAt.comp (0 : ℝ) hF h2).hasDerivAt
    have h5 : recMap q ρ ∘ (fun e : ℝ => (e, b)) = fun e : ℝ => recMap q ρ (0, b) -
        e • ∑ i ∈ Finset.range (q + 2), wc' q b i • (shiftOp q i b + shiftConst q i) := by
      funext e
      have hterm : ∀ (a c : ℝ) (x : Seq), (a - e * c) • x = a • x - e • c • x := fun a c x => by
        ext t
        change (a - e * c) * x t = a * x t - e * (c * x t)
        ring
      simp only [recMap, Function.comp, zero_mul, sub_zero]
      rw [Finset.sum_congr rfl fun i _ => hterm (wc q b i) (wc' q b i) (shiftOp q i b + shiftConst q i), Finset.sum_sub_distrib,
        Finset.smul_sum]
      abel
    rw [h5] at h3
    have h6 := ((hasDerivAt_id (0 : ℝ)).smul_const (∑ i ∈ Finset.range (q + 2), wc' q b i • (shiftOp q i b + shiftConst q i))).const_sub
      (recMap q ρ (0, b))
    have h7 := h3.unique h6
    rw [one_smul] at h7
    exact h7
  have h8 : ((h, β) : ℝ × Seq) = h • ((1, 0) : ℝ × Seq) + (0, β) := by simp
  rw [h8, map_add, map_smul, h1, h4, smul_neg]; abel

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.recMap_apply
#print axioms DiscreteSmoothing.Limit.recMap_partial
