import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The derivative of `Ψ` in Lemma 6.2
-/

open Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- `Ψ(z) = z^a √(1 - ε z²) Q(ε z²)/Q(0)`. -/
noncomputable def psiFun (a : ℕ) (ε : ℝ) (Q : ℝ[X]) (z : ℝ) : ℝ := z ^ a * Real.sqrt (1 - ε * z ^ 2) * (Q.eval (ε * z ^ 2) / Q.eval 0)

/-- `r Ψ' = -z^{a-1} D/(2 Q(0))`, written out with `a = b + 1`. -/
lemma psi_key (b : ℕ) (z ε r c q d q₀ : ℝ) (hr : r ≠ 0) (_hq : q₀ ≠ 0) (hr2 : r ^ 2 = 1 - ε * z ^ 2) :
    ((c * z ^ b * r + z ^ (b + 1) * (-(ε * (2 * z)) / (2 * r))) * (q / q₀) + z ^ (b + 1) * r * (d * (ε * (2 * z)) / q₀)) * r =
      -(z ^ b * (((2 * c + 2) * (ε * z ^ 2) - 2 * c) * q + 4 * (ε * z ^ 2) * (ε * z ^ 2 - 1) * d) / (2 * q₀)) := by
  have e : -(ε * (2 * z)) / (2 * r) * r = -(ε * z) := by field_simp
  linear_combination (z ^ (b + 1) * (q / q₀)) * e + (c * z ^ b * (q / q₀) + z ^ (b + 1) * (d * (ε * (2 * z)) / q₀)) * hr2

lemma psi_diff (K ta v q q₀ l D V : ℝ) (h : l - ta * v * q ^ 2 = D ^ 2 * V) :
    K * l / q₀ ^ 2 - K * ta * v * (q ^ 2 / q₀ ^ 2) = D ^ 2 * (4 * K * V) / (4 * q₀ ^ 2) := by
  have e : K * l / q₀ ^ 2 - K * ta * v * (q ^ 2 / q₀ ^ 2) = K * (l - ta * v * q ^ 2) / q₀ ^ 2 := by ring
  rw [e, h]; ring

lemma psi_final (a : ℕ) (z Y W q₀ : ℝ) :
    z ^ (2 * a - 2) * (Y ^ 2 * W / (4 * q₀ ^ 2)) = (z ^ (a - 1) * Y / (2 * q₀)) ^ 2 * W := by
  rw [show 2 * a - 2 = (a - 1) * 2 by omega, pow_mul]; ring

lemma sqrt_part {ε z : ℝ} (hz2 : 0 < 1 - ε * z ^ 2) : HasDerivAt (fun z : ℝ => Real.sqrt (1 - ε * z ^ 2))
    (-(ε * (2 * z)) / (2 * Real.sqrt (1 - ε * z ^ 2))) z := by
  have hin : HasDerivAt (fun z : ℝ => ε * z ^ 2) (ε * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul ε
  exact (hin.const_sub 1).sqrt hz2.ne'

lemma poly_part (ε z : ℝ) (Q : ℝ[X]) : HasDerivAt (fun z : ℝ => Q.eval (ε * z ^ 2) / Q.eval 0)
    ((derivative Q).eval (ε * z ^ 2) * (ε * (2 * z)) / Q.eval 0) z := by
  have hin : HasDerivAt (fun z : ℝ => ε * z ^ 2) (ε * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul ε
  have h1 : HasDerivAt (fun t : ℝ => Q.eval t) ((derivative Q).eval (ε * z ^ 2)) (ε * z ^ 2) := Q.hasDerivAt _
  have h : HasDerivAt (fun z : ℝ => Q.eval (ε * z ^ 2)) ((derivative Q).eval (ε * z ^ 2) * (ε * (2 * z))) z :=
    HasDerivAt.comp (h₂ := fun t : ℝ => Q.eval t) (h := fun z : ℝ => ε * z ^ 2) z h1 hin
  exact h.div_const (Q.eval 0)

lemma product_part {f g h : ℝ → ℝ} {f' g' h' z : ℝ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (hh : HasDerivAt h h' z) :
    HasDerivAt (fun z => f z * g z * h z) ((f' * g z + f z * g') * h z + f z * g z * h') z := (hf.mul hg).mul hh

/-- `(1 - ε z²) Ψ'(z)² = (z^{a-1} D(ε z²)/(2 Q(0)))²`. -/
lemma psi_deriv {b : ℕ} {ε z : ℝ} {Q : ℝ[X]} (hz2 : 0 < 1 - ε * z ^ 2) (hQ0 : Q.eval 0 ≠ 0) :
    DifferentiableAt ℝ (psiFun (b + 1) ε Q) z ∧ deriv (psiFun (b + 1) ε Q) z ^ 2 * (1 - ε * z ^ 2) =
      (z ^ b * (((2 * ((b + 1 : ℕ) : ℝ) + 2) * (ε * z ^ 2) - 2 * ((b + 1 : ℕ) : ℝ)) * Q.eval (ε * z ^ 2) +
        4 * (ε * z ^ 2) * (ε * z ^ 2 - 1) * (derivative Q).eval (ε * z ^ 2)) / (2 * Q.eval 0)) ^ 2 := by
  have hd0 : HasDerivAt (fun z : ℝ => z ^ (b + 1)) (((b + 1 : ℕ) : ℝ) * z ^ b) z := by
    have := hasDerivAt_pow (b + 1) z
    rwa [Nat.add_sub_cancel] at this
  have hd := product_part hd0 (sqrt_part hz2) (poly_part ε z Q)
  have he : psiFun (b + 1) ε Q = fun z => z ^ (b + 1) * Real.sqrt (1 - ε * z ^ 2) * (Q.eval (ε * z ^ 2) / Q.eval 0) := rfl
  rw [← he] at hd
  refine ⟨hd.differentiableAt, ?_⟩
  have hr2 : Real.sqrt (1 - ε * z ^ 2) ^ 2 = 1 - ε * z ^ 2 := Real.sq_sqrt hz2.le
  have hk := psi_key b z ε (Real.sqrt (1 - ε * z ^ 2)) ((b + 1 : ℕ) : ℝ) (Q.eval (ε * z ^ 2)) ((derivative Q).eval (ε * z ^ 2))
    (Q.eval 0) (Real.sqrt_pos.mpr hz2).ne' hQ0 hr2
  rw [hd.deriv]
  generalize Real.sqrt (1 - ε * z ^ 2) = r at hk hr2 ⊢
  rw [← hr2, ← mul_pow, hk, neg_sq]

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.psi_deriv
