import PaperA.JacobiPoly
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The energy function (for Theorem 4.3)

For `t P' = D - (a/2) P` and `t (1 - ε t) D' = (1 - a + a ε t)/2 D - (ν t - a(a-1))/4 P` the function
`S = t^a (P² + 4 (1 - ε t) D²/(ν t - a(a-1)))` has the derivative `-4 a (a-1) (1 - ε t) t^{a-1} D²/(ν t - a(a-1))²`.
At the zeros of `D`, the critical points of `t^{a/2} P`, it is `(t^{a/2} P)²`.
-/

open Set

namespace DiscreteSmoothing.Limit

/-- The first-order system at the point `t`. -/
def Sys (a ε ν : ℝ) (P D : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt P ((D t - a / 2 * P t) / t) t ∧
    HasDerivAt D (((1 - a + a * ε * t) / 2 * D t - (ν * t - a * (a - 1)) / 4 * P t) / (t * (1 - ε * t))) t

/-- The energy. -/
noncomputable def En (a ε ν : ℝ) (P D : ℝ → ℝ) (t : ℝ) : ℝ := t ^ a * (P t ^ 2 + 4 * (1 - ε * t) * D t ^ 2 / (ν * t - a * (a - 1)))

lemma En_deriv {a ε ν : ℝ} {P D : ℝ → ℝ} {t : ℝ} (h : Sys a ε ν P D t) (ht : 0 < t) (h1 : 1 - ε * t ≠ 0) (hq : ν * t - a * (a - 1) ≠ 0) :
    HasDerivAt (En a ε ν P D) (-(4 * (a * (a - 1)) * (1 - ε * t) * t ^ (a - 1) * D t ^ 2 / (ν * t - a * (a - 1)) ^ 2)) t := by
  obtain ⟨hP, hD⟩ := h
  have d0 : HasDerivAt (fun t : ℝ => t ^ a) (a * t ^ (a - 1)) t := Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have d1 : HasDerivAt (fun t : ℝ => 4 * (1 - ε * t)) (4 * (-(ε * 1))) t := (((hasDerivAt_id t).const_mul ε).const_sub 1).const_mul 4
  have d2 : HasDerivAt (fun t : ℝ => ν * t - a * (a - 1)) (ν * 1) t := ((hasDerivAt_id t).const_mul ν).sub_const _
  have h3 := d0.mul ((hP.pow 2).add ((d1.mul (hD.pow 2)).div d2 hq))
  refine h3.congr_deriv ?_
  have e : t ^ a = t ^ (a - 1) * t := by rw [← Real.rpow_add_one ht.ne']; congr 1; ring
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply]
  rw [e]
  have ht' := ht.ne'
  set q := ν * t - a * (a - 1) with hqd
  have hν : ν = (q + a * (a - 1)) / t := by rw [hqd]; field_simp; ring
  rw [hν]
  set r := 1 - ε * t with hr
  have hεt : ε = (1 - r) / t := by rw [hr]; field_simp; ring
  rw [hεt]
  field_simp
  ring

lemma En_crit {a ε ν : ℝ} {P D : ℝ → ℝ} {t : ℝ} (h : D t = 0) (ht : 0 < t) : En a ε ν P D t = (t ^ (a / 2) * |P t|) ^ 2 := by
  have e : (t ^ (a / 2)) ^ 2 = t ^ a := by
    rw [pow_two, ← Real.rpow_add ht]; congr 1; ring
  unfold En
  rw [h, mul_pow, sq_abs, e]; ring

/-- The polynomials `₂F₁(-n, n + a; a + 1/2; t)` satisfy the system with `ε = 1`, `ν = (2n + a)²`. -/
lemma jp_sys {a : ℝ} (ha : 0 < a) (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    Sys a 1 ((2 * n + a) ^ 2) (fun x => (jp n a (a + 1 / 2)).eval x) (fun x => (critPoly (a / 2) (jp n a (a + 1 / 2))).eval x) t := by
  set P := jp n a (a + 1 / 2) with hP
  have h1 : 1 - 1 * t ≠ 0 := by linarith
  have h1' : 1 - t ≠ 0 := by linarith
  constructor
  · refine (P.hasDerivAt t).congr_deriv ?_
    beta_reduce; rw [critPoly_eval]; field_simp; ring
  · have hode := congrArg (Polynomial.eval t) (jp_ode n a (by linarith : 0 < a + 1 / 2))
    rw [← hP] at hode
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_zero] at hode
    have e : (fun x => (critPoly (a / 2) P).eval x) = fun x => a / 2 * P.eval x + x * (Polynomial.derivative P).eval x :=
      funext fun x => critPoly_eval _ _ _
    have h2 : HasDerivAt (fun x => a / 2 * P.eval x + x * (Polynomial.derivative P).eval x)
        (a / 2 * (Polynomial.derivative P).eval t + (1 * (Polynomial.derivative P).eval t +
          t * (Polynomial.derivative (Polynomial.derivative P)).eval t)) t :=
      ((P.hasDerivAt t).const_mul _).add ((hasDerivAt_id t).mul ((Polynomial.derivative P).hasDerivAt t))
    rw [e]
    refine h2.congr_deriv ?_
    rw [eq_div_iff (mul_ne_zero ht.ne' h1)]
    linear_combination t * hode

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.En_deriv
#print axioms DiscreteSmoothing.Limit.jp_sys
