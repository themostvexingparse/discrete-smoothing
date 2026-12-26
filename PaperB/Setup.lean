import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Paper B, Section 2: the division system

Paper B uses the division system of Paper A, Theorem 2.1, over the complex numbers (and over number fields). We
write it over any field `K`. With parameters `k` (order), `h ∈ {2, 4}`, `e ∈ {0, 1}` and `m` (number of free roots):

* `F_Q = t^k (t - 1)^{2e} Q^h`,
* `D_Q = k Q + h t Q'` if `e = 0`, and `D_Q = ((k + 2) t - k) Q + h t (t - 1) Q'` if `e = 1`,
* `Q` is a solution if `Q` is monic of degree `m` and `F_Q = D_Q² H + L` for a polynomial `H` and a constant `L`, with
  `H(1) = 0` if `e = 0`,
* `Y(Q) = 4^k L / Q(0)^h`.

For `K = ℝ` and `(h, e) = (2, 0)`, `(4, 0)`, `(4, 1)` the equation is literally the one of
`DiscreteSmoothing.ruleset_class1`, `ruleset_class2_even`, `ruleset_class2_odd` in `DiscreteSmoothing/Ruleset.lean`
(Class 1: `F = t^k Q²`, `D = kQ + 2tQ'`; Class 2, `n = 2m`: `F = t^k Q⁴`, `D = kQ + 4tQ'`; Class 2, `n = 2m + 1`:
`F = t^k (t - 1)² Q⁴`, `D = ((k + 2)t - k)Q + 4t(t - 1)Q'`). There the extra condition that the roots of `Q` lie in
`(0, 1)` selects the extremal solution; Paper B studies all solutions.
-/

open Polynomial

namespace PaperB

variable {K : Type*} [Field K]

/-- `F_Q = t^k (t - 1)^{2e} Q^h`. -/
noncomputable def Fpoly (k h e : ℕ) (Q : K[X]) : K[X] := X ^ k * (X - 1) ^ (2 * e) * Q ^ h

/-- `D_Q`, the reduced derivative: `F_Q' = t^{k-1} (t - 1)^{2e-1} Q^{h-1} D_Q`. -/
noncomputable def Dpoly (k h e : ℕ) (Q : K[X]) : K[X] :=
  if e = 0 then C (k : K) * Q + C (h : K) * X * derivative Q
  else (C ((k + 2 : ℕ) : K) * X - C (k : K)) * Q + C (h : K) * X * (X - 1) * derivative Q

/-- The division system of Paper A, Theorem 2.1, with `H` and `L` given: `F_Q = D_Q² H + L`, and `H(1) = 0` if
`e = 0`. -/
def SolvesWith (k h e : ℕ) (Q H : K[X]) (L : K) : Prop :=
  Fpoly k h e Q = Dpoly k h e Q ^ 2 * H + C L ∧ (e = 0 → H.eval 1 = 0)

/-- `Q` is a solution of the division system with `m` free roots. -/
def IsSolution (k h e m : ℕ) (Q : K[X]) : Prop :=
  Q.Monic ∧ Q.natDegree = m ∧ ∃ (H : K[X]) (L : K), SolvesWith k h e Q H L

/-- The squared value `Y(Q) = 4^k L / Q(0)^h`. -/
noncomputable def Yval (k h : ℕ) (Q : K[X]) (L : K) : K := 4 ^ k * L / Q.eval 0 ^ h

end PaperB

#print axioms PaperB.Yval
