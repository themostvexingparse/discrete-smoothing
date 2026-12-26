import PaperB.Order2Extremal

/-!
# Paper B, Theorem 4.3 (even orders in Class 2) and Theorem 4.4 (Order four), the case `e = 0`

Paper B, Theorem 4.3, case `e = 0`: *a Class 1 solution `Q` at order `a` with level `L₁` is
a Class 2 solution at order `2a` (with `n = 2m`) with level `L = L₁²`, and `Y = Y₁²`.* We prove this over any field of
characteristic `0` (`class2_of_class1`), and that for `e = 0` the level is `L = Q(1)^h` (`level_eq`).

Paper B, Theorem 4.4 (Order four), case `e = 0`, `n = 2m`, `b = n + 2 = 2m + 2`: with `ℓ = 2(m - j) + 1`,
`c = -cos(ℓπ/b) = cos((2j + 1)π/(2m + 2)) = c_j`, so the solutions of the theorem are the order-two Class 1 solutions
`Qtwo m j` of `Order2.lean`, and `64(1 + c)/(b²(1 - c)) = 16(1 + c)/((m + 1)²(1 - c))`. We prove over `ℂ`
(`order_four_even`): each `Qtwo m j`, `j ≤ m`, is a Class 2 solution at order `4`, with
`Y = (16(1 + c_j)/((m + 1)²(1 - c_j)))²`; these values are pairwise different; and the roots of `Qtwo m j` are all
real and in `(0, 1)` if and only if `j = m` (`ℓ = 1`), so with Paper A, Theorem 2.1, `Qtwo m m` is the extremal
Class 2 solution and `C²_{4,2m,2}` is its value `Y`.

The other half of Theorem 4.3 (a Class 2 solution in the subset `U` is a Class 1 solution at order `a`), and hence
that these are all the solutions in `U`, is in `EvenClass2.lean`. Not in Lean: the case `e = 1`; the Galois orbits
and the fields (by hand in the paper). The degree `[ℚ(C²_{4,n,2}) : ℚ] = φ(2n + 4)/2` for even `n` is
`PaperB.degree_C_order_four` in `Order4Degree.lean`.
-/

open Polynomial

namespace PaperB

variable {K : Type*} [Field K]

/-- For `e = 0` the level is determined by `Q`: `L = F(1) = Q(1)^h`. -/
lemma level_eq {k h : ℕ} {Q H : K[X]} {L : K} (hs : SolvesWith k h 0 Q H L) : L = Q.eval 1 ^ h := by
  have h1 := congrArg (eval 1) hs.1
  simp only [Fpoly, mul_zero, pow_zero, mul_one, eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_add,
    eval_C, hs.2 rfl, mul_zero, zero_add] at h1
  exact h1.symm

/-- **Class 1 at order `a` gives Class 2 at order `2a`** (Paper B, Theorem 4.3, case `e = 0`, converse step):
if `t^a Q² = D₁² H₁ + L₁` with `H₁(1) = 0`, then `t^{2a} Q⁴ = D² H + L₁²` with `H(1) = 0`, and `Y = Y₁²`. -/
theorem class2_of_class1 [CharZero K] {a : ℕ} {Q H₁ : K[X]} {L₁ : K} (hs : SolvesWith a 2 0 Q H₁ L₁) :
    SolvesWith (2 * a) 4 0 Q (C (1 / 4 : K) * H₁ * (Fpoly a 2 0 Q + C L₁)) (L₁ ^ 2) ∧
      Yval (2 * a) 4 Q (L₁ ^ 2) = Yval a 2 Q L₁ ^ 2 := by
  obtain ⟨heq, h1⟩ := hs
  have hF : Fpoly (2 * a) 4 0 Q = Fpoly a 2 0 Q ^ 2 := by
    simp only [Fpoly, mul_zero, pow_zero, mul_one]
    ring
  have hD : Dpoly (2 * a) 4 0 Q = C 2 * Dpoly a 2 0 Q := by
    simp only [Dpoly, ↓reduceIte]
    push_cast
    simp only [map_mul, map_ofNat, map_natCast]
    ring
  refine ⟨⟨?_, fun _ => ?_⟩, ?_⟩
  · rw [hF, hD]
    have h4 : C (1 / 4 : K) * C 2 ^ 2 = 1 := by
      rw [← map_pow, ← map_mul]
      norm_num
    have hF1 : Fpoly a 2 0 Q ^ 2 - C L₁ ^ 2 =
        (Fpoly a 2 0 Q - C L₁) * (Fpoly a 2 0 Q + C L₁) := by ring
    rw [map_pow]
    linear_combination (Dpoly a 2 0 Q ^ 2 * H₁ * (Fpoly a 2 0 Q + C L₁)) * h4.symm +
      (Fpoly a 2 0 Q + C L₁) * heq
  · rw [eval_mul, eval_mul, h1 rfl, mul_zero, zero_mul]
  · simp only [Yval]
    rw [div_pow]
    ring

/-- The values `Y` at order two are positive reals. -/
lemma Y_two_real (n j : ℕ) :
    16 * (1 + cC (n + 1) j) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j)) =
      ((16 * (1 + cR (n + 1) j) / (((n + 1 : ℕ) : ℝ) ^ 2 * (1 - cR (n + 1) j)) : ℝ) : ℂ) := by
  rw [cC]
  push_cast
  rfl

lemma Y_two_pos {n j : ℕ} (hj : j < n + 1) :
    0 < 16 * (1 + cR (n + 1) j) / (((n + 1 : ℕ) : ℝ) ^ 2 * (1 - cR (n + 1) j)) := by
  have hb := cR_bounds hj
  apply div_pos (by linarith) (mul_pos (by positivity) (by linarith))

/-- **Order four in Class 2, `n = 2m` even** (Paper B, Theorem 4.4, case `e = 0`, with `ℓ = 2(m - j) + 1`):
the order-two Class 1 solutions `Qtwo m j` are Class 2 solutions at order `4`, with
`Y = (16(1 + c_j)/((m + 1)²(1 - c_j)))²`; these values separate them; and the only one whose roots are all real
and in `(0, 1)` is `j = m` (`ℓ = 1`), whose roots are distinct. -/
theorem order_four_even (m : ℕ) :
    (∀ j < m + 1, IsSolution 4 4 0 m (Qtwo m j) ∧
      ∀ (H : ℂ[X]) (L : ℂ), SolvesWith 4 4 0 (Qtwo m j) H L →
        Yval 4 4 (Qtwo m j) L = (16 * (1 + cC (m + 1) j) / (((m + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (m + 1) j))) ^ 2) ∧
    (∀ j j', j < m + 1 → j' < m + 1 →
      (16 * (1 + cC (m + 1) j) / (((m + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (m + 1) j))) ^ 2 =
        (16 * (1 + cC (m + 1) j') / (((m + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (m + 1) j'))) ^ 2 → j = j') ∧
    (∀ j < m + 1, (∀ z : ℂ, (Qtwo m j).eval z = 0 → ∃ r : ℝ, z = r ∧ 0 < r ∧ r < 1) ↔ j = m) ∧
    (Qtwo m m).Separable := by
  refine ⟨fun j hj => ?_, fun j j' hj hj' h => ?_, fun j hj => (order_two_extremal m j hj).1,
    (order_two_extremal m m (by omega)).2⟩
  · obtain ⟨hmon, hdeg, H₁, L₁, hs⟩ := Qtwo_isSolution m j hj
    obtain ⟨hs2, hY⟩ := class2_of_class1 hs
    refine ⟨⟨hmon, hdeg, _, _, hs2⟩, fun H L hsL => ?_⟩
    have hL : L = L₁ ^ 2 := by
      rw [level_eq hsL, level_eq hs]
      ring
    have h1 := ((order_two m).2.2.1 j hj H₁ L₁ hs).2.2
    rw [hL, hY, h1]
  · apply Y_two_injective m hj hj'
    rw [Y_two_real, Y_two_real] at h ⊢
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at h
    have h' := Complex.ofReal_injective h
    rw [(pow_left_inj₀ (Y_two_pos hj).le (Y_two_pos hj').le two_ne_zero).mp h']

end PaperB

#print axioms PaperB.level_eq
#print axioms PaperB.class2_of_class1
#print axioms PaperB.order_four_even
