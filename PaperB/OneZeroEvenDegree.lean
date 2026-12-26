import PaperB.OneZeroYDegree
import PaperB.OneZeroParts
import PaperB.Headline

/-!
# Paper B, Theorem 5.1(1) and (4) for `h = 2`, `k = 2a`, `a + 1` an odd prime: the degree of `C²_{2a,1,1}`

Paper B, Theorem 5.1(4) for `h = 2`: the solutions split into the roots of `Sp a = (x^{a+1} - (a+1)x + a)/(x - 1)²`
and of `Rp a = x^{a+1} + (a+1)x - a` in `x = ac/(a+1)`, and for `a + 1` an odd prime both are single orbits
(`PaperB.one_zero_even`, `OneZeroParts.lean`). The extremal solution has `c ∈ (0, 1)`, so `x > 0`, and `Sp a` has
positive coefficients: the extremal solution lies in the orbit of size `a + 1`. With Theorem 5.1(1)
(`PaperB.degree_Y_eq`; `k + h = 2(a + 1)` has the odd prime factor `a + 1`):

* `degree_C_even_prime`: `[ℚ(C²_{2a,1,1}) : ℚ] = a + 1` if `a + 1` is an odd prime, for the sharp constant itself
  (joined to Paper A's `DiscreteSmoothing.ruleset_class1` through `PaperB.C1_eq`).

Not in this file: `a + 1` not prime.
-/

open Polynomial

namespace PaperB

/-- **Paper B, Theorem 5.1(1), (4), `h = 2`**: `[ℚ(C²_{2a,1,1}) : ℚ] = a + 1` if `a + 1` is an odd prime. -/
theorem degree_C_even_prime (a : ℕ) (hp : (a + 1).Prime) (h2 : a + 1 ≠ 2) :
    (minpoly ℚ (C1 (2 * a) 1 ^ 2)).natDegree = a + 1 := by
  have ha : 1 ≤ a := by have := hp.two_le; omega
  obtain ⟨Q, H, L, -, -, hroots, heq, h1, hL, hC⟩ := C1_eq (2 * a) 1 (by omega) le_rfl
  have hs := solvesWith_map heq h1
  obtain ⟨r, -, hr, hQ⟩ := hroots
  rw [Fin.prod_univ_one] at hQ
  have hQc : Q.map (algebraMap ℝ ℂ) = X - C ((r 0 : ℝ) : ℂ) := by
    rw [hQ, Polynomial.map_sub, map_X, map_C]
    rfl
  rw [hQc] at hs
  obtain ⟨p1, -, -, -, p5⟩ := one_zero_even ha
  have hsol : IsSolution (2 * a) 2 0 1 (X - C ((r 0 : ℝ) : ℂ)) :=
    ⟨monic_X_sub_C _, natDegree_X_sub_C _, _, _, hs⟩
  set x : ℝ := (a : ℝ) * r 0 / ((a + 1 : ℕ) : ℝ) with hx
  have hxc : (a : ℂ) * ((r 0 : ℝ) : ℂ) / ((a + 1 : ℕ) : ℂ) = ((x : ℝ) : ℂ) := by
    rw [hx]; push_cast; ring
  have hx0 : 0 < x := by
    rw [hx]
    have := (hr 0).1
    have : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    positivity
  -- `Sp a` has positive coefficients, so `x > 0` is not a root
  have hSp : aeval ((x : ℝ) : ℂ) (Sp a) ≠ 0 := by
    have e : aeval ((x : ℝ) : ℂ) (Sp a) = ((∑ i ∈ Finset.range a, ((a : ℝ) - i) * x ^ i : ℝ) : ℂ) := by
      simp [Sp]
    rw [e, Complex.ofReal_ne_zero]
    apply ne_of_gt
    apply Finset.sum_pos
    · intro i hi
      have h3 : (i : ℝ) < a := by exact_mod_cast Finset.mem_range.mp hi
      exact mul_pos (by linarith) (pow_pos hx0 _)
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hRp : aeval ((a : ℂ) * ((r 0 : ℝ) : ℂ) / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0 := by
    rcases (p1 _).mp hsol with h | h
    · rw [hxc] at h
      exact absurd h hSp
    · exact h
  have hdeg : (minpoly ℚ ((r 0 : ℝ) : ℂ)).natDegree = a + 1 := (p5 hp h2).2.1 _ hRp
  have hpo : Odd (a + 1) := hp.odd_of_ne_two h2
  have h := degree_Y_eq (k := 2 * a) (h := 2) (p := a + 1) (by omega) (Or.inl rfl) hp hpo ⟨2, by ring⟩ hs
    (by omega)
  rw [hdeg, ← hQc, Yval_map, ← C1_sq hL hC] at h
  rw [← minpoly_real]
  exact h

end PaperB

#print axioms PaperB.degree_C_even_prime
