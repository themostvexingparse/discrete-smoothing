import DiscreteSmoothing.Ruleset
import PaperB.Order2Galois
import PaperB.Order2Extremal
import PaperB.OneZeroY

/-!
# Paper B: the degree of the squared sharp constant itself, for `k = 2` and for `n = 1`

Here the results of Paper B are joined to Paper A's formal statement `DiscreteSmoothing.ruleset_class1` (Paper A,
Theorem 2.1, in `DiscreteSmoothing/Ruleset.lean`), so that they are statements about the sharp constant itself:
`C1 k n` is the infimum of the smoothing ratio over the Class 1 kernels of width `n`, as defined in Paper A's Lean
files (`DiscreteSmoothing.smoothingRatio` on `ℓ²(ℤ)`).

* `C1_eq`: `C1 k n = 2^k √L / |Q(0)|` for the extremal solution `Q` (Paper A, Theorem 2.1; this is (A1) of Paper B);
* `degree_C_order_two` (Paper B, Theorem 3.3, last statement): `[ℚ(C²_{2,n,1}) : ℚ] = φ(4n + 4)/2` for `n ≥ 1`;
* `degree_C_one_zero` (Paper B, Theorem 5.1(1), (2) for `h = 2`): `[ℚ(C²_{k,1,1}) : ℚ] = k` for odd `k`.

Nothing is missing for these two statements; the other statements of Theorems 3.3 and 5.1 are discussed in the files
named in Paper B's status table.
-/

open Polynomial

namespace PaperB

/-- The sharp constant `C_{k,n,1}`: the infimum of the smoothing ratio over the Class 1 kernels of width `n`. -/
noncomputable def C1 (k n : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ u : ℤ → ℝ, DiscreteSmoothing.IsClass1Kernel n u ∧ c = DiscreteSmoothing.smoothingRatio k n u}

/-- **(A1)**: the sharp constant is given by the extremal solution (from Paper A's `ruleset_class1`). -/
theorem C1_eq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ (Q H : ℝ[X]) (L : ℝ), Q.Monic ∧ Q.natDegree = n ∧ DiscreteSmoothing.HasAllRootsInOpenUnitInterval n Q ∧
      X ^ k * Q ^ 2 = (C (k : ℝ) * Q + C 2 * X * derivative Q) ^ 2 * H + C L ∧ H.eval 1 = 0 ∧ 0 < L ∧
      C1 k n = 2 ^ k * Real.sqrt L / |Q.eval 0| := by
  obtain ⟨⟨Q, ⟨hmon, hdeg, hroots, H, L, heq, h1⟩, -⟩, hall⟩ := DiscreteSmoothing.ruleset_class1 k hk n hn
  obtain ⟨hpos, hin, hlb, hiff⟩ := hall Q H L hmon hdeg hroots heq h1
  refine ⟨Q, H, L, hmon, hdeg, hroots, heq, h1, hpos, ?_⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨_, hin, ((hiff _ hin).mpr rfl).symm⟩, ?_⟩
  rintro c ⟨u, hu, rfl⟩
  exact hlb u hu

lemma C1_sq {k n : ℕ} {Q : ℝ[X]} {L : ℝ} (hL : 0 < L) (h : C1 k n = 2 ^ k * Real.sqrt L / |Q.eval 0|) :
    C1 k n ^ 2 = 4 ^ k * L / Q.eval 0 ^ 2 := by
  rw [h, div_pow, mul_pow, Real.sq_sqrt hL.le, sq_abs, ← pow_mul, mul_comm k 2, pow_mul]
  norm_num

/-- The real equation of Paper A, mapped to `ℂ`, is the division system of `Setup.lean`. -/
lemma solvesWith_map {k : ℕ} {Q H : ℝ[X]} {L : ℝ}
    (heq : X ^ k * Q ^ 2 = (C (k : ℝ) * Q + C 2 * X * derivative Q) ^ 2 * H + C L) (h1 : H.eval 1 = 0) :
    SolvesWith k 2 0 (Q.map (algebraMap ℝ ℂ)) (H.map (algebraMap ℝ ℂ)) (L : ℂ) := by
  refine ⟨?_, fun _ => ?_⟩
  · have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) heq
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_X, map_C, derivative_map,
      map_natCast, map_ofNat] at h
    rw [congrFun Complex.coe_algebraMap L] at h
    rw [Fpoly, Dpoly, if_pos rfl, mul_zero, pow_zero, mul_one, h, Nat.cast_ofNat, map_ofNat C 2]
    simp [derivative_map]
  · rw [eval_map, eval₂_at_one, h1, map_zero]

lemma Yval_map {k : ℕ} {Q : ℝ[X]} {L : ℝ} :
    Yval k 2 (Q.map (algebraMap ℝ ℂ)) (L : ℂ) = ((4 ^ k * L / Q.eval 0 ^ 2 : ℝ) : ℂ) := by
  rw [Yval, eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero, congrFun Complex.coe_algebraMap]
  push_cast
  ring

/-- The degree over `ℚ` of a real number is that of its image in `ℂ`. -/
lemma minpoly_real (x : ℝ) : minpoly ℚ (x : ℂ) = minpoly ℚ x :=
  minpoly.algHom_eq (Complex.ofRealAm.restrictScalars ℚ) Complex.ofReal_injective x

lemma map_roots {n : ℕ} {Q : ℝ[X]} (hroots : DiscreteSmoothing.HasAllRootsInOpenUnitInterval n Q) (z : ℂ)
    (hz : (Q.map (algebraMap ℝ ℂ)).eval z = 0) : ∃ r : ℝ, z = r ∧ 0 < r ∧ r < 1 := by
  obtain ⟨r, -, hr, rfl⟩ := hroots
  rw [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, -, hi⟩ := hz
  simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hi
  exact ⟨r i, sub_eq_zero.mp hi, hr i⟩

/-- The squared sharp constant at order two is the value `Y` of the solution with `ℓ₁ = 2n + 1`:
`C²_{2,n,1} = 16(1 + c)/((n + 1)²(1 - c))` with `c = cos((2n + 1)π/(2n + 2))`. -/
theorem C1_two_sq (n : ℕ) (hn : 1 ≤ n) :
    ((C1 2 n ^ 2 : ℝ) : ℂ) = 16 * (1 + cC (n + 1) n) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) n)) := by
  obtain ⟨Q, H, L, hmon, hdeg, hroots, heq, h1, hL, hC⟩ := C1_eq 2 n (by norm_num) hn
  have hs := solvesWith_map heq h1
  have hsol : IsSolution 2 2 0 n (Q.map (algebraMap ℝ ℂ)) :=
    ⟨hmon.map _, by rw [natDegree_map, hdeg], _, _, hs⟩
  obtain ⟨j, hj, hQj⟩ := ((order_two n).1 _).mp hsol
  have hjn : j = n := (order_two_extremal n j hj).1.mp (fun z hz => map_roots hroots z (by rw [hQj]; exact hz))
  rw [hjn] at hQj
  rw [hQj] at hs
  have hY := ((order_two n).2.2.1 n (by omega) _ _ hs).2.2
  rw [← hQj, Yval_map, ← C1_sq hL hC] at hY
  exact hY

/-- **Paper B, Theorem 3.3**: `[ℚ(C²_{2,n,1}) : ℚ] = φ(4n + 4)/2` for every width `n ≥ 1`. -/
theorem degree_C_order_two (n : ℕ) (hn : 1 ≤ n) :
    (minpoly ℚ (C1 2 n ^ 2)).natDegree = (4 * n + 4).totient / 2 := by
  rw [← minpoly_real, C1_two_sq n hn]
  exact order_two_degree_extremal n

/-- **Paper B, Theorem 5.1(1), (2), for `h = 2`**: `[ℚ(C²_{k,1,1}) : ℚ] = k` for every odd order `k`. -/
theorem degree_C_one_zero (k : ℕ) (hk : Odd k) : (minpoly ℚ (C1 k 1 ^ 2)).natDegree = k := by
  obtain ⟨Q, H, L, -, -, hroots, heq, h1, hL, hC⟩ := C1_eq k 1 hk.pos le_rfl
  have hs := solvesWith_map heq h1
  obtain ⟨r, -, -, hQ⟩ := hroots
  rw [Fin.prod_univ_one] at hQ
  have hQc : Q.map (algebraMap ℝ ℂ) = X - C ((r 0 : ℝ) : ℂ) := by
    rw [hQ, Polynomial.map_sub, map_X, map_C]
    rfl
  rw [hQc] at hs
  have h := one_zero_odd_Y_degree hk hs
  rw [← hQc, Yval_map, ← C1_sq hL hC] at h
  rw [← minpoly_real]
  exact h

end PaperB

#print axioms PaperB.C1_eq
#print axioms PaperB.degree_C_order_two
#print axioms PaperB.degree_C_one_zero
