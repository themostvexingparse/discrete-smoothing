import DiscreteSmoothing.Faithful

/-!
# The Equations and the Rule, Written Out

One set of equations and one rule give the best constant and the only best kernel, for every order `k ≥ 1` and every
width `n`. `Main.lean` states this with names for the quotient, the remainder and so on. Here everything is written out,
so that it can be compared with the paper sign by sign. The unknown is a polynomial `Q`.

* first class, `n ≥ 1`: `t^k Q² = (k Q + 2 t Q')² H + L` and `H(1) = 0`;
* second class, `n = 2m`, `m ≥ 1`: `t^k Q⁴ = (k Q + 4 t Q')² H + L` and `H(1) = 0`;
* second class, `n = 2m + 1`, `m ≥ 1`: `t^k (t - 1)² Q⁴ = (((k + 2) t - k) Q + 4 t (t - 1) Q')² H + L`;
* the rule: `Q` is monic, its degree is `n`, `m` or `m`, and its roots are distinct and lie in `(0, 1)`.

The widths without an unknown (`n = 0`, and `n = 1` in the second class) are explicit.
-/

open Polynomial Real

namespace DiscreteSmoothing

/-- The equations of `Main.lean` say: `F_Q = D_Q² H + L` for some polynomial `H` and some number `L`, and `H(1) = 0` if `e = 0`.
`H` and `L` are determined by `Q`. -/
theorem equations_written_out (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (cls : KernelClass) (hm : 1 ≤ paramM n cls) (Q : ℝ[X])
    (hmon : Q.Monic) (hdeg : Q.natDegree = paramM n cls) (H : ℝ[X]) (L : ℝ) :
    (F_poly k n cls Q = D_poly k n cls Q ^ 2 * H + C L ∧ (paramE n cls = 0 → H.eval 1 = 0)) ↔
      (SolvesRecipe k n cls Q ∧ H = H_poly k n cls Q ∧ L = levelL k n cls Q) := by
  have he : paramE n cls = 0 ∨ paramE n cls = 1 := by
    cases cls with
    | class1 => exact Or.inl rfl
    | class2 => exact Nat.mod_two_eq_zero_or_one n
  have hh : 1 ≤ paramH cls := by cases cls <;> decide
  obtain ⟨hF, hR, _⟩ := division k hk n cls Q hmon hdeg
  have hDdeg : (D_poly k n cls Q).natDegree = paramM n cls + paramE n cls :=
    (SmoothProof.Dpoly_natDegree_leadingCoeff (k := k) (e := paramE n cls) (h := paramH cls) hk he hmon hdeg).1
  have hD : D_poly k n cls Q ≠ 0 :=
    SmoothProof.Dpoly_ne_zero (k := k) (e := paramE n cls) (h := paramH cls) hk he hmon hdeg
  have hlevel : levelL k n cls Q = (R_poly k n cls Q).eval 0 := by
    unfold levelL
    rw [ite_eq_right (by omega)]
  constructor
  · rintro ⟨heq, h1⟩
    -- both are divisions with remainder by the same polynomial, so they agree
    have hC : (C L : ℝ[X]).degree < (D_poly k n cls Q ^ 2).degree := by
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_eq_natDegree (pow_ne_zero 2 hD), natDegree_pow, hDdeg]
      exact_mod_cast (by omega : 0 < 2 * (paramM n cls + paramE n cls))
    have hdiff : D_poly k n cls Q ^ 2 * (H - H_poly k n cls Q) = R_poly k n cls Q - C L := by
      have : D_poly k n cls Q ^ 2 * H + C L = D_poly k n cls Q ^ 2 * H_poly k n cls Q + R_poly k n cls Q := by
        rw [← heq, ← hF]
      linear_combination this
    have hlt : (R_poly k n cls Q - C L).degree < (D_poly k n cls Q ^ 2).degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt hR hC)
    have hzero : H - H_poly k n cls Q = 0 := by
      by_contra hne
      rw [← hdiff, degree_mul] at hlt
      have : (0 : WithBot ℕ) ≤ (H - H_poly k n cls Q).degree := zero_le_degree_iff.mpr hne
      exact absurd hlt (not_lt.mpr (le_add_of_nonneg_right this))
    have hH : H = H_poly k n cls Q := sub_eq_zero.mp hzero
    have hRL : R_poly k n cls Q = C L := by
      rw [hzero, mul_zero] at hdiff
      exact (sub_eq_zero.mp hdiff.symm)
    have hL : levelL k n cls Q = L := by rw [hlevel, hRL, eval_C]
    refine ⟨⟨hmon, hdeg, Or.inr ⟨?_, fun h0 => hH ▸ h1 h0⟩⟩, hH, hL.symm⟩
    refine (SmoothProof.Spoly_eq_zero_iff_coeffs (k := k) (e := paramE n cls) (h := paramH cls) hk hm he hh hmon hdeg).mp ?_
    refine (SmoothProof.Spoly_eq_zero_iff_Rpoly_const (k := k) (e := paramE n cls) (h := paramH cls) hk he hh hmon hdeg).mpr ?_
    change R_poly k n cls Q = C ((R_poly k n cls Q).eval 0)
    rw [hRL, eval_C]
  · rintro ⟨hs, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← remainder_constant k hk n cls hm Q hs]
      exact hF
    · obtain ⟨_, _, hz | ⟨_, h1⟩⟩ := hs
      · omega
      · exact h1

/-- The equations and the rule, for all orders, widths and both classes at once (`m ≥ 1` unknown roots):
exactly one `Q` satisfies them, and whoever has a `Q` with `H` and `L` has the best constant and the only best kernel. -/
theorem ruleset (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (cls : KernelClass) (hm : 1 ≤ paramM n cls) :
    (∃! Q : ℝ[X], Q.Monic ∧ Q.natDegree = paramM n cls ∧ HasAllRootsInOpenUnitInterval (paramM n cls) Q ∧
      ∃ (H : ℝ[X]) (L : ℝ), F_poly k n cls Q = D_poly k n cls Q ^ 2 * H + C L ∧ (paramE n cls = 0 → H.eval 1 = 0)) ∧
    (∀ (Q H : ℝ[X]) (L : ℝ), Q.Monic → Q.natDegree = paramM n cls → HasAllRootsInOpenUnitInterval (paramM n cls) Q →
      F_poly k n cls Q = D_poly k n cls Q ^ 2 * H + C L → (paramE n cls = 0 → H.eval 1 = 0) →
        0 < L ∧ InKernelClass n cls (kernelFromPoly n (optimalPoly n cls Q)) ∧
        (∀ u : ℤ → ℝ, InKernelClass n cls u →
          (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| ^ (paramH cls / 2) ≤ smoothingRatio k n u) ∧
        (∀ u : ℤ → ℝ, InKernelClass n cls u →
          (smoothingRatio k n u = (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| ^ (paramH cls / 2) ↔
            u = kernelFromPoly n (optimalPoly n cls Q)))) := by
  obtain ⟨⟨Q, hQ, huniq⟩, hall⟩ := main_smoothing_theorem k hk n cls
  constructor
  · refine ⟨Q, ⟨hQ.1.1, hQ.1.2.1, hQ.2, H_poly k n cls Q, levelL k n cls Q, ?_⟩, ?_⟩
    · exact (equations_written_out k hk n cls hm Q hQ.1.1 hQ.1.2.1 _ _).mpr ⟨hQ.1, rfl, rfl⟩
    · rintro Q' ⟨hmon, hdeg, hroots, H, L, h⟩
      exact huniq Q' ⟨((equations_written_out k hk n cls hm Q' hmon hdeg H L).mp h).1, hroots⟩
  · intro Q' H L hmon hdeg hroots heq h1
    obtain ⟨hs, _, hL⟩ := (equations_written_out k hk n cls hm Q' hmon hdeg H L).mp ⟨heq, h1⟩
    obtain ⟨hpos, _, hin, hlb, hiff⟩ := hall Q' hs hroots
    subst hL
    exact ⟨hpos, hin, hlb, hiff⟩

/-! ## The three cases without any abbreviation -/

/-- **First class, every order `k ≥ 1` and every width `n ≥ 1`.** -/
theorem ruleset_class1 (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    (∃! Q : ℝ[X], Q.Monic ∧ Q.natDegree = n ∧ HasAllRootsInOpenUnitInterval n Q ∧
      ∃ (H : ℝ[X]) (L : ℝ), X ^ k * Q ^ 2 = (C (k : ℝ) * Q + C 2 * X * derivative Q) ^ 2 * H + C L ∧ H.eval 1 = 0) ∧
    (∀ (Q H : ℝ[X]) (L : ℝ), Q.Monic → Q.natDegree = n → HasAllRootsInOpenUnitInterval n Q →
      X ^ k * Q ^ 2 = (C (k : ℝ) * Q + C 2 * X * derivative Q) ^ 2 * H + C L → H.eval 1 = 0 →
        0 < L ∧ IsClass1Kernel n (kernelFromPoly n (C (Q.eval 0)⁻¹ * Q)) ∧
        (∀ u : ℤ → ℝ, IsClass1Kernel n u → (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| ≤ smoothingRatio k n u) ∧
        (∀ u : ℤ → ℝ, IsClass1Kernel n u →
          (smoothingRatio k n u = (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| ↔ u = kernelFromPoly n (C (Q.eval 0)⁻¹ * Q)))) := by
  have h := ruleset k hk n .class1 hn
  simpa [F_poly, D_poly, paramM, paramE, paramH, optimalPoly, InKernelClass] using h

/-- **Second class, every order `k ≥ 1` and every even width `n = 2m ≥ 2`.** -/
theorem ruleset_class2_even (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m) :
    (∃! Q : ℝ[X], Q.Monic ∧ Q.natDegree = m ∧ HasAllRootsInOpenUnitInterval m Q ∧
      ∃ (H : ℝ[X]) (L : ℝ), X ^ k * Q ^ 4 = (C (k : ℝ) * Q + C 4 * X * derivative Q) ^ 2 * H + C L ∧ H.eval 1 = 0) ∧
    (∀ (Q H : ℝ[X]) (L : ℝ), Q.Monic → Q.natDegree = m → HasAllRootsInOpenUnitInterval m Q →
      X ^ k * Q ^ 4 = (C (k : ℝ) * Q + C 4 * X * derivative Q) ^ 2 * H + C L → H.eval 1 = 0 →
        0 < L ∧ IsClass2Kernel (2 * m) (kernelFromPoly (2 * m) ((C (Q.eval 0)⁻¹ * Q) ^ 2)) ∧
        (∀ u : ℤ → ℝ, IsClass2Kernel (2 * m) u → (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| ^ 2 ≤ smoothingRatio k (2 * m) u) ∧
        (∀ u : ℤ → ℝ, IsClass2Kernel (2 * m) u →
          (smoothingRatio k (2 * m) u = (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| ^ 2 ↔
            u = kernelFromPoly (2 * m) ((C (Q.eval 0)⁻¹ * Q) ^ 2)))) := by
  have hM : paramM (2 * m) .class2 = m := by simp [paramM]
  have hE : paramE (2 * m) .class2 = 0 := by simp [paramE]
  have h := ruleset k hk (2 * m) .class2 (by rw [hM]; exact hm)
  simp only [F_poly, D_poly, optimalPoly, InKernelClass, hM, hE, paramH, ite_true, mul_zero, pow_zero, mul_one, one_mul,
    forall_true_left, show 4 / 2 = 2 from rfl, Nat.cast_ofNat] at h
  exact h

/-- **Second class, every order `k ≥ 1` and every odd width `n = 2m + 1 ≥ 3`.** -/
theorem ruleset_class2_odd (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m) :
    (∃! Q : ℝ[X], Q.Monic ∧ Q.natDegree = m ∧ HasAllRootsInOpenUnitInterval m Q ∧
      ∃ (H : ℝ[X]) (L : ℝ), X ^ k * (X - 1) ^ 2 * Q ^ 4 =
        ((C ((k + 2 : ℕ) : ℝ) * X - C (k : ℝ)) * Q + C 4 * X * (X - 1) * derivative Q) ^ 2 * H + C L) ∧
    (∀ (Q H : ℝ[X]) (L : ℝ), Q.Monic → Q.natDegree = m → HasAllRootsInOpenUnitInterval m Q →
      X ^ k * (X - 1) ^ 2 * Q ^ 4 =
        ((C ((k + 2 : ℕ) : ℝ) * X - C (k : ℝ)) * Q + C 4 * X * (X - 1) * derivative Q) ^ 2 * H + C L →
        0 < L ∧ IsClass2Kernel (2 * m + 1) (kernelFromPoly (2 * m + 1) ((1 - X) * (C (Q.eval 0)⁻¹ * Q) ^ 2)) ∧
        (∀ u : ℤ → ℝ, IsClass2Kernel (2 * m + 1) u →
          (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| ^ 2 ≤ smoothingRatio k (2 * m + 1) u) ∧
        (∀ u : ℤ → ℝ, IsClass2Kernel (2 * m + 1) u →
          (smoothingRatio k (2 * m + 1) u = (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| ^ 2 ↔
            u = kernelFromPoly (2 * m + 1) ((1 - X) * (C (Q.eval 0)⁻¹ * Q) ^ 2)))) := by
  have hM : paramM (2 * m + 1) .class2 = m := by simp only [paramM]; omega
  have hE : paramE (2 * m + 1) .class2 = 1 := by simp only [paramE]; omega
  have h := ruleset k hk (2 * m + 1) .class2 (by rw [hM]; exact hm)
  simp only [F_poly, D_poly, optimalPoly, InKernelClass, hM, hE, paramH, one_ne_zero, ite_false, mul_one, pow_one,
    false_implies, forall_true_left, and_true, show 4 / 2 = 2 from rfl, Nat.cast_ofNat] at h
  exact h

/-- **The widths without an unknown**: `n = 0` in both classes, where the constant is `2^k`, and `n = 1` in the second class. -/
theorem without_unknown (k : ℕ) (hk : 1 ≤ k) :
    (∀ (cls : KernelClass) (u : ℤ → ℝ), InKernelClass 0 cls u → smoothingRatio k 0 u = 2 ^ k) ∧
    (∀ u : ℤ → ℝ, IsClass2Kernel 1 u →
      (2 : ℝ) ^ k * Real.sqrt (((k : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ k * ((2 : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2) ≤ smoothingRatio k 1 u ∧
      (smoothingRatio k 1 u = (2 : ℝ) ^ k * Real.sqrt (((k : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ k * ((2 : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2) ↔
        u = kernelFromPoly 1 (1 - X))) := by
  constructor
  · intro cls u hu
    have hu1 : IsClass1Kernel 0 u := by
      cases cls with
      | class1 => exact hu
      | class2 => exact hu.toIsClass1Kernel
    exact (SmoothProof.case_n0_optimality hk u hu1.supp hu1.symm hu1.sum_one).2
  · intro u hu
    obtain ⟨⟨Q, hQ, _⟩, hall⟩ := main_smoothing_theorem k hk 1 .class2
    obtain ⟨_, _, _, hlb, hiff⟩ := hall Q hQ.1 hQ.2
    have hQ1 : Q = 1 := by
      have h0 : Q.natDegree = 0 := hQ.1.2.1
      have := eq_C_of_natDegree_eq_zero h0
      have hc : Q.coeff 0 = 1 := by simpa [leadingCoeff, h0] using hQ.1.1.leadingCoeff
      rw [this, hc, map_one]
    subst hQ1
    have hc : optimalConstant k 1 .class2 1 =
        (2 : ℝ) ^ k * Real.sqrt (((k : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ k * ((2 : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2) := by
      simp [optimalConstant, levelL, paramM, paramE, paramH]
    have hp : optimalPoly 1 .class2 1 = 1 - X := by simp [optimalPoly, paramE, paramH]
    have h1 := hlb u hu
    have h2 := hiff u hu
    rw [hc] at h1 h2
    rw [hp] at h2
    exact ⟨h1, h2⟩

end DiscreteSmoothing

#print axioms DiscreteSmoothing.equations_written_out
#print axioms DiscreteSmoothing.ruleset
#print axioms DiscreteSmoothing.ruleset_class1
#print axioms DiscreteSmoothing.ruleset_class2_even
#print axioms DiscreteSmoothing.ruleset_class2_odd
#print axioms DiscreteSmoothing.without_unknown
