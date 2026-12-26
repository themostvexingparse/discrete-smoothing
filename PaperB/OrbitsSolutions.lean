import PaperB.Orbits
import PaperB.Simple

/-!
# Lemma 2.1 for the solutions of the division system (Paper B)

Over an algebraic closure `Qb` of `ℚ`, with `k, h ≥ 1`, `e ≤ 1`, `m ≥ 1`:

* `isSolution_map`: a field homomorphism maps solutions to solutions; so the Galois group permutes them.
* `L_unique`: the constant `L` of a solution is determined by `Q`; `Yfun Q = Y(Q)` is therefore well defined on
  solutions, and `Yfun_smul`: `Y(σQ) = σ(Y(Q))`.
* `lemma_orbits`: if `S` is the (finite) set of all solutions, then
  (1) a linear form `ℓ` with rational coefficients in the coefficients of `Q` takes distinct values on `S`; the
  eliminant `E = ∏_{Q ∈ S} (X - ℓ(Q))` has rational coefficients and is separable; its monic irreducible factors are the
  minimal polynomials of the `ℓ(Q)`, and the degree of that of `ℓ(Q)` is the size of the orbit of `Q`;
  (2) for every solution, `[ℚ(Y(Q)):ℚ]` divides the size of the orbit of `Q`, with equality if and only if `Y` is
  injective on the orbit.

The finiteness of the set of solutions is a hypothesis here; it follows from Paper A, Proposition 2.7, whose count is
`DiscreteSmoothing.Count.solution_count_of_exists` in `PaperA/SolutionCount.lean` (not imported here). Every `G`-stable subset gives a rational factor by `Orbits.eliminant` applied to it.
-/

open Polynomial

namespace PaperB

section Map

variable {K K' : Type*} [Field K] [Field K']

lemma Fpoly_map (φ : K →+* K') (k h e : ℕ) (Q : K[X]) : (Fpoly k h e Q).map φ = Fpoly k h e (Q.map φ) := by
  simp [Fpoly, Polynomial.map_mul, Polynomial.map_pow]

lemma Dpoly_map (φ : K →+* K') (k h e : ℕ) (Q : K[X]) : (Dpoly k h e Q).map φ = Dpoly k h e (Q.map φ) := by
  unfold Dpoly
  split_ifs <;> simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, derivative_map, map_ofNat]

lemma solvesWith_ringHom (φ : K →+* K') {k h e : ℕ} {Q H : K[X]} {L : K} (hs : SolvesWith k h e Q H L) :
    SolvesWith k h e (Q.map φ) (H.map φ) (φ L) := by
  refine ⟨?_, fun he => ?_⟩
  · have := congrArg (Polynomial.map φ) hs.1
    rwa [Fpoly_map, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Dpoly_map, map_C] at this
  · rw [eval_map, eval₂_at_one, hs.2 he, map_zero]

lemma isSolution_map (φ : K →+* K') {k h e m : ℕ} {Q : K[X]} (hs : IsSolution k h e m Q) :
    IsSolution k h e m (Q.map φ) := by
  obtain ⟨hmon, hdeg, H, L, hsw⟩ := hs
  exact ⟨hmon.map φ, by rw [natDegree_map, hdeg], H.map φ, φ L, solvesWith_ringHom φ hsw⟩

end Map

variable {K : Type*} [Field K] [CharZero K]

/-- The constant of a solution is determined by `Q`. -/
lemma L_unique {k h e m : ℕ} (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) {Q H H' : K[X]} {L L' : K}
    (hmon : Q.Monic) (hdeg : Q.natDegree = m) (hs : SolvesWith k h e Q H L) (hs' : SolvesWith k h e Q H' L') :
    L = L' := by
  have hD := natDegree_Dpoly_ge (h := h) hk he hm hmon hdeg
  have hD0 : Dpoly k h e Q ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hD; omega
  have heq : Dpoly k h e Q ^ 2 * (H - H') = C (L' - L) := by
    rw [map_sub, mul_sub]
    have := hs.1.symm.trans hs'.1
    linear_combination this
  by_cases hH : H - H' = 0
  · rw [hH, mul_zero, eq_comm, C_eq_zero, sub_eq_zero] at heq
    exact heq.symm
  · exfalso
    have h1 := congrArg natDegree heq
    rw [natDegree_C, natDegree_mul (pow_ne_zero 2 hD0) hH, natDegree_pow] at h1
    omega

open Classical in
/-- `L(Q)` for a solution `Q` (and `0` otherwise). -/
noncomputable def Lfun (k h e : ℕ) (Q : K[X]) : K := if hQ : ∃ H L, SolvesWith k h e Q H L then hQ.choose_spec.choose else 0

lemma solvesWith_Lfun {k h e : ℕ} {Q : K[X]} (hQ : ∃ H L, SolvesWith k h e Q H L) :
    ∃ H, SolvesWith k h e Q H (Lfun k h e Q) := by
  rw [Lfun, dif_pos hQ]
  exact ⟨hQ.choose, hQ.choose_spec.choose_spec⟩

/-- `Y(Q) = 4^k L(Q) / Q(0)^h`. -/
noncomputable def Yfun (k h e : ℕ) (Q : K[X]) : K := Yval k h Q (Lfun k h e Q)

lemma Lfun_map {k h e m : ℕ} (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) (φ : K →+* K) {Q : K[X]}
    (hs : IsSolution k h e m Q) : Lfun k h e (Q.map φ) = φ (Lfun k h e Q) := by
  obtain ⟨hmon, hdeg, hQ⟩ := hs
  obtain ⟨H, hH⟩ := solvesWith_Lfun hQ
  have h1 := solvesWith_ringHom φ hH
  obtain ⟨H', hH'⟩ := solvesWith_Lfun ⟨_, _, h1⟩
  exact L_unique hk he hm (hmon.map φ) (by rw [natDegree_map, hdeg]) hH' h1

lemma Yfun_map {k h e m : ℕ} (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) (φ : K →+* K) {Q : K[X]}
    (hs : IsSolution k h e m Q) : Yfun k h e (Q.map φ) = φ (Yfun k h e Q) := by
  rw [Yfun, Yfun, Lfun_map hk he hm φ hs, Yval, Yval, map_div₀, map_mul, map_pow, map_pow, eval_map, eval₂_at_zero,
    coeff_zero_eq_eval_zero, map_ofNat]

section Galois

variable {Qb : Type*} [Field Qb] [Algebra ℚ Qb] [IsAlgClosure ℚ Qb]

omit [IsAlgClosure ℚ Qb] in
lemma smul_poly (σ : Gal(Qb/ℚ)) (Q : Qb[X]) : σ • Q = Q.map (σ : Qb →+* Qb) := by
  rw [smul_eq_map]
  rfl

/-- The coefficient vector `(c_0, …, c_{m-1})` of `Q`. -/
noncomputable def coeffVec (m : ℕ) (Q : Qb[X]) : Fin m → Qb := fun i => Q.coeff i

omit [IsAlgClosure ℚ Qb] in
lemma coeffVec_injOn {m : ℕ} {Q Q' : Qb[X]} (hQ : Q.Monic) (hd : Q.natDegree = m) (hQ' : Q'.Monic)
    (hd' : Q'.natDegree = m) (h : coeffVec m Q = coeffVec m Q') : Q = Q' := by
  ext n
  rcases lt_trichotomy n m with hn | rfl | hn
  · exact congrFun h ⟨n, hn⟩
  · have h1 : Q.coeff n = 1 := hd ▸ hQ.coeff_natDegree
    have h2 : Q'.coeff n = 1 := hd' ▸ hQ'.coeff_natDegree
    rw [h1, h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

omit [IsAlgClosure ℚ Qb] in
lemma coeffVec_smul (m : ℕ) (σ : Gal(Qb/ℚ)) (Q : Qb[X]) : coeffVec m (σ • Q) = σ • coeffVec m Q := by
  funext i
  rw [smul_poly, coeffVec, coeff_map, Pi.smul_apply, AlgEquiv.smul_def]
  rfl

/-- **Lemma 2.1** for the set `S` of all solutions. -/
theorem lemma_orbits {k h e m : ℕ} (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) (S : Finset Qb[X])
    (hS : ∀ Q, Q ∈ S ↔ IsSolution k h e m Q) :
    (∃ c : Fin m → ℚ, Set.InjOn (fun Q => ∑ i, algebraMap ℚ Qb (c i) * coeffVec m Q i) S ∧
      ∃ E : ℚ[X], E.map (algebraMap ℚ Qb) = ∏ Q ∈ S, (X - C (∑ i, algebraMap ℚ Qb (c i) * coeffVec m Q i)) ∧
        E.Separable ∧
        (∀ q : ℚ[X], q.Monic → Irreducible q → q ∣ E →
          ∃ Q ∈ S, q = minpoly ℚ (∑ i, algebraMap ℚ Qb (c i) * coeffVec m Q i)) ∧
        ∀ Q ∈ S, minpoly ℚ (∑ i, algebraMap ℚ Qb (c i) * coeffVec m Q i) ∣ E ∧
          (minpoly ℚ (∑ i, algebraMap ℚ Qb (c i) * coeffVec m Q i)).natDegree =
            (MulAction.orbit Gal(Qb/ℚ) Q).ncard) ∧
    ∀ Q ∈ S, (minpoly ℚ (Yfun k h e Q)).natDegree ∣ (MulAction.orbit Gal(Qb/ℚ) Q).ncard ∧
      ((minpoly ℚ (Yfun k h e Q)).natDegree = (MulAction.orbit Gal(Qb/ℚ) Q).ncard ↔
        Set.InjOn (Yfun k h e) (MulAction.orbit Gal(Qb/ℚ) Q)) := by
  classical
  have : CharZero Qb := charZero_of_injective_algebraMap (algebraMap ℚ Qb).injective
  have hstab : ∀ σ : Gal(Qb/ℚ), ∀ Q ∈ S, σ • Q ∈ S := fun σ Q hQ => by
    rw [hS] at hQ ⊢
    rw [smul_poly]
    exact isSolution_map _ hQ
  have hY : ∀ σ : Gal(Qb/ℚ), ∀ Q ∈ S, Yfun k h e (σ • Q) = σ (Yfun k h e Q) := fun σ Q hQ => by
    rw [smul_poly]
    exact Yfun_map hk he hm _ ((hS Q).mp hQ)
  refine ⟨?_, fun Q hQ => ?_⟩
  · obtain ⟨c, hc⟩ := Orbits.exists_separating_form (S.image (coeffVec m))
    set ℓ : Qb[X] → Qb := fun Q => ∑ i, algebraMap ℚ Qb (c i) * coeffVec m Q i with hℓ
    have hinj : Set.InjOn ℓ S := by
      intro Q hQ Q' hQ' h
      have h1 := hc (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hQ))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hQ')) h
      obtain ⟨hm1, hd1, -⟩ := (hS Q).mp hQ
      obtain ⟨hm2, hd2, -⟩ := (hS Q').mp hQ'
      exact coeffVec_injOn hm1 hd1 hm2 hd2 h1
    have hf : ∀ σ : Gal(Qb/ℚ), ∀ Q ∈ S, ℓ (σ • Q) = σ (ℓ Q) := fun σ Q _ => by
      simp only [hℓ]
      rw [coeffVec_smul]
      exact Orbits.form_equivariant c σ _
    obtain ⟨E, hE, hsep, hdvd, hirr, hdeg⟩ := Orbits.eliminant S hstab ℓ hf
    exact ⟨c, hinj, E, hE, hsep hinj, hirr, fun Q hQ => ⟨hdvd Q hQ, hdeg hinj Q hQ⟩⟩
  · have hsub : MulAction.orbit Gal(Qb/ℚ) Q ⊆ S := by
      rintro _ ⟨σ, rfl⟩
      exact hstab σ Q hQ
    exact Orbits.degree_dvd_orbit (Yfun k h e) Q (fun σ => hY σ Q hQ) (S.finite_toSet.subset hsub)

end Galois

end PaperB

#print axioms PaperB.L_unique
#print axioms PaperB.Yfun_map
#print axioms PaperB.lemma_orbits
