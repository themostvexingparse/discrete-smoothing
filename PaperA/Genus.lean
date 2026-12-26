import PaperB.A2Level
import Mathlib.Analysis.Complex.Polynomial.Basic
import DiscreteSmoothing.Minimax
import DiscreteSmoothing.Ruleset

/-!
# The Pell–Abel identities of the genus classification (Proposition 8.1)

For every solution of the division system with at least one free zero we prove the identity `T² - 1 = G U²`, that `G` has no
repeated complex root, and its degree, which is even. The genus of the smooth projective curve `y² = G(t)` is then
`deg G/2 - 1` by the standard formula for hyperelliptic curves; that last step (the definition of the genus) is not in Lean.
The widths without a free zero (`n = 0, 1` in parts (3), (4)) are in `GenusZero.lean`; for part (1) see the main theorem.
-/

open Polynomial

namespace DiscreteSmoothing.Limit

lemma isCoprime_of_isUnit_left' {R : Type*} [CommRing R] {a b : R} (h : IsUnit a) : IsCoprime a b := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨↑u⁻¹, 0, by simp⟩

/-- `X - r` is prime to a polynomial that does not vanish at `r`. -/
lemma coprime_of_eval {K : Type*} [Field K] {r : K} {P : K[X]} (h : P.eval r ≠ 0) : IsCoprime (X - C r) P :=
  ((irreducible_X_sub_C r).coprime_iff_not_dvd).mpr fun h1 => h (dvd_iff_isRoot.mp h1)

lemma squarefree_X_pow_mul {K : Type*} [Field K] {i : ℕ} (hi : i < 2) {P : K[X]} (hP : Squarefree P) (h0 : P.eval 0 ≠ 0) :
    Squarefree (X ^ i * P) := by
  interval_cases i
  · simpa using hP
  · rw [pow_one, squarefree_mul_iff]
    have h1 := coprime_of_eval (r := (0 : K)) h0
    rw [C_0, sub_zero] at h1
    exact ⟨h1.isRelPrime, irreducible_X.squarefree, hP⟩

lemma dpoly_eq (k e h : ℕ) (Q : ℝ[X]) : PaperB.Dpoly k h e Q = SmoothProof.Dpoly k e h Q := rfl

/-- The facts of Proposition 2.7 for a real solution, after extension to `ℂ`. -/
lemma complex_facts {k h e m : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) {Q H : ℝ[X]} {L : ℝ} (hmon : Q.Monic)
    (hdeg : Q.natDegree = m) (hs : PaperB.SolvesWith k h e Q H L) :
    L ≠ 0 ∧ Squarefree (H.map (algebraMap ℝ ℂ)) ∧ H.eval 0 ≠ 0 ∧ (e = 1 → H.eval 1 ≠ 0) := by
  have hev : ∀ (P : ℝ[X]) (x : ℝ), (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := fun P x => by
    rw [eval_map]; exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) x (p := P)
  have hs' : PaperB.SolvesWith k h e (Q.map (algebraMap ℝ ℂ)) (H.map (algebraMap ℝ ℂ)) (L : ℂ) := by
    obtain ⟨h1, h2⟩ := hs
    refine ⟨?_, fun h3 => ?_⟩
    · have h4 := congrArg (Polynomial.map (algebraMap ℝ ℂ)) h1
      unfold PaperB.Fpoly PaperB.Dpoly at h4 ⊢
      split_ifs at h4 ⊢ with h5
      · simpa [Polynomial.map_mul, Polynomial.map_pow, derivative_map] using h4
      · simpa [Polynomial.map_mul, Polynomial.map_pow, derivative_map] using h4
    · have := hev H 1
      rw [h2 h3] at this; simpa using this
  obtain ⟨h1, _, _, _, _, h6, h7, h8⟩ := PaperB.a2 (K := ℂ) hk hh he hm (hmon.map _) (by rw [natDegree_map, hdeg]) hs'
  refine ⟨by exact_mod_cast h1, h6, fun h0 => h7 ?_, fun h9 h0 => h8 h9 ?_⟩
  · have := hev H 0
    rw [h0] at this; simpa using this
  · have := hev H 1
    rw [h0] at this; simpa using this

lemma natDegree_solution {k h e m : ℕ} (hk : 1 ≤ k) (he : e = 0 ∨ e = 1) (hm : 1 ≤ m) {Q H : ℝ[X]} {L : ℝ}
    (hmon : Q.Monic) (hdeg : Q.natDegree = m) (hs : PaperB.SolvesWith k h e Q H L) (hH : H ≠ 0) :
    H.natDegree + 2 * (m + e) = k + 2 * e + h * m := by
  have h1 := congrArg natDegree hs.1
  have hF : (PaperB.Fpoly k h e Q).natDegree = k + 2 * e + h * m := by
    unfold PaperB.Fpoly
    have h2 : ((X - 1 : ℝ[X]) ^ (2 * e)).Monic := by
      have := (monic_X_sub_C (1 : ℝ)).pow (2 * e); rwa [C_1] at this
    rw [((monic_X_pow k).mul h2).natDegree_mul (hmon.pow h), (monic_X_pow k).natDegree_mul h2, natDegree_X_pow, natDegree_pow,
      natDegree_pow, hdeg]
    have : (X - 1 : ℝ[X]).natDegree = 1 := by rw [← C_1, natDegree_X_sub_C]
    rw [this]; ring
  obtain ⟨hD, hDl⟩ := SmoothProof.Dpoly_natDegree_leadingCoeff (k := k) (e := e) (h := h) hk he hmon hdeg
  rw [← dpoly_eq] at hD
  have hD0 : PaperB.Dpoly k h e Q ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hD; omega
  rw [hF, natDegree_add_C, natDegree_mul (pow_ne_zero 2 hD0) hH, natDegree_pow, hD] at h1
  omega

/-- **Proposition 8.1, parts (2) and (4).** For a real solution of the division system with `m ≥ 1` free zeros, any `h = 2 h'`
(`h' = 1` in the first class, `h' = 2` in the second): `T = 2F/L - 1`, `U = 2 t^{⌊k/2⌋} (t-1)^e Q^{h'} D/L` and
`G = t^{k mod 2} H` satisfy `T² - 1 = G U²`; `G` has no repeated complex root, and `deg G = (k mod 2) + k + h m - 2 m`.
In the first class (`h = 2`, `e = 0`) this is `2⌈k/2⌉`, genus `⌊(k-1)/2⌋`; in the second class (`h = 4`) for odd `k` it is
`k + 2m + 1`, genus `m + (k-1)/2`. -/
theorem genus_direct {k h' e m : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h') (he : e = 0 ∨ e = 1) (hm : 1 ≤ m) {Q H : ℝ[X]} {L : ℝ}
    (hmon : Q.Monic) (hdeg : Q.natDegree = m) (hs : PaperB.SolvesWith k (2 * h') e Q H L) :
    (C (2 / L) * PaperB.Fpoly k (2 * h') e Q - 1) ^ 2 - 1 =
        (X ^ (k % 2) * H) * (C (2 / L) * X ^ (k / 2) * (X - 1) ^ e * Q ^ h' * PaperB.Dpoly k (2 * h') e Q) ^ 2 ∧
      Squarefree ((X ^ (k % 2) * H).map (algebraMap ℝ ℂ)) ∧
      (X ^ (k % 2) * H).natDegree + 2 * m = k % 2 + k + 2 * h' * m ∧
      (h' = 1 → (X ^ (k % 2) * H).natDegree = 2 * ((k + 1) / 2) ∧ (X ^ (k % 2) * H).natDegree / 2 - 1 = (k - 1) / 2) ∧
      (h' = 2 → k % 2 = 1 → (X ^ (k % 2) * H).natDegree = k + 2 * m + 1 ∧
        (X ^ (k % 2) * H).natDegree / 2 - 1 = m + (k - 1) / 2) := by
  obtain ⟨hL, hsq, h0, _⟩ := complex_facts hk (by omega) (by omega) hm hmon hdeg hs
  have hH0 : H ≠ 0 := by rintro rfl; simp at h0
  have hd := natDegree_solution hk he hm hmon hdeg hs hH0
  have hdG : (X ^ (k % 2) * H).natDegree = k % 2 + H.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hH0, natDegree_X_pow]
  refine ⟨?_, ?_, by rw [hdG]; omega, fun h1 => ?_, fun h1 h2 => ?_⟩
  · have h1 := hs.1
    have h2 : C (2 / L) * C L = (2 : ℝ[X]) := by rw [← C_mul, div_mul_cancel₀ _ hL]; exact map_ofNat C 2
    have h3 : (X : ℝ[X]) ^ (k % 2) * (X ^ (k / 2)) ^ 2 = X ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h4 : PaperB.Fpoly k (2 * h') e Q = X ^ k * ((X - 1) ^ e) ^ 2 * (Q ^ h') ^ 2 := by
      unfold PaperB.Fpoly; rw [← pow_mul, ← pow_mul, mul_comm e 2, mul_comm h' 2]
    have h5 : (X ^ (k % 2) * H) * (C (2 / L) * X ^ (k / 2) * (X - 1) ^ e * Q ^ h' * PaperB.Dpoly k (2 * h') e Q) ^ 2 =
        C (2 / L) ^ 2 * PaperB.Fpoly k (2 * h') e Q * (PaperB.Dpoly k (2 * h') e Q ^ 2 * H) := by
      rw [h4, ← h3]; ring
    have h6 : PaperB.Dpoly k (2 * h') e Q ^ 2 * H = PaperB.Fpoly k (2 * h') e Q - C L := by rw [h1]; ring
    rw [h5, h6]
    linear_combination (C (2 / L) * PaperB.Fpoly k (2 * h') e Q) * h2
  · rw [Polynomial.map_mul, Polynomial.map_pow, map_X]
    refine squarefree_X_pow_mul (Nat.mod_lt _ two_pos) hsq ?_
    have := Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) (0 : ℝ) (p := H)
    rw [map_zero] at this
    rw [eval_map, this]
    simpa using h0
  · subst h1; rw [hdG]; constructor <;> omega
  · subst h1; rw [hdG]; constructor <;> omega

/-- **Proposition 8.1, part (3)** (second class, even order `k = 2l`, `n ≥ 2`). For the solution whose free zeros lie in `(0,1)`:
with `A = t^l (1-t)^e Q²` and `s = √L`, `D²` divides `A - s`; the quotient `K` has degree `l - e`; `T = 2A/s - 1`,
`U = 2 t^{⌊l/2⌋} Q D/s` and `G = t^{l mod 2} (1-t)^e K` satisfy `T² - 1 = G U²`; `G` has no repeated complex root and
`deg G = 2⌈l/2⌉`, genus `⌊(l-1)/2⌋`. -/
theorem genus_even {l e m : ℕ} (hl : 1 ≤ l) (he : e = 0 ∨ e = 1) (hm : 1 ≤ m) {Q H : ℝ[X]} {L : ℝ} (hL : 0 < L)
    (hroots : HasAllRootsInOpenUnitInterval m Q) (hs : PaperB.SolvesWith (2 * l) 4 e Q H L) :
    ∃ K : ℝ[X], X ^ l * (1 - X) ^ e * Q ^ 2 - C (Real.sqrt L) = PaperB.Dpoly (2 * l) 4 e Q ^ 2 * K ∧
      K.natDegree = l - e ∧
      (C (2 / Real.sqrt L) * (X ^ l * (1 - X) ^ e * Q ^ 2) - 1) ^ 2 - 1 =
        (X ^ (l % 2) * ((1 - X) ^ e * K)) * (C (2 / Real.sqrt L) * X ^ (l / 2) * Q * PaperB.Dpoly (2 * l) 4 e Q) ^ 2 ∧
      Squarefree ((X ^ (l % 2) * ((1 - X) ^ e * K)).map (algebraMap ℝ ℂ)) ∧
      (X ^ (l % 2) * ((1 - X) ^ e * K)).natDegree = 2 * ((l + 1) / 2) ∧
      (X ^ (l % 2) * ((1 - X) ^ e * K)).natDegree / 2 - 1 = (l - 1) / 2 := by
  classical
  obtain ⟨y, hy, hy01, hQ⟩ := id hroots
  have hmon : Q.Monic := by rw [hQ]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hdeg : Q.natDegree = m := by rw [hQ, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]; simp
  obtain ⟨_, hsq, h0, h1⟩ := complex_facts (by omega) (by omega) (by omega) hm hmon hdeg hs
  have hH0 : H ≠ 0 := by rintro rfl; simp at h0
  have hd := natDegree_solution (by omega) he hm hmon hdeg hs hH0
  obtain ⟨p, _, hp01, _, _, hD, _⟩ := SmoothProof.rolle_peak_structure (k := 2 * l) (e := e) (h := 4) (by omega) hm he
    (Or.inr rfl) hy hy01
  simp only [← hQ] at hD
  rw [← dpoly_eq] at hD
  set D := PaperB.Dpoly (2 * l) 4 e Q with hDdef
  set s := Real.sqrt L with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL
  have hsL : s ^ 2 = L := Real.sq_sqrt hL.le
  set A : ℝ[X] := X ^ l * (1 - X) ^ e * Q ^ 2 with hA
  have hFA : PaperB.Fpoly (2 * l) 4 e Q = A ^ 2 := by
    unfold PaperB.Fpoly
    rw [hA]
    have : (X - 1 : ℝ[X]) ^ (2 * e) = ((1 - X) ^ e) ^ 2 := by
      rw [← pow_mul, mul_comm e 2, pow_mul, pow_mul]; congr 1; ring
    rw [this, mul_comm 2 l, pow_mul]; ring
  have hfac : (A - C s) * (A + C s) = D ^ 2 * H := by
    have h2 := hs.1
    rw [hFA, ← hsL, C_pow] at h2
    linear_combination h2
  -- `D` is prime to `A + s`, because the zeros of `D` lie in `(0,1)`, where `A ≥ 0`
  have hcop : IsCoprime (D ^ 2) (A + C s) := by
    refine IsCoprime.pow_left ?_
    rw [hD]
    refine IsCoprime.mul_left ?_ (IsCoprime.prod_left fun j _ => coprime_of_eval ?_)
    · exact isCoprime_of_isUnit_left' (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by positivity)))
    · have h2 := hp01 j
      have h3 : 0 ≤ A.eval (p j) := by
        rw [hA]; simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
        exact mul_nonneg (mul_nonneg (pow_nonneg h2.1.le _) (pow_nonneg (by linarith) _)) (sq_nonneg _)
      rw [eval_add, eval_C]; linarith
  obtain ⟨K, hK⟩ : D ^ 2 ∣ A - C s := hcop.dvd_of_dvd_mul_right (by rw [hfac]; exact dvd_mul_right _ _)
  have hD0 : D ≠ 0 := by
    have := (SmoothProof.Dpoly_natDegree_leadingCoeff (k := 2 * l) (e := e) (h := 4) (by omega) he hmon hdeg).1
    rw [← dpoly_eq] at this
    intro h2; rw [← hDdef, h2, natDegree_zero] at this; omega
  have hHK : H = K * (A + C s) := by
    have h2 : D ^ 2 * H = D ^ 2 * (K * (A + C s)) := by rw [← hfac, hK]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hD0) h2
  have hK0 : K ≠ 0 := by rintro rfl; rw [zero_mul] at hHK; exact hH0 hHK
  have hAs0 : A + C s ≠ 0 := by intro h2; rw [h2, mul_zero] at hHK; exact hH0 hHK
  -- degrees
  have h1X : (1 - X : ℝ[X]).natDegree = 1 := by
    have : (1 - X : ℝ[X]) = -(X - C 1) := by rw [C_1]; ring
    rw [this, natDegree_neg, natDegree_X_sub_C]
  have h1X0 : (1 - X : ℝ[X]) ≠ 0 := by intro h2; rw [h2, natDegree_zero] at h1X; omega
  have hAd : A.natDegree = l + e + 2 * m := by
    rw [hA, natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h1X0)) (pow_ne_zero _ hmon.ne_zero),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h1X0), natDegree_X_pow, natDegree_pow, natDegree_pow, hdeg, h1X]
    ring
  have hKd : K.natDegree = l - e := by
    have h2 := congrArg natDegree hHK
    rw [natDegree_mul hK0 hAs0, natDegree_add_C, hAd] at h2
    omega
  have hGd : (X ^ (l % 2) * ((1 - X) ^ e * K)).natDegree = l % 2 + (e + (l - e)) := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (mul_ne_zero (pow_ne_zero _ h1X0) hK0),
      natDegree_mul (pow_ne_zero _ h1X0) hK0, natDegree_X_pow, natDegree_pow, h1X, hKd, mul_one]
  refine ⟨K, hK, hKd, ?_, ?_, by rw [hGd]; omega, by rw [hGd]; omega⟩
  · have h2 : C (2 / s) * C s = (2 : ℝ[X]) := by rw [← C_mul, div_mul_cancel₀ _ hs0.ne']; exact map_ofNat C 2
    have h3 : (X : ℝ[X]) ^ (l % 2) * (X ^ (l / 2)) ^ 2 = X ^ l := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h4 : (X ^ (l % 2) * ((1 - X) ^ e * K)) * (C (2 / s) * X ^ (l / 2) * Q * D) ^ 2 = C (2 / s) ^ 2 * A * (D ^ 2 * K) := by
      rw [hA, ← h3]; ring
    rw [h4, ← hK]
    linear_combination (C (2 / s) * A) * h2
  · have hKsq : Squarefree (K.map (algebraMap ℝ ℂ)) := by
      rw [hHK, Polynomial.map_mul] at hsq
      exact hsq.squarefree_of_dvd (dvd_mul_right _ _)
    have hKe : ∀ x : ℝ, H.eval x ≠ 0 → (K.map (algebraMap ℝ ℂ)).eval (x : ℂ) ≠ 0 := by
      intro x hx
      have h2 := Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) x (p := K)
      have h3 : K.eval x ≠ 0 := by
        intro h4; rw [hHK, eval_mul, h4, zero_mul] at hx; exact hx rfl
      rw [eval_map]
      have h5 : eval₂ (algebraMap ℝ ℂ) (x : ℂ) K = ((K.eval x : ℝ) : ℂ) := h2
      rw [h5]; exact_mod_cast h3
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X]
    rcases he with rfl | rfl
    · rw [pow_zero, one_mul]
      exact squarefree_X_pow_mul (Nat.mod_lt _ two_pos) hKsq (by simpa using hKe 0 h0)
    · have h2 : ((1 - X) ^ 1 * K : ℝ[X]).map (algebraMap ℝ ℂ) = (-1 : ℂ[X]) * ((X - C 1) * K.map (algebraMap ℝ ℂ)) := by
        rw [pow_one, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_X, C_1]; ring
      have h3 : Squarefree ((X - C (1 : ℂ)) * K.map (algebraMap ℝ ℂ)) := by
        rw [squarefree_mul_iff]
        exact ⟨(coprime_of_eval (by simpa using hKe 1 (h1 rfl))).isRelPrime, (irreducible_X_sub_C _).squarefree, hKsq⟩
      refine squarefree_X_pow_mul (Nat.mod_lt _ two_pos) ?_ ?_
      · rw [h2, squarefree_mul_iff]
        exact ⟨(isCoprime_of_isUnit_left' (isUnit_one.neg)).isRelPrime, (isUnit_one.neg).squarefree, h3⟩
      · rw [h2]
        simp only [eval_mul, eval_neg, eval_one, eval_sub, eval_X, eval_C]
        have := hKe 0 h0
        simpa using this

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.genus_direct
#print axioms DiscreteSmoothing.Limit.genus_even
