import PaperB.OneZeroMinus
import PaperB.OneZeroOdd
import PaperA.SolutionCount

/-!
# Paper B, Theorem 5.1(3): two orbits

Class 2, width two (`m = 1`, `h = 4`), order `2a` with odd `a`. The solutions `t - c` that solve the Class 1 system at order `a` are `a` in
number and conjugate; the others are `a + 2` in number and conjugate.
-/

open Polynomial IntermediateField

namespace PaperB

/-- Numbers that are the values of one rational polynomial at roots of one irreducible polynomial and generate the same fields. -/
lemma conj_of_param {P : ℚ[X]} (hP : Irreducible P) (R : ℚ[X]) {u₁ u₂ : ℂ} (h₁ : aeval u₁ P = 0) (h₂ : aeval u₂ P = 0) :
    minpoly ℚ (aeval u₁ R) = minpoly ℚ (aeval u₂ R) := by
  have hi₁ : IsIntegral ℚ u₁ := isAlgebraic_iff_isIntegral.mp ⟨P, hP.ne_zero, h₁⟩
  have hmin : minpoly ℚ u₁ = minpoly ℚ u₂ := by
    rw [← minpoly.eq_of_irreducible hP h₁, ← minpoly.eq_of_irreducible hP h₂]
  have hroot : u₂ ∈ (minpoly ℚ u₁).aroots ℂ := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hi₁, by rw [hmin]; exact minpoly.aeval ℚ u₂⟩
  let φ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hi₁).symm ⟨u₂, hroot⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen ℚ u₁) = u₂ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hi₁ ⟨u₂, hroot⟩
  set y := aeval (IntermediateField.AdjoinSimple.gen ℚ u₁) R with hy
  have hy1 : (IntermediateField.val ℚ⟮u₁⟯) y = aeval u₁ R := by
    rw [hy, ← aeval_algHom_apply]; rfl
  have hy2 : φ y = aeval u₂ R := by rw [hy, ← aeval_algHom_apply, hφ]
  rw [← hy1, ← hy2, minpoly.algHom_eq _ (IntermediateField.val ℚ⟮u₁⟯).injective, minpoly.algHom_eq φ φ.injective]

lemma degree_of_param {P : ℚ[X]} (hP : Irreducible P) {u c : ℂ} (h : aeval u P = 0) (hc : c ∈ ℚ⟮u⟯) (hu : u ∈ ℚ⟮c⟯) :
    (minpoly ℚ c).natDegree = P.natDegree := by
  have hi : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp ⟨P, hP.ne_zero, h⟩
  have hF : ℚ⟮c⟯ = ℚ⟮u⟯ := le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hc) (IntermediateField.adjoin_simple_le_iff.mpr hu)
  have hci : IsIntegral ℚ c := by
    haveI : FiniteDimensional ℚ ℚ⟮u⟯ := IntermediateField.adjoin.finiteDimensional hi
    exact (Algebra.IsIntegral.isIntegral (⟨c, hc⟩ : ℚ⟮u⟯) : IsIntegral ℚ (⟨c, hc⟩ : ℚ⟮u⟯)).map (IntermediateField.val ℚ⟮u⟯)
  rw [← IntermediateField.adjoin.finrank hci, hF, IntermediateField.adjoin.finrank hi, ← minpoly.eq_of_irreducible hP h,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hP.ne_zero))]

lemma isSolution_linear {k h : ℕ} {c : ℂ} :
    IsSolution k h 0 1 (X - C c) ↔ ∃ (H : ℂ[X]) (L : ℂ), SolvesWith k h 0 (X - C c) H L :=
  ⟨fun hs => hs.2.2, fun hs => ⟨monic_X_sub_C c, natDegree_X_sub_C c, hs⟩⟩

/-- The two cases of the equation. -/
lemma two_cases {a : ℕ} (ha : 1 ≤ a) (c : ℂ) :
    IsSolution (2 * a) 4 0 1 (X - C c) ↔ (a : ℂ) * c / ((a + 2 : ℕ) : ℂ) ≠ 1 ∧
      (4 * ((a : ℂ) * c / ((a + 2 : ℕ) : ℂ)) ^ (a + 2) = (((a + 2 : ℕ) : ℂ) * ((a : ℂ) * c / ((a + 2 : ℕ) : ℂ)) - a) ^ 2 ∨
        4 * ((a : ℂ) * c / ((a + 2 : ℕ) : ℂ)) ^ (a + 2) = -(((a + 2 : ℕ) : ℂ) * ((a : ℂ) * c / ((a + 2 : ℕ) : ℂ)) - a) ^ 2) := by
  have hM : ((a + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show a + 2 ≠ 0 by omega)
  have hx : ((2 * a : ℕ) : ℂ) * c / ((2 * a + 4 : ℕ) : ℂ) = (a : ℂ) * c / ((a + 2 : ℕ) : ℂ) := by
    have h1 : ((2 * a + 4 : ℕ) : ℂ) = 2 * ((a + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [h1]; push_cast at hM ⊢; field_simp
  rw [isSolution_linear, one_zero_iff (2 * a) 4 (by omega) (by decide) (by norm_num) c, hx]
  refine and_congr_right fun _ => ?_
  generalize (a : ℂ) * c / ((a + 2 : ℕ) : ℂ) = x
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  have e : x ^ (2 * a + 4) = (x ^ (a + 2)) ^ 2 := by rw [← pow_mul]; congr 1; ring
  rw [e]
  constructor
  · intro h; push_cast at h ⊢; linear_combination (1 / 16 : ℂ) * h
  · intro h; push_cast at h ⊢; linear_combination (16 : ℂ) * h

/-- The first case is Class 1 at order `a`. -/
lemma plus_iff {a : ℕ} (ha : 1 ≤ a) (c : ℂ) :
    IsSolution a 2 0 1 (X - C c) ↔ (a : ℂ) * c / ((a + 2 : ℕ) : ℂ) ≠ 1 ∧
      4 * ((a : ℂ) * c / ((a + 2 : ℕ) : ℂ)) ^ (a + 2) = (((a + 2 : ℕ) : ℂ) * ((a : ℂ) * c / ((a + 2 : ℕ) : ℂ)) - a) ^ 2 := by
  rw [isSolution_linear, one_zero_iff a 2 ha even_two le_rfl c]
  norm_num

/-- The second case: `x = -z²` with a root `z` of `2 z^{a+2} - (a+2) z² - a`. -/
lemma minus_param {a : ℕ} (ha : 1 ≤ a) (hodd : Odd a) {c : ℂ} (hs : IsSolution (2 * a) 4 0 1 (X - C c)) (hn : ¬ IsSolution a 2 0 1 (X - C c)) :
    ∃ z : ℂ, aeval z ((gm a).map (Int.castRingHom ℚ)) = 0 ∧ c = aeval z (C (-((a + 2 : ℕ) : ℚ) / a) * X ^ 2) ∧
      z = (a - ((a + 2 : ℕ) : ℂ) * ((a : ℂ) * c / ((a + 2 : ℕ) : ℂ))) / (2 * (-((a : ℂ) * c / ((a + 2 : ℕ) : ℂ))) ^ ((a + 1) / 2)) := by
  have hM : ((a + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show a + 2 ≠ 0 by omega)
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  obtain ⟨h1, h2⟩ := (two_cases ha c).mp hs
  have h3 := h2.resolve_left fun h => hn ((plus_iff ha c).mpr ⟨h1, h⟩)
  have hcx : c = ((a + 2 : ℕ) : ℂ) * ((a : ℂ) * c / ((a + 2 : ℕ) : ℂ)) / a := by field_simp
  set x := (a : ℂ) * c / ((a + 2 : ℕ) : ℂ) with hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), mul_zero, mul_zero, zero_sub] at h3
    exact pow_ne_zero 2 (neg_ne_zero.mpr ha0) (neg_eq_zero.mp h3.symm)
  obtain ⟨j, hj⟩ := hodd
  have hj1 : (a + 1) / 2 = j + 1 := by omega
  set w := (-x) ^ ((a + 1) / 2) with hw
  have hw0 : w ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hx0)
  have hw2 : w ^ 2 = x ^ (a + 1) := by
    rw [hw, ← pow_mul, show (a + 1) / 2 * 2 = a + 1 by omega, Even.neg_pow ⟨j + 1, by omega⟩]
  set z := (a - ((a + 2 : ℕ) : ℂ) * x) / (2 * w) with hz
  have hzw : 2 * w * z = a - ((a + 2 : ℕ) : ℂ) * x := by rw [hz]; field_simp
  have hz2 : z ^ 2 = -x := by
    have h4 : 4 * w ^ 2 * (z ^ 2 + x) = 0 := by
      have e : x ^ (a + 2) = x ^ (a + 1) * x := pow_succ _ _
      rw [e, ← hw2] at h3
      linear_combination (2 * w * z + (a - ((a + 2 : ℕ) : ℂ) * x)) * hzw + h3
    have := (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw0))
    linear_combination this
  refine ⟨z, ?_, ?_, rfl⟩
  · rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
    unfold gm
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_natCast]
    have e : z ^ (a + 2) = w * z := by
      rw [show a + 2 = 2 * ((a + 1) / 2) + 1 by omega, pow_succ, pow_mul, hz2]
    rw [e, hz2]
    push_cast at hzw ⊢
    linear_combination hzw
  · rw [map_mul, map_pow, aeval_X, aeval_C, hz2, hcx]
    simp only [eq_ratCast]; push_cast; ring

open Classical in
/-- **Paper B, Theorem 5.1(3), the orbits.** Let `a` be odd. Among the solutions `Q = t - c` of the Class 2 system of order `2a` and width
two, those that solve the Class 1 system of order `a` and width one are `a` in number, and the others `a + 2`; `c` has degree `a`,
respectively `a + 2`, over `ℚ`; and two solutions are conjugate exactly if they are in the same part. -/
theorem one_zero_two_orbits {a : ℕ} (hodd : Odd a) :
    {Q : ℂ[X] | IsSolution (2 * a) 4 0 1 Q ∧ IsSolution a 2 0 1 Q}.ncard = a ∧
    {Q : ℂ[X] | IsSolution (2 * a) 4 0 1 Q ∧ ¬ IsSolution a 2 0 1 Q}.ncard = a + 2 ∧
    (∀ c : ℂ, IsSolution (2 * a) 4 0 1 (X - C c) →
      (minpoly ℚ c).natDegree = if IsSolution a 2 0 1 (X - C c) then a else a + 2) ∧
    (∀ c₁ c₂ : ℂ, IsSolution (2 * a) 4 0 1 (X - C c₁) → IsSolution (2 * a) 4 0 1 (X - C c₂) →
      (minpoly ℚ c₁ = minpoly ℚ c₂ ↔ (IsSolution a 2 0 1 (X - C c₁) ↔ IsSolution a 2 0 1 (X - C c₂)))) := by
  have ha : 1 ≤ a := hodd.pos
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hsub : ∀ Q : ℂ[X], IsSolution a 2 0 1 Q → IsSolution (2 * a) 4 0 1 Q := fun Q hQ => by
    have hQ' : Q = X - C (-Q.coeff 0) := by
      rw [hQ.1.eq_X_add_C hQ.2.1]; simp
    rw [hQ'] at hQ ⊢
    obtain ⟨h1, h2⟩ := (plus_iff ha _).mp hQ
    exact (two_cases ha _).mpr ⟨h1, Or.inl h2⟩
  obtain ⟨f1, n1⟩ := DiscreteSmoothing.Count.solution_count (k := a) (h := 2) (e := 0) (m := 1) ha le_rfl (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨f2, n2⟩ := DiscreteSmoothing.Count.solution_count (k := 2 * a) (h := 4) (e := 0) (m := 1) (by omega) le_rfl (Or.inr ⟨rfl, by omega⟩)
  have hset : {Q : ℂ[X] | IsSolution (2 * a) 4 0 1 Q ∧ IsSolution a 2 0 1 Q} = {Q | IsSolution a 2 0 1 Q} :=
    Set.ext fun Q => ⟨fun h => h.2, fun h => ⟨hsub Q h, h⟩⟩
  have hset2 : {Q : ℂ[X] | IsSolution (2 * a) 4 0 1 Q ∧ ¬ IsSolution a 2 0 1 Q} = {Q | IsSolution (2 * a) 4 0 1 Q} \ {Q | IsSolution a 2 0 1 Q} := rfl
  rw [Nat.choose_one_right] at n1 n2
  have hdeg : ∀ c : ℂ, IsSolution (2 * a) 4 0 1 (X - C c) →
      (minpoly ℚ c).natDegree = if IsSolution a 2 0 1 (X - C c) then a else a + 2 := fun c hc => by
    split_ifs with h
    · exact (one_zero_odd hodd).1 c h
    · obtain ⟨z, hz, h1, h2⟩ := minus_param ha hodd hc h
      have h3 := degree_of_param (gm_irreducible ha hodd) (c := c) hz
        (by
          rw [h1, map_mul, map_pow, aeval_X, aeval_C]
          exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ z) _)) ?_
      · rw [h3, natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)), gm_natDegree ha]
      · have hc' := IntermediateField.mem_adjoin_simple_self ℚ c
        have hn : ∀ n : ℕ, (n : ℂ) ∈ ℚ⟮c⟯ := fun n => IntermediateField.natCast_mem _ n
        have hx : (a : ℂ) * c / ((a + 2 : ℕ) : ℂ) ∈ ℚ⟮c⟯ := div_mem (mul_mem (hn a) hc') (hn (a + 2))
        have h22 : (2 : ℂ) ∈ ℚ⟮c⟯ := by exact_mod_cast hn 2
        rw [h2]
        exact div_mem (sub_mem (hn a) (mul_mem (hn (a + 2)) hx)) (mul_mem h22 (pow_mem (neg_mem hx) _))
  refine ⟨by rw [hset, n1]; omega, ?_, hdeg, fun c₁ c₂ h₁ h₂ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hset2, Set.ncard_sdiff (fun Q hQ => hsub Q hQ) f1, n1, n2]; omega
  · have e1 := hdeg c₁ h₁
    have e2 := hdeg c₂ h₂
    rw [h, e2] at e1
    split_ifs at e1 with h3 h4 h4
    · exact ⟨fun _ => h3, fun _ => h4⟩
    · omega
    · omega
    · exact ⟨fun h => absurd h h4, fun h => absurd h h3⟩
  · by_cases h3 : IsSolution a 2 0 1 (X - C c₁)
    · exact (one_zero_odd hodd).2 c₁ c₂ h3 (h.mp h3)
    · obtain ⟨z₁, hz₁, e1, _⟩ := minus_param ha hodd h₁ h3
      obtain ⟨z₂, hz₂, e2, _⟩ := minus_param ha hodd h₂ fun h4 => h3 (h.mpr h4)
      rw [e1, e2]
      exact conj_of_param (gm_irreducible ha hodd) _ hz₁ hz₂

end PaperB

#print axioms PaperB.one_zero_two_orbits
