import PaperB.OneZeroParts

/-!
# Paper B, Theorem 5.1(4) for `h = 4`: the invariant sets

Order `4a`, Class 2, width two. The solutions are the `2a` solutions of the Class 1 system at order `2a`, that is the parts `S` and `R` of
`OneZeroParts.lean`, and `2(a + 1)` others, the roots of `x^{2(a+1)} + ((a+1) x - a)²`, `x = a c/(a+1)`.
-/

open Polynomial

namespace PaperB

/-- `x^{2(a+1)} + ((a+1) x - a)²`. -/
noncomputable def Tp (a : ℕ) : ℤ[X] := X ^ (2 * (a + 1)) + (C ((a : ℤ) + 1) * X - C (a : ℤ)) ^ 2

lemma four_iff {a : ℕ} (ha : 1 ≤ a) (c : ℂ) :
    IsSolution (4 * a) 4 0 1 (X - C c) ↔
      (IsSolution (2 * a) 2 0 1 (X - C c) ∨ aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Tp a) = 0) := by
  have hM : ((a + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show a + 1 ≠ 0 by omega)
  have hx : ((4 * a : ℕ) : ℂ) * c / ((4 * a + 4 : ℕ) : ℂ) = (a : ℂ) * c / ((a + 1 : ℕ) : ℂ) := by
    have h1 : ((4 * a + 4 : ℕ) : ℂ) = 4 * ((a + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h1]; push_cast at hM ⊢; field_simp
  rw [isSolution_linear, one_zero_iff (4 * a) 4 (by omega) (by decide) (by norm_num) c, hx, even_cases ha]
  generalize (a : ℂ) * c / ((a + 1 : ℕ) : ℂ) = x
  have hT : aeval x (Tp a) = (x ^ (a + 1)) ^ 2 + ((a + 1) * x - a) ^ 2 := by
    unfold Tp; rw [mul_comm 2 (a + 1), pow_mul]; simp
  have key : ((4 : ℕ) : ℂ) ^ 4 * x ^ (4 * a + 4) = (((4 * a + 4 : ℕ) : ℂ) * x - ((4 * a : ℕ) : ℂ)) ^ 4 ↔
      ((x ^ (a + 1)) ^ 2 - ((a + 1) * x - a) ^ 2) * ((x ^ (a + 1)) ^ 2 + ((a + 1) * x - a) ^ 2) = 0 := by
    have e : x ^ (4 * a + 4) = (x ^ (a + 1)) ^ 4 := by rw [← pow_mul]; congr 1; ring
    rw [e]
    constructor
    · intro h; push_cast at h; linear_combination (1 / 256 : ℂ) * h
    · intro h; push_cast; linear_combination (256 : ℂ) * h
  rw [key, mul_eq_zero, hT, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  push_cast
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h2
  · rintro (⟨h1, h2⟩ | h2)
    · exact ⟨h1, Or.inl h2⟩
    · refine ⟨?_, Or.inr h2⟩
      rintro rfl
      have h3 : (2 : ℂ) = 0 := by rw [one_pow] at h2; linear_combination h2
      exact two_ne_zero h3

/-- **Paper B, Theorem 5.1(4) for `h = 4`, the invariant sets**, with their sizes: `a - 1` (roots of `S`), `a + 1` (roots of `R`) and
`2(a + 1)` (roots of `T`); no solution belongs to two of them. For prime `a + 1 ≠ 2` the first two are single orbits by `one_zero_even`. -/
theorem one_zero_four_parts {a : ℕ} (ha : 1 ≤ a) :
    (∀ c : ℂ, IsSolution (4 * a) 4 0 1 (X - C c) ↔
      (aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Sp a) = 0 ∨ aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0 ∨
        aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Tp a) = 0)) ∧
    (∀ c : ℂ, aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Tp a) = 0 → ¬ IsSolution (2 * a) 2 0 1 (X - C c)) ∧
    {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Sp a) = 0}.ncard = a - 1 ∧
    {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0}.ncard = a + 1 ∧
    {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Tp a) = 0}.ncard = 2 * (a + 1) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  obtain ⟨p1, p2, p3, p4, -⟩ := one_zero_even ha
  have hdis : ∀ c : ℂ, aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Tp a) = 0 → ¬ IsSolution (2 * a) 2 0 1 (X - C c) := fun c h1 h2 => by
    obtain ⟨-, h3⟩ := (even_cases ha c).mp h2
    revert h1 h3
    generalize (a : ℂ) * c / ((a + 1 : ℕ) : ℂ) = x
    intro h1 h3
    have hT : aeval x (Tp a) = (x ^ (a + 1)) ^ 2 + ((a + 1) * x - a) ^ 2 := by
      unfold Tp; rw [mul_comm 2 (a + 1), pow_mul]; simp
    rw [hT] at h1
    push_cast at h3
    have h4 : (x ^ (a + 1)) ^ 2 = 0 := by
      rcases h3 with h3 | h3
      · linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * (x ^ (a + 1) + ((a + 1) * x - a)) * h3
      · linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * (x ^ (a + 1) - ((a + 1) * x - a)) * h3
    have h5 : x = 0 := pow_eq_zero_iff (by omega) |>.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)
    rw [h5, zero_pow (by omega)] at h1
    exact ha0 (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination h1 : (a : ℂ) ^ 2 = 0))
  have hcount : ∀ k h : ℕ, 1 ≤ k → ((h = 2 ∧ 0 = 0) ∨ (h = 4 ∧ 0 ≤ 1)) →
      {c : ℂ | IsSolution k h 0 1 (X - C c)}.Finite ∧ {c : ℂ | IsSolution k h 0 1 (X - C c)}.ncard = k + h - 2 := fun k h hk hh => by
    obtain ⟨f1, n1⟩ := DiscreteSmoothing.Count.solution_count (k := k) (h := h) (e := 0) (m := 1) hk le_rfl hh
    have hinj : Function.Injective fun c : ℂ => X - C c := fun c d h => C_injective (by simpa using h)
    have himg2 : {Q : ℂ[X] | IsSolution k h 0 1 Q} = (fun c : ℂ => X - C c) '' {c : ℂ | IsSolution k h 0 1 (X - C c)} := by
      ext Q
      constructor
      · intro hQ
        have hQ' : X - C (-Q.coeff 0) = Q := by
          conv_rhs => rw [hQ.1.eq_X_add_C hQ.2.1]
          simp
        refine ⟨-Q.coeff 0, ?_, hQ'⟩
        change IsSolution _ _ _ _ _; rw [hQ']; exact hQ
      · rintro ⟨c, hc, rfl⟩; exact hc
    rw [himg2] at f1 n1
    rw [Set.ncard_image_of_injective _ hinj, Nat.choose_one_right] at n1
    exact ⟨f1.of_finite_image hinj.injOn, by omega⟩
  obtain ⟨f2, n2⟩ := hcount (2 * a) 2 (by omega) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨f4, n4⟩ := hcount (4 * a) 4 (by omega) (Or.inr ⟨rfl, by omega⟩)
  have hsplit : {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Tp a) = 0} =
      {c : ℂ | IsSolution (4 * a) 4 0 1 (X - C c)} \ {c : ℂ | IsSolution (2 * a) 2 0 1 (X - C c)} := by
    ext c
    simp only [Set.mem_diff, Set.mem_setOf_eq, four_iff ha c]
    exact ⟨fun h => ⟨Or.inr h, hdis c h⟩, fun h => h.1.resolve_left h.2⟩
  refine ⟨fun c => by rw [four_iff ha, p1, or_assoc], hdis, p3, p4, ?_⟩
  rw [hsplit, Set.ncard_sdiff (fun c hc => (four_iff ha c).mpr (Or.inl hc)) f2, n2, n4]; omega

end PaperB

#print axioms PaperB.one_zero_four_parts
