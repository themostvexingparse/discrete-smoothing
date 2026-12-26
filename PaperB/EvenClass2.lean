import PaperB.Order4Even
import PaperB.A2Level

/-!
# Paper B, Theorem 4.3 (Even orders in Class 2), the case `e = 0`, both directions

Paper B, Theorem 4.3, `e = 0`: *let `U` be the set of Class 2 solutions at order `2a` and width `n = 2m` whose `d`
critical points all lie over one value; then `U` is exactly the set of Class 1 solutions at order `a` and width `m`,
and `Y = Y₁²` on `U`.* Here `A = t^a Q²`, `F = A²` and `D = 2 D₁`; "the critical points lie over one value" means
that `A` takes the value `A(1)` at all roots of `D` (Paper B, Section 4: `P = A/A(1) = 1` there). Over any
algebraically closed field of characteristic `0`:

* `class1_of_class2`: a Class 2 solution in `U` is a Class 1 solution at order `a`, with level `A(1)`;
* `even_class2`: for monic `Q` of degree `m ≥ 1`, `Q` is a Class 2 solution in `U` if and only if it is a Class 1
  solution at order `a`; then `Y = Y₁²`;
* `order_four_U`: at order four (`a = 2`) over `ℂ`, the solutions in `U` are exactly the polynomials `Qtwo m j`,
  `j ≤ m` (Paper B, Theorem 4.4, `e = 0`).

The proof of `class1_of_class2` uses (A2) (`PaperB.a2`): `D` is separable and `Q(1) ≠ 0`, so `D₁² ∣ A - A(1)` and
`D(1) ≠ 0`. Not in Lean: the case `e = 1`, the size `|U|` (it uses Theorem 4.1, by hand), the Galois invariance of `U`.
-/

open Polynomial

namespace PaperB

variable {K : Type*} [Field K] [CharZero K]

lemma Dpoly_double (a : ℕ) (Q : K[X]) : Dpoly (2 * a) 4 0 Q = C 2 * Dpoly a 2 0 Q := by
  simp only [Dpoly, ↓reduceIte]
  push_cast
  simp only [map_mul, map_ofNat, map_natCast]
  ring

lemma Fpoly_double (a : ℕ) (Q : K[X]) : Fpoly (2 * a) 4 0 Q = Fpoly a 2 0 Q ^ 2 := by
  simp only [Fpoly, mul_zero, pow_zero, mul_one]
  ring

/-- The condition defining `U` for `e = 0`: `A = t^a Q²` takes the value `A(1)` at every root of `D`. -/
def InU (a : ℕ) (Q : K[X]) : Prop :=
  ∀ ρ : K, (Dpoly (2 * a) 4 0 Q).eval ρ = 0 → (Fpoly a 2 0 Q).eval ρ = (Fpoly a 2 0 Q).eval 1

/-- **A Class 2 solution in `U` is a Class 1 solution at order `a`.** -/
theorem class1_of_class2 [IsAlgClosed K] {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) {Q H : K[X]} {L : K}
    (hmon : Q.Monic) (hdeg : Q.natDegree = m) (hs : SolvesWith (2 * a) 4 0 Q H L) (hU : InU a Q) :
    ∃ H₁ : K[X], SolvesWith a 2 0 Q H₁ ((Fpoly a 2 0 Q).eval 1) := by
  classical
  obtain ⟨hL0, -, hQ1, -, hDsep, -⟩ :=
    a2 (k := 2 * a) (h := 4) (e := 0) (m := m) (by omega) (by norm_num) (by norm_num) hm hmon hdeg hs
  set D₁ := Dpoly a 2 0 Q with hD₁
  set A := Fpoly a 2 0 Q with hA
  set G := A - C (A.eval 1) with hG
  have hD : Dpoly (2 * a) 4 0 Q = C 2 * D₁ := Dpoly_double a Q
  have hD₁sep : D₁.Separable := by
    rw [hD] at hDsep
    exact hDsep.of_mul_right
  have hD₁0 : D₁ ≠ 0 := hD₁sep.ne_zero
  have hroot : ∀ ρ, D₁.eval ρ = 0 → G.eval ρ = 0 := by
    intro ρ hρ
    have := hU ρ (by rw [hD, eval_mul, hρ, mul_zero])
    rw [hG, eval_sub, eval_C, sub_eq_zero]
    exact this
  have hG' : derivative G = Wpoly a 2 0 Q * D₁ := by
    rw [hG, derivative_sub, derivative_C, sub_zero, hA]
    exact derivative_Fpoly ha (by norm_num) (by norm_num) Q
  -- `D₁² ∣ G`
  have hdvd : D₁ ^ 2 ∣ G := by
    by_cases hG0 : G = 0
    · rw [hG0]; exact dvd_zero _
    rw [IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero 2 hD₁0) hG0, Multiset.le_iff_count]
    intro ρ
    rw [roots_pow, Multiset.count_nsmul]
    by_cases hρ : ρ ∈ D₁.roots
    · rw [Multiset.count_eq_one_of_mem (nodup_roots hD₁sep) hρ, count_roots]
      have hρ0 : D₁.eval ρ = 0 := (mem_roots hD₁0).mp hρ
      rw [mul_one, le_rootMultiplicity_iff hG0]
      apply sq_dvd_of_dvd_derivative (irreducible_X_sub_C ρ)
      · exact dvd_iff_isRoot.mpr (hroot ρ hρ0)
      · rw [hG']
        exact dvd_iff_isRoot.mpr (by rw [IsRoot, eval_mul, hρ0, mul_zero])
    · rw [Multiset.count_eq_zero_of_notMem hρ, mul_zero]
      exact Nat.zero_le _
  obtain ⟨H₁, hH₁⟩ := hdvd
  -- `D(1) ≠ 0`
  have hD1 : D₁.eval 1 ≠ 0 := by
    intro h1
    apply no_sq_dvd_D (k := 2 * a) (h := 4) (e := 0) (by omega) (by norm_num) (by norm_num) hs hL0
      (p := X - C 1) (not_isUnit_X_sub_C 1)
    -- `(t - 1)³ ∣ F - L`, so `(t - 1)² ∣ F' = W D`, and `W(1) ≠ 0`
    have hDr : (X - C 1) ∣ Dpoly (2 * a) 4 0 Q := dvd_iff_isRoot.mpr (by rw [IsRoot, hD, eval_mul, h1, mul_zero])
    have hHr : (X - C 1) ∣ H := dvd_iff_isRoot.mpr (hs.2 rfl)
    have h3 : (X - C 1) ^ 3 ∣ Fpoly (2 * a) 4 0 Q - C L := by
      rw [hs.1, add_sub_cancel_right, show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd hDr 2) hHr
    have h2 := pow_sub_one_dvd_derivative_of_pow_dvd h3
    rw [derivative_sub, derivative_C, sub_zero,
      derivative_Fpoly (by omega) (by norm_num) (by norm_num)] at h2
    have hW : ¬ (X - C 1) ∣ Wpoly (2 * a) 4 0 Q := by
      rw [dvd_iff_isRoot, IsRoot, Wpoly]
      simp only [eval_mul, eval_pow, eval_X, one_pow, pow_zero, mul_one, one_mul]
      exact pow_ne_zero _ hQ1
    have hcop : IsCoprime ((X - C (1 : K)) ^ (3 - 1)) (Wpoly (2 * a) 4 0 Q) :=
      ((irreducible_X_sub_C 1).coprime_iff_not_dvd.mpr hW).pow_left
    exact hcop.dvd_of_dvd_mul_left h2
  refine ⟨H₁, ?_, fun _ => ?_⟩
  · rw [← hA, ← hD₁]
    linear_combination hH₁
  · have h := congrArg (eval 1) hH₁
    rw [hG, eval_sub, eval_C, sub_self, eval_mul, eval_pow] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hD1)

/-- **Paper B, Theorem 4.3, `e = 0`**: a monic `Q` of degree `m ≥ 1` is a Class 2 solution at order `2a` in `U` if
and only if it is a Class 1 solution at order `a`; and then `Y = Y₁²`. -/
theorem even_class2 [IsAlgClosed K] {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) {Q : K[X]} :
    (IsSolution (2 * a) 4 0 m Q ∧ InU a Q) ↔ IsSolution a 2 0 m Q := by
  constructor
  · rintro ⟨⟨hmon, hdeg, H, L, hs⟩, hU⟩
    obtain ⟨H₁, hs₁⟩ := class1_of_class2 ha hm hmon hdeg hs hU
    exact ⟨hmon, hdeg, H₁, _, hs₁⟩
  · rintro ⟨hmon, hdeg, H₁, L₁, hs₁⟩
    refine ⟨⟨hmon, hdeg, _, _, (class2_of_class1 hs₁).1⟩, fun ρ hρ => ?_⟩
    rw [Dpoly_double, eval_mul, eval_C, mul_eq_zero] at hρ
    have hρ' : (Dpoly a 2 0 Q).eval ρ = 0 := hρ.resolve_left two_ne_zero
    have h := congrArg (eval ρ) hs₁.1
    have h1 := congrArg (eval 1) hs₁.1
    rw [eval_add, eval_mul, eval_pow, hρ', eval_C] at h
    rw [eval_add, eval_mul, hs₁.2 rfl, mul_zero, eval_C] at h1
    rw [h, h1]
    ring

/-- `Y = Y₁²` on `U` (for `e = 0` the levels are `L = Q(1)⁴` and `L₁ = Q(1)²`). -/
theorem even_class2_Y {a : ℕ} {Q H H₁ : K[X]} {L L₁ : K} (hs : SolvesWith (2 * a) 4 0 Q H L)
    (hs₁ : SolvesWith a 2 0 Q H₁ L₁) : Yval (2 * a) 4 Q L = Yval a 2 Q L₁ ^ 2 := by
  rw [level_eq hs, level_eq hs₁, ← (class2_of_class1 (L₁ := Q.eval 1 ^ 2) (by
    rw [← level_eq hs₁]; exact hs₁)).2]
  ring_nf

/-- **Paper B, Theorem 4.4, `e = 0`, `n = 2m`**: the Class 2 solutions at order four in `U` are exactly the
`Qtwo m j`, `j ≤ m` (with `ℓ = 2(m - j) + 1`). -/
theorem order_four_U (m : ℕ) (hm : 1 ≤ m) (Q : ℂ[X]) :
    (IsSolution 4 4 0 m Q ∧ InU 2 Q) ↔ ∃ j < m + 1, Q = Qtwo m j := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, even_class2 (by norm_num) hm]
  exact (order_two m).1 Q

end PaperB

#print axioms PaperB.class1_of_class2
#print axioms PaperB.even_class2
#print axioms PaperB.even_class2_Y
#print axioms PaperB.order_four_U
