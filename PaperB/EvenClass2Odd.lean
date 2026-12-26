import PaperB.EvenClass2
import PaperB.OrbitsSolutions

/-!
# Paper B, Theorem 4.3 (Even orders in Class 2), the case `e = 1`: the subset `U`

Paper B, Theorem 4.3, `e = 1` (odd width `n = 2m + 1`, order `k = 2a`, `j = 2`): `U` is the set of solutions whose
`d = m + 1` critical points all lie over one value of `P = A/λ`, with `A = t^a (t - 1) Q²` and `λ² = L` (the unordered
profile `{m + 1, 0}`). Then `F = A²` and `D = 2 D₁` with `D₁ = ((a + 1)t - a)Q + 2t(t - 1)Q'`, and
`A' = t^{a-1} Q D₁`. "The critical points lie over one value" means that `A` takes one value `μ` at all roots of
`D` (`InUOdd`). Over any algebraically closed field of characteristic `0`:

* `half_of_class2_odd`: a solution in `U` satisfies `A - μ = D₁² H₁` for some `H₁`, and `L = μ²`;
* `class2_odd_of_half`: conversely, `A - μ = D₁² H₁` gives a solution with `L = μ²` (over any field);
* `even_class2_odd`: for monic `Q` of degree `m ≥ 1`, `Q` is a solution in `U` if and only if `A - μ = D₁² H₁` for
  some `μ`, `H₁`; and then `Y = (4^a μ/Q(0)²)²` (`even_class2_odd_Y`);
* `inUOdd_map`: `U` is mapped to itself by every field homomorphism, in particular by the Galois group (the case
  `e = 1`, `r = 2` of Proposition 4.2(3) for this profile).

This is the analogue for `e = 1` of `EvenClass2.lean`; the half system `A - μ = D₁² H₁` has the odd exponent `1` at
`t = 1`, so it is not a Class 1 system. Not in Lean: `|U| = binom(a + m - 1, m)` (it uses Theorem 4.1, by hand),
`Q_* ∈ U` (it uses Paper A, Lemma 2.4(3)), and hence the degree bound.
-/

open Polynomial

namespace PaperB

variable {K : Type*} [Field K]

/-- `A = t^a (t - 1) Q²`. -/
noncomputable def Ahalf (a : ℕ) (Q : K[X]) : K[X] := X ^ a * (X - 1) * Q ^ 2

/-- `D₁ = ((a + 1)t - a)Q + 2t(t - 1)Q'`. -/
noncomputable def Dhalf (a : ℕ) (Q : K[X]) : K[X] :=
  (C ((a + 1 : ℕ) : K) * X - C (a : K)) * Q + C 2 * X * (X - 1) * derivative Q

/-- The subset `U` for `e = 1`: `A` takes one value at all roots of `D`. -/
def InUOdd (a : ℕ) (Q : K[X]) : Prop :=
  ∃ μ : K, ∀ ρ : K, (Dpoly (2 * a) 4 1 Q).eval ρ = 0 → (Ahalf a Q).eval ρ = μ

lemma Fpoly_odd (a : ℕ) (Q : K[X]) : Fpoly (2 * a) 4 1 Q = Ahalf a Q ^ 2 := by
  simp only [Fpoly, Ahalf]
  ring

lemma Dpoly_odd (a : ℕ) (Q : K[X]) : Dpoly (2 * a) 4 1 Q = C 2 * Dhalf a Q := by
  simp only [Dpoly, Dhalf, one_ne_zero, ↓reduceIte]
  have h1 : (C ((2 * a + 2 : ℕ) : K)) = C 2 * C ((a + 1 : ℕ) : K) := by
    rw [← C_mul]; congr 1; push_cast; ring
  have h2 : (C ((2 * a : ℕ) : K)) = C 2 * C (a : K) := by
    rw [← C_mul]; congr 1; push_cast; ring
  have h3 : (C ((4 : ℕ) : K)) = C 2 * C 2 := by
    rw [← C_mul]; congr 1; push_cast; ring
  rw [h1, h2, h3]
  ring

lemma derivative_Ahalf {a : ℕ} (ha : 1 ≤ a) (Q : K[X]) :
    derivative (Ahalf a Q) = X ^ (a - 1) * Q * Dhalf a Q := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simp only [Ahalf, Dhalf, derivative_mul, derivative_X_pow, derivative_pow, derivative_sub, derivative_X,
    derivative_one, sub_zero, mul_one, Nat.add_sub_cancel, map_natCast]
  push_cast
  simp only [map_add, map_natCast, map_one, C_ofNat]
  ring

/-- **The converse**: `A - μ = D₁² H₁` gives a solution with `L = μ²` (over any field). -/
theorem class2_odd_of_half [CharZero K] {a : ℕ} {Q H₁ : K[X]} {μ : K}
    (h : Ahalf a Q - C μ = Dhalf a Q ^ 2 * H₁) :
    SolvesWith (2 * a) 4 1 Q (C (1 / 4 : K) * H₁ * (Ahalf a Q + C μ)) (μ ^ 2) := by
  refine ⟨?_, fun h0 => absurd h0 one_ne_zero⟩
  rw [Fpoly_odd, Dpoly_odd]
  have h4 : (C (1 / 4 : K)) * C 2 ^ 2 = 1 := by
    rw [← C_pow, ← C_mul]; norm_num
  rw [C_pow]
  linear_combination (Ahalf a Q + C μ) * h - (Dhalf a Q ^ 2 * H₁ * (Ahalf a Q + C μ)) * h4

/-- **A solution in `U` satisfies the half system**, and `L = μ²`. -/
theorem half_of_class2_odd [CharZero K] [IsAlgClosed K] {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) {Q H : K[X]} {L : K}
    (hmon : Q.Monic) (hdeg : Q.natDegree = m) (hs : SolvesWith (2 * a) 4 1 Q H L) (hU : InUOdd a Q) :
    ∃ μ : K, ∃ H₁ : K[X], Ahalf a Q - C μ = Dhalf a Q ^ 2 * H₁ ∧ L = μ ^ 2 := by
  classical
  obtain ⟨μ, hμ⟩ := hU
  obtain ⟨-, -, -, -, hDsep, -⟩ :=
    a2 (k := 2 * a) (h := 4) (e := 1) (m := m) (by omega) (by norm_num) (by norm_num) hm hmon hdeg hs
  set D₁ := Dhalf a Q with hD₁
  set G := Ahalf a Q - C μ with hG
  have hD : Dpoly (2 * a) 4 1 Q = C 2 * D₁ := Dpoly_odd a Q
  have hD₁sep : D₁.Separable := by
    rw [hD] at hDsep
    exact hDsep.of_mul_right
  have hD₁0 : D₁ ≠ 0 := hD₁sep.ne_zero
  have hroot : ∀ ρ, D₁.eval ρ = 0 → G.eval ρ = 0 := by
    intro ρ hρ
    have := hμ ρ (by rw [hD, eval_mul, hρ, mul_zero])
    rw [hG, eval_sub, eval_C, sub_eq_zero]
    exact this
  have hG' : derivative G = X ^ (a - 1) * Q * D₁ := by
    rw [hG, derivative_sub, derivative_C, sub_zero]
    exact derivative_Ahalf ha Q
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
  refine ⟨μ, H₁, hH₁, ?_⟩
  exact L_unique (k := 2 * a) (h := 4) (e := 1) (by omega) le_rfl hm hmon hdeg hs (class2_odd_of_half hH₁)

/-- **Paper B, Theorem 4.3, `e = 1`**: a monic `Q` of degree `m ≥ 1` is a solution in `U` if and only if it solves
the half system `A - μ = D₁² H₁`. -/
theorem even_class2_odd [CharZero K] [IsAlgClosed K] {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) {Q : K[X]} :
    (IsSolution (2 * a) 4 1 m Q ∧ InUOdd a Q) ↔
      Q.Monic ∧ Q.natDegree = m ∧ ∃ μ : K, ∃ H₁ : K[X], Ahalf a Q - C μ = Dhalf a Q ^ 2 * H₁ := by
  constructor
  · rintro ⟨⟨hmon, hdeg, H, L, hs⟩, hU⟩
    obtain ⟨μ, H₁, h, -⟩ := half_of_class2_odd ha hm hmon hdeg hs hU
    exact ⟨hmon, hdeg, μ, H₁, h⟩
  · rintro ⟨hmon, hdeg, μ, H₁, h⟩
    refine ⟨⟨hmon, hdeg, _, _, class2_odd_of_half h⟩, μ, fun ρ hρ => ?_⟩
    rw [Dpoly_odd, eval_mul, eval_C, mul_eq_zero] at hρ
    have hρ' : (Dhalf a Q).eval ρ = 0 := hρ.resolve_left two_ne_zero
    have h' := congrArg (eval ρ) h
    rw [eval_sub, eval_C, eval_mul, eval_pow, hρ'] at h'
    linear_combination h'

/-- `Y = (4^a μ / Q(0)²)²` on `U`. -/
theorem even_class2_odd_Y {a : ℕ} (Q : K[X]) (μ : K) :
    Yval (2 * a) 4 Q (μ ^ 2) = (4 ^ a * μ / Q.eval 0 ^ 2) ^ 2 := by
  rw [Yval]
  ring

lemma Ahalf_map {K' : Type*} [Field K'] (φ : K →+* K') (a : ℕ) (Q : K[X]) :
    (Ahalf a Q).map φ = Ahalf a (Q.map φ) := by
  simp [Ahalf, Polynomial.map_mul, Polynomial.map_pow]

lemma Dhalf_map {K' : Type*} [Field K'] (φ : K →+* K') (a : ℕ) (Q : K[X]) :
    (Dhalf a Q).map φ = Dhalf a (Q.map φ) := by
  simp [Dhalf, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, derivative_map, map_ofNat]

/-- **`U` is Galois-invariant**: it is mapped to itself by every field homomorphism. -/
theorem inUOdd_map [CharZero K] [IsAlgClosed K] {K' : Type*} [Field K'] [CharZero K'] [IsAlgClosed K']
    (φ : K →+* K') {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) {Q : K[X]}
    (hQ : IsSolution (2 * a) 4 1 m Q ∧ InUOdd a Q) :
    IsSolution (2 * a) 4 1 m (Q.map φ) ∧ InUOdd a (Q.map φ) := by
  obtain ⟨hmon, hdeg, μ, H₁, h⟩ := (even_class2_odd ha hm).mp hQ
  refine (even_class2_odd ha hm).mpr ⟨hmon.map φ, by rw [natDegree_map, hdeg], φ μ, H₁.map φ, ?_⟩
  have := congrArg (Polynomial.map φ) h
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, Ahalf_map, Dhalf_map] at this
  exact this

end PaperB

#print axioms PaperB.class2_odd_of_half
#print axioms PaperB.half_of_class2_odd
#print axioms PaperB.even_class2_odd
#print axioms PaperB.even_class2_odd_Y
#print axioms PaperB.inUOdd_map
