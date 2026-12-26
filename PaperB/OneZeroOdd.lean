import PaperB.OneZero
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Paper B, Theorem 5.1(2) for `h = 2`: one orbit at odd orders

Paper B, Theorem 5.1(2): *If `k` is odd, the solutions form one orbit.* Proof for `h = 2`: *`f(z) = k + Σ_{i=1}^k
2(k + 1 - i) z^i`, so `f ≡ 1 (mod 2)` with leading coefficient `2`, and `z^k f(1/z)` is Eisenstein at `2`.*

Here, for Class 1 at width `n = 1` (`h = 2`, `e = 0`, `m = 1`, `Q = t - c`) and odd `k`, over `ℂ`:

* `gZ_irreducible`: `g(u) = k u^k + Σ_{j<k} 2(j + 1) u^j` (the paper's `z^k f(1/z)`) is irreducible over `ℚ`
  (Eisenstein at `2` and Gauss's lemma);
* `one_zero_odd`: for every solution `t - c`, the minimal polynomial of `c` over `ℚ` has degree `k`, and all solutions
  have the same minimal polynomial. Since there are `B = k` solutions (Paper A, Proposition 2.7, not proved here), they
  are the `k` roots of one irreducible polynomial over `ℚ`: one Galois orbit.

The link between the solutions and the roots of `g` is (5.1) (`PaperB.one_zero_iff`): with `x = kc/N`, `N = k + 2`,
`x ≠ 1` and `4 x^N = (Nx - k)^2`; choose `z` with `z² = x` and `2 z^N = Nx - k`; then `u = 1/z` is a root of `g`, and
`ℚ(c) = ℚ(u)`.
-/

open Polynomial
open scoped IntermediateField

namespace PaperB

/-- `g = k X^k + Σ_{j<k} 2(j + 1) X^j` over `ℤ`. -/
noncomputable def gZ (k : ℕ) : ℤ[X] :=
  C (k : ℤ) * X ^ k + ∑ j ∈ Finset.range k, C (2 * ((j : ℤ) + 1)) * X ^ j

lemma coeff_gZ (k i : ℕ) :
    (gZ k).coeff i = (if i = k then (k : ℤ) else 0) + (if i < k then 2 * ((i : ℤ) + 1) else 0) := by
  simp only [gZ, coeff_add, coeff_C_mul_X_pow, finsetSum_coeff]
  congr 1
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma natDegree_gZ {k : ℕ} (hk : 1 ≤ k) : (gZ k).natDegree = k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_gZ]
    simp [show N ≠ k by omega, show ¬ N < k by omega]
  · rw [coeff_gZ]
    simp
    omega

lemma gZ_isPrimitive {k : ℕ} (hk : Odd k) : (gZ k).IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h0 := hr 0
  have hk' := hr k
  have hk1 : 1 ≤ k := hk.pos
  rw [coeff_gZ] at h0 hk'
  simp [show (0 : ℕ) ≠ k by omega, show 0 < k by omega] at h0
  simp at hk'
  obtain ⟨q, hq⟩ := hk
  have : r ∣ (k : ℤ) - q * 2 := dvd_sub hk' (dvd_mul_of_dvd_right h0 _)
  rw [hq] at this
  push_cast at this
  have h1 : (2 * (q : ℤ) + 1 - q * 2) = 1 := by ring
  rw [h1] at this
  exact isUnit_of_dvd_one this

/-- **Eisenstein at `2`.** -/
theorem gZ_irreducible {k : ℕ} (hk : Odd k) : Irreducible (gZ k) := by
  have hk1 : 1 ≤ k := hk.pos
  have hdeg := natDegree_gZ hk1
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime := (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two
  have h2k : ¬ (2 : ℤ) ∣ k := by
    rw [Int.two_dvd_ne_zero]
    obtain ⟨q, hq⟩ := hk
    rw [hq]
    push_cast
    omega
  apply irreducible_of_eisenstein_criterion hP
  · rw [leadingCoeff, hdeg, coeff_gZ, Ideal.mem_span_singleton]
    simpa using h2k
  · intro n hn
    rw [degree_eq_natDegree (fun h => by rw [h] at hdeg; simp at hdeg; omega), hdeg] at hn
    have hn' : n < k := by exact_mod_cast hn
    rw [coeff_gZ, Ideal.mem_span_singleton]
    simp [show n ≠ k by omega, hn']
  · rw [degree_eq_natDegree (fun h => by rw [h] at hdeg; simp at hdeg; omega), hdeg]
    exact_mod_cast hk1
  · rw [coeff_gZ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [show (0 : ℕ) ≠ k by omega, show 0 < k by omega]
  · exact gZ_isPrimitive hk

/-- `g` over `ℚ`. -/
noncomputable def gQ (k : ℕ) : ℚ[X] := (gZ k).map (Int.castRingHom ℚ)

lemma gQ_irreducible {k : ℕ} (hk : Odd k) : Irreducible (gQ k) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (gZ_isPrimitive hk)).mp (gZ_irreducible hk)

lemma natDegree_gQ {k : ℕ} (hk : 1 ≤ k) : (gQ k).natDegree = k := by
  rw [gQ, natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)), natDegree_gZ hk]

lemma aeval_gQ (k : ℕ) (u : ℂ) :
    aeval u (gQ k) = (k : ℂ) * u ^ k + ∑ j ∈ Finset.range k, 2 * ((j : ℂ) + 1) * u ^ j := by
  simp only [gQ, gZ, Polynomial.map_add, Polynomial.map_sum, map_add, map_sum, Polynomial.map_mul, Polynomial.map_pow,
    map_X, Polynomial.map_C, aeval_C, aeval_X, map_mul, map_pow]
  simp

/-- `(u - 1)² Σ_{j<k} (j + 1) u^j = k u^{k+1} - (k + 1) u^k + 1`. -/
lemma sum_identity {R : Type*} [CommRing R] (u : R) (k : ℕ) :
    (u - 1) ^ 2 * ∑ j ∈ Finset.range k, ((j : R) + 1) * u ^ j = k * u ^ (k + 1) - (k + 1) * u ^ k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `(u - 1)² g(u) = k u^{k+2} - (k + 2) u^k + 2`. -/
lemma gQ_identity (k : ℕ) (u : ℂ) :
    (u - 1) ^ 2 * aeval u (gQ k) = k * u ^ (k + 2) - (k + 2) * u ^ k + 2 := by
  rw [aeval_gQ]
  have h := sum_identity u k
  have e : ∑ j ∈ Finset.range k, 2 * ((j : ℂ) + 1) * u ^ j = 2 * ∑ j ∈ Finset.range k, ((j : ℂ) + 1) * u ^ j := by
    rw [Finset.mul_sum]
    congr 1
    ext j
    ring
  rw [e]
  linear_combination 2 * h

/-- For a solution `t - c` (`h = 2`, odd `k`): there is `u` with `g(u) = 0` and `c = N / (k u²)`. -/
lemma exists_root_of_solution {k : ℕ} (hk : Odd k) {c : ℂ} (hs : ∃ (H : ℂ[X]) (L : ℂ), SolvesWith k 2 0 (X - C c) H L) :
    ∃ u : ℂ, u ≠ 0 ∧ aeval u (gQ k) = 0 ∧ c = ((k + 2 : ℕ) : ℂ) / ((k : ℂ) * u ^ 2) ∧
      u = 2 * ((k : ℂ) * c / ((k + 2 : ℕ) : ℂ)) ^ ((k + 1) / 2) /
        (((k + 2 : ℕ) : ℂ) * ((k : ℂ) * c / ((k + 2 : ℕ) : ℂ)) - k) := by
  have hk1 : 1 ≤ k := hk.pos
  obtain ⟨hx1, heqn⟩ := (one_zero_iff k 2 hk1 even_two le_rfl c).mp hs
  set N : ℂ := ((k + 2 : ℕ) : ℂ) with hNdef
  set x : ℂ := (k : ℂ) * c / N with hxdef
  have hN : N ≠ 0 := by rw [hNdef]; exact_mod_cast (show k + 2 ≠ 0 by omega)
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hNodd : Odd (k + 2) := by obtain ⟨q, hq⟩ := hk; exact ⟨q + 1, by omega⟩
  -- a square root `z` of `x` with `2 z^N = N x - k`
  obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 2)
  have hsq : (2 * s ^ (k + 2)) ^ 2 = (N * x - k) ^ 2 := by
    have : (2 * s ^ (k + 2)) ^ 2 = 4 * (s ^ 2) ^ (k + 2) := by ring
    rw [this, hs2, ← heqn]
    push_cast
    ring
  obtain ⟨z, hz2, hzN⟩ : ∃ z : ℂ, z ^ 2 = x ∧ 2 * z ^ (k + 2) = N * x - k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨s, hs2, h⟩
    · refine ⟨-s, by rw [neg_sq, hs2], ?_⟩
      rw [hNodd.neg_pow]
      linear_combination -h
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz2 hzN
    rw [← hz2, mul_zero, zero_sub, zero_eq_neg] at hzN
    exact hk0 hzN
  have hz1 : z ≠ 1 := by
    rintro rfl
    rw [one_pow] at hz2
    exact hx1 hz2.symm
  set u := z⁻¹ with hu
  have hzu : z * u = 1 := mul_inv_cancel₀ hz0
  have hu0 : u ≠ 0 := inv_ne_zero hz0
  have hu1 : u ≠ 1 := by
    intro h
    apply hz1
    rw [← inv_inv z, ← hu, h, inv_one]
  refine ⟨u, hu0, ?_, ?_, ?_⟩
  · have h1 : u ^ (k + 2) * z ^ (k + 2) = 1 := by rw [← mul_pow, mul_comm, hzu, one_pow]
    have h2 : u ^ k * z ^ k = 1 := by rw [← mul_pow, mul_comm, hzu, one_pow]
    have key : ((k : ℂ) * u ^ (k + 2) - (k + 2) * u ^ k + 2) * z ^ (k + 2) = 0 := by
      have e : (k : ℂ) - (k + 2) * z ^ 2 + 2 * z ^ (k + 2) = 0 := by
        rw [hzN, hz2, hNdef]
        push_cast
        ring
      linear_combination (k : ℂ) * h1 - ((k : ℂ) + 2) * z ^ 2 * h2 + e
    have hval := gQ_identity k u
    have h3 : (u - 1) ^ 2 * aeval u (gQ k) = 0 := by
      rw [hval]
      exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ hz0)
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hu1))
  · have hx : x = (u ^ 2)⁻¹ := by rw [← hz2, hu, inv_pow, inv_inv]
    have hc : c = N * x / k := by rw [hxdef]; field_simp
    rw [hc, hx]
    field_simp
  · -- `z^N = z x^m` with `m = (k + 1)/2`, so `1/z = 2 x^m / (N x - k)`
    obtain ⟨q, hq⟩ := hk
    have hm : (k + 1) / 2 = q + 1 := by omega
    rw [hm]
    have hzN' : 2 * z * x ^ (q + 1) = N * x - k := by
      rw [← hzN, ← hz2, ← pow_mul, show k + 2 = 2 * (q + 1) + 1 by omega, pow_succ]
      ring
    have hd : N * x - k ≠ 0 := by
      rw [← hzN']
      exact mul_ne_zero (mul_ne_zero two_ne_zero hz0) (pow_ne_zero _ (by rw [← hz2]; exact pow_ne_zero 2 hz0))
    have hx0 : x ≠ 0 := by rw [← hz2]; exact pow_ne_zero 2 hz0
    rw [← hzN', hu]
    field_simp

lemma isIntegral_of_gQ {k : ℕ} (hk : Odd k) {u : ℂ} (hu : aeval u (gQ k) = 0) : IsIntegral ℚ u :=
  (isAlgebraic_iff_isIntegral).mp ⟨gQ k, (gQ_irreducible hk).ne_zero, hu⟩

lemma minpoly_of_gQ {k : ℕ} (hk : Odd k) {u : ℂ} (hu : aeval u (gQ k) = 0) :
    minpoly ℚ u = gQ k * C (gQ k).leadingCoeff⁻¹ :=
  (minpoly.eq_of_irreducible (gQ_irreducible hk) hu).symm

/-- **Paper B, Theorem 5.1(2) for `h = 2`.** Class 1, width one, odd order `k`, over `ℂ`: every solution `t - c` has
`[ℚ(c) : ℚ] = k`, and any two solutions have the same minimal polynomial over `ℚ` (they are conjugate). -/
theorem one_zero_odd {k : ℕ} (hk : Odd k) :
    (∀ c : ℂ, IsSolution k 2 0 1 (X - C c) → (minpoly ℚ c).natDegree = k) ∧
    (∀ c₁ c₂ : ℂ, IsSolution k 2 0 1 (X - C c₁) → IsSolution k 2 0 1 (X - C c₂) →
      minpoly ℚ c₁ = minpoly ℚ c₂) := by
  have hk1 : 1 ≤ k := hk.pos
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  set N : ℂ := ((k + 2 : ℕ) : ℂ) with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; exact_mod_cast (show k + 2 ≠ 0 by omega)
  -- `c ∈ ℚ(u)` and `u ∈ ℚ(c)`
  have hfield : ∀ c u : ℂ, c = N / ((k : ℂ) * u ^ 2) →
      u = 2 * ((k : ℂ) * c / N) ^ ((k + 1) / 2) / (N * ((k : ℂ) * c / N) - k) → ℚ⟮c⟯ = ℚ⟮u⟯ := by
    intro c u hc hu
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff, hc]
      have hN' : N = algebraMap ℚ ℂ ((k + 2 : ℕ) : ℚ) := by rw [hNdef]; simp
      have hk' : (k : ℂ) = algebraMap ℚ ℂ (k : ℚ) := by simp
      rw [hN', hk']
      refine div_mem (IntermediateField.algebraMap_mem _ _) (mul_mem (IntermediateField.algebraMap_mem _ _)
        (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ u) _))
    · rw [IntermediateField.adjoin_simple_le_iff, hu]
      have hN' : N = algebraMap ℚ ℂ ((k + 2 : ℕ) : ℚ) := by rw [hNdef]; simp
      have hk' : (k : ℂ) = algebraMap ℚ ℂ (k : ℚ) := by simp
      have h2 : (2 : ℂ) = algebraMap ℚ ℂ 2 := by simp
      have hc' := IntermediateField.mem_adjoin_simple_self ℚ c
      rw [hN', hk', h2]
      have hx : algebraMap ℚ ℂ (k : ℚ) * c / algebraMap ℚ ℂ ((k + 2 : ℕ) : ℚ) ∈ ℚ⟮c⟯ :=
        div_mem (mul_mem (IntermediateField.algebraMap_mem _ _) hc') (IntermediateField.algebraMap_mem _ _)
      exact div_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem hx _))
        (sub_mem (mul_mem (IntermediateField.algebraMap_mem _ _) hx) (IntermediateField.algebraMap_mem _ _))
  have hdeg : ∀ c : ℂ, IsSolution k 2 0 1 (X - C c) → (minpoly ℚ c).natDegree = k := by
    intro c hsol
    obtain ⟨u, hu0, hgu, hc, hu⟩ := exists_root_of_solution hk hsol.2.2
    have hui := isIntegral_of_gQ hk hgu
    have hF := hfield c u hc hu
    have hci : IsIntegral ℚ c := by
      have : FiniteDimensional ℚ ℚ⟮u⟯ := IntermediateField.adjoin.finiteDimensional hui
      have hmem : c ∈ ℚ⟮u⟯ := by rw [← hF]; exact IntermediateField.mem_adjoin_simple_self ℚ c
      have := (Algebra.IsIntegral.isIntegral (⟨c, hmem⟩ : ℚ⟮u⟯) : IsIntegral ℚ (⟨c, hmem⟩ : ℚ⟮u⟯))
      exact this.map (IntermediateField.val ℚ⟮u⟯)
    rw [← IntermediateField.adjoin.finrank hci, hF, IntermediateField.adjoin.finrank hui, minpoly_of_gQ hk hgu,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr (gQ_irreducible hk).ne_zero)), natDegree_gQ hk1]
  refine ⟨hdeg, ?_⟩
  intro c₁ c₂ hs₁ hs₂
  obtain ⟨u₁, hu₁0, hgu₁, hc₁, -⟩ := exists_root_of_solution hk hs₁.2.2
  obtain ⟨u₂, hu₂0, hgu₂, hc₂, -⟩ := exists_root_of_solution hk hs₂.2.2
  have hui₁ := isIntegral_of_gQ hk hgu₁
  have hmin : minpoly ℚ u₁ = minpoly ℚ u₂ := by rw [minpoly_of_gQ hk hgu₁, minpoly_of_gQ hk hgu₂]
  have hroot : u₂ ∈ (minpoly ℚ u₁).aroots ℂ := by
    rw [mem_aroots, hmin]
    exact ⟨minpoly.ne_zero (isIntegral_of_gQ hk hgu₂), minpoly.aeval ℚ u₂⟩
  set φ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hui₁).symm ⟨u₂, hroot⟩ with hφ
  have hφgen : φ (IntermediateField.AdjoinSimple.gen ℚ u₁) = u₂ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hui₁ ⟨u₂, hroot⟩
  set g := IntermediateField.AdjoinSimple.gen ℚ u₁ with hg
  set y : ℚ⟮u₁⟯ := ((k + 2 : ℕ) : ℚ⟮u₁⟯) / ((k : ℚ⟮u₁⟯) * g ^ 2) with hy
  have hy1 : (y : ℂ) = c₁ := by
    change (IntermediateField.val ℚ⟮u₁⟯) y = c₁
    rw [hc₁, hy, map_div₀, map_mul, map_pow, map_natCast, map_natCast, hg]
    rfl
  have hy2 : φ y = c₂ := by
    rw [hc₂, hy, map_div₀, map_mul, map_pow, hφgen, map_natCast, map_natCast]
  rw [← hy1, ← hy2, minpoly.algHom_eq φ φ.toRingHom.injective, IntermediateField.minpoly_eq]

end PaperB

#print axioms PaperB.gZ_irreducible
#print axioms PaperB.one_zero_odd
