import PaperB.OneZeroOdd
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Perfect

/-!
# Paper B, Theorem 5.1(1) for `h = 2` at odd `k`: distinct solutions have distinct `Y`

Paper B, Theorem 5.1(1): *distinct solutions have distinct `Y`.* With `w = 1 - 1/c`, `Y = 4^k w^h` and
`w^h (1 - w)^k = h^h k^k / N^N` (`PaperB.one_zero_level`). For `h = 2`: equal `Y` gives `w' = ± w`. If `w' = -w`, then
`ζ = (1 + w)/(1 - w)` has `ζ^k = 1`, `ζ ≠ 1`; for odd `k`, `u = Σ_{i < (k+1)/2} ζ^{2i}` satisfies `u (1 + ζ) = 1`, so
`u = (1 - w)/2` is an algebraic integer, hence so is `w² (1 - w)^k = (1 - 2u)² (2u)^k = 4 k^k / N^N`; but this rational
number is not an integer, because `N = k + 2` is odd, prime to `k`, and `N ≥ 3`.

(The paper proves (1) for `h ∈ {2, 4}` and all `k` by valuations; here only `h = 2` with odd `k`, by the integrality
argument above.)

* `one_zero_odd_Y_injective`: two Class 1 solutions `t - c₁`, `t - c₂` at width one, `h = 2`, odd `k`, with equal `Y`,
  are equal.
* `one_zero_odd_Y_degree`: for each such solution, `[ℚ(Y) : ℚ] = k`, i.e. `natDegree (minpoly ℚ Y) = k`.
-/

open Polynomial
open scoped IntermediateField

namespace PaperB

/-- For odd `k`, `ζ^k = 1`, `ζ ≠ 1`: `(1 + ζ) Σ_{i < (k+1)/2} ζ^{2i} = 1`. -/
lemma one_add_mul_sum_even {R : Type*} [Field R] {k : ℕ} (hk : Odd k) {ζ : R} (hζ : ζ ^ k = 1) (hζ1 : ζ ≠ 1) :
    (1 + ζ) * ∑ i ∈ Finset.range ((k + 1) / 2), ζ ^ (2 * i) = 1 := by
  have hstep : ∀ m : ℕ, (1 + ζ) * ∑ i ∈ Finset.range m, ζ ^ (2 * i) = ∑ i ∈ Finset.range (2 * m), ζ ^ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      ring
  obtain ⟨q, hq⟩ := hk
  rw [hstep, show 2 * ((k + 1) / 2) = k + 1 by omega, Finset.sum_range_succ, hζ]
  have hg := geom_sum_mul ζ k
  rw [hζ, sub_self] at hg
  have h0 : ∑ i ∈ Finset.range k, ζ ^ i = 0 :=
    (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hζ1)
  rw [h0, zero_add]

/-- `4 k^k / (k + 2)^{k+2}` is not an algebraic integer for odd `k`. -/
lemma not_isIntegral_const {k : ℕ} (hk : Odd k) :
    ¬ IsIntegral ℤ ((4 : ℂ) * (k : ℂ) ^ k / ((k + 2 : ℕ) : ℂ) ^ (k + 2)) := by
  intro hint
  have hq : ((4 : ℂ) * (k : ℂ) ^ k / ((k + 2 : ℕ) : ℂ) ^ (k + 2)) =
      algebraMap ℚ ℂ ((4 : ℚ) * (k : ℚ) ^ k / ((k + 2 : ℕ) : ℚ) ^ (k + 2)) := by
    simp
  rw [hq, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at hint
  obtain ⟨m, hm⟩ := hint
  have hN : ((k + 2 : ℕ) : ℚ) ^ (k + 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show k + 2 ≠ 0 by omega))
  rw [eq_div_iff hN] at hm
  have hmZ : m * ((k + 2 : ℕ) : ℤ) ^ (k + 2) = 4 * (k : ℤ) ^ k := by
    have : ((m * ((k + 2 : ℕ) : ℤ) ^ (k + 2) : ℤ) : ℚ) = ((4 * (k : ℤ) ^ k : ℤ) : ℚ) := by
      push_cast
      simpa using hm
    exact_mod_cast this
  have hdvdZ : (((k + 2) ^ (k + 2) : ℕ) : ℤ) ∣ ((4 * k ^ k : ℕ) : ℤ) := ⟨m, by
    have := hmZ; push_cast at this ⊢; linear_combination -this⟩
  have hdvd : (k + 2) ^ (k + 2) ∣ 4 * k ^ k := Int.natCast_dvd_natCast.mp hdvdZ
  have hcop : Nat.Coprime ((k + 2) ^ (k + 2)) (4 * k ^ k) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.coprime_two_left]
      obtain ⟨q, hq⟩ := hk
      exact ⟨q + 1, by omega⟩
    · apply Nat.Coprime.pow_right
      rw [add_comm, Nat.coprime_add_self_left, Nat.coprime_two_left]
      exact hk
  have hg := Nat.gcd_eq_left hdvd
  rw [Nat.Coprime] at hcop
  rw [hcop] at hg
  have : 3 ^ (k + 2) ≤ (k + 2) ^ (k + 2) := Nat.pow_le_pow_left (by obtain ⟨q, hq⟩ := hk; omega) _
  have : 1 < 3 ^ (k + 2) := Nat.one_lt_pow (by omega) (by norm_num)
  omega

/-- A solution `t - c` (`h = 2`) has `c ≠ 0`. -/
lemma ne_zero_of_solution {k : ℕ} (hk : 1 ≤ k) {c : ℂ} {H : ℂ[X]} {L : ℂ} (hs : SolvesWith k 2 0 (X - C c) H L) :
    c ≠ 0 := by
  rintro rfl
  obtain ⟨-, heqn⟩ := (one_zero_iff k 2 hk even_two le_rfl (0 : ℂ)).mp ⟨H, L, hs⟩
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp at heqn
  exact hk0 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp heqn.symm)

/-- **Paper B, Theorem 5.1(1) for `h = 2`, odd `k`.** Distinct solutions have distinct `Y`. -/
theorem one_zero_odd_Y_injective {k : ℕ} (hk : Odd k) {c₁ c₂ : ℂ} {H₁ H₂ : ℂ[X]} {L₁ L₂ : ℂ}
    (hs₁ : SolvesWith k 2 0 (X - C c₁) H₁ L₁) (hs₂ : SolvesWith k 2 0 (X - C c₂) H₂ L₂)
    (hY : Yval k 2 (X - C c₁) L₁ = Yval k 2 (X - C c₂) L₂) : c₁ = c₂ := by
  have hk1 : 1 ≤ k := hk.pos
  have hc₁ := ne_zero_of_solution hk1 hs₁
  have hc₂ := ne_zero_of_solution hk1 hs₂
  obtain ⟨hY₁, hA₁⟩ := (one_zero_level k 2 hk1 even_two le_rfl c₁ H₁ L₁ hs₁).2 hc₁
  obtain ⟨hY₂, hA₂⟩ := (one_zero_level k 2 hk1 even_two le_rfl c₂ H₂ L₂ hs₂).2 hc₂
  set w₁ := 1 - 1 / c₁ with hw₁
  set w₂ := 1 - 1 / c₂ with hw₂
  set A : ℂ := ((2 : ℕ) : ℂ) ^ 2 * (k : ℂ) ^ k / ((k + 2 : ℕ) : ℂ) ^ (k + 2) with hA
  have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsq : w₁ ^ 2 = w₂ ^ 2 := by
    rw [hY₁, hY₂] at hY
    exact mul_left_cancel₀ h4k hY
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · -- `w₁ = w₂`
    have : 1 / c₁ = 1 / c₂ := by linear_combination -h
    simpa using this
  · exfalso
    set w := w₁
    have hA0 : A ≠ 0 := by
      rw [hA]
      have : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hk0)) (pow_ne_zero _ this)
    have h' : w₂ = -w := by linear_combination h
    rw [h'] at hA₂
    have hw0 : w ≠ 0 := by
      rintro h0
      rw [h0] at hA₁
      simp at hA₁
      exact hA0 (by rw [hA]; exact hA₁.symm)
    have hw1 : 1 - w ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega), mul_zero] at hA₁
      exact hA0 hA₁.symm
    set ζ := (1 + w) / (1 - w) with hζdef
    have hζk : ζ ^ k = 1 := by
      have e : (-w) ^ 2 * (1 - -w) ^ k = w ^ 2 * (1 - w) ^ k := by rw [hA₁, hA₂]
      rw [neg_sq, sub_neg_eq_add] at e
      have e2 : (1 + w) ^ k = (1 - w) ^ k := mul_left_cancel₀ (pow_ne_zero 2 hw0) e
      rw [hζdef, div_pow, e2, div_self (pow_ne_zero _ hw1)]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζdef, div_eq_one_iff_eq hw1] at h1
      exact hw0 (by linear_combination h1 / 2)
    -- `u = (1 - w)/2` is the inverse of `1 + ζ`, hence an algebraic integer
    have hS := one_add_mul_sum_even hk hζk hζ1
    have hu : (1 - w) / 2 = ∑ i ∈ Finset.range ((k + 1) / 2), ζ ^ (2 * i) := by
      have h1ζ : 1 + ζ = 2 / (1 - w) := by rw [hζdef]; field_simp; ring
      rw [h1ζ] at hS
      field_simp at hS ⊢
      linear_combination -hS
    have hζint : ζ ∈ integralClosure ℤ ℂ := by
      rw [mem_integralClosure_iff]
      exact IsIntegral.of_pow hk.pos (by rw [hζk]; exact isIntegral_one)
    have huint : (1 - w) / 2 ∈ integralClosure ℤ ℂ := by
      rw [hu]
      exact Subalgebra.sum_mem _ (fun i _ => Subalgebra.pow_mem _ hζint _)
    have hAint : A ∈ integralClosure ℤ ℂ := by
      have e : A = (1 - 2 * ((1 - w) / 2)) ^ 2 * (2 * ((1 - w) / 2)) ^ k := by
        rw [← hA₁]
        ring
      rw [e]
      have h2 : (2 : ℂ) ∈ integralClosure ℤ ℂ := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num]
        exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.one_mem _)
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (Subalgebra.one_mem _)
        (Subalgebra.mul_mem _ h2 huint)) _) (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ h2 huint) _)
    apply not_isIntegral_const hk
    rw [mem_integralClosure_iff, hA] at hAint
    convert hAint using 2
    norm_num

/-- Equation (5.1) for `h = 2`, multiplied by `N^N` and written in `c`:
`E(t) = 4 (k t)^N - N^N (k t - k)^2 ∈ ℚ[X]`. -/
noncomputable def Epoly (k : ℕ) : ℚ[X] :=
  C 4 * (C (k : ℚ) * X) ^ (k + 2) - C (((k + 2 : ℕ) : ℚ) ^ (k + 2)) * (C (k : ℚ) * X - C (k : ℚ)) ^ 2

lemma eqn_iff_aeval (k : ℕ) (c : ℂ) :
    ((2 : ℕ) : ℂ) ^ 2 * ((k : ℂ) * c / ((k + 2 : ℕ) : ℂ)) ^ (k + 2) =
      (((k + 2 : ℕ) : ℂ) * ((k : ℂ) * c / ((k + 2 : ℕ) : ℂ)) - k) ^ 2 ↔ aeval c (Epoly k) = 0 := by
  set N : ℂ := ((k + 2 : ℕ) : ℂ) with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; exact_mod_cast (show k + 2 ≠ 0 by omega)
  have e1 : N * ((k : ℂ) * c / N) = k * c := by field_simp
  have hE : aeval c (Epoly k) = 4 * ((k : ℂ) * c) ^ (k + 2) - N ^ (k + 2) * ((k : ℂ) * c - k) ^ 2 := by
    simp [Epoly, hNdef]
  rw [e1, hE, div_pow, sub_eq_zero]
  have hNp : N ^ (k + 2) ≠ 0 := pow_ne_zero _ hN
  constructor
  · intro h
    rw [mul_div_assoc', div_eq_iff hNp] at h
    linear_combination h
  · intro h
    rw [mul_div_assoc', div_eq_iff hNp]
    push_cast
    linear_combination h

/-- **`[ℚ(Y) : ℚ] = k`** for every Class 1 solution at width one, `h = 2`, odd `k` (Paper B, Theorem 5.1(1) and (2)
together, for `h = 2` and odd `k`). -/
theorem one_zero_odd_Y_degree {k : ℕ} (hk : Odd k) {c : ℂ} {H : ℂ[X]} {L : ℂ}
    (hs : SolvesWith k 2 0 (X - C c) H L) : (minpoly ℚ (Yval k 2 (X - C c) L)).natDegree = k := by
  have hk1 : 1 ≤ k := hk.pos
  have hc0 := ne_zero_of_solution hk1 hs
  obtain ⟨hY, -⟩ := (one_zero_level k 2 hk1 even_two le_rfl c H L hs).2 hc0
  rw [hY]
  set f : ℂ → ℂ := fun t => 4 ^ k * (1 - 1 / t) ^ 2 with hf
  change (minpoly ℚ (f c)).natDegree = k
  have hsol : IsSolution k 2 0 1 (X - C c) := ⟨monic_X_sub_C c, natDegree_X_sub_C c, H, L, hs⟩
  have hdegc := (one_zero_odd hk).1 c hsol
  have hci : IsIntegral ℚ c := by
    by_contra hni
    rw [minpoly.eq_zero hni, natDegree_zero] at hdegc
    omega
  -- every root of the minimal polynomial of `c` is a solution
  have hroots : ∀ c' ∈ (minpoly ℚ c).aroots ℂ, ∃ (H' : ℂ[X]) (L' : ℂ), SolvesWith k 2 0 (X - C c') H' L' := by
    intro c' hc'
    rw [mem_aroots] at hc'
    obtain ⟨hx1, heqn⟩ := (one_zero_iff k 2 hk1 even_two le_rfl c).mp ⟨H, L, hs⟩
    have hEc : aeval c (Epoly k) = 0 := (eqn_iff_aeval k c).mp heqn
    obtain ⟨q, hq⟩ := minpoly.dvd ℚ c hEc
    have hEc' : aeval c' (Epoly k) = 0 := by rw [hq, map_mul, hc'.2, zero_mul]
    apply (one_zero_iff k 2 hk1 even_two le_rfl c').mpr
    refine ⟨?_, (eqn_iff_aeval k c').mpr hEc'⟩
    -- `k c'/N = 1` would make `c'` rational, hence `c = c'` and `x = 1`
    intro hx1'
    have hN : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hc'q : c' = algebraMap ℚ ℂ (((k + 2 : ℕ) : ℚ) / k) := by
      rw [div_eq_one_iff_eq hN] at hx1'
      simp only [map_div₀, map_natCast]
      field_simp
      linear_combination hx1'
    have hmin : minpoly ℚ c = X - C (((k + 2 : ℕ) : ℚ) / k) := by
      rw [← minpoly.eq_X_sub_C (B := ℂ)]
      exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hci) (hc'q ▸ hc'.2) (minpoly.monic hci)
    have hcq := minpoly.aeval ℚ c
    rw [hmin] at hcq
    simp only [map_sub, aeval_X, aeval_C, map_div₀, map_natCast, sub_eq_zero] at hcq
    apply hx1
    rw [hcq]
    field_simp
  -- `Y` as an element of `ℚ(c)`
  set g := IntermediateField.AdjoinSimple.gen ℚ c with hg
  set y : ℚ⟮c⟯ := 4 ^ k * (1 - 1 / g) ^ 2 with hydef
  have hy : (y : ℂ) = f c := by
    change (IntermediateField.val ℚ⟮c⟯) y = f c
    rw [hydef, map_mul, map_pow, map_pow, map_sub, map_one, map_div₀, map_one, map_ofNat, hg]
    rfl
  have hYmin : minpoly ℚ (f c) = minpoly ℚ y := by rw [← hy, IntermediateField.minpoly_eq]
  have : FiniteDimensional ℚ ℚ⟮c⟯ := IntermediateField.adjoin.finiteDimensional hci
  -- upper bound
  have hup : (minpoly ℚ (f c)).natDegree ≤ k := by
    rw [hYmin]
    calc (minpoly ℚ y).natDegree ≤ Module.finrank ℚ ℚ⟮c⟯ := minpoly.natDegree_le y
      _ = k := by rw [IntermediateField.adjoin.finrank hci, hdegc]
  -- the conjugates of `c` give roots of the minimal polynomial of `Y`
  have hmaps : ∀ c' ∈ (minpoly ℚ c).aroots ℂ, f c' ∈ (minpoly ℚ (f c)).aroots ℂ := by
    intro c' hc'
    set σ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hci).symm ⟨c', hc'⟩
    have hσ : σ g = c' := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hci ⟨c', hc'⟩
    have hσy : σ y = f c' := by
      rw [hydef, map_mul, map_pow, map_pow, map_sub, map_one, map_div₀, map_one, map_ofNat, hσ]
    rw [mem_aroots]
    refine ⟨by rw [hYmin]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), ?_⟩
    rw [← hσy, hYmin, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hinj : ∀ c₁ ∈ (minpoly ℚ c).aroots ℂ, ∀ c₂ ∈ (minpoly ℚ c).aroots ℂ, f c₁ = f c₂ → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ heq
    obtain ⟨H₁, L₁, hs₁⟩ := hroots c₁ h₁
    obtain ⟨H₂, L₂, hs₂⟩ := hroots c₂ h₂
    apply one_zero_odd_Y_injective hk hs₁ hs₂
    rw [((one_zero_level k 2 hk1 even_two le_rfl c₁ H₁ L₁ hs₁).2 (ne_zero_of_solution hk1 hs₁)).1,
      ((one_zero_level k 2 hk1 even_two le_rfl c₂ H₂ L₂ hs₂).2 (ne_zero_of_solution hk1 hs₂)).1]
    exact heq
  -- counting roots
  have hnodup : ((minpoly ℚ c).aroots ℂ).Nodup :=
    nodup_roots ((PerfectField.separable_of_irreducible (minpoly.irreducible hci)).map)
  have hcard : ((minpoly ℚ c).aroots ℂ).toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_aroots_eq_natDegree, hdegc]
  have hle : ((minpoly ℚ c).aroots ℂ).toFinset.card ≤ ((minpoly ℚ (f c)).aroots ℂ).toFinset.card := by
    rw [← Finset.card_image_of_injOn (f := f) (fun a ha b hb hab => hinj a (Multiset.mem_toFinset.mp ha) b
      (Multiset.mem_toFinset.mp hb) hab)]
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact Multiset.mem_toFinset.mpr (hmaps a (Multiset.mem_toFinset.mp ha))
  have hle2 : ((minpoly ℚ (f c)).aroots ℂ).toFinset.card ≤ (minpoly ℚ (f c)).natDegree :=
    (Multiset.toFinset_card_le _).trans IsAlgClosed.card_aroots_eq_natDegree.le
  omega

end PaperB

#print axioms PaperB.one_zero_odd_Y_injective
#print axioms PaperB.one_zero_odd_Y_degree
