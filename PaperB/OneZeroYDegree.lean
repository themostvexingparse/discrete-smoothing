import PaperB.OneZeroYGeneral

/-!
# Paper B, Theorem 5.1(1): `[ℚ(Y) : ℚ] = [ℚ(c) : ℚ]` when `Y` separates the solutions

Paper B, Theorem 5.1(1): *the squared values `Y` separate the solutions, so `[ℚ(C²) : ℚ]` is the size of the orbit of
`Q_*`.* The second half, in general: for a solution `t - c` (one free zero, `e = 0`, `m = 1`, even `h ≥ 2`) with
`[ℚ(c) : ℚ] ≥ 2`, every conjugate of `c` is again a solution (equation (5.1) has rational coefficients, and a conjugate
with `x = 1` would make `c` rational), `Y = 4^k (1 - 1/c)^h` lies in `ℚ(c)`, and if `Y` separates the solutions the
conjugates of `c` give `[ℚ(c) : ℚ]` distinct conjugates of `Y`.

* `degree_Y_eq_of_injective`: if `Y` separates the solutions, `[ℚ(Y) : ℚ] = [ℚ(c) : ℚ]` for every solution with
  `[ℚ(c) : ℚ] ≥ 2`;
* `degree_Y_eq`: the same for `h ∈ {2, 4}` whenever `k + h` has an odd prime factor (with
  `PaperB.one_zero_Y_injective_of_odd_prime`).

Not in this file: the case `[ℚ(c) : ℚ] = 1`, which (5.1) does not exclude by itself.
-/

open Polynomial
open scoped IntermediateField

namespace PaperB

/-- Equation (5.1), multiplied by `N^N` and written in `c`. -/
noncomputable def EpolyG (k h : ℕ) : ℚ[X] :=
  C ((h : ℚ) ^ h) * (C (k : ℚ) * X) ^ (k + h) - C (((k + h : ℕ) : ℚ) ^ (k + h)) * (C (k : ℚ) * X - C (k : ℚ)) ^ h

lemma eqn_iff_aevalG (k h : ℕ) (hk : 1 ≤ k) (c : ℂ) :
    (h : ℂ) ^ h * ((k : ℂ) * c / ((k + h : ℕ) : ℂ)) ^ (k + h) =
      (((k + h : ℕ) : ℂ) * ((k : ℂ) * c / ((k + h : ℕ) : ℂ)) - k) ^ h ↔ aeval c (EpolyG k h) = 0 := by
  set N : ℂ := ((k + h : ℕ) : ℂ) with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; exact_mod_cast (show k + h ≠ 0 by omega)
  have e1 : N * ((k : ℂ) * c / N) = k * c := by field_simp
  have hE : aeval c (EpolyG k h) = (h : ℂ) ^ h * ((k : ℂ) * c) ^ (k + h) - N ^ (k + h) * ((k : ℂ) * c - k) ^ h := by
    simp [EpolyG, hNdef]
  rw [e1, hE, div_pow, sub_eq_zero]
  have hNp : N ^ (k + h) ≠ 0 := pow_ne_zero _ hN
  constructor
  · intro h'
    rw [mul_div_assoc', div_eq_iff hNp] at h'
    linear_combination h'
  · intro h'
    rw [mul_div_assoc', div_eq_iff hNp]
    linear_combination h'

/-- **`[ℚ(Y) : ℚ] = [ℚ(c) : ℚ]`** for every solution `t - c` with `[ℚ(c) : ℚ] ≥ 2`, if `Y` separates the solutions. -/
theorem degree_Y_eq_of_injective {k h : ℕ} (hk : 1 ≤ k) (hh : Even h) (hh2 : 2 ≤ h)
    (hinj : ∀ (c₁ c₂ : ℂ) (H₁ H₂ : ℂ[X]) (L₁ L₂ : ℂ), SolvesWith k h 0 (X - C c₁) H₁ L₁ →
      SolvesWith k h 0 (X - C c₂) H₂ L₂ → Yval k h (X - C c₁) L₁ = Yval k h (X - C c₂) L₂ → c₁ = c₂)
    {c : ℂ} {H : ℂ[X]} {L : ℂ} (hs : SolvesWith k h 0 (X - C c) H L) (hd : 2 ≤ (minpoly ℚ c).natDegree) :
    (minpoly ℚ (Yval k h (X - C c) L)).natDegree = (minpoly ℚ c).natDegree := by
  have hc0 := ne_zero_of_solution_gen hk hh hh2 hs
  obtain ⟨hY, -⟩ := (one_zero_level k h hk hh hh2 c H L hs).2 hc0
  rw [hY]
  set f : ℂ → ℂ := fun t => 4 ^ k * (1 - 1 / t) ^ h with hf
  change (minpoly ℚ (f c)).natDegree = (minpoly ℚ c).natDegree
  have hci : IsIntegral ℚ c := by
    by_contra hni
    rw [minpoly.eq_zero hni, natDegree_zero] at hd
    omega
  -- every root of the minimal polynomial of `c` is a solution
  have hroots : ∀ c' ∈ (minpoly ℚ c).aroots ℂ, ∃ (H' : ℂ[X]) (L' : ℂ), SolvesWith k h 0 (X - C c') H' L' := by
    intro c' hc'
    rw [mem_aroots] at hc'
    obtain ⟨-, heqn⟩ := (one_zero_iff k h hk hh hh2 c).mp ⟨H, L, hs⟩
    have hEc : aeval c (EpolyG k h) = 0 := (eqn_iff_aevalG k h hk c).mp heqn
    obtain ⟨q, hq⟩ := minpoly.dvd ℚ c hEc
    have hEc' : aeval c' (EpolyG k h) = 0 := by rw [hq, map_mul, hc'.2, zero_mul]
    apply (one_zero_iff k h hk hh hh2 c').mpr
    refine ⟨?_, (eqn_iff_aevalG k h hk c').mpr hEc'⟩
    intro hx1'
    have hN : ((k + h : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k + h ≠ 0 by omega)
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hc'q : c' = algebraMap ℚ ℂ (((k + h : ℕ) : ℚ) / k) := by
      rw [div_eq_one_iff_eq hN] at hx1'
      simp only [map_div₀, map_natCast]
      field_simp
      linear_combination hx1'
    have hmin : minpoly ℚ c = X - C (((k + h : ℕ) : ℚ) / k) := by
      rw [← minpoly.eq_X_sub_C (B := ℂ)]
      exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hci) (hc'q ▸ hc'.2) (minpoly.monic hci)
    rw [hmin, natDegree_X_sub_C] at hd
    omega
  -- `Y` as an element of `ℚ(c)`
  set g := IntermediateField.AdjoinSimple.gen ℚ c with hg
  set y : ℚ⟮c⟯ := 4 ^ k * (1 - 1 / g) ^ h with hydef
  have hy : (y : ℂ) = f c := by
    change (IntermediateField.val ℚ⟮c⟯) y = f c
    rw [hydef, map_mul, map_pow, map_pow, map_sub, map_one, map_div₀, map_one, map_ofNat, hg]
    rfl
  have hYmin : minpoly ℚ (f c) = minpoly ℚ y := by rw [← hy, IntermediateField.minpoly_eq]
  have : FiniteDimensional ℚ ℚ⟮c⟯ := IntermediateField.adjoin.finiteDimensional hci
  have hup : (minpoly ℚ (f c)).natDegree ≤ (minpoly ℚ c).natDegree := by
    rw [hYmin]
    calc (minpoly ℚ y).natDegree ≤ Module.finrank ℚ ℚ⟮c⟯ := minpoly.natDegree_le y
      _ = (minpoly ℚ c).natDegree := by rw [IntermediateField.adjoin.finrank hci]
  have hmaps : ∀ c' ∈ (minpoly ℚ c).aroots ℂ, f c' ∈ (minpoly ℚ (f c)).aroots ℂ := by
    intro c' hc'
    set σ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hci).symm ⟨c', hc'⟩
    have hσ : σ g = c' := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hci ⟨c', hc'⟩
    have hσy : σ y = f c' := by
      rw [hydef, map_mul, map_pow, map_pow, map_sub, map_one, map_div₀, map_one, map_ofNat, hσ]
    rw [mem_aroots]
    refine ⟨by rw [hYmin]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), ?_⟩
    rw [← hσy, hYmin, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hinj' : ∀ c₁ ∈ (minpoly ℚ c).aroots ℂ, ∀ c₂ ∈ (minpoly ℚ c).aroots ℂ, f c₁ = f c₂ → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ heq
    obtain ⟨H₁, L₁, hs₁⟩ := hroots c₁ h₁
    obtain ⟨H₂, L₂, hs₂⟩ := hroots c₂ h₂
    apply hinj c₁ c₂ H₁ H₂ L₁ L₂ hs₁ hs₂
    rw [((one_zero_level k h hk hh hh2 c₁ H₁ L₁ hs₁).2 (ne_zero_of_solution_gen hk hh hh2 hs₁)).1,
      ((one_zero_level k h hk hh hh2 c₂ H₂ L₂ hs₂).2 (ne_zero_of_solution_gen hk hh hh2 hs₂)).1]
    exact heq
  have hnodup : ((minpoly ℚ c).aroots ℂ).Nodup :=
    nodup_roots ((PerfectField.separable_of_irreducible (minpoly.irreducible hci)).map)
  have hcard : ((minpoly ℚ c).aroots ℂ).toFinset.card = (minpoly ℚ c).natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_aroots_eq_natDegree]
  have hle : ((minpoly ℚ c).aroots ℂ).toFinset.card ≤ ((minpoly ℚ (f c)).aroots ℂ).toFinset.card := by
    rw [← Finset.card_image_of_injOn (f := f) (fun a ha b hb hab => hinj' a (Multiset.mem_toFinset.mp ha) b
      (Multiset.mem_toFinset.mp hb) hab)]
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact Multiset.mem_toFinset.mpr (hmaps a (Multiset.mem_toFinset.mp ha))
  have hle2 : ((minpoly ℚ (f c)).aroots ℂ).toFinset.card ≤ (minpoly ℚ (f c)).natDegree :=
    (Multiset.toFinset_card_le _).trans IsAlgClosed.card_aroots_eq_natDegree.le
  omega

/-- **Paper B, Theorem 5.1(1)**, `h ∈ {2, 4}`, `k + h` with an odd prime factor: `[ℚ(Y) : ℚ] = [ℚ(c) : ℚ]` for every
solution `t - c` with `[ℚ(c) : ℚ] ≥ 2`. -/
theorem degree_Y_eq {k h p : ℕ} (hk : 1 ≤ k) (hh : h = 2 ∨ h = 4) (hp : p.Prime) (hpo : Odd p) (hpN : p ∣ k + h)
    {c : ℂ} {H : ℂ[X]} {L : ℂ} (hs : SolvesWith k h 0 (X - C c) H L) (hd : 2 ≤ (minpoly ℚ c).natDegree) :
    (minpoly ℚ (Yval k h (X - C c) L)).natDegree = (minpoly ℚ c).natDegree := by
  have hhe : Even h := by rcases hh with rfl | rfl <;> decide
  have hh2 : 2 ≤ h := by omega
  exact degree_Y_eq_of_injective hk hhe hh2
    (fun c₁ c₂ H₁ H₂ L₁ L₂ hs₁ hs₂ hY => one_zero_Y_injective_of_odd_prime hk hh hp hpo hpN hs₁ hs₂ hY) hs hd

end PaperB

#print axioms PaperB.degree_Y_eq_of_injective
#print axioms PaperB.degree_Y_eq
