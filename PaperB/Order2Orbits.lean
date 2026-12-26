import PaperB.Order4Degree

/-!
# Paper B, Theorem 3.3 (Order two): the Galois orbits

Paper B, Theorem 3.3: *the Galois orbits correspond to the odd divisors `δ` of `b`: the orbit of `δ` consists of the
`ℓ₁` with `gcd(ℓ₁, b) = δ`.* With `ℓ₁ = 2j + 1`, `c_j = cos((2j + 1)π/2b)` and `Y_j = 16(1 + c_j)/(b²(1 - c_j))`, two
solutions are conjugate if and only if their numbers `c` are, if and only if their values `Y` are (`ℚ(Y_j) = ℚ(c_j)`,
and the solution is determined by `c_j`, `Order2.lean`). We prove:

* `order_two_orbits`: for `j, j' < b`, `c_j` and `c_j'` have the same minimal polynomial over `ℚ` if and only if
  `gcd(2j + 1, b) = gcd(2j' + 1, b)`, and the same holds for `Y_j` and `Y_j'`.

The direction `⇐` is `order_two_conj` (`Order2Galois.lean`). For `⇒`, an embedding of `ℚ(ζ_j)` into `ℂ` sending `c_j`
to `c_j'` sends the primitive root of unity `ζ_j` of order `4b/δ` to `ζ_j'` or `ζ_j'⁻¹`, so the orders agree.

The number `φ(4b/δ)/2` of `ℓ₁` with `gcd(ℓ₁, b) = δ` and the splitting field are in `Order2Count.lean`, and
`K_Q = ℚ(c)` is in `Order2Field.lean`. Not in Lean: the Galois groups.
-/

open Polynomial
open scoped IntermediateField

namespace PaperB

/-- If an embedding of `ℚ(ζ_j)` sends `c_j` to `c_j'`, then `gcd(2j + 1, b) = gcd(2j' + 1, b)`. -/
lemma gcd_eq_of_embed {b j j' : ℕ} (hb : 0 < b) (φ : ℚ⟮zeta b j⟯ →ₐ[ℚ] ℂ)
    (hφ : φ ⟨cC b j, cC_mem_adjoin_zeta hb j⟩ = cC b j') :
    Nat.gcd (2 * j + 1) b = Nat.gcd (2 * j' + 1) b := by
  set M := 4 * b / Nat.gcd (2 * j + 1) b with hM
  set M' := 4 * b / Nat.gcd (2 * j' + 1) b with hM'
  have hζ : IsPrimitiveRoot (zeta b j) M := zeta_primitive hb j
  have hζ' : IsPrimitiveRoot (zeta b j') M' := zeta_primitive hb j'
  have hM4 : 4 ≤ M := four_le_order hb j
  set γ : ℚ⟮zeta b j⟯ := ⟨zeta b j, IntermediateField.mem_adjoin_simple_self ℚ _⟩ with hγ
  have hγp : IsPrimitiveRoot γ M := by
    exact IsPrimitiveRoot.of_map_of_injective (f := (IntermediateField.val ℚ⟮zeta b j⟯).toRingHom) hζ
      Subtype.val_injective
  have hω : IsPrimitiveRoot (φ γ) M := hγp.map_of_injective φ.toRingHom.injective
  have hcγ : (⟨cC b j, cC_mem_adjoin_zeta hb j⟩ : ℚ⟮zeta b j⟯) = (γ + γ⁻¹) / 2 := by
    apply Subtype.ext
    simp only [IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_inv, hγ]
    rw [cC_eq_zeta hb j]
    rfl
  rw [hcγ, map_div₀, map_add, map_inv₀, map_ofNat, cC_eq_zeta hb j'] at hφ
  set ω := φ γ
  set z := zeta b j'
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hz0 : z ≠ 0 := hζ'.ne_zero (by
    intro h
    rw [hM'] at h
    have := four_le_order hb j'
    omega)
  have hsum : ω + ω⁻¹ = z + z⁻¹ := by linear_combination 2 * hφ
  have hprod : (ω - z) * (ω * z - 1) = 0 := by
    field_simp at hsum
    linear_combination hsum
  have hMM : M = M' := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact hω.unique (by rw [sub_eq_zero.mp h]; exact hζ')
    · have : ω = z⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination h)
      exact hω.unique (by rw [this]; exact hζ'.inv)
  have hg : 0 < Nat.gcd (2 * j + 1) b := Nat.gcd_pos_of_pos_right _ hb
  have hg' : 0 < Nat.gcd (2 * j' + 1) b := Nat.gcd_pos_of_pos_right _ hb
  have hd : Nat.gcd (2 * j + 1) b ∣ 4 * b := Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 4
  have hd' : Nat.gcd (2 * j' + 1) b ∣ 4 * b := Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 4
  have h1 := Nat.div_mul_cancel hd
  have h2 := Nat.div_mul_cancel hd'
  rw [← hM] at h1
  rw [← hM', ← hMM] at h2
  have hMpos : 0 < M := by omega
  exact Nat.eq_of_mul_eq_mul_left hMpos (by rw [h1, h2])

lemma hK_zeta {b : ℕ} (hb : 0 < b) (j : ℕ) :
    ∀ s ∈ ({zeta b j} : Set ℂ), IsIntegral ℚ s ∧ ((minpoly ℚ s).map (algebraMap ℚ ℂ)).Splits := by
  intro s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  exact ⟨zeta_integral hb j, IsAlgClosed.splits _⟩

/-- **The Galois orbits at order two** (Paper B, Theorem 3.3): for `j, j' < b`, the numbers `c_j`, `c_j'` are
conjugate over `ℚ` if and only if `gcd(2j + 1, b) = gcd(2j' + 1, b)`; the same holds for the values `Y_j`, `Y_j'`. -/
theorem order_two_orbits (n j j' : ℕ) (hj : j < n + 1) (hj' : j' < n + 1) :
    (minpoly ℚ (cC (n + 1) j) = minpoly ℚ (cC (n + 1) j') ↔
      Nat.gcd (2 * j + 1) (n + 1) = Nat.gcd (2 * j' + 1) (n + 1)) ∧
    (minpoly ℚ (16 * (1 + cC (n + 1) j) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j))) =
        minpoly ℚ (16 * (1 + cC (n + 1) j') / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j'))) ↔
      Nat.gcd (2 * j + 1) (n + 1) = Nat.gcd (2 * j' + 1) (n + 1)) := by
  set b := n + 1 with hbdef
  have hb : 0 < b := by omega
  refine ⟨⟨fun h => ?_, fun h => (order_two_conj n j j' h).1⟩, ⟨fun h => ?_, fun h => (order_two_conj n j j' h).2⟩⟩
  · -- `c_j'` is a root of the minimal polynomial of `c_j`
    have hy : aeval (cC b j') (minpoly ℚ (cC b j)) = 0 := by rw [h]; exact minpoly.aeval ℚ _
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval (hK_zeta hb j)
      (cC_mem_adjoin_zeta hb j) hy
    exact gcd_eq_of_embed hb φ hφ
  · set Yj := 16 * (1 + cC b j) / ((b : ℂ) ^ 2 * (1 - cC b j)) with hYj
    set Yj' := 16 * (1 + cC b j') / ((b : ℂ) ^ 2 * (1 - cC b j')) with hYj'
    have hy : aeval Yj' (minpoly ℚ Yj) = 0 := by rw [h]; exact minpoly.aeval ℚ _
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval (hK_zeta hb j)
      (Y_mem_adjoin_zeta hb hj) hy
    apply gcd_eq_of_embed hb φ
    -- `φ(Y_j) = Y_j'`, and `Y` is an injective Möbius function of `c`
    set γc : ℚ⟮zeta b j⟯ := ⟨cC b j, cC_mem_adjoin_zeta hb j⟩ with hγc
    have hYγ : (⟨Yj, Y_mem_adjoin_zeta hb hj⟩ : ℚ⟮zeta b j⟯) = 16 * (1 + γc) / ((b : ℚ⟮zeta b j⟯) ^ 2 * (1 - γc)) := by
      apply Subtype.ext
      simp only [hγc, hYj, IntermediateField.coe_div, IntermediateField.coe_mul, IntermediateField.coe_add,
        IntermediateField.coe_pow, IntermediateField.coe_one]
      norm_cast
    rw [hYγ] at hφ
    simp only [map_div₀, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_natCast] at hφ
    set u := φ γc
    have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hu1 : u ≠ 1 := by
      intro hu
      have : γc = 1 := φ.toRingHom.injective (by rw [map_one]; exact hu)
      exact cC_ne_one hj (congrArg Subtype.val this)
    have hc1 : (1 : ℂ) - cC b j' ≠ 0 := sub_ne_zero.mpr (Ne.symm (cC_ne_one hj'))
    have hu1' : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    rw [hYj', div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hb0) hu1') (mul_ne_zero (pow_ne_zero 2 hb0) hc1)] at hφ
    have : (32 * (b : ℂ) ^ 2) * (u - cC b j') = 0 := by linear_combination hφ
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb0)))

end PaperB

#print axioms PaperB.gcd_eq_of_embed
#print axioms PaperB.order_two_orbits
