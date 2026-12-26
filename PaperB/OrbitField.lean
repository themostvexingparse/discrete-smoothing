import PaperB.CosGalois
import PaperB.Order2Field

/-!
# The field of an orbit at order two (Paper B, Theorem 3.3)

`order_two_orbit_field`: let `b = n + 1`, `ℓ = 2j + 1 < 2b`, `δ = gcd(ℓ, b)` and `N = 4b/δ`. Then
`ℚ(c) = ℚ(cos(2π/N)) = ℚ(cos(2πδ/4b))` for `c = cos(πℓ/2b)`, the field is Galois over `ℚ`, and its Galois group is
`(ℤ/Nℤ)ˣ/{±1}` (with `PaperB.cos_galois`). `order_two_orbit_field_KQ`: the same for `K_Q ⊆ ℂ` of the solution `Q_j`.

Proof: `c = cos(2πa/N)` with `a = ℓ/δ` prime to `N`, and `cos(2πa/N) = T_a(cos(2π/N))`,
`cos(2π/N) = T_{a'}(cos(2πa/N))` for `aa' ≡ 1 mod N`.
-/

open Polynomial IntermediateField Polynomial.Chebyshev

namespace PaperB

lemma cos_mul_mem (n : ℕ) (x : ℝ) : Real.cos (n * x) ∈ ℚ⟮Real.cos x⟯ := by
  have h := T_real_cos x n
  push_cast at h
  rw [← h, ← map_T (algebraMap ℚ ℝ), eval_map, ← aeval_def]
  exact IntermediateField.algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ _)

/-- For `a` prime to `N > 1`, `ℚ(cos(2πa/N)) = ℚ(cos(2π/N))`. -/
lemma adjoin_cos_coprime {N a : ℕ} (hN : 1 < N) (ha : Nat.Coprime a N) :
    ℚ⟮Real.cos (2 * Real.pi * a / N)⟯ = ℚ⟮Real.cos (2 * Real.pi / N)⟯ := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    have := cos_mul_mem a (2 * Real.pi / N)
    convert this using 2
    ring
  · rw [adjoin_simple_le_iff]
    obtain ⟨a', ha'⟩ := Nat.exists_mul_mod_eq_one_of_coprime ha hN
    have hdiv := Nat.div_add_mod (a * a') N
    rw [ha'.2] at hdiv
    set q := a * a' / N
    have hx : (a' : ℝ) * (2 * Real.pi * a / N) = 2 * Real.pi / N + q * (2 * Real.pi) := by
      have h1 : (a : ℝ) * a' = N * q + 1 := by exact_mod_cast hdiv.symm
      field_simp
      linear_combination h1
    rw [← Real.cos_add_nat_mul_two_pi (2 * Real.pi / N) q, ← hx]
    exact cos_mul_mem a' _

/-- The numbers of Theorem 3.3: `ℓ = 2j + 1 = δa`, `b = δb'`, `N = 4b'`, and `a` is prime to `N`. -/
lemma orbit_numbers (n j : ℕ) :
    let δ := Nat.gcd (2 * j + 1) (n + 1)
    (2 * j + 1) = δ * ((2 * j + 1) / δ) ∧ 4 * (n + 1) = δ * (4 * (n + 1) / δ) ∧
      Nat.Coprime ((2 * j + 1) / δ) (4 * (n + 1) / δ) := by
  intro δ
  have hδ0 : 0 < δ := Nat.gcd_pos_of_pos_left _ (by omega)
  have hδl : δ ∣ 2 * j + 1 := Nat.gcd_dvd_left _ _
  have hδb : δ ∣ n + 1 := Nat.gcd_dvd_right _ _
  refine ⟨(Nat.mul_div_cancel' hδl).symm, (Nat.mul_div_cancel' (hδb.mul_left 4)).symm, ?_⟩
  rw [Nat.mul_div_assoc 4 hδb]
  refine Nat.Coprime.mul_right ?_ (Nat.coprime_div_gcd_div_gcd hδ0)
  have hodd : Odd ((2 * j + 1) / δ) := by
    have h := Nat.mul_div_cancel' hδl
    have : Odd (δ * ((2 * j + 1) / δ)) := by rw [h]; exact odd_two_mul_add_one j
    exact (Nat.odd_mul.mp this).2
  have h2 : Nat.Coprime 2 ((2 * j + 1) / δ) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
  show Nat.Coprime _ (2 ^ 2)
  exact (Nat.Coprime.pow_left 2 h2).symm

/-- **Theorem 3.3, the field of the orbit**: `ℚ(c_j) = ℚ(cos(2π/N)) = ℚ(cos(2πδ/4b))`, Galois with group
`(ℤ/Nℤ)ˣ/{±1}`. -/
theorem order_two_orbit_field (n j : ℕ) :
    ℚ⟮cR (n + 1) j⟯ = ℚ⟮Real.cos (2 * Real.pi / (4 * (n + 1) / Nat.gcd (2 * j + 1) (n + 1) : ℕ))⟯ ∧
      ℚ⟮cR (n + 1) j⟯ = ℚ⟮Real.cos (2 * Real.pi * Nat.gcd (2 * j + 1) (n + 1) / (4 * (n + 1)))⟯ ∧
      IsGalois ℚ ℚ⟮cR (n + 1) j⟯ ∧
      Nonempty (Gal(ℚ⟮cR (n + 1) j⟯/ℚ) ≃*
        (ZMod (4 * (n + 1) / Nat.gcd (2 * j + 1) (n + 1)))ˣ ⧸ Subgroup.zpowers (-1)) := by
  obtain ⟨hl, hb, hcop⟩ := orbit_numbers n j
  set δ := Nat.gcd (2 * j + 1) (n + 1)
  set a := (2 * j + 1) / δ
  set N := 4 * (n + 1) / δ
  have hδ0 : 0 < δ := Nat.gcd_pos_of_pos_left _ (by omega)
  have hN1 : 1 < N := by
    have hδb : δ ≤ n + 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    by_contra h
    have : δ * N ≤ δ * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have : NeZero N := ⟨by omega⟩
  have hδR : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ0.ne'
  have hc : cR (n + 1) j = Real.cos (2 * Real.pi * a / N) := by
    rw [cR]
    congr 1
    have h1 : ((2 * j + 1 : ℕ) : ℝ) = δ * a := by exact_mod_cast hl
    have h2 : ((4 * (n + 1) : ℕ) : ℝ) = δ * N := by exact_mod_cast hb
    push_cast at h1 h2
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [div_eq_div_iff (by positivity) hN0]
    push_cast
    linear_combination Real.pi * ((N : ℝ) * h1 - (a : ℝ) * h2)
  have hc2 : Real.cos (2 * Real.pi * δ / (4 * (n + 1))) = Real.cos (2 * Real.pi / N) := by
    congr 1
    have h2 : ((4 * (n + 1) : ℕ) : ℝ) = δ * N := by exact_mod_cast hb
    push_cast at h2
    rw [h2]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  have heq : ℚ⟮cR (n + 1) j⟯ = ℚ⟮Real.cos (2 * Real.pi / N)⟯ := by
    rw [hc]
    exact adjoin_cos_coprime hN1 hcop
  obtain ⟨hgal, ⟨φ⟩⟩ := cos_galois N
  refine ⟨heq, heq.trans (by rw [hc2]), ?_, ?_⟩
  · exact IsGalois.of_algEquiv (IntermediateField.equivOfEq heq.symm)
  · exact ⟨(AlgEquiv.autCongr (IntermediateField.equivOfEq heq)).trans φ⟩

/-- **Theorem 3.3, the field of the orbit**, for the field `K_Q ⊆ ℂ` of the solution `Q_j`. -/
theorem order_two_orbit_field_KQ (n j : ℕ) (hj : j < n + 1) :
    IsGalois ℚ (KQ (Qtwo n j)) ∧
      Nonempty (Gal(KQ (Qtwo n j)/ℚ) ≃*
        (ZMod (4 * (n + 1) / Nat.gcd (2 * j + 1) (n + 1)))ˣ ⧸ Subgroup.zpowers (-1)) := by
  obtain ⟨-, -, hgal, ⟨φ⟩⟩ := order_two_orbit_field n j
  have hK := (order_two_field n j hj).1
  let f : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ
  have hmap : (ℚ⟮cR (n + 1) j⟯).map f = KQ (Qtwo n j) := by
    rw [hK, adjoin_map, Set.image_singleton]
    rfl
  let E : ℚ⟮cR (n + 1) j⟯ ≃ₐ[ℚ] KQ (Qtwo n j) :=
    (IntermediateField.equivMap _ f).trans (IntermediateField.equivOfEq hmap)
  exact ⟨IsGalois.of_algEquiv E, ⟨(AlgEquiv.autCongr E).symm.trans φ⟩⟩

end PaperB

#print axioms PaperB.adjoin_cos_coprime
#print axioms PaperB.order_two_orbit_field
#print axioms PaperB.order_two_orbit_field_KQ
