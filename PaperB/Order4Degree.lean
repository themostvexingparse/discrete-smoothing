import PaperB.Headline
import PaperB.Order4Even

/-!
# Paper B, Theorem 4.4 (Order four): the degree of `C²_{4,n,2}` for even `n`

Paper B, Theorem 4.4: *`[ℚ(C²_{4,n,2}) : ℚ] = φ(2n + 4)/2`.* We prove this for even `n = 2m ≥ 2`, as a statement
about the sharp constant itself (`C2 k n`, the infimum of the smoothing ratio over the Class 2 kernels, from Paper A's
`DiscreteSmoothing.ruleset_class2_even`):

* `conj_cC`, `conj_Y`: every conjugate over `ℚ` of `c_j = cos((2j + 1)π/2b)` is a real number in `(-1, 1)`, and every
  conjugate of `Y_j = 16(1 + c_j)/(b²(1 - c_j))` is a positive real number (embeddings of `ℚ(ζ)` into `ℂ` send the
  root of unity `ζ` to a root of unity);
* `natDegree_minpoly_sq`: if all conjugates of `x` are positive reals, then `[ℚ(x²) : ℚ] = [ℚ(x) : ℚ]`;
* `C2_four_eq`: `C_{4,2m,2} = C²_{2,m,1}` (Paper B, Theorem 4.3 for `e = 0`, the converse step, joined to Paper A's
  Theorem 2.1 for both classes; this is the case `k = 2` of Paper A's identity `C_{2k,2m,2} = C²_{k,m,1}`);
* `degree_C_order_four`: `[ℚ(C²_{4,2m,2}) : ℚ] = φ(4m + 4)/2`.

Not in Lean: odd `n` (the case `e = 1` of Theorem 4.4).
-/

open Polynomial
open scoped IntermediateField

namespace PaperB

lemma cC_mem_adjoin_zeta {b : ℕ} (hb : 0 < b) (j : ℕ) : cC b j ∈ ℚ⟮zeta b j⟯ := by
  rw [cC_eq_zeta hb j]
  have h2 : (2 : ℂ) = algebraMap ℚ ℂ 2 := by simp
  rw [h2]
  exact div_mem (add_mem (IntermediateField.mem_adjoin_simple_self ℚ _)
    (inv_mem (IntermediateField.mem_adjoin_simple_self ℚ _))) (IntermediateField.algebraMap_mem _ _)

lemma four_le_order {b : ℕ} (hb : 0 < b) (j : ℕ) : 4 ≤ 4 * b / Nat.gcd (2 * j + 1) b := by
  set g := Nat.gcd (2 * j + 1) b with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right (2 * j + 1) b
  rw [← hg] at hq
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  have : 4 * b / g = 4 * q := Nat.div_eq_of_eq_mul_left hg0 (by rw [hq]; ring)
  omega

lemma zeta_integral {b : ℕ} (hb : 0 < b) (j : ℕ) : IsIntegral ℚ (zeta b j) :=
  ((zeta_primitive hb j).isIntegral (by have := four_le_order hb j; omega)).tower_top

/-- **Every embedding of `ℚ(ζ)` sends `c_j` to a real number in `(-1, 1)`.** -/
lemma embed_cC {b : ℕ} (hb : 0 < b) (j : ℕ) (φ : ℚ⟮zeta b j⟯ →ₐ[ℚ] ℂ) :
    ∃ r : ℝ, φ ⟨cC b j, cC_mem_adjoin_zeta hb j⟩ = r ∧ -1 < r ∧ r < 1 := by
  set M := 4 * b / Nat.gcd (2 * j + 1) b with hMdef
  have hζ : IsPrimitiveRoot (zeta b j) M := zeta_primitive hb j
  have hM : 4 ≤ M := four_le_order hb j
  set γ : ℚ⟮zeta b j⟯ := ⟨zeta b j, IntermediateField.mem_adjoin_simple_self ℚ _⟩ with hγ
  have hcγ : (⟨cC b j, cC_mem_adjoin_zeta hb j⟩ : ℚ⟮zeta b j⟯) = (γ + γ⁻¹) / 2 := by
    apply Subtype.ext
    simp only [IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_inv, hγ]
    rw [cC_eq_zeta hb j]
    rfl
  set w := φ γ with hw
  have hγM : γ ^ M = 1 := Subtype.ext (by simp only [IntermediateField.coe_pow, hγ]; exact hζ.pow_eq_one)
  have hwM : w ^ M = 1 := by rw [hw, ← map_pow, hγM, map_one]
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hw1 : w ≠ 1 := by
    intro h
    have : γ = 1 := hinj (by rw [← hw, h, map_one])
    have hz : zeta b j = 1 := congrArg Subtype.val this
    exact hζ.ne_one (by omega) hz
  have hwm1 : w ≠ -1 := by
    intro h
    have : γ = -1 := hinj (by rw [← hw, h, map_neg, map_one])
    have hz : zeta b j = -1 := congrArg Subtype.val this
    have h2 : zeta b j ^ 2 = 1 := by rw [hz]; norm_num
    have := Nat.le_of_dvd (by norm_num) (hζ.dvd_of_pow_eq_one 2 h2)
    omega
  have hnorm : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hwM (by omega)
  have hns : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hnorm, Complex.normSq_apply] at h
    nlinarith
  have hinv : w⁻¹ = (starRingEnd ℂ) w := by
    rw [Complex.inv_def, Complex.normSq_apply]
    have : w.re * w.re + w.im * w.im = 1 := by nlinarith
    rw [this]
    simp
  refine ⟨w.re, ?_, ?_, ?_⟩
  · rw [hcγ, map_div₀, map_add, map_inv₀, map_ofNat, ← hw, hinv, Complex.add_conj]
    push_cast
    ring
  · by_contra h
    push Not at h
    have him : w.im = 0 := by nlinarith
    exact hwm1 (Complex.ext (by simp; nlinarith) (by simp [him]))
  · by_contra h
    push Not at h
    have him : w.im = 0 := by nlinarith
    exact hw1 (Complex.ext (by simp; nlinarith) (by simp [him]))

lemma Y_mem_adjoin_zeta {b j : ℕ} (hb : 0 < b) (hj : j < b) :
    16 * (1 + cC b j) / ((b : ℂ) ^ 2 * (1 - cC b j)) ∈ ℚ⟮zeta b j⟯ := by
  have h := (Y_mem_and_mem (cC_ne_one hj) b hb.ne').1
  exact IntermediateField.adjoin_simple_le_iff.mpr (cC_mem_adjoin_zeta hb j) h

/-- **Every conjugate of `Y_j` is a positive real number.** -/
lemma conj_Y {b j : ℕ} (hb : 0 < b) (hj : j < b) {y : ℂ}
    (hy : aeval y (minpoly ℚ (16 * (1 + cC b j) / ((b : ℂ) ^ 2 * (1 - cC b j)))) = 0) :
    ∃ r : ℝ, y = r ∧ 0 < r := by
  have hK : ∀ s ∈ ({zeta b j} : Set ℂ), IsIntegral ℚ s ∧ ((minpoly ℚ s).map (algebraMap ℚ ℂ)).Splits := by
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨zeta_integral hb j, IsAlgClosed.splits _⟩
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval hK (Y_mem_adjoin_zeta hb hj) hy
  obtain ⟨r, hr, hr1, hr2⟩ := embed_cC hb j φ
  set γc : ℚ⟮zeta b j⟯ := ⟨cC b j, cC_mem_adjoin_zeta hb j⟩ with hγc
  have hYγ : (⟨_, Y_mem_adjoin_zeta hb hj⟩ : ℚ⟮zeta b j⟯) = 16 * (1 + γc) / ((b : ℚ⟮zeta b j⟯) ^ 2 * (1 - γc)) := by
    apply Subtype.ext
    simp only [hγc, IntermediateField.coe_div, IntermediateField.coe_mul, IntermediateField.coe_add,
      IntermediateField.coe_pow, IntermediateField.coe_one]
    norm_cast
  rw [hYγ] at hφ
  simp only [map_div₀, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_natCast] at hφ
  rw [hr] at hφ
  refine ⟨16 * (1 + r) / ((b : ℝ) ^ 2 * (1 - r)), ?_, ?_⟩
  · rw [← hφ]
    push_cast
    rfl
  · have : (0 : ℝ) < b := by exact_mod_cast hb
    apply div_pos (by linarith) (mul_pos (by positivity) (by linarith))

/-- If every conjugate of `x` is a positive real number, then `x²` has the same degree as `x`. -/
lemma natDegree_minpoly_sq {x : ℂ} (hx : IsIntegral ℚ x)
    (hpos : ∀ y : ℂ, aeval y (minpoly ℚ x) = 0 → ∃ r : ℝ, y = r ∧ 0 < r) :
    (minpoly ℚ (x ^ 2)).natDegree = (minpoly ℚ x).natDegree := by
  set p := minpoly ℚ x with hp
  set q := minpoly ℚ (x ^ 2) with hq
  have hx2 : IsIntegral ℚ (x ^ 2) := hx.pow 2
  have hp0 : p ≠ 0 := minpoly.ne_zero hx
  have hq0 : q ≠ 0 := minpoly.ne_zero hx2
  apply le_antisymm
  · -- `x² ∈ ℚ(x)`
    have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
    have hmem : x ^ 2 ∈ ℚ⟮x⟯ := pow_mem (IntermediateField.mem_adjoin_simple_self ℚ x) 2
    have h : (minpoly ℚ (⟨x ^ 2, hmem⟩ : ℚ⟮x⟯)).natDegree ≤ Module.finrank ℚ ℚ⟮x⟯ := minpoly.natDegree_le _
    rwa [IntermediateField.minpoly_eq, IntermediateField.adjoin.finrank hx] at h
  · -- the squares of the distinct positive roots of `p` are distinct roots of `q`
    have hdvd : p ∣ q.comp (X ^ 2) := by
      apply minpoly.dvd
      rw [aeval_comp, aeval_X_pow, hq, minpoly.aeval]
    have hsep : p.Separable := (minpoly.irreducible hx).separable
    have hnd : (p.aroots ℂ).Nodup := nodup_roots (hsep.map)
    have hcard : (p.aroots ℂ).toFinset.card = p.natDegree := by
      rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_aroots_eq_natDegree]
    rw [← hcard]
    calc (p.aroots ℂ).toFinset.card ≤ (q.aroots ℂ).toFinset.card := by
          apply Finset.card_le_card_of_injOn (fun y => y ^ 2)
          · intro y hy
            rw [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots] at hy ⊢
            refine ⟨hq0, ?_⟩
            obtain ⟨g, hg⟩ := hdvd
            have := congrArg (aeval y) hg
            rw [aeval_comp, aeval_X_pow, map_mul, hy.2, zero_mul] at this
            exact this
          · intro y₁ hy₁ y₂ hy₂ h
            rw [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots] at hy₁ hy₂
            obtain ⟨r₁, rfl, hr₁⟩ := hpos y₁ hy₁.2
            obtain ⟨r₂, rfl, hr₂⟩ := hpos y₂ hy₂.2
            simp only at h
            rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at h
            rw [(pow_left_inj₀ hr₁.le hr₂.le two_ne_zero).mp (Complex.ofReal_injective h)]
      _ ≤ Multiset.card (q.aroots ℂ) := Multiset.toFinset_card_le _
      _ = q.natDegree := IsAlgClosed.card_aroots_eq_natDegree

/-- The sharp constant `C_{k,n,2}`: the infimum of the smoothing ratio over the Class 2 kernels of width `n`. -/
noncomputable def C2 (k n : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ u : ℤ → ℝ, DiscreteSmoothing.IsClass2Kernel n u ∧ c = DiscreteSmoothing.smoothingRatio k n u}

/-- **`C_{4,2m,2} = C²_{2,m,1}`**, from the converse step of Paper B, Theorem 4.3 and Paper A, Theorem 2.1. -/
theorem C2_four_eq (m : ℕ) (hm : 1 ≤ m) : C2 4 (2 * m) = C1 2 m ^ 2 := by
  obtain ⟨Q, H, L, hmon, hdeg, hroots, heq, h1, hL, hC⟩ := C1_eq 2 m (by norm_num) hm
  have hs : SolvesWith 2 2 0 Q H L := by
    refine ⟨?_, fun _ => h1⟩
    simp only [Fpoly, Dpoly, if_pos rfl, mul_zero, pow_zero, mul_one]
    rw [heq]
    norm_num
  obtain ⟨hs2, -⟩ := class2_of_class1 hs
  have heq2 : X ^ 4 * Q ^ 4 = (C ((4 : ℕ) : ℝ) * Q + C 4 * X * derivative Q) ^ 2 *
      (C (1 / 4 : ℝ) * H * (Fpoly 2 2 0 Q + C L)) + C (L ^ 2) := by
    have h := hs2.1
    simp only [Fpoly, Dpoly, if_pos rfl, mul_zero, pow_zero, mul_one] at h ⊢
    rw [show 2 * 2 = 4 from rfl] at h
    rw [h]
    norm_num
  obtain ⟨-, hin, hlb, hiff⟩ := (DiscreteSmoothing.ruleset_class2_even 4 (by norm_num) m hm).2 Q _ (L ^ 2)
    hmon hdeg hroots heq2 (hs2.2 rfl)
  have hval : C2 4 (2 * m) = (2 : ℝ) ^ 4 * Real.sqrt (L ^ 2) / |Q.eval 0| ^ 2 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨_, hin, ((hiff _ hin).mpr rfl).symm⟩, ?_⟩
    rintro c ⟨u, hu, rfl⟩
    exact hlb u hu
  rw [hval, C1_sq hL hC, Real.sqrt_sq hL.le, sq_abs]
  norm_num

/-- **Paper B, Theorem 4.4, for even widths**: `[ℚ(C²_{4,2m,2}) : ℚ] = φ(4m + 4)/2` for `m ≥ 1`. -/
theorem degree_C_order_four (m : ℕ) (hm : 1 ≤ m) :
    (minpoly ℚ (C2 4 (2 * m) ^ 2)).natDegree = (4 * m + 4).totient / 2 := by
  have hb : 0 < m + 1 := by omega
  have hdeg := order_two_degree_extremal m
  have hYint : IsIntegral ℚ (16 * (1 + cC (m + 1) m) / (((m + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (m + 1) m))) := by
    by_contra h
    rw [minpoly.eq_zero h, natDegree_zero] at hdeg
    have h1 : 0 < (4 * m + 4).totient := Nat.totient_pos.mpr (by omega)
    obtain ⟨t, ht⟩ : Even (4 * m + 4).totient := Nat.totient_even (by omega)
    omega
  rw [C2_four_eq m hm, ← minpoly_real, Complex.ofReal_pow, C1_two_sq m hm,
    natDegree_minpoly_sq hYint (fun y hy => conj_Y hb (by omega) hy)]
  exact hdeg

end PaperB

#print axioms PaperB.embed_cC
#print axioms PaperB.conj_Y
#print axioms PaperB.natDegree_minpoly_sq
#print axioms PaperB.C2_four_eq
#print axioms PaperB.degree_C_order_four
