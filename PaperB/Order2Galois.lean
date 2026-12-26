import PaperB.Order2
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.Relrank
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Paper B, Theorem 3.3 (order two): the fields

Paper B, Theorem 3.3: *the orbit of `δ` consists of the `ℓ₁` with `gcd(ℓ₁, b) = δ`, it has `φ(4b/δ)/2` elements, and
its field is `ℚ(cos(2πδ/4b))` ... `[ℚ(C²_{2,n,1}) : ℚ] = φ(4n + 4)/2`.* Proof: *`e^{πiℓ₁/2b}` is a primitive root of
unity of order `M = 4b/δ`, ... `ℚ(cos(2π/M))` has degree `φ(M)/2`.*

Here, with `c_j = cos((2j + 1)π/2b)` (so `ℓ₁ = 2j + 1`) and `Y_j = 16(1 + c_j)/(b²(1 - c_j))` as in
`PaperB.order_two`:

* `natDegree_minpoly_re`: for a primitive `M`-th root of unity `ζ ∈ ℂ`, `M ≥ 3`, whose real part
  `(ζ + ζ⁻¹)/2` is real: `[ℚ((ζ + ζ⁻¹)/2) : ℚ] = φ(M)/2` (cyclotomic polynomial irreducible, and `[ℚ(ζ) : ℚ(c)] = 2`);
* `order_two_degree`: `[ℚ(c_j) : ℚ] = [ℚ(Y_j) : ℚ] = φ(4b/δ)/2` with `δ = gcd(2j + 1, b)`;
* `order_two_degree_extremal`: for `j = n` (`ℓ₁ = 2n + 1`): `[ℚ(Y_n) : ℚ] = φ(4n + 4)/2`;
* `order_two_conj`: if `gcd(2j + 1, b) = gcd(2j' + 1, b)`, then `c_j` and `c_j'` (and `Y_j`, `Y_j'`) are conjugate
  (same minimal polynomial over `ℚ`).

That the solution with `ℓ₁ = 2n + 1` is the extremal one is `PaperB.order_two_extremal` (file `Order2Extremal.lean`).

That solutions with different `δ` are not conjugate is `PaperB.order_two_orbits` (file `Order2Orbits.lean`).

`K_Q = ℚ(c)` is `PaperB.order_two_field` (file `Order2Field.lean`).

The count `φ(4b/δ)/2` of the `ℓ₁` with a given `δ` and the splitting field of the eliminant are in
`Order2Count.lean`. Not in Lean: the Galois group.
-/

open Polynomial
open scoped IntermediateField

namespace PaperB

/-- Elements of `ℚ(c)` are real when `c` is real. -/
lemma im_eq_zero_of_mem_adjoin {c : ℂ} (hc : c.im = 0) {z : ℂ} (hz : z ∈ ℚ⟮c⟯) : z.im = 0 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ z).mp hz
  have hcr : c = algebraMap ℝ ℂ c.re := Complex.ext (by simp) (by simp [hc])
  rw [hcr, aeval_algebraMap_apply, aeval_algebraMap_apply, ← map_div₀]
  simp

/-- **`[ℚ(cos 2π/M) : ℚ] = φ(M)/2`.** -/
theorem natDegree_minpoly_re {M : ℕ} (hM : 3 ≤ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    (hreal : ((ζ + ζ⁻¹) / 2).im = 0) : (minpoly ℚ ((ζ + ζ⁻¹) / 2)).natDegree = M.totient / 2 := by
  set c := (ζ + ζ⁻¹) / 2 with hcdef
  have hM0 : 0 < M := by omega
  have hζi : IsIntegral ℚ ζ := (hζ.isIntegral hM0).tower_top
  have hdegζ : (minpoly ℚ ζ).natDegree = M.totient := by
    rw [← cyclotomic_eq_minpoly_rat hζ hM0, natDegree_cyclotomic]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hgen := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have hcmem : c ∈ ℚ⟮ζ⟯ := by
    rw [hcdef, show (2 : ℂ) = algebraMap ℚ ℂ 2 by simp]
    exact div_mem (add_mem hgen (inv_mem hgen)) (IntermediateField.algebraMap_mem _ _)
  have hle : ℚ⟮c⟯ ≤ ℚ⟮ζ⟯ := IntermediateField.adjoin_simple_le_iff.mpr hcmem
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional hζi
  have hci : IsIntegral ℚ c :=
    (Algebra.IsIntegral.isIntegral (⟨c, hcmem⟩ : ℚ⟮ζ⟯)).map (IntermediateField.val ℚ⟮ζ⟯)
  have htower := IntermediateField.finrank_bot_mul_relfinrank hle
  rw [IntermediateField.adjoin.finrank hci, IntermediateField.adjoin.finrank hζi, hdegζ] at htower
  -- `[ℚ(ζ) : ℚ(c)] ≤ 2`
  have hrel2 : IntermediateField.relfinrank ℚ⟮c⟯ ℚ⟮ζ⟯ ≤ 2 := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle, IntermediateField.extendScalars_adjoin hle]
    have hζi' : IsIntegral ℚ⟮c⟯ ζ := hζi.tower_top
    rw [IntermediateField.adjoin.finrank hζi']
    set g := IntermediateField.AdjoinSimple.gen ℚ c
    have hp : aeval ζ (X ^ 2 - C (2 * g) * X + 1 : ℚ⟮c⟯[X]) = 0 := by
      have hg : algebraMap ℚ⟮c⟯ ℂ g = c := rfl
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat, hg, hcdef]
      field_simp
      ring
    have hne : (X ^ 2 - C (2 * g) * X + 1 : ℚ⟮c⟯[X]) ≠ 0 := by
      intro h0
      have := congrArg (fun p : ℚ⟮c⟯[X] => p.coeff 2) h0
      simp [coeff_one] at this
    calc (minpoly ℚ⟮c⟯ ζ).natDegree ≤ (X ^ 2 - C (2 * g) * X + 1 : ℚ⟮c⟯[X]).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd _ _ hp) hne
      _ ≤ 2 := by compute_degree
  -- `ζ ∉ ℚ(c)`
  have hrel1 : IntermediateField.relfinrank ℚ⟮c⟯ ℚ⟮ζ⟯ ≠ 1 := by
    rw [Ne, IntermediateField.relfinrank_eq_one_iff]
    intro hle'
    have hζim : ζ.im = 0 := im_eq_zero_of_mem_adjoin hreal (hle' hgen)
    have hζr : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hζim])
    have hpow : (ζ.re) ^ M = 1 := by
      have h1 := hζ.pow_eq_one
      rw [hζr] at h1
      exact_mod_cast h1
    have habs : |ζ.re| = 1 := by
      have : |ζ.re| ^ M = 1 := by rw [← abs_pow, hpow, abs_one]
      exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by omega)).mp this
    have hsq : ζ ^ 2 = 1 := by
      rw [hζr]
      have : (ζ.re) ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
      exact_mod_cast this
    have hdvd := hζ.dvd_of_pow_eq_one 2 hsq
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have htot : 0 < M.totient := Nat.totient_pos.mpr hM0
  have hrel0 : IntermediateField.relfinrank ℚ⟮c⟯ ℚ⟮ζ⟯ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at htower
    omega
  have hrel : IntermediateField.relfinrank ℚ⟮c⟯ ℚ⟮ζ⟯ = 2 := by omega
  rw [hrel] at htower
  omega

/-- `ζ_j = e^{iπ(2j+1)/2b}`. -/
noncomputable def zeta (b j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((4 * b : ℕ) : ℂ)) ^ (2 * j + 1)

lemma gcd_odd (b j : ℕ) : Nat.gcd (2 * j + 1) (4 * b) = Nat.gcd (2 * j + 1) b := by
  have h4 : Nat.Coprime 4 (2 * j + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr ⟨j, by ring⟩)
  rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel b h4, Nat.gcd_comm]

/-- `ζ_j` is a primitive root of unity of order `4b/δ`, `δ = gcd(2j + 1, b)`. -/
lemma zeta_primitive {b : ℕ} (hb : 0 < b) (j : ℕ) :
    IsPrimitiveRoot (zeta b j) (4 * b / Nat.gcd (2 * j + 1) b) := by
  set a := 2 * j + 1
  have h0 := Complex.isPrimitiveRoot_exp (4 * b) (by omega)
  rw [← gcd_odd]
  set δ := Nat.gcd a (4 * b) with hδ
  have hδ0 : δ ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have h1 := h0.pow_of_dvd hδ0 (Nat.gcd_dvd_right a (4 * b))
  have hcop : Nat.Coprime (a / δ) (4 * b / δ) := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hδ0)
  have h2 := h1.pow_of_coprime (a / δ) hcop
  rw [← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left a (4 * b))] at h2
  exact h2

lemma cC_eq_zeta {b : ℕ} (hb : 0 < b) (j : ℕ) : cC b j = (zeta b j + (zeta b j)⁻¹) / 2 := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have harg : ((2 * j + 1) * Real.pi / (2 * b) : ℝ) * Complex.I =
      ((2 * j + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((4 * b : ℕ) : ℂ)) := by
    push_cast
    field_simp
    ring
  have hz : zeta b j = Complex.exp (((2 * j + 1) * Real.pi / (2 * b) : ℝ) * Complex.I) := by
    rw [zeta, harg, Complex.exp_nat_mul]
  rw [cC, cR, Complex.ofReal_cos, Complex.cos, hz, ← Complex.exp_neg, neg_mul]

lemma cC_im (b j : ℕ) : (cC b j).im = 0 := Complex.ofReal_im _

/-- If each of `a`, `b` lies in the field generated by the other, they have minimal polynomials of equal degree. -/
lemma natDegree_minpoly_eq_of_mem {a b : ℂ} (hb : IsIntegral ℚ b) (hab : a ∈ ℚ⟮b⟯) (hba : b ∈ ℚ⟮a⟯) :
    (minpoly ℚ a).natDegree = (minpoly ℚ b).natDegree := by
  have heq : ℚ⟮a⟯ = ℚ⟮b⟯ :=
    le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hab) (IntermediateField.adjoin_simple_le_iff.mpr hba)
  have : FiniteDimensional ℚ ℚ⟮b⟯ := IntermediateField.adjoin.finiteDimensional hb
  have ha : IsIntegral ℚ a := (Algebra.IsIntegral.isIntegral (⟨a, hab⟩ : ℚ⟮b⟯)).map (IntermediateField.val ℚ⟮b⟯)
  rw [← IntermediateField.adjoin.finrank ha, ← IntermediateField.adjoin.finrank hb, heq]

/-- `Y = 16(1 + c)/(b²(1 - c))` and `c` generate the same field. -/
lemma Y_mem_and_mem {c : ℂ} (hc : c ≠ 1) (B : ℕ) (hB : B ≠ 0) :
    16 * (1 + c) / ((B : ℂ) ^ 2 * (1 - c)) ∈ ℚ⟮c⟯ ∧ c ∈ ℚ⟮16 * (1 + c) / ((B : ℂ) ^ 2 * (1 - c))⟯ := by
  set Y := 16 * (1 + c) / ((B : ℂ) ^ 2 * (1 - c)) with hY
  have h16 : (16 : ℂ) = algebraMap ℚ ℂ 16 := by simp
  have hB2 : (B : ℂ) ^ 2 = algebraMap ℚ ℂ ((B : ℚ) ^ 2) := by simp
  have hc1 : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  constructor
  · have hg := IntermediateField.mem_adjoin_simple_self ℚ c
    rw [hY, h16, hB2]
    exact div_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (add_mem (one_mem _) hg))
      (mul_mem (IntermediateField.algebraMap_mem _ _) (sub_mem (one_mem _) hg))
  · have hg := IntermediateField.mem_adjoin_simple_self ℚ Y
    have hc' : c = (Y * (B : ℂ) ^ 2 - 16) / (Y * (B : ℂ) ^ 2 + 16) := by
      have hden : Y * (B : ℂ) ^ 2 + 16 = 32 / (1 - c) := by rw [hY]; field_simp; ring
      have hden0 : Y * (B : ℂ) ^ 2 + 16 ≠ 0 := by rw [hden]; exact div_ne_zero (by norm_num) hc1
      rw [eq_div_iff hden0, hY]
      field_simp
      ring
    rw [hc', h16, hB2]
    exact div_mem (sub_mem (mul_mem hg (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _))
      (add_mem (mul_mem hg (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _))

/-- **Paper B, Theorem 3.3, degrees.** For `b = n + 1`, `j < b`, `δ = gcd(2j + 1, b)`:
`[ℚ(c_j) : ℚ] = [ℚ(Y_j) : ℚ] = φ(4b/δ)/2`. -/
theorem order_two_degree (n j : ℕ) (hj : j < n + 1) :
    (minpoly ℚ (cC (n + 1) j)).natDegree = (4 * (n + 1) / Nat.gcd (2 * j + 1) (n + 1)).totient / 2 ∧
    (minpoly ℚ (16 * (1 + cC (n + 1) j) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j)))).natDegree =
      (4 * (n + 1) / Nat.gcd (2 * j + 1) (n + 1)).totient / 2 := by
  have hb : 0 < n + 1 := by omega
  set δ := Nat.gcd (2 * j + 1) (n + 1)
  have hδ : δ ∣ n + 1 := Nat.gcd_dvd_right _ _
  have hδ0 : 0 < δ := Nat.gcd_pos_of_pos_right _ hb
  have hM : 3 ≤ 4 * (n + 1) / δ := by
    rw [Nat.mul_div_assoc 4 hδ]
    have := Nat.div_pos (Nat.le_of_dvd hb hδ) hδ0
    omega
  have hprim := zeta_primitive hb j
  have hreal : ((zeta (n + 1) j + (zeta (n + 1) j)⁻¹) / 2).im = 0 := by rw [← cC_eq_zeta hb]; exact cC_im _ _
  have hdeg := natDegree_minpoly_re hM hprim hreal
  rw [← cC_eq_zeta hb] at hdeg
  refine ⟨hdeg, ?_⟩
  have hc1 : cC (n + 1) j ≠ 1 := cC_ne_one hj
  have hci : IsIntegral ℚ (cC (n + 1) j) := by
    by_contra hni
    rw [minpoly.eq_zero hni, natDegree_zero] at hdeg
    have : 0 < (4 * (n + 1) / δ).totient := Nat.totient_pos.mpr (by omega)
    have : 2 ≤ (4 * (n + 1) / δ).totient := by
      have := Nat.totient_even (show 2 < 4 * (n + 1) / δ by omega)
      obtain ⟨r, hr⟩ := this
      omega
    omega
  obtain ⟨h1, h2⟩ := Y_mem_and_mem hc1 (n + 1) (by omega)
  rw [natDegree_minpoly_eq_of_mem hci h1 h2, hdeg]

/-- **The extremal solution** (`j = n`, `ℓ₁ = 2n + 1`): `[ℚ(Y_n) : ℚ] = φ(4n + 4)/2`. That this solution is the
extremal one (so that `Y_n = C²_{2,n,1}`) is `PaperB.order_two_extremal` with Paper A, Theorem 2.1. -/
theorem order_two_degree_extremal (n : ℕ) :
    (minpoly ℚ (16 * (1 + cC (n + 1) n) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) n)))).natDegree =
      (4 * n + 4).totient / 2 := by
  have h := (order_two_degree n n (by omega)).2
  have hg : Nat.gcd (2 * n + 1) (n + 1) = 1 := by
    have : 2 * n + 1 = (n + 1) * 2 - 1 := by omega
    rw [show 2 * n + 1 = n + (n + 1) by ring, Nat.gcd_add_self_left]
    simp
  rw [hg, Nat.div_one, show 4 * (n + 1) = 4 * n + 4 by ring] at h
  exact h

/-- **Paper B, Theorem 3.3, conjugacy within a class.** If `gcd(2j + 1, b) = gcd(2j' + 1, b)` then `c_j` and `c_j'`
have the same minimal polynomial over `ℚ`, and so do `Y_j` and `Y_j'`. -/
theorem order_two_conj (n j j' : ℕ) (hg : Nat.gcd (2 * j + 1) (n + 1) = Nat.gcd (2 * j' + 1) (n + 1)) :
    minpoly ℚ (cC (n + 1) j) = minpoly ℚ (cC (n + 1) j') ∧
    minpoly ℚ (16 * (1 + cC (n + 1) j) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j))) =
      minpoly ℚ (16 * (1 + cC (n + 1) j') / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j'))) := by
  have hb : 0 < n + 1 := by omega
  set M := 4 * (n + 1) / Nat.gcd (2 * j + 1) (n + 1) with hMdef
  have hM0 : 0 < M := by
    rw [hMdef, Nat.mul_div_assoc 4 (Nat.gcd_dvd_right _ _)]
    have := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right (2 * j + 1) (n + 1)))
      (Nat.gcd_pos_of_pos_right (2 * j + 1) hb)
    omega
  have hζ := zeta_primitive hb j
  have hζ' := zeta_primitive hb j'
  rw [← hg, ← hMdef] at hζ'
  rw [← hMdef] at hζ
  set ζ := zeta (n + 1) j
  set ζ' := zeta (n + 1) j'
  have hζi : IsIntegral ℚ ζ := (hζ.isIntegral hM0).tower_top
  have hmin : minpoly ℚ ζ = minpoly ℚ ζ' := by
    rw [← cyclotomic_eq_minpoly_rat hζ hM0, ← cyclotomic_eq_minpoly_rat hζ' hM0]
  have hroot : ζ' ∈ (minpoly ℚ ζ).aroots ℂ := by
    rw [mem_aroots, hmin]
    exact ⟨minpoly.ne_zero ((hζ'.isIntegral hM0).tower_top), minpoly.aeval ℚ ζ'⟩
  set σ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hζi).symm ⟨ζ', hroot⟩
  set g := IntermediateField.AdjoinSimple.gen ℚ ζ with hgdef
  have hσ : σ g = ζ' := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hζi ⟨ζ', hroot⟩
  -- `σ` preserves minimal polynomials
  have hy : ∀ y : ℚ⟮ζ⟯, minpoly ℚ (y : ℂ) = minpoly ℚ (σ y) := fun y => by
    rw [← IntermediateField.minpoly_eq, minpoly.algHom_eq σ σ.toRingHom.injective]
  set y : ℚ⟮ζ⟯ := (g + g⁻¹) / 2 with hydef
  have hy1 : (y : ℂ) = cC (n + 1) j := by
    rw [cC_eq_zeta hb]
    change (IntermediateField.val ℚ⟮ζ⟯) y = _
    rw [hydef, map_div₀, map_add, map_inv₀, map_ofNat, hgdef]
    rfl
  have hy2 : σ y = cC (n + 1) j' := by
    rw [cC_eq_zeta hb, hydef, map_div₀, map_add, map_inv₀, map_ofNat, hσ]
  refine ⟨by rw [← hy1, ← hy2, hy], ?_⟩
  set B : ℚ⟮ζ⟯ := ((n + 1 : ℕ) : ℚ⟮ζ⟯)
  set z : ℚ⟮ζ⟯ := 16 * (1 + y) / (B ^ 2 * (1 - y)) with hzdef
  have hz1 : (z : ℂ) = 16 * (1 + cC (n + 1) j) / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j)) := by
    change (IntermediateField.val ℚ⟮ζ⟯) z = _
    rw [hzdef, map_div₀, map_mul, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_natCast, ← hy1]
    rfl
  have hz2 : σ z = 16 * (1 + cC (n + 1) j') / (((n + 1 : ℕ) : ℂ) ^ 2 * (1 - cC (n + 1) j')) := by
    rw [hzdef, map_div₀, map_mul, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_natCast, hy2]
  rw [← hz1, ← hz2, hy]

end PaperB

#print axioms PaperB.natDegree_minpoly_re
#print axioms PaperB.order_two_degree
#print axioms PaperB.order_two_degree_extremal
#print axioms PaperB.order_two_conj
