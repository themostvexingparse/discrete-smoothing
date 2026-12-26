import PaperB.OneZeroH4

/-!
# Paper B, Theorem 5.1(3): the irreducibility for the orbit of size `a + 2`

For odd `a` the polynomial `2 z^{a+2} - (a+2) z^2 - a` is irreducible over `ℚ`. The proof is that of `OneZeroH4.lean`; with the bound
`|z| < 17/10` for the roots it covers all odd `a ≥ 1`.
-/

open Polynomial Finset

namespace PaperB

/-- `2 z^{a+2} - (a+2) z^2 - a`. -/
noncomputable def gm (a : ℕ) : ℤ[X] := C 2 * X ^ (a + 2) - C ((a : ℤ) + 2) * X ^ 2 - C (a : ℤ)

lemma gm_coeff (a i : ℕ) : (gm a).coeff i = (if i = a + 2 then 2 else 0) - (if i = 2 then (a : ℤ) + 2 else 0) - if i = 0 then (a : ℤ) else 0 := by
  unfold gm
  rw [coeff_sub, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C]

lemma gm_natDegree {a : ℕ} (ha : 1 ≤ a) : (gm a).natDegree = a + 2 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · rw [gm_coeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · rw [gm_coeff, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num

lemma gm_root {K : Type*} [Field K] {a : ℕ} {z : K} (hz : aeval z (gm a) = 0) : 2 * z ^ (a + 2) = (a + 2) * z ^ 2 + a := by
  unfold gm at hz
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_natCast] at hz
  linear_combination hz

lemma pow_bound' {a : ℕ} (ha : 1 ≤ a) : 2 + 27 / 20 * (a : ℝ) < 2 * (17 / 10) ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    rw [pow_succ]; push_cast; nlinarith

section
variable {a : ℕ} (ha : 1 ≤ a) {z : ℂ} (hz : aeval z (gm a) = 0)
include ha hz

lemma gm_root_lt : ‖z‖ < 17 / 10 := by
  by_contra hcon
  push Not at hcon
  have h := congrArg norm (gm_root hz)
  have h1 : ‖((a : ℂ) + 2) * z ^ 2 + a‖ ≤ (a + 2) * ‖z‖ ^ 2 + a := by
    refine (norm_add_le _ _).trans ?_
    have : ‖(a : ℂ) + 2‖ = a + 2 := by
      have : (a : ℂ) + 2 = ((a + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    rw [norm_mul, norm_pow, this, Complex.norm_natCast]
  rw [← h, norm_mul, norm_pow, pow_add] at h1
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2] at h1
  have h3 : (17 / 10 : ℝ) ^ a ≤ ‖z‖ ^ a := pow_le_pow_left₀ (by norm_num) hcon a
  have h4 : (289 / 100 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
  have h5 := pow_bound' ha
  have h6 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h7 : (2 + 27 / 20 * (a : ℝ)) * ‖z‖ ^ 2 < 2 * (‖z‖ ^ a * ‖z‖ ^ 2) := by
    have := mul_lt_mul_of_pos_right (h5.trans_le (by linarith : 2 * (17 / 10 : ℝ) ^ a ≤ 2 * ‖z‖ ^ a)) (by linarith : (0 : ℝ) < ‖z‖ ^ 2); linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 h6]

lemma gm_norm_ne (hodd : Odd a) : ‖z‖ ≠ 1 := by
  intro h1
  have h := gm_root hz
  have ht1 : Complex.normSq (z ^ 2) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_pow, h1]; norm_num
  have h2 : Complex.normSq (((a : ℂ) + 2) * z ^ 2 + a) = 4 := by
    rw [← h, Complex.normSq_eq_norm_sq, norm_mul, norm_pow, h1]; norm_num
  have ht' : z ^ 2 = -1 := by
    generalize z ^ 2 = t at ht1 h2
    have hre : t.re = -1 := by
      rw [Complex.normSq_apply] at h2 ht1
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.re_ofNat, Complex.add_im, Complex.natCast_im,
        Complex.im_ofNat, Complex.mul_im] at h2
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
      have h3 : 2 * (a : ℝ) * (a + 2) * (1 + t.re) = 0 := by linear_combination h2 - ((a : ℝ) + 2) ^ 2 * ht1
      have h4 := (mul_eq_zero.mp h3).resolve_left (by positivity)
      linarith
    have him : t.im = 0 := by
      rw [Complex.normSq_apply, hre] at ht1
      have : t.im * t.im = 0 := by linarith
      exact mul_self_eq_zero.mp this
    exact Complex.ext (by rw [hre]; simp) (by rw [him]; simp)
  rw [pow_add, ht'] at h
  have h5 : z ^ a = 1 := by linear_combination (-1 / 2 : ℂ) * h
  have h6 : z ^ 2 = 1 := by
    obtain ⟨j, hj⟩ := hodd
    rw [hj, pow_add, pow_mul, ht', pow_one] at h5
    rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] at h5
    · have : z = 1 := by linear_combination h5
      rw [this]; ring
    · have : z = -1 := by linear_combination -h5
      rw [this]; ring
  rw [h6] at ht'; norm_num at ht'

end

lemma gm_real_unique {a : ℕ} (ha : 1 ≤ a) (hodd : Odd a) {r s : ℝ} (hr : aeval r (gm a) = 0) (hs : aeval s (gm a) = 0) : r = s := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hpos : ∀ {u : ℝ}, aeval u (gm a) = 0 → 0 < u := fun {u} hu => by
    by_contra h; push Not at h
    have h1 := gm_root hu
    have h2 : u ^ (a + 2) ≤ 0 := Odd.pow_nonpos (by rcases hodd with ⟨j, rfl⟩; exact ⟨j + 1, by ring⟩) h
    nlinarith [sq_nonneg u, mul_nonneg ha0.le (sq_nonneg u)]
  have key : ∀ {u v : ℝ}, aeval u (gm a) = 0 → aeval v (gm a) = 0 → ¬ u < v := fun {u v} hu hv huv => by
    have hu0 := hpos hu
    have hv0 := hpos hv
    have h1 : u ^ a < v ^ a := pow_lt_pow_left₀ huv hu0.le (by omega)
    have h2 : u ^ 2 < v ^ 2 := pow_lt_pow_left₀ huv hu0.le two_ne_zero
    have h4 := gm_root hu
    have h5 := gm_root hv
    rw [pow_add] at h4 h5
    -- `(2 u^a - (a+2)) u² = a = (2 v^a - (a+2)) v²`
    have e1 : (2 * u ^ a - (a + 2)) * u ^ 2 = a := by linear_combination h4
    have e2 : (2 * v ^ a - (a + 2)) * v ^ 2 = a := by linear_combination h5
    have h6 : 0 < 2 * u ^ a - (a + 2) := pos_of_mul_pos_left (by rw [e1]; exact ha0) (sq_nonneg u)
    have h7 : (2 * u ^ a - (a + 2)) * u ^ 2 < (2 * v ^ a - (a + 2)) * v ^ 2 :=
      mul_lt_mul'' (by linarith) h2 h6.le (sq_nonneg u)
    rw [e1, e2] at h7; exact lt_irrefl _ h7
  exact le_antisymm (not_lt.mp (key hs hr)) (not_lt.mp (key hr hs))

/-- No quadratic factor `z² + u z + w` with odd `w`, if all complex roots have modulus less than `17/10` and different from `1`, and there is
at most one real root. -/
lemma no_quadratic' {P : ℤ[X]} (hlt : ∀ z : ℂ, aeval z P = 0 → ‖z‖ < 17 / 10) (hne : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ≠ 1)
    (hreal : ∀ r s : ℝ, aeval r P = 0 → aeval s P = 0 → r = s) {u w : ℤ} (hw : Odd w)
    (h : ∀ z : ℂ, z ^ 2 + u * z + w = 0 → aeval z P = 0) : False := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 + u * z + w = 0 := by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (((u : ℂ)) ^ 2 - 4 * w) two_pos
    exact ⟨(-u + d) / 2, by linear_combination (1 / 4 : ℂ) * hd⟩
  have hz' : (-u - z) ^ 2 + u * (-u - z) + w = 0 := by linear_combination hz
  have hprod : z * (-u - z) = w := by linear_combination -hz
  have r1 := h z hz
  have r2 := h _ hz'
  have hw1 : ‖(w : ℂ)‖ < 3 := by
    rw [← hprod, norm_mul]
    have h1 := hlt _ r1
    have h2 := hlt _ r2
    nlinarith [norm_nonneg z, norm_nonneg (-(u : ℂ) - z)]
  have hw2 : |w| = 1 := by
    rw [Complex.norm_intCast] at hw1
    have h1 : |w| < 3 := by exact_mod_cast hw1
    have h2 : Odd |w| := by rcases abs_choice w with h | h <;> rw [h]; exacts [hw, hw.neg]
    have := abs_nonneg w
    obtain ⟨j, hj⟩ := h2
    omega
  have hn : ‖z‖ * ‖-(u : ℂ) - z‖ = 1 := by
    rw [← norm_mul, hprod, Complex.norm_intCast]; exact_mod_cast hw2
  by_cases him : z.im = 0
  · have e1 : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have e2 : -(u : ℂ) - z = ((-(u : ℝ) - z.re : ℝ) : ℂ) := by rw [e1]; push_cast; simp
    have h1 : aeval z.re P = 0 := by rw [e1, aeval_real] at r1; exact_mod_cast r1
    have h2 : aeval (-(u : ℝ) - z.re) P = 0 := by rw [e2, aeval_real] at r2; exact_mod_cast r2
    have h3 := hreal _ _ h1 h2
    rw [e2, ← h3, ← e1] at hn
    exact hne z r1 (by nlinarith [norm_nonneg z])
  · have hc : (starRingEnd ℂ z) ^ 2 + u * starRingEnd ℂ z + w = 0 := by
      have := congrArg (starRingEnd ℂ) hz
      simpa using this
    have hne' : starRingEnd ℂ z - z ≠ 0 := fun h0 => him (Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h0))
    have h1 : starRingEnd ℂ z = -u - z := by
      have h2 : (starRingEnd ℂ z - z) * (starRingEnd ℂ z + z + u) = 0 := by linear_combination hc - hz
      have := (mul_eq_zero.mp h2).resolve_left hne'
      linear_combination this
    rw [← h1, Complex.norm_conj] at hn
    exact hne z r1 (by nlinarith [norm_nonneg z])

/-- The factor that does not contain the edge is a unit. -/
lemma gm_small_factor {a : ℕ} (ha : 1 ≤ a) (hodd : Odd a) {g h : ℤ[X]} (hgh : gm a = g * h) {c c' b' : ℕ}
    (hc : g.coeff c ≠ 0) (hb' : h.coeff b' ≠ 0) (hsum : c + c' ≤ 2) (hedge : (a : ℤ) ≤ (b' : ℤ) - c')
    (hv : padicValInt 2 ((g * h).coeff (c + c')) = padicValInt 2 (g.coeff c) + padicValInt 2 (h.coeff c'))
    (hom : Dumas.om 2 a 1 (g * h) (c + c') = Dumas.om 2 a 1 (g * h) 2) : IsUnit g := by
  have hf0 : gm a ≠ 0 := fun h0 => by have := gm_natDegree ha; rw [h0, natDegree_zero] at this; omega
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hf0 hgh
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hf0 hgh
  have hdeg : g.natDegree + h.natDegree = a + 2 := by rw [← natDegree_mul hg0 hh0, ← hgh, gm_natDegree ha]
  have h1 : c ≤ g.natDegree := le_natDegree_of_ne_zero hc
  have h2 : b' ≤ h.natDegree := le_natDegree_of_ne_zero hb'
  have hv2 : padicValInt 2 ((gm a).coeff 2) = 0 := by
    rw [gm_coeff, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
    refine padicValInt.eq_zero_of_not_dvd fun hd => ?_
    obtain ⟨j, rfl⟩ := hodd
    push_cast at hd; omega
  have hc2 : c + c' = 2 := by
    unfold Dumas.om at hom
    rw [← hgh, hv2] at hom
    have hk0 : (0 : ℤ) ≤ (a : ℤ) * (padicValInt 2 ((gm a).coeff (c + c')) : ℤ) := by positivity
    push_cast at hom; omega
  have hga : c = g.natDegree := by omega
  rw [hc2, ← hgh, hv2] at hv
  have hvg : padicValInt 2 g.leadingCoeff = 0 := by unfold leadingCoeff; rw [← hga]; omega
  have hlead : g.leadingCoeff * h.leadingCoeff = 2 := by
    rw [← leadingCoeff_mul, ← hgh, leadingCoeff, gm_natDegree ha, gm_coeff, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have hlodd : ¬ (2 : ℤ) ∣ g.leadingCoeff := fun hd => by
    have h3 := ((padicValInt_dvd_iff (p := 2) 1 g.leadingCoeff).mp (by simpa using hd)).resolve_left (leadingCoeff_ne_zero.mpr hg0)
    omega
  have hl1 : g.leadingCoeff = 1 ∨ g.leadingCoeff = -1 := by
    have h4 : IsCoprime g.leadingCoeff (2 : ℤ) := ((Int.prime_two.coprime_iff_not_dvd).mpr hlodd).symm
    exact Int.isUnit_iff.mp (h4.isUnit_of_dvd' dvd_rfl ⟨_, hlead.symm⟩)
  have hc0 : Odd (g.coeff 0) := by
    have h3 : g.coeff 0 * h.coeff 0 = -(a : ℤ) := by
      rw [← mul_coeff_zero, ← hgh, gm_coeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; ring
    have h4 : Odd (g.coeff 0 * h.coeff 0) := by rw [h3]; exact (by exact_mod_cast hodd : Odd (a : ℤ)).neg
    exact (Int.odd_mul.mp h4).1
  have hroot : ∀ z : ℂ, aeval z g = 0 → aeval z (gm a) = 0 := fun z hz => by rw [hgh, map_mul, hz, zero_mul]
  have hno := fun {u w : ℤ} (hw : Odd w) => no_quadratic' (P := gm a) (fun z hz => gm_root_lt ha hz) (fun z hz => gm_norm_ne ha hz hodd)
    (fun r s hr hs => gm_real_unique ha hodd hr hs) (u := u) hw
  have hd2 : g.natDegree ≤ 2 := by omega
  have heval : ∀ z : ℂ, aeval z g = g.coeff 0 + g.coeff 1 * z + g.coeff 2 * z ^ 2 := fun z => by
    rw [aeval_eq_sum_range' (n := 3) (by omega)]
    simp [sum_range_succ]
  have hcl : g.coeff g.natDegree = 1 ∨ g.coeff g.natDegree = -1 := hl1
  rcases (by omega : g.natDegree = 0 ∨ g.natDegree = 1 ∨ g.natDegree = 2) with h3 | h3 | h3
  · rw [eq_C_of_natDegree_eq_zero h3, isUnit_C, Int.isUnit_iff]; rw [h3] at hcl; exact hcl
  · exfalso
    rw [h3] at hcl
    have h4 : g.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hsg : g.coeff 1 * g.coeff 1 = 1 := by rcases hcl with h | h <;> rw [h] <;> norm_num
    refine hno (u := 2 * (g.coeff 1 * g.coeff 0)) (w := g.coeff 0 * g.coeff 0) (hc0.mul hc0) fun z hz => hroot z ?_
    rw [heval, h4]
    have hsg' : ((g.coeff 1 : ℂ)) * g.coeff 1 = 1 := by exact_mod_cast hsg
    have h5 : ((g.coeff 0 : ℂ) + g.coeff 1 * z) ^ 2 = 0 := by push_cast at hz; linear_combination hz + z ^ 2 * hsg'
    have h6 := pow_eq_zero_iff two_ne_zero |>.mp h5
    push_cast; linear_combination h6
  · exfalso
    rw [h3] at hcl
    have hsg : g.coeff 2 * g.coeff 2 = 1 := by rcases hcl with h | h <;> rw [h] <;> norm_num
    have hsg' : ((g.coeff 2 : ℂ)) * g.coeff 2 = 1 := by exact_mod_cast hsg
    have hodd2 : Odd (g.coeff 2 * g.coeff 0) := by
      refine Odd.mul ?_ hc0
      rcases hcl with h | h <;> rw [h] <;> decide
    refine hno (u := g.coeff 2 * g.coeff 1) (w := g.coeff 2 * g.coeff 0) hodd2 fun z hz => hroot z ?_
    rw [heval]
    push_cast at hz
    linear_combination (g.coeff 2 : ℂ) * hz - (g.coeff 0 + g.coeff 1 * z) * hsg'

theorem gm_irreducible_int {a : ℕ} (ha : 1 ≤ a) (hodd : Odd a) : Irreducible (gm a) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf0 : gm a ≠ 0 := fun h0 => by have := gm_natDegree ha; rw [h0, natDegree_zero] at this; omega
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    rw [gm_natDegree ha] at this; omega
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hf0 hgh
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hf0 hgh
  have hcop : IsCoprime (a : ℤ) 1 := isCoprime_one_right
  have hk0 : (0 : ℤ) < a := by exact_mod_cast ha
  have c2 : (gm a).coeff 2 = -((a : ℤ) + 2) := by rw [gm_coeff, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]; ring
  have ct : (gm a).coeff (a + 2) = 2 := by rw [gm_coeff, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have v2 : padicValInt 2 ((gm a).coeff 2) = 0 := padicValInt.eq_zero_of_not_dvd fun hd => by
    rw [c2] at hd; obtain ⟨j, rfl⟩ := hodd; push_cast at hd; omega
  have vt : padicValInt 2 ((gm a).coeff (a + 2)) = 1 := by
    rw [ct]; exact padicValInt.self (p := 2) (by norm_num)
  have o2 : Dumas.om 2 a 1 (gm a) 2 = -2 := by unfold Dumas.om; rw [v2]; push_cast; ring
  have ot : Dumas.om 2 a 1 (gm a) (a + 2) = -2 := by unfold Dumas.om; rw [vt]; push_cast; ring
  have hmin : ∀ j, (gm a).coeff j ≠ 0 → Dumas.om 2 a 1 (gm a) 2 ≤ Dumas.om 2 a 1 (gm a) j := fun j hj => by
    have hj' : j = 0 ∨ j = 2 ∨ j = a + 2 := by
      by_contra hcon
      push Not at hcon
      exact hj (by rw [gm_coeff, ite_eq_right hcon.2.2, ite_eq_right hcon.2.1, ite_eq_right hcon.1]; ring)
    rcases hj' with rfl | rfl | rfl
    · rw [o2]; unfold Dumas.om
      have : (0 : ℤ) ≤ (a : ℤ) * (padicValInt 2 ((gm a).coeff 0) : ℤ) := by positivity
      push_cast; omega
    · exact le_rfl
    · rw [o2, ot]
  rw [hgh] at o2 ot hmin
  obtain ⟨c, b, c', b', hc, hb, hc', hb', h1, h2, h3, h4, h5, h6, h7, h8⟩ := Dumas.dumas (p := 2) (L := a) (δ := 1) hk0 hcop hg0 hh0
    (i₀ := 2) (i₁ := a + 2) (by rw [← hgh, c2]; omega) (by rw [← hgh, ct]; norm_num) (by rw [o2, ot]) hmin
  by_cases hcase : (a : ℤ) ≤ (b' : ℤ) - c'
  · left; exact gm_small_factor ha hodd hgh hc.1 hb'.1 h1 hcase h7 h8
  · right
    have h9 : (b' : ℤ) - c' = 0 := by
      by_contra hne
      exact hcase (Int.le_of_dvd (by omega) h4)
    have h10 : (a : ℤ) ≤ (b : ℤ) - c := Int.le_of_dvd (by omega) h3
    refine gm_small_factor ha hodd (hgh.trans (mul_comm g h)) hc'.1 hb.1 (by omega) h10 ?_ ?_
    · rw [mul_comm h g, add_comm c' c, h7, add_comm]
    · rw [mul_comm h g, add_comm c' c, h8]

/-- `2 z^{a+2} - (a+2) z^2 - a` is irreducible over `ℚ` for odd `a`. -/
theorem gm_irreducible {a : ℕ} (ha : 1 ≤ a) (hodd : Odd a) : Irreducible ((gm a).map (Int.castRingHom ℚ)) := by
  have h := gm_irreducible_int ha hodd
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (h.isPrimitive (by rw [gm_natDegree ha]; omega))).mp h

end PaperB

#print axioms PaperB.gm_irreducible
