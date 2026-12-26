import PaperA.Extremal5

/-!
# The finite problem has the shape of the limit problem (Lemma 5.2)
-/

open Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- `(X - r)²` divides a polynomial that vanishes at `r` together with its derivative. -/
lemma sq_dvd {N : ℝ[X]} (hN : N ≠ 0) {r : ℝ} (h0 : N.eval r = 0) (h1 : (derivative N).eval r = 0) :
    (X - C r) ^ 2 ∣ N :=
  (le_rootMultiplicity_iff hN).mp ((one_lt_rootMultiplicity_iff_isRoot hN).mpr ⟨h0, h1⟩)

lemma critPoly_coeff (b : ℝ) (P : ℝ[X]) (n : ℕ) : (critPoly b P).coeff n = (b + n) * P.coeff n := by
  cases n with
  | zero => simp [critPoly]
  | succ n => simp [critPoly, coeff_X_mul, coeff_derivative]; ring

/-- The division identity of the minimizer: `L² - t^k P² = (b P + t P')² (1 - t) W₀(t)`, `b = k/2`, with `deg W₀ = k - 1` and
leading coefficient `(k/2 + n)^{-2}`. -/
lemma finite_division {k : ℕ} (hk : 1 ≤ k) {n : ℕ} {P : ℝ[X]} {y : Fin n → ℝ} {t : Fin (n + 1) → ℝ}
    (h : MinData k n P y t) :
    ∃ W₀ : ℝ[X], C (polyConst ((k : ℝ) / 2) n ^ 2) - X ^ k * P ^ 2 = critPoly ((k : ℝ) / 2) P ^ 2 * ((1 - X) * W₀) ∧
      W₀.natDegree = k - 1 ∧ W₀.leadingCoeff = (((k : ℝ) / 2 + n) ^ 2)⁻¹ := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set b : ℝ := (k : ℝ) / 2 with hb
  have hb0 : 0 < b := by positivity
  set L := polyConst b n with hL
  set N : ℝ[X] := C (L ^ 2) - X ^ k * P ^ 2 with hN
  have hP0 : P ≠ 0 := by intro h0; have := h.min.one; rw [h0] at this; simp at this
  have hdXP : (X ^ k * P ^ 2).natDegree = k + 2 * n := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hP0), natDegree_X_pow, natDegree_pow, h.deg]
  have hdN : N.natDegree = k + 2 * n := by
    rw [hN, natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_C, hdXP]; omega), hdXP]
  have hN0 : N ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdN; omega
  have hNe : ∀ s, N.eval s = L ^ 2 - s ^ k * P.eval s ^ 2 := fun s => by simp [hN]
  have hsq : ∀ s : ℝ, 0 ≤ s → s ^ k = (s ^ b) ^ 2 := fun s hs => by
    rw [← Real.rpow_natCast (s ^ b), ← Real.rpow_mul hs, ← Real.rpow_natCast]; congr 1; rw [hb]; push_cast; ring
  have hNt : ∀ i, N.eval (t i) = 0 := fun i => by
    have h1 := h.height i
    rw [hNe, hsq _ (h.tpos' i).le, ← sq_abs (P.eval (t i)), ← mul_pow, h1, sub_self]
  have hdN' : derivative N = -(C 2 * X ^ (k - 1) * P * critPoly b P) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e : C b = C (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ[X]) := by
      rw [hb, ← C_eq_natCast, ← C_mul]; congr 1; push_cast; ring
    have e2 : (C (2 : ℝ) : ℝ[X]) * C (1 / 2) = 1 := by rw [← C_mul]; norm_num
    simp only [hN, critPoly, derivative_sub, derivative_C, derivative_mul, derivative_X, derivative_pow, e,
      Nat.add_sub_cancel, zero_sub]
    push_cast
    have e3 : (C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat C 2
    rw [e3] at e2 ⊢
    simp only [map_natCast, map_add, map_one]
    linear_combination (X ^ m * P ^ 2 * ((m : ℝ[X]) + 1)) * e2
  -- the critical polynomial as a product
  set Q := critPoly b P with hQ
  have hQ0 : Q ≠ 0 := critPoly_ne hb0 h.min.one
  have hinj : Function.Injective fun i : Fin n => t i.castSucc := fun i j hij =>
    Fin.castSucc_injective n (h.tmono.injective hij)
  have hQz : ∀ i : Fin n, Q.eval (t i.castSucc) = 0 := fun i => (h.crit _).mpr ⟨i, rfl⟩
  have hQd : Q.natDegree = n := (zeros_exact hQ0 (critPoly_deg h.min.deg) hinj hQz).1
  have hQp := SmoothProof.poly_eq_C_mul_prod_of_roots hQd hinj hQz
  have hQl : Q.leadingCoeff = (b + n) * P.leadingCoeff := by
    rw [leadingCoeff, hQd, hQ, critPoly_coeff, leadingCoeff, h.deg]
  have hdvd : Q ^ 2 ∣ N := by
    have h1 : (∏ i : Fin n, (X - C (t i.castSucc)) ^ 2) ∣ N := by
      refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun i _ => ?_
      · exact (isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h2 => hij (hinj h2)))).pow
      · refine sq_dvd hN0 (hNt _) ?_
        rw [hdN', eval_neg, eval_mul, hQz, mul_zero, neg_zero]
    rw [Finset.prod_pow] at h1
    have hu : IsUnit (C (Q.leadingCoeff ^ 2)) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hQ0)))
    have h2 : Q ^ 2 = C (Q.leadingCoeff ^ 2) * (∏ i : Fin n, (X - C (t i.castSucc))) ^ 2 := by
      conv_lhs => rw [hQp]
      rw [mul_pow, C_pow]
    rw [h2]
    exact hu.mul_left_dvd.mpr h1
  obtain ⟨V, hV⟩ := hdvd
  have hQ20 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ0
  have hV0 : V ≠ 0 := by rintro rfl; rw [mul_zero] at hV; exact hN0 hV
  have hQ1 : Q.eval 1 ≠ 0 := by
    intro h1
    obtain ⟨i, hi⟩ := (h.crit 1).mp h1
    have h2 : t i.castSucc < t (Fin.last n) := h.tmono (Fin.castSucc_lt_last i)
    rw [h.tlast, ← hi] at h2
    exact lt_irrefl _ h2
  have hV1 : V.eval 1 = 0 := by
    have h1 := hNt (Fin.last n)
    rw [h.tlast, hV, eval_mul, eval_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hQ1)
  obtain ⟨W₁, hW₁⟩ := dvd_iff_isRoot.mpr hV1
  have hW₁0 : W₁ ≠ 0 := by rintro rfl; rw [mul_zero] at hW₁; exact hV0 hW₁
  have hVdeg : V.natDegree = k := by
    have h1 := congrArg natDegree hV
    rw [hdN, natDegree_mul hQ20 hV0, natDegree_pow, hQd] at h1
    omega
  have hW₁deg : W₁.natDegree = k - 1 := by
    have h1 := congrArg natDegree hW₁
    rw [hVdeg, natDegree_mul (X_sub_C_ne_zero 1) hW₁0, natDegree_X_sub_C] at h1
    omega
  have hNl : N.leadingCoeff = -P.leadingCoeff ^ 2 := by
    rw [hN, leadingCoeff_sub_of_degree_lt' (by
      rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hP0)), hdXP]
      exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < k + 2 * n)))]
    simp [leadingCoeff_mul, leadingCoeff_pow]
  have hbn : (b + n) ≠ 0 := by positivity
  have hpl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  refine ⟨-W₁, ?_, by rw [natDegree_neg, hW₁deg], ?_⟩
  · rw [hV, hW₁, C_1]; ring
  · have h1 := congrArg leadingCoeff hV
    rw [hNl, hW₁, leadingCoeff_mul, leadingCoeff_pow, hQl, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at h1
    rw [leadingCoeff_neg]
    refine eq_inv_of_mul_eq_one_left ?_
    have h2 : P.leadingCoeff ^ 2 * (-W₁.leadingCoeff * (b + n) ^ 2) = P.leadingCoeff ^ 2 * 1 := by linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hpl) h2

/-- `Φ_ν(z) = z^k P(z²/N²)`, `N = 2n + k`. -/
noncomputable def phiPoly (k n : ℕ) (P : ℝ[X]) : ℝ[X] := X ^ k * P.comp (C (((2 * n + k : ℝ) ^ 2)⁻¹) * X ^ 2)

lemma phiPoly_eval (k n : ℕ) (P : ℝ[X]) (z : ℝ) :
    (phiPoly k n P).eval z = z ^ k * P.eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) := by
  simp [phiPoly, eval_comp]

/-- `Φ_ν'(z) = 2 z^{k-1} (b P + t P')(z²/N²)`, `b = k/2`. -/
lemma phiPoly_deriv {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (P : ℝ[X]) (z : ℝ) :
    (derivative (phiPoly k n P)).eval z =
      z ^ (k - 1) * (2 * (critPoly ((k : ℝ) / 2) P).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [critPoly_eval]
  simp only [phiPoly, derivative_mul, derivative_X_pow, derivative_comp, eval_add, eval_mul, eval_comp, eval_pow, eval_X,
    eval_C, derivative_C, zero_mul, zero_add, Nat.add_sub_cancel]
  push_cast
  ring

/-- **Lemma 5.2.** Let `N = 2n + k`, `ε = N^{-2}`, `ν = n + k/2`, `P` the extremal polynomial of `(k, n, 1)` and
`Φ(z) = z^k P(z²/N²)`, `E = ν^k C_{k,n,1}`. Then `Φ` is a polynomial and there is a real monic polynomial `W` of degree `k - 1`
with `z^{2k-2}(E² - Φ(z)²) = Φ'(z)² (1 - ε z²) W(z²)` and `E = k √W(0)`. `E` is the common height of the peaks: `|Φ| ≤ E` on
`[0, N]`, and there are `n + 1` points `0 < z_0 < ... < z_n = N` with `Φ(z_i) = (-1)^i E`. (The paper has `n ≥ 1`; the statement holds for `n = 0` as well. `C_{k,n,1}` is `finiteConst k n .class1`,
identified with the smoothing constant in `finiteConst_eq_smoothing`.) -/
theorem finite_shape {k : ℕ} (hk : 1 ≤ k) {n : ℕ} {P : ℝ[X]} (hP : IsPolyMin ((k : ℝ) / 2) n P) :
    ∃ W : ℝ[X], W.Monic ∧ W.natDegree = k - 1 ∧
      (∀ z : ℝ, z ^ (2 * k - 2) * ((((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) ^ 2 - (phiPoly k n P).eval z ^ 2) =
        (derivative (phiPoly k n P)).eval z ^ 2 * (1 - ((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) * W.eval (z ^ 2)) ∧
      (∀ z : ℝ, (((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) ^ 2 - (phiPoly k n P).eval z ^ 2 =
        (2 * (critPoly ((k : ℝ) / 2) P).eval (((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2)) ^ 2 *
          (1 - ((2 * n + k : ℝ) ^ 2)⁻¹ * z ^ 2) * W.eval (z ^ 2)) ∧
      ((n : ℝ) + k / 2) ^ k * finiteConst k n .class1 = k * Real.sqrt (W.eval 0) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) (2 * n + k), |(phiPoly k n P).eval z| ≤ ((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) ∧
      ∃ z : Fin (n + 1) → ℝ, StrictMono z ∧ 0 < z 0 ∧ z (Fin.last n) = 2 * n + k ∧
        ∀ i : Fin (n + 1), (phiPoly k n P).eval (z i) = (-1) ^ (i : ℕ) * (((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨y, t, hd⟩ := exists_minData hk0 n hP
  obtain ⟨W₀, hW, hWd, hWl⟩ := finite_division hk hd
  set L := polyConst ((k : ℝ) / 2) n with hL
  have hLp : 0 < L := hd.Lpos hk0
  set N : ℝ := 2 * n + k with hN
  have hN0 : 0 < N := by positivity
  have hE : ((n : ℝ) + k / 2) ^ k * finiteConst k n .class1 = N ^ k * L := by
    rw [finiteConst_class1 hk0, Real.rpow_natCast, ← mul_assoc, ← mul_pow]; congr 2; rw [hN]; ring
  rw [hE]
  let W : ℝ[X] := C (N ^ (2 * k) / 4) * W₀.comp (C ((N ^ 2)⁻¹) * X)
  have hWe : ∀ s, W.eval s = N ^ (2 * k) / 4 * W₀.eval ((N ^ 2)⁻¹ * s) := fun s => by simp [W, eval_comp]
  have hlin : (C ((N ^ 2)⁻¹) * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X _ (by positivity)
  have hcomp : (W₀.comp (C ((N ^ 2)⁻¹) * X)).natDegree = k - 1 := by rw [natDegree_comp, hlin, mul_one, hWd]
  have hc0 : N ^ (2 * k) / 4 ≠ 0 := by positivity
  have hWdeg : W.natDegree = k - 1 := by rw [natDegree_C_mul hc0, hcomp]
  have hmon : W.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hlin]; exact one_ne_zero), hWd, hWl]
    have : (C ((N ^ 2)⁻¹) * X : ℝ[X]).leadingCoeff = (N ^ 2)⁻¹ := by simp
    rw [this]
    have h1 : (k : ℝ) / 2 + n = N / 2 := by rw [hN]; ring
    have h2 : N ^ (2 * k) = (N ^ 2) ^ (k - 1) * N ^ 2 := by rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [h1, h2, inv_pow]
    field_simp
    norm_num
  have hident : ∀ z : ℝ, (N ^ k * L) ^ 2 - (phiPoly k n P).eval z ^ 2 =
      (2 * (critPoly ((k : ℝ) / 2) P).eval ((N ^ 2)⁻¹ * z ^ 2)) ^ 2 * (1 - (N ^ 2)⁻¹ * z ^ 2) * W.eval (z ^ 2) := by
    intro z
    have h1 := congrArg (eval ((N ^ 2)⁻¹ * z ^ 2)) hW
    simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X, eval_one] at h1
    have h2 : z ^ (2 * k) = N ^ (2 * k) * ((N ^ 2)⁻¹ * z ^ 2) ^ k := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul]; field_simp
    rw [phiPoly_eval, hWe, ← hN, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, h2]
    linear_combination N ^ (2 * k) * h1
  refine ⟨W, hmon, hWdeg, fun z => ?_, hident, ?_, fun z hz => ?_, fun i => N * Real.sqrt (t i), fun i j hij => ?_, ?_, ?_,
    fun i => ?_⟩
  · rw [hident, phiPoly_deriv hk, ← hN]
    have : z ^ (2 * k - 2) = (z ^ (k - 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
    rw [this]; ring
  · have h1 := hident 0
    rw [phiPoly_eval, critPoly_eval] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, mul_one, zero_mul, add_zero,
      hP.one, show k ≠ 0 by omega] at h1
    have h2 : (N ^ k * L) ^ 2 = (k : ℝ) ^ 2 * W.eval 0 := by rw [h1]; ring
    have h3 : 0 < W.eval 0 := by
      have : 0 < (k : ℝ) ^ 2 * W.eval 0 := by rw [← h2]; positivity
      exact (mul_pos_iff_of_pos_left (by positivity)).mp this
    rw [← Real.sqrt_sq (by positivity : 0 ≤ N ^ k * L), h2, Real.sqrt_mul (by positivity), Real.sqrt_sq hk0.le]
  · set s : ℝ := (N ^ 2)⁻¹ * z ^ 2 with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by
      rw [hs, inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_left₀ hz.1 hz.2 2
    have h1 := hP.le s ⟨hs0, hs1⟩
    have h2 : s ^ ((k : ℝ) / 2) = (z / N) ^ k := by
      have : s = (z / N) ^ 2 := by rw [hs, div_pow]; ring
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hz.1 hN0.le), ← Real.rpow_natCast]
      congr 1; push_cast; ring
    rw [phiPoly_eval, ← hN, ← hs, abs_mul, abs_of_nonneg (pow_nonneg hz.1 k)]
    calc z ^ k * |P.eval s| = N ^ k * ((z / N) ^ k * |P.eval s|) := by rw [div_pow]; field_simp
      _ ≤ N ^ k * L := by rw [← h2]; gcongr
  · exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (hd.tpos' i).le (hd.tmono hij)) hN0
  · exact mul_pos hN0 (Real.sqrt_pos.mpr hd.tpos)
  · simp only [hd.tlast, Real.sqrt_one, mul_one]
  · have ht := hd.tpos' i
    have h1 : (N ^ 2)⁻¹ * (N * Real.sqrt (t i)) ^ 2 = t i := by
      rw [mul_pow, Real.sq_sqrt ht.le]; field_simp
    have h2 : Real.sqrt (t i) ^ k = t i ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
    have h3 : ((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ)) = 1 := by rw [← mul_pow]; norm_num
    have h4 := hd.height' i
    rw [← hL] at h4
    rw [phiPoly_eval, ← hN, h1, mul_pow, h2, ← h4]
    linear_combination (-(N ^ k * t i ^ ((k : ℝ) / 2) * P.eval (t i))) * h3

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.finite_shape
