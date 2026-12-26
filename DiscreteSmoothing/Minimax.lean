import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import DiscreteSmoothing.Interpolation

/-!
# Minimax Existence, Alternation, and Rolle Peak Structure

Lemmas L1.3–L1.6:
1. `derivative_Fpoly` & `Dpoly_natDegree_leadingCoeff` (L1.5):
   `F' = W * D` and `deg D = m + e`, `leadingCoeff D = k + h * m + 2 * e`.
2. `exists_minimax_monic` (L1.3):
   Existence of a global minimizer `Q_*` of `sup_{t ∈ [0,1]} F_Q(t)` among monic degree-`m` polynomials.
3. `minimax_has_roots_and_alternating_contacts` (L1.4):
   Any minimizer `Q_*` has `m + 1` alternating contact points in `(0, 1]` and hence
   `m` strictly increasing roots `0 < y_0 < ... < y_{m-1} < 1`.
4. `rolle_peak_structure` (L1.6):
   For any monic `Q = ∏ (X - C (y i))` with `0 < y_0 < ... < y_{m-1} < 1`:
   - `D_Q` has `d = m + e` strictly increasing roots `p_0 < ... < p_{d-1}` interlacing `0, y_0, ..., y_{m-1}` (and `1` when `e = 1`),
     so `D_Q = C N * ∏ (X - C (p j))`;
   - On each gap, `F_Q` attains its unique maximum at `p_j` (and at `1` on `[y_{m-1}, 1]` when `e = 0`);
   - For the minimizer `Q_*`, all `m + 1` peaks attain the same value `L_* = supF Q_* > 0`.
-/

open scoped BigOperators
open Polynomial Real Set

namespace SmoothProof

/-! ## 1. Definitions & Derivative Factorization (Lemma L1.5) -/

/-- `F_Q(t) = t^k (t - 1)^{2e} Q(t)^h`. -/
noncomputable def Fpoly (k e h : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  X ^ k * (X - 1) ^ (2 * e) * Q ^ h

/-- `W_Q(t) = t^{k-1} (t - 1)^e Q(t)^{h-1}`. -/
noncomputable def Wpoly (k e h : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  X ^ (k - 1) * (X - 1) ^ e * Q ^ (h - 1)

/-- `D_Q(t) = k Q + h t Q'` if `e = 0`, and `((k+2)t - k) Q + h t(t-1) Q'` if `e = 1`. -/
noncomputable def Dpoly (k e h : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  if e = 0 then
    C (k : ℝ) * Q + C (h : ℝ) * X * derivative Q
  else
    (C ((k + 2 : ℕ) : ℝ) * X - C (k : ℝ)) * Q +
      C (h : ℝ) * X * (X - 1) * derivative Q

/-- Polynomial evaluation on `ℝ` is continuous. -/
lemma poly_continuous (P : ℝ[X]) : Continuous (fun t : ℝ => P.eval t) :=
  continuous_iff_continuousAt.mpr fun t => (P.hasDerivAt t).continuousAt

/-- **Lemma L1.5a:** `derivative (Fpoly k e h Q) = Wpoly k e h Q * Dpoly k e h Q`. -/
theorem derivative_Fpoly {k e h : ℕ} (hk : 1 ≤ k) (he : e = 0 ∨ e = 1) (hh : 1 ≤ h) (Q : ℝ[X]) :
    derivative (Fpoly k e h Q) = Wpoly k e h Q * Dpoly k e h Q := by
  have hk1 : k = (k - 1) + 1 := by omega
  have hh1 : h = (h - 1) + 1 := by omega
  rcases he with rfl | rfl
  · unfold Fpoly Wpoly Dpoly
    simp only [mul_zero, pow_zero, mul_one, ite_true]
    rw [derivative_mul, derivative_pow, derivative_pow, derivative_X, mul_one]
    have hXpow : (X : ℝ[X]) ^ k = X ^ (k - 1) * X := by conv_lhs => rw [hk1, pow_succ]
    have hQpow : Q ^ h = Q ^ (h - 1) * Q := by conv_lhs => rw [hh1, pow_succ]
    rw [hXpow, hQpow]
    ring
  · unfold Fpoly Wpoly Dpoly
    simp only [mul_one, pow_one, one_ne_zero, ite_false]
    rw [derivative_mul, derivative_mul, derivative_pow, derivative_pow, derivative_pow,
        derivative_X, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one, mul_one]
    have hXpow : (X : ℝ[X]) ^ k = X ^ (k - 1) * X := by conv_lhs => rw [hk1, pow_succ]
    have hQpow : Q ^ h = Q ^ (h - 1) * Q := by conv_lhs => rw [hh1, pow_succ]
    have hck2 : (C ((k + 2 : ℕ) : ℝ) : ℝ[X]) = C (k : ℝ) + 2 := by
      rw [Nat.cast_add, Nat.cast_ofNat, map_add, map_ofNat]
    have hC2 : (C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat C 2
    have hsq : (X - 1 : ℝ[X]) ^ 2 = (X - 1) * (X - 1) := sq (X - 1)
    have h21 : (X - 1 : ℝ[X]) ^ (2 - 1) = X - 1 := pow_one _
    rw [hXpow, hQpow, hsq, h21, hck2]
    push_cast
    rw [hC2]
    ring

/-- **Lemma L1.5b:** Degree `m + e` and leading coefficient `k + h * m + 2 * e` of `Dpoly`. -/
theorem Dpoly_natDegree_leadingCoeff {k e h m : ℕ} (hk : 1 ≤ k) (he : e = 0 ∨ e = 1)
    {Q : ℝ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = m) :
    (Dpoly k e h Q).natDegree = m + e ∧
    (Dpoly k e h Q).leadingCoeff = ((k + h * m + 2 * e : ℕ) : ℝ) := by
  have hQm : Q.coeff m = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
  have hQgt : ∀ i, m < i → Q.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hXQ'_coeff : ∀ i : ℕ, (X * derivative Q).coeff i = (i : ℝ) * Q.coeff i := by
    intro i
    cases i with
    | zero => simp
    | succ r => simp [coeff_X_mul, coeff_derivative]; ring
  rcases he with rfl | rfl
  · have hcoeff : ∀ i : ℕ, (Dpoly k 0 h Q).coeff i = ((k + h * i : ℕ) : ℝ) * Q.coeff i := by
      intro i
      unfold Dpoly
      simp only [ite_true, coeff_add, mul_assoc, coeff_C_mul, hXQ'_coeff]
      push_cast; ring
    have hdeg_le : (Dpoly k 0 h Q).natDegree ≤ m := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [hcoeff i, hQgt i hi, mul_zero]
    have htop : (Dpoly k 0 h Q).coeff m = ((k + h * m : ℕ) : ℝ) := by
      rw [hcoeff m, hQm, mul_one]
    have htop_ne : (Dpoly k 0 h Q).coeff m ≠ 0 := by
      rw [htop]; exact Nat.cast_ne_zero.mpr (by omega)
    have hdeg_eq : (Dpoly k 0 h Q).natDegree = m :=
      le_antisymm hdeg_le (le_natDegree_of_ne_zero htop_ne)
    refine ⟨by simpa using hdeg_eq, ?_⟩
    rw [leadingCoeff, hdeg_eq, htop]
    simp
  · -- e = 1: D = ((k+2)X - k) Q + h X (X - 1) Q'
    have hcoeff : ∀ i : ℕ, (Dpoly k 1 h Q).coeff i =
        (if i = 0 then -(k : ℝ) * Q.coeff 0
         else (((k + 2) + h * (i - 1) : ℕ) : ℝ) * Q.coeff (i - 1) -
              ((k + h * i : ℕ) : ℝ) * Q.coeff i) := by
      intro i
      unfold Dpoly
      simp only [one_ne_zero, ite_false]
      have hrew : (C ((k + 2 : ℕ) : ℝ) * X - C (k : ℝ)) * Q +
          C (h : ℝ) * X * (X - 1) * derivative Q =
          C ((k + 2 : ℕ) : ℝ) * (X * Q) - C (k : ℝ) * Q +
          C (h : ℝ) * (X * (X * derivative Q)) - C (h : ℝ) * (X * derivative Q) := by ring
      rw [hrew]
      cases i with
      | zero =>
        simp
      | succ r =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, coeff_sub, coeff_add,
                   coeff_C_mul, coeff_X_mul, hXQ'_coeff]
        push_cast; ring
    have hdeg_le : (Dpoly k 1 h Q).natDegree ≤ m + 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [hcoeff i]
      have hi0 : i ≠ 0 := by omega
      simp only [hi0, ite_false]
      rw [hQgt (i - 1) (by omega), hQgt i (by omega), mul_zero, mul_zero, sub_zero]
    have htop : (Dpoly k 1 h Q).coeff (m + 1) = ((k + h * m + 2 : ℕ) : ℝ) := by
      rw [hcoeff (m + 1)]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hQm, hQgt (m + 1) (Nat.lt_succ_self m), mul_one, mul_zero, sub_zero]
      push_cast; ring
    have htop_ne : (Dpoly k 1 h Q).coeff (m + 1) ≠ 0 := by
      rw [htop]; exact Nat.cast_ne_zero.mpr (by omega)
    have hdeg_eq : (Dpoly k 1 h Q).natDegree = m + 1 :=
      le_antisymm hdeg_le (le_natDegree_of_ne_zero htop_ne)
    refine ⟨hdeg_eq, ?_⟩
    rw [leadingCoeff, hdeg_eq, htop]

/-! ## 2. Existence of a Monic Degree-`m` Minimizer (Lemma L1.3) -/

/-- Monic polynomial of degree `m` from its lower `m` coefficients `c : Fin m → ℝ`. -/
noncomputable def polyFromCoeffs {m : ℕ} (c : Fin m → ℝ) : ℝ[X] :=
  X ^ m + ∑ i : Fin m, C (c i) * X ^ (i : ℕ)

lemma polyFromCoeffs_coeff_lt {m : ℕ} (c : Fin m → ℝ) (i : Fin m) :
    (polyFromCoeffs c).coeff (i : ℕ) = c i := by
  unfold polyFromCoeffs
  rw [coeff_add, coeff_X_pow]
  have hne : (i : ℕ) ≠ m := Nat.ne_of_lt i.2
  simp only [hne, ite_false, zero_add]
  have hsum : (∑ j : Fin m, C (c j) * X ^ (j : ℕ)).coeff (i : ℕ) =
      ∑ j : Fin m, (C (c j) * X ^ (j : ℕ)).coeff (i : ℕ) :=
    map_sum (Polynomial.lcoeff ℝ (i : ℕ)) _ _
  rw [hsum, Finset.sum_eq_single i]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro j _ hji
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h).symm
    simp [coeff_C_mul, coeff_X_pow, hval]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma polyFromCoeffs_monic_deg {m : ℕ} (c : Fin m → ℝ) :
    (polyFromCoeffs c).Monic ∧ (polyFromCoeffs c).natDegree = m := by
  by_cases hm : m = 0
  · subst hm; unfold polyFromCoeffs; simp
  · have hlt : (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).natDegree < m := by
      have hle : (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).natDegree ≤ m - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun i _ =>
          (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; have := i.2; omega)
      omega
    have hdeg : (polyFromCoeffs c).natDegree = m := by
      unfold polyFromCoeffs
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hlt), natDegree_X_pow]
    refine ⟨?_, hdeg⟩
    rw [Monic, leadingCoeff, hdeg]
    unfold polyFromCoeffs
    rw [coeff_add, coeff_X_pow_self, coeff_eq_zero_of_natDegree_lt hlt, add_zero]

lemma eq_polyFromCoeffs {m : ℕ} {Q : ℝ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = m) :
    Q = polyFromCoeffs (fun i : Fin m => Q.coeff (i : ℕ)) := by
  ext j
  by_cases hj : j < m
  · exact (polyFromCoeffs_coeff_lt (fun i : Fin m => Q.coeff (i : ℕ)) ⟨j, hj⟩).symm
  · by_cases hjm : j = m
    · rw [hjm]
      have h1 := polyFromCoeffs_monic_deg (fun i : Fin m => Q.coeff (i : ℕ))
      have hQm : Q.coeff m = 1 := by simpa [leadingCoeff, hdeg] using hmon.leadingCoeff
      have hPm : (polyFromCoeffs (fun i : Fin m => Q.coeff (i : ℕ))).coeff m = 1 := by
        simpa [leadingCoeff, h1.2] using h1.1.leadingCoeff
      rw [hQm, hPm]
    · have hgt : m < j := by omega
      have h1 := (polyFromCoeffs_monic_deg (fun i : Fin m => Q.coeff (i : ℕ))).2
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Maximum of `Fpoly k e h Q` on `[0, 1]`. -/
noncomputable def supF (k e h : ℕ) (Q : ℝ[X]) : ℝ :=
  sSup ((fun t : ℝ => (Fpoly k e h Q).eval t) '' Set.Icc (0 : ℝ) 1)

lemma Fpoly_eval_nonneg {k e h : ℕ} (hh : h = 2 ∨ h = 4) (Q : ℝ[X]) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (Fpoly k e h Q).eval t := by
  unfold Fpoly
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
  have ht0 : 0 ≤ t := ht.1
  have h1 : 0 ≤ (t - 1) ^ (2 * e) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) e
  have h2 : 0 ≤ (Q.eval t) ^ h := by
    rcases hh with rfl | rfl
    · exact sq_nonneg _
    · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _
  positivity

lemma exists_max_Fpoly (k e h : ℕ) (Q : ℝ[X]) :
    ∃ t0 ∈ Set.Icc (0 : ℝ) 1,
      (Fpoly k e h Q).eval t0 = supF k e h Q ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (Fpoly k e h Q).eval t ≤ supF k e h Q := by
  have hcont : ContinuousOn (fun t : ℝ => (Fpoly k e h Q).eval t) (Set.Icc 0 1) :=
    (poly_continuous (Fpoly k e h Q)).continuousOn
  obtain ⟨t0, ht0, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  have hbdd : BddAbove ((fun t : ℝ => (Fpoly k e h Q).eval t) '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨(Fpoly k e h Q).eval t0, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact hmax ht
  have heq : supF k e h Q = (Fpoly k e h Q).eval t0 := by
    refine le_antisymm ?_ (le_csSup hbdd ⟨t0, ht0, rfl⟩)
    refine csSup_le ⟨_, ⟨t0, ht0, rfl⟩⟩ ?_
    rintro y ⟨t, ht, rfl⟩
    exact hmax ht
  exact ⟨t0, ht0, heq.symm, fun t ht => heq.symm ▸ hmax ht⟩

lemma eval_Fpoly_le_supF (k e h : ℕ) (Q : ℝ[X]) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Fpoly k e h Q).eval t ≤ supF k e h Q :=
  (exists_max_Fpoly k e h Q).choose_spec.2.2 t ht

lemma supF_pos_of_monic {k e h m : ℕ} (hh : h = 2 ∨ h = 4) {Q : ℝ[X]}
    (hmon : Q.Monic) (hdeg : Q.natDegree = m) :
    0 < supF k e h Q := by
  -- Among m + 1 distinct points in (0, 1), Q cannot vanish at all of them (deg Q = m, Q ≠ 0)
  let pts : Fin (m + 1) → ℝ := fun j => ((j : ℕ) + 1 : ℝ) / ((m : ℝ) + 2)
  have hpts_Ioo : ∀ j : Fin (m + 1), pts j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j
    have hd : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h1 : (0 : ℝ) < (j : ℕ) + 1 := by positivity
    have h2 : ((j : ℕ) + 1 : ℝ) < (m : ℝ) + 2 := by
      have := j.2; exact_mod_cast (show j.1 + 1 < m + 2 by omega)
    exact ⟨div_pos h1 hd, (div_lt_one hd).mpr h2⟩
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    have hd : ((m : ℝ) + 2) ≠ 0 := by positivity
    have h1 : ((a : ℕ) + 1 : ℝ) = ((b : ℕ) + 1 : ℝ) := (div_left_inj₀ hd).mp hab
    have h2 : (a : ℕ) + 1 = (b : ℕ) + 1 := by exact_mod_cast h1
    exact Fin.ext (by omega)
  have hex : ∃ j : Fin (m + 1), Q.eval (pts j) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hQ0 : Q = 0 := poly_eq_zero_of_roots (le_of_eq hdeg) hpts_inj hall
    exact hmon.ne_zero hQ0
  obtain ⟨j, hQt⟩ := hex
  set t := pts j
  have ht := hpts_Ioo j
  have hFt_pos : 0 < (Fpoly k e h Q).eval t := by
    unfold Fpoly
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    have ht0 : 0 < t := ht.1
    have ht1 : t - 1 ≠ 0 := by linarith [ht.2]
    have h1 : 0 < (t - 1) ^ (2 * e) := by
      rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero ht1) e
    have h2 : 0 < (Q.eval t) ^ h := by
      rcases hh with rfl | rfl
      · exact sq_pos_of_ne_zero hQt
      · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
        exact sq_pos_of_ne_zero (sq_pos_of_ne_zero hQt).ne'
    positivity
  exact hFt_pos.trans_le (eval_Fpoly_le_supF k e h Q ⟨le_of_lt ht.1, le_of_lt ht.2⟩)

/-- Uniform pointwise Lipschitz bound for `Fpoly` under polynomial perturbation on `[0, 1]`. -/
lemma Fpoly_diff_bound (k e h : ℕ) (hh : h = 2 ∨ h = 4) (Q1 Q2 : ℝ[X])
    (B : ℝ) (hB : 0 ≤ B)
    (hQ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Q1.eval t| ≤ B)
    (hQ2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Q2.eval t| ≤ B)
    (δ : ℝ) (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Q1.eval t - Q2.eval t| ≤ δ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(Fpoly k e h Q1).eval t - (Fpoly k e h Q2).eval t| ≤ (h : ℝ) * B ^ (h - 1) * δ := by
  intro t ht
  unfold Fpoly
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
  have hw_nn : 0 ≤ t ^ k * (t - 1) ^ (2 * e) := by
    have h0 : 0 ≤ t := ht.1
    have h1 : 0 ≤ (t - 1) ^ (2 * e) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) e
    positivity
  have hw_le : t ^ k * (t - 1) ^ (2 * e) ≤ 1 := by
    have htk : t ^ k ≤ 1 := pow_le_one₀ ht.1 ht.2
    have htm1 : (t - 1) ^ (2 * e) ≤ 1 := by
      rw [pow_mul]
      refine pow_le_one₀ (sq_nonneg _) ?_
      have h1 : |t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsq : (t - 1) ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using h1)
      linarith
    have h1 : t ^ k * (t - 1) ^ (2 * e) ≤ 1 * 1 :=
      mul_le_mul htk htm1 (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) e) zero_le_one
    linarith
  have hfac : t ^ k * (t - 1) ^ (2 * e) * Q1.eval t ^ h -
      t ^ k * (t - 1) ^ (2 * e) * Q2.eval t ^ h =
      (t ^ k * (t - 1) ^ (2 * e)) * (Q1.eval t ^ h - Q2.eval t ^ h) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hw_nn]
  have hpow_diff : |Q1.eval t ^ h - Q2.eval t ^ h| ≤ (h : ℝ) * B ^ (h - 1) * δ := by
    have ha := hQ1 t ht
    have hb := hQ2 t ht
    have hd := hdiff t ht
    have hab1 : |Q1.eval t + Q2.eval t| ≤ 2 * B :=
      (abs_add_le _ _).trans (by linarith)
    rcases hh with rfl | rfl
    · have h2 : Q1.eval t ^ 2 - Q2.eval t ^ 2 = (Q1.eval t + Q2.eval t) * (Q1.eval t - Q2.eval t) := by ring
      rw [h2, abs_mul]
      have hmul : |Q1.eval t + Q2.eval t| * |Q1.eval t - Q2.eval t| ≤ (2 * B) * δ :=
        mul_le_mul hab1 hd (abs_nonneg _) (by positivity)
      simpa using hmul
    · have h4 : Q1.eval t ^ 4 - Q2.eval t ^ 4 =
          (Q1.eval t ^ 2 + Q2.eval t ^ 2) * (Q1.eval t + Q2.eval t) * (Q1.eval t - Q2.eval t) := by ring
      rw [h4, abs_mul, abs_mul]
      have hsq : |Q1.eval t ^ 2 + Q2.eval t ^ 2| ≤ 2 * B ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : Q1.eval t ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
        have h2 : Q2.eval t ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
        linarith
      have hmul1 : |Q1.eval t ^ 2 + Q2.eval t ^ 2| * |Q1.eval t + Q2.eval t| ≤ (2 * B ^ 2) * (2 * B) :=
        mul_le_mul hsq hab1 (abs_nonneg _) (by positivity)
      have hmul2 : |Q1.eval t ^ 2 + Q2.eval t ^ 2| * |Q1.eval t + Q2.eval t| * |Q1.eval t - Q2.eval t| ≤
          ((2 * B ^ 2) * (2 * B)) * δ :=
        mul_le_mul hmul1 hd (abs_nonneg _) (by positivity)
      calc |Q1.eval t ^ 2 + Q2.eval t ^ 2| * |Q1.eval t + Q2.eval t| * |Q1.eval t - Q2.eval t|
          ≤ ((2 * B ^ 2) * (2 * B)) * δ := hmul2
        _ = ((4 : ℕ) : ℝ) * B ^ (4 - 1) * δ := by
            show (2 * B ^ 2) * (2 * B) * δ = (4 : ℝ) * B ^ 3 * δ; ring
  have hnn : 0 ≤ (h : ℝ) * B ^ (h - 1) * δ := by
    have : 0 ≤ δ := (abs_nonneg _).trans (hdiff t ht)
    positivity
  calc t ^ k * (t - 1) ^ (2 * e) * |Q1.eval t ^ h - Q2.eval t ^ h|
      ≤ 1 * ((h : ℝ) * B ^ (h - 1) * δ) :=
        mul_le_mul hw_le hpow_diff (abs_nonneg _) zero_le_one
    _ = (h : ℝ) * B ^ (h - 1) * δ := one_mul _

lemma supF_sub_abs_le (k e h : ℕ) (Q1 Q2 : ℝ[X]) (C : ℝ)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(Fpoly k e h Q1).eval t - (Fpoly k e h Q2).eval t| ≤ C) :
    |supF k e h Q1 - supF k e h Q2| ≤ C := by
  obtain ⟨t1, ht1, hmax1, _⟩ := exists_max_Fpoly k e h Q1
  obtain ⟨t2, ht2, hmax2, _⟩ := exists_max_Fpoly k e h Q2
  have h1 : supF k e h Q1 - supF k e h Q2 ≤ C := by
    have hle := eval_Fpoly_le_supF k e h Q2 ht1
    have hd := (abs_le.mp (hdiff t1 ht1)).2
    linarith
  have h2 : supF k e h Q2 - supF k e h Q1 ≤ C := by
    have hle := eval_Fpoly_le_supF k e h Q1 ht2
    have hd := (abs_le.mp (hdiff t2 ht2)).1
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma continuous_supF_polyFromCoeffs (k e h m : ℕ) (hh : h = 2 ∨ h = 4) :
    Continuous (fun c : Fin m → ℝ => supF k e h (polyFromCoeffs c)) := by
  rw [Metric.continuous_iff]
  intro c ε hε
  let B : ℝ := 1 + (m : ℝ) * (‖c‖ + 1)
  have hB : 0 ≤ B := by positivity
  let L : ℝ := (h : ℝ) * B ^ (h - 1) * (m : ℝ) + 1
  have hL : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun c' hc' => ?_⟩
  rw [Real.dist_eq]
  have hdist1 : dist c' c < 1 := lt_of_lt_of_le hc' (min_le_left _ _)
  have hdist2 : dist c' c < ε / L := lt_of_lt_of_le hc' (min_le_right _ _)
  have hc'_norm : ‖c'‖ ≤ ‖c‖ + 1 := by
    have := norm_sub_norm_le c' c
    rw [dist_eq_norm] at hdist1
    linarith
  have heval_le : ∀ (d : Fin m → ℝ), ‖d‖ ≤ ‖c‖ + 1 →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |(polyFromCoeffs d).eval t| ≤ B := by
    intro d hd t ht
    have hpe : (polyFromCoeffs d).eval t = t ^ m + ∑ i : Fin m, d i * t ^ (i : ℕ) := by
      unfold polyFromCoeffs
      rw [eval_add, eval_pow, eval_X, eval_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hpe]
    have h1 : |t ^ m| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg ht.1 m)]; exact pow_le_one₀ ht.1 ht.2
    have h2 : |∑ i : Fin m, d i * t ^ (i : ℕ)| ≤ (m : ℝ) * (‖c‖ + 1) := by
      calc |∑ i : Fin m, d i * t ^ (i : ℕ)|
          ≤ ∑ i : Fin m, |d i * t ^ (i : ℕ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, (‖c‖ + 1) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
            have hdi : |d i| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
            have hti : t ^ (i : ℕ) ≤ 1 := pow_le_one₀ ht.1 ht.2
            have hmul : |d i| * t ^ (i : ℕ) ≤ ‖d‖ * 1 :=
              mul_le_mul hdi hti (pow_nonneg ht.1 _) (norm_nonneg d)
            linarith
        _ = (m : ℝ) * (‖c‖ + 1) := by simp; ring
    calc |t ^ m + ∑ i : Fin m, d i * t ^ (i : ℕ)|
        ≤ |t ^ m| + |∑ i : Fin m, d i * t ^ (i : ℕ)| := abs_add_le _ _
      _ ≤ 1 + (m : ℝ) * (‖c‖ + 1) := add_le_add h1 h2
      _ = B := rfl
  have hdiff_poly : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(polyFromCoeffs c').eval t - (polyFromCoeffs c).eval t| ≤ (m : ℝ) * dist c' c := by
    intro t ht
    unfold polyFromCoeffs
    rw [eval_add, eval_add, eval_finsetSum, eval_finsetSum]
    have hsub : t ^ m + ∑ i : Fin m, (C (c' i) * X ^ (i : ℕ)).eval t -
        (t ^ m + ∑ i : Fin m, (C (c i) * X ^ (i : ℕ)).eval t) =
        ∑ i : Fin m, (c' i - c i) * t ^ (i : ℕ) := by
      have : ∀ (f g : Fin m → ℝ), (∑ i, f i) - (∑ i, g i) = ∑ i, (f i - g i) :=
        fun f g => (Finset.sum_sub_distrib (f := f) (g := g)).symm
      rw [add_sub_add_left_eq_sub, this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp; ring
    have hX : (X ^ m : ℝ[X]).eval t = t ^ m := by simp
    rw [hX, hsub]
    calc |∑ i : Fin m, (c' i - c i) * t ^ (i : ℕ)|
        ≤ ∑ i : Fin m, |(c' i - c i) * t ^ (i : ℕ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, dist c' c := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
          have hdi : |c' i - c i| ≤ dist c' c := by
            rw [← Real.dist_eq]; exact dist_le_pi_dist c' c i
          have hti : t ^ (i : ℕ) ≤ 1 := pow_le_one₀ ht.1 ht.2
          calc |c' i - c i| * t ^ (i : ℕ) ≤ dist c' c * 1 :=
                mul_le_mul hdi hti (pow_nonneg ht.1 _) dist_nonneg
            _ = dist c' c := mul_one _
      _ = (m : ℝ) * dist c' c := by simp
  have hFdiff := Fpoly_diff_bound k e h hh (polyFromCoeffs c') (polyFromCoeffs c) B hB
    (heval_le c' hc'_norm) (heval_le c (by linarith)) ((m : ℝ) * dist c' c) hdiff_poly
  have hsup := supF_sub_abs_le k e h (polyFromCoeffs c') (polyFromCoeffs c)
    ((h : ℝ) * B ^ (h - 1) * ((m : ℝ) * dist c' c)) hFdiff
  have hlt : (h : ℝ) * B ^ (h - 1) * ((m : ℝ) * dist c' c) < ε := by
    have h1 : (h : ℝ) * B ^ (h - 1) * ((m : ℝ) * dist c' c) ≤ L * dist c' c := by
      have : 0 ≤ dist c' c := dist_nonneg
      nlinarith [show (h : ℝ) * B ^ (h - 1) * ((m : ℝ) * dist c' c) =
        ((h : ℝ) * B ^ (h - 1) * (m : ℝ)) * dist c' c by ring]
    have h2 : L * dist c' c < ε := (lt_div_iff₀' hL).mp hdist2
    linarith
  exact lt_of_le_of_lt hsup hlt

/-- **Lemma L1.3 (Existence of a global monic minimizer of `supF k e h`).** -/
theorem exists_minimax_monic (k e h m : ℕ) (hm : 1 ≤ m) (hh : h = 2 ∨ h = 4) :
    ∃ Qstar : ℝ[X], Qstar.Monic ∧ Qstar.natDegree = m ∧
      0 < supF k e h Qstar ∧
      ∀ Q : ℝ[X], Q.Monic → Q.natDegree = m → supF k e h Qstar ≤ supF k e h Q := by
  let M0 : ℝ := supF k e h (polyFromCoeffs (0 : Fin m → ℝ))
  -- Fix m distinct interior nodes x_j = (j + 1) / (m + 1) ∈ (0, 1)
  let x : Fin m → ℝ := fun j => ((j : ℕ) + 1 : ℝ) / ((m : ℝ) + 1)
  have hx_mem : ∀ j : Fin m, x j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j
    have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : (0 : ℝ) < (j : ℕ) + 1 := by positivity
    have h2 : ((j : ℕ) + 1 : ℝ) < (m : ℝ) + 1 := by
      have : (j : ℕ) < m := j.2
      exact_mod_cast Nat.add_lt_add_right this 1
    exact ⟨div_pos h1 hmp, (div_lt_one hmp).mpr h2⟩
  have hx_inj : Function.Injective x := by
    intro a b hab
    have hmp : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h1 : ((a : ℕ) + 1 : ℝ) = ((b : ℕ) + 1 : ℝ) := (div_left_inj₀ hmp).mp hab
    have h2 : (a : ℕ) + 1 = (b : ℕ) + 1 := by exact_mod_cast h1
    exact Fin.ext (by omega)
  -- Weight at each node is strictly positive
  let wt : Fin m → ℝ := fun j => (x j) ^ k * (x j - 1) ^ (2 * e)
  have hwt_pos : ∀ j : Fin m, 0 < wt j := by
    intro j
    have hxj := hx_mem j
    have h1 : 0 < (x j - 1) ^ (2 * e) := by
      rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (by linarith [hxj.2])) e
    exact mul_pos (pow_pos hxj.1 k) h1
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let w_min : ℝ := (Finset.univ.image wt).min' (hne_fin.image wt)
  have hw_min_pos : 0 < w_min := by
    have hmem := Finset.min'_mem (Finset.univ.image wt) (hne_fin.image wt)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    show 0 < (Finset.univ.image wt).min' (hne_fin.image wt)
    rw [← hj]; exact hwt_pos j
  have hw_min_le : ∀ j : Fin m, w_min ≤ wt j := fun j =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem wt (Finset.mem_univ j))
  -- Lagrange basis polynomials for x (degree < m)
  let L : Fin m → ℝ[X] := fun j =>
    ∏ l ∈ Finset.univ.erase j, C ((x j - x l)⁻¹) * (X - C (x l))
  have hL_deg : ∀ j : Fin m, (L j).natDegree ≤ m - 1 := by
    intro j
    refine (natDegree_prod_le _ _).trans ?_
    have hle : ∑ l ∈ Finset.univ.erase j, (C (x j - x l)⁻¹ * (X - C (x l))).natDegree ≤
        ∑ _l ∈ Finset.univ.erase j, (1 : ℕ) :=
      Finset.sum_le_sum fun l _ => (natDegree_C_mul_le _ _).trans (by simp)
    exact hle.trans (by simp)
  have hL_self : ∀ j : Fin m, (L j).eval (x j) = 1 := by
    intro j; unfold L; rw [eval_prod]
    refine Finset.prod_eq_one fun l hl => ?_
    have hne : x j - x l ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hl).1 (hx_inj h).symm
    simp [inv_mul_cancel₀ hne]
  have hL_other : ∀ j l : Fin m, l ≠ j → (L j).eval (x l) = 0 := by
    intro j l hlj; unfold L; rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩) (by simp)
  -- Coercivity radius R
  let Bq : ℝ := max 1 (M0 / w_min) + 1
  let Clag : ℝ := ∑ j : Fin m, ∑ i : Fin m, |(L j).coeff (i : ℕ)|
  let R : ℝ := Bq * Clag + 1
  have hR_nn : 0 ≤ R := by positivity
  -- Coercivity: supF (polyFromCoeffs c) ≤ M0 implies ‖c‖ ≤ R
  have hcoerc : ∀ c : Fin m → ℝ, supF k e h (polyFromCoeffs c) ≤ M0 → ‖c‖ ≤ R := by
    intro c hc
    -- Bound |Q_c(x j)| ≤ Bq - 1 = max 1 (M0 / w_min)
    have hQ_bd : ∀ j : Fin m, |(polyFromCoeffs c).eval (x j)| ≤ max 1 (M0 / w_min) := by
      intro j
      have hxj := hx_mem j
      have hFj : wt j * ((polyFromCoeffs c).eval (x j)) ^ h ≤ M0 := by
        have hle := (eval_Fpoly_le_supF k e h (polyFromCoeffs c)
          ⟨le_of_lt hxj.1, le_of_lt hxj.2⟩).trans hc
        simpa [Fpoly, wt] using hle
      have hpow : ((polyFromCoeffs c).eval (x j)) ^ h ≤ M0 / w_min := by
        rw [le_div_iff₀ hw_min_pos]
        have hnn : 0 ≤ ((polyFromCoeffs c).eval (x j)) ^ h := by
          rcases hh with rfl | rfl
          · exact sq_nonneg _
          · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _
        have h1 : ((polyFromCoeffs c).eval (x j)) ^ h * w_min ≤
            ((polyFromCoeffs c).eval (x j)) ^ h * wt j :=
          mul_le_mul_of_nonneg_left (hw_min_le j) hnn
        linarith
      -- For a ≥ 0, if a^h ≤ K then a ≤ max 1 K (since if a ≤ 1 done; if a ≥ 1 then a ≤ a^h ≤ K)
      set a := |(polyFromCoeffs c).eval (x j)|
      by_cases ha1 : a ≤ 1
      · exact ha1.trans (le_max_left _ _)
      · push Not at ha1
        have ha_le_pow : a ≤ a ^ h := by
          rcases hh with rfl | rfl
          · nlinarith
          · have : 1 ≤ a ^ 2 := by nlinarith
            nlinarith
        have ha_pow_eq : a ^ h = ((polyFromCoeffs c).eval (x j)) ^ h := by
          rcases hh with rfl | rfl
          · exact sq_abs _
          · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        exact (ha_le_pow.trans (ha_pow_eq ▸ hpow)).trans (le_max_right _ _)
    -- Let Rc := polyFromCoeffs c - X^m; deg Rc ≤ m - 1 and |Rc(x j)| ≤ Bq
    let Rc : ℝ[X] := ∑ i : Fin m, C (c i) * X ^ (i : ℕ)
    have hRc_deg : Rc.natDegree ≤ m - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; have := i.2; omega)
    have hRc_interp : Rc = ∑ j : Fin m, C (Rc.eval (x j)) * L j := by
      let Lsum : ℝ[X] := ∑ j : Fin m, C (Rc.eval (x j)) * L j
      have hLsum_deg : Lsum.natDegree ≤ m - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (natDegree_C_mul_le _ _).trans (hL_deg j)
      have hdiff_deg : (Rc - Lsum).natDegree ≤ m - 1 :=
        (natDegree_sub_le_of_le hRc_deg hLsum_deg).trans (by simp)
      -- Use poly_eq_zero_of_roots on Fin ((m - 1) + 1)
      have hm_eq : (m - 1) + 1 = m := by omega
      have hzero : Rc - Lsum = 0 := by
        let x' : Fin ((m - 1) + 1) → ℝ := fun j => x (j.cast hm_eq)
        refine poly_eq_zero_of_roots (x := x') hdiff_deg (fun a b h => Fin.ext (by
          have := congrArg Fin.val (hx_inj h); simpa using this)) fun k' => ?_
        have hLk : Lsum.eval (x' k') = Rc.eval (x' k') := by
          unfold Lsum; rw [eval_finsetSum]
          rw [Finset.sum_eq_single (k'.cast hm_eq)]
          · rw [eval_mul, eval_C, hL_self, mul_one]
          · intro j _ hjk
            rw [eval_mul, eval_C, hL_other j _ hjk.symm, mul_zero]
          · intro hk'; exact absurd (Finset.mem_univ _) hk'
        rw [eval_sub, hLk, sub_self]
      exact sub_eq_zero.mp hzero
    -- Bound every |c i| ≤ Bq * Clag ≤ R
    rw [pi_norm_le_iff_of_nonneg hR_nn]
    intro i
    have hci : c i = Rc.coeff (i : ℕ) := by
      have h1 := polyFromCoeffs_coeff_lt c i
      unfold polyFromCoeffs at h1
      have hne : (i : ℕ) ≠ m := Nat.ne_of_lt i.2
      rw [coeff_add, coeff_X_pow] at h1
      simp only [hne, ite_false, zero_add] at h1
      exact h1.symm
    have hcoeff_sum : (∑ j : Fin m, C (Rc.eval (x j)) * L j).coeff (i : ℕ) =
        ∑ j : Fin m, (C (Rc.eval (x j)) * L j).coeff (i : ℕ) :=
      map_sum (Polynomial.lcoeff ℝ (i : ℕ)) _ _
    rw [Real.norm_eq_abs, hci, hRc_interp, hcoeff_sum]
    calc |∑ j : Fin m, (C (Rc.eval (x j)) * L j).coeff (i : ℕ)|
        ≤ ∑ j : Fin m, |(C (Rc.eval (x j)) * L j).coeff (i : ℕ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |Rc.eval (x j)| * |(L j).coeff (i : ℕ)| := by
          refine Finset.sum_congr rfl fun j _ => by rw [coeff_C_mul, abs_mul]
      _ ≤ ∑ j : Fin m, Bq * |(L j).coeff (i : ℕ)| := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hRc_eq : Rc.eval (x j) = (polyFromCoeffs c).eval (x j) - (x j) ^ m := by
            unfold polyFromCoeffs Rc; simp
          rw [hRc_eq]
          have hxj := hx_mem j
          have hxm : |(x j) ^ m| ≤ 1 := by
            rw [abs_of_nonneg (pow_nonneg (le_of_lt hxj.1) m)]
            exact pow_le_one₀ (le_of_lt hxj.1) (le_of_lt hxj.2)
          calc |(polyFromCoeffs c).eval (x j) - (x j) ^ m|
              ≤ |(polyFromCoeffs c).eval (x j)| + |(x j) ^ m| := abs_sub _ _
            _ ≤ max 1 (M0 / w_min) + 1 := add_le_add (hQ_bd j) hxm
      _ = Bq * ∑ j : Fin m, |(L j).coeff (i : ℕ)| := (Finset.mul_sum _ _ _).symm
      _ ≤ Bq * Clag := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum fun j _ => ?_
          exact Finset.single_le_sum (f := fun l : Fin m => |(L j).coeff (l : ℕ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ R := by linarith
  -- Minimize continuous function on compact closedBall 0 R
  have hcomp : IsCompact (Metric.closedBall (0 : Fin m → ℝ) R) := isCompact_closedBall 0 R
  have hnonempty : (Metric.closedBall (0 : Fin m → ℝ) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_nn⟩
  obtain ⟨cstar, hcstar_mem, hcstar_min⟩ :=
    hcomp.exists_isMinOn hnonempty (continuous_supF_polyFromCoeffs k e h m hh).continuousOn
  refine ⟨polyFromCoeffs cstar, (polyFromCoeffs_monic_deg cstar).1,
          (polyFromCoeffs_monic_deg cstar).2,
          supF_pos_of_monic hh (polyFromCoeffs_monic_deg cstar).1 (polyFromCoeffs_monic_deg cstar).2, ?_⟩
  intro Q hQmon hQdeg
  let c : Fin m → ℝ := fun i => Q.coeff (i : ℕ)
  rw [eq_polyFromCoeffs hQmon hQdeg]
  by_cases hle : supF k e h (polyFromCoeffs c) ≤ M0
  · have hc_mem : c ∈ Metric.closedBall (0 : Fin m → ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hcoerc c hle
    exact hcstar_min hc_mem
  · push Not at hle
    have h0_mem : (0 : Fin m → ℝ) ∈ Metric.closedBall (0 : Fin m → ℝ) R :=
      Metric.mem_closedBall_self hR_nn
    exact (hcstar_min h0_mem).trans (le_of_lt hle)

/-! ## 3. Alternation & `m` Distinct Roots in `(0, 1)` (Lemma L1.4) -/

/-- Pure combinatorial alternation dichotomy: given `r ≥ 1`, strictly increasing nodes `s : Fin r → ℝ`,
    and nonzero values `v : Fin r → ℝ`, either `v` has `m + 1` strictly alternating indices, or
    there exists a polynomial `U` of degree `< m` strictly matching the sign of `v` at all `s i`. -/
lemma sign_alternation_dichotomy {m r : ℕ} (hr : 1 ≤ r)
    (s : Fin r → ℝ) (hs : StrictMono s) (v : Fin r → ℝ) (hv : ∀ i, v i ≠ 0) :
    (∃ idx : Fin (m + 1) → Fin r, StrictMono idx ∧
      ∀ a : Fin m, v (idx a.castSucc) * v (idx a.succ) < 0) ∨
    (∃ U : ℝ[X], U.natDegree < m ∧ ∀ i : Fin r, 0 < U.eval (s i) * v i) := by
  -- Set of sign-change indices j : Fin r with j + 1 < r and v j * v (j + 1) < 0
  let S : Finset (Fin r) := Finset.univ.filter fun j =>
    ∃ hj : j.1 + 1 < r, v j * v ⟨j.1 + 1, hj⟩ < 0
  -- Helper: between any a ≤ b with no element of S in [a, b), v a and v b have the same sign
  have hsame : ∀ (a b : Fin r), a ≤ b →
      (∀ j : Fin r, a ≤ j → j < b → j ∉ S) → 0 < v a * v b := by
    intro a b hab hno
    -- Induction on d = b.1 - a.1
    obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + d := ⟨b.1 - a.1, by omega⟩
    induction d generalizing b with
    | zero =>
      have heq : b = a := Fin.ext (by omega)
      rw [heq]; exact mul_self_pos.mpr (hv a)
    | succ d' ih =>
      let b' : Fin r := ⟨a.1 + d', by omega⟩
      have hb'1 : a ≤ b' := by simp [Fin.le_def, b']
      have hb'2 : b' < b := by simp [Fin.lt_def, b']; omega
      have h1 : 0 < v a * v b' := ih b' hb'1 (fun j hj1 hj2 => hno j hj1 (hj2.trans hb'2)) rfl
      have hnotS : b' ∉ S := hno b' hb'1 hb'2
      have hstep : 0 < v b' * v b := by
        have hne : v b' * v b ≠ 0 := mul_ne_zero (hv b') (hv b)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exfalso; apply hnotS
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          have hb_eq : (⟨b'.1 + 1, by omega⟩ : Fin r) = b := Fin.ext (by simp [b']; omega)
          rwa [hb_eq]
        · exact hgt
      have hprod : 0 < (v a * v b') * (v b' * v b) := mul_pos h1 hstep
      have hsq : 0 < v b' * v b' := mul_self_pos.mpr (hv b')
      have hrew : (v a * v b') * (v b' * v b) = (v b' * v b') * (v a * v b) := by ring
      rw [hrew] at hprod
      exact pos_of_mul_pos_right hprod (le_of_lt hsq)
  by_cases hcard : m ≤ S.card
  · -- Case 1: ≥ m sign changes → extract m + 1 alternating indices
    left
    let emb : Fin S.card ↪o Fin r := S.orderEmbOfFin rfl
    have hemb_mem : ∀ t : Fin S.card, emb t ∈ S := fun t => S.orderEmbOfFin_mem rfl t
    -- Define idx 0 := emb ⟨0, ...⟩ and idx (a + 1) := (emb ⟨a, ...⟩) + 1
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨fun _ => ⟨0, by omega⟩,
        fun a b h => by have := a.2; have := b.2; simp only [Fin.lt_def] at h; omega,
        fun a => a.elim0⟩
    · have hSpos : 0 < S.card := by omega
      let idx : Fin (m + 1) → Fin r := fun t =>
        if ht : t.1 = 0 then emb ⟨0, hSpos⟩
        else
          let prev := emb ⟨t.1 - 1, by omega⟩
          have hprevS : prev ∈ S := hemb_mem ⟨t.1 - 1, by omega⟩
          have hlt : prev.1 + 1 < r := (Finset.mem_filter.mp hprevS).2.choose
          ⟨prev.1 + 1, hlt⟩
      have hidx_mono : StrictMono idx := by
        intro a b hab
        simp only [idx]
        split_ifs with ha hb hb
        · omega
        · have h0le : (⟨0, hSpos⟩ : Fin S.card) ≤ ⟨b.1 - 1, by omega⟩ := by simp [Fin.le_def]
          have hle : emb ⟨0, hSpos⟩ ≤ emb ⟨b.1 - 1, by omega⟩ := emb.monotone h0le
          simp only [Fin.lt_def, Fin.le_def] at hle ⊢; omega
        · omega
        · have hlt : (⟨a.1 - 1, by omega⟩ : Fin S.card) < ⟨b.1 - 1, by omega⟩ := by
            simp only [Fin.lt_def]; omega
          have hlt' : emb ⟨a.1 - 1, by omega⟩ < emb ⟨b.1 - 1, by omega⟩ := emb.strictMono hlt
          simp only [Fin.lt_def] at hlt' ⊢; omega
      refine ⟨idx, hidx_mono, fun a => ?_⟩
      by_cases ha0 : a.1 = 0
      · have ha0' : (a.castSucc : ℕ) = 0 := ha0
        have h1 : idx a.castSucc = emb ⟨0, hSpos⟩ := by simp only [idx, ha0', ↓reduceDIte]
        have h2_mem := hemb_mem ⟨0, hSpos⟩
        have h2_spec := (Finset.mem_filter.mp h2_mem).2.choose_spec
        have h2 : idx a.succ = ⟨(emb ⟨0, hSpos⟩).1 + 1, (Finset.mem_filter.mp h2_mem).2.choose⟩ := by
          simp only [idx, Fin.val_succ, ha0, Nat.zero_add, one_ne_zero, ↓reduceDIte, Nat.sub_self]
        rw [h1, h2]
        exact h2_spec
      · let j1 := emb ⟨a.1 - 1, by omega⟩
        let j2 := emb ⟨a.1, by omega⟩
        have hj1S : j1 ∈ S := hemb_mem ⟨a.1 - 1, by omega⟩
        have hj2S : j2 ∈ S := hemb_mem ⟨a.1, by omega⟩
        have hj1_lt : j1.1 + 1 < r := (Finset.mem_filter.mp hj1S).2.choose
        let j1p : Fin r := ⟨j1.1 + 1, hj1_lt⟩
        have hidx1 : idx a.castSucc = j1p := by
          simp only [idx, Fin.val_castSucc, ha0, ↓reduceDIte, j1, j1p]
        have hidx2 : idx a.succ = ⟨j2.1 + 1, (Finset.mem_filter.mp hj2S).2.choose⟩ := by
          simp only [idx, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, j2]
        have hj12 : j1 < j2 := emb.strictMono (by simp only [Fin.lt_def]; omega)
        have hj1p_le : j1p ≤ j2 := by simp only [Fin.le_def, Fin.lt_def, j1p] at hj12 ⊢; omega
        -- No element of S lies strictly between j1 and j2
        have hno : ∀ j : Fin r, j1p ≤ j → j < j2 → j ∉ S := by
          intro j hj_lo hj_hi hjS
          have hmem_range : j ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]; exact hjS
          rcases hmem_range with ⟨t, rfl⟩
          have ht1 : (⟨a.1 - 1, by omega⟩ : Fin S.card) < t := by
            rw [← emb.lt_iff_lt]
            simp only [Fin.lt_def, Fin.le_def, j1p] at hj_lo ⊢; omega
          have ht2 : t < ⟨a.1, by omega⟩ := by
            rw [← emb.lt_iff_lt]; exact hj_hi
          simp only [Fin.lt_def] at ht1 ht2; omega
        have hsame_sign : 0 < v j1p * v j2 := hsame j1p j2 hj1p_le hno
        have hchg : v j2 * v ⟨j2.1 + 1, (Finset.mem_filter.mp hj2S).2.choose⟩ < 0 :=
          (Finset.mem_filter.mp hj2S).2.choose_spec
        rw [hidx1, hidx2]
        have hsq : 0 < v j2 * v j2 := mul_self_pos.mpr (hv j2)
        have hprod : (v j1p * v j2) * (v j2 * v ⟨j2.1 + 1, (Finset.mem_filter.mp hj2S).2.choose⟩) < 0 :=
          mul_neg_of_pos_of_neg hsame_sign hchg
        have hrew : (v j1p * v j2) * (v j2 * v ⟨j2.1 + 1, (Finset.mem_filter.mp hj2S).2.choose⟩) =
            (v j2 * v j2) * (v j1p * v ⟨j2.1 + 1, (Finset.mem_filter.mp hj2S).2.choose⟩) := by ring
        rw [hrew] at hprod
        exact neg_of_mul_neg_right hprod (le_of_lt hsq)
  · -- Case 2: S.card < m → build U of degree S.card < m with roots at midpoints of sign changes
    right
    push Not at hcard
    let mid : Fin r → ℝ := fun j =>
      if hj : j.1 + 1 < r then (s j + s ⟨j.1 + 1, hj⟩) / 2 else s j + 1
    let U0 : ℝ[X] := ∏ j ∈ S, (X - C (mid j))
    have hU0_deg : U0.natDegree < m := by
      have hle : U0.natDegree ≤ S.card := by
        refine (natDegree_prod_le _ _).trans ?_
        have hsum : ∑ j ∈ S, (X - C (mid j)).natDegree ≤ ∑ _j ∈ S, (1 : ℕ) :=
          Finset.sum_le_sum fun _ _ => by simp
        exact hsum.trans (by simp)
      omega
    -- Sign of each factor (s i - mid j) for j ∈ S
    have hmid_btwn : ∀ j ∈ S, ∃ hj : j.1 + 1 < r, s j < mid j ∧ mid j < s ⟨j.1 + 1, hj⟩ := by
      intro j hjS
      have hj : j.1 + 1 < r := (Finset.mem_filter.mp hjS).2.choose
      refine ⟨hj, ?_⟩
      simp only [mid, hj, ↓reduceDIte]
      have hlt : s j < s ⟨j.1 + 1, hj⟩ := hs (by simp [Fin.lt_def])
      constructor <;> linarith
    have hU0_ne : ∀ i : Fin r, U0.eval (s i) ≠ 0 := by
      intro i
      unfold U0; rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hjS => ?_
      rcases hmid_btwn j hjS with ⟨hj, hlo, hhi⟩
      simp only [eval_sub, eval_X, eval_C]
      by_cases hij : i ≤ j
      · have hle : s i ≤ s j := hs.monotone hij
        linarith
      · have hge : (⟨j.1 + 1, hj⟩ : Fin r) ≤ i := by
          simp only [Fin.le_def] at hij ⊢; omega
        have hle : s ⟨j.1 + 1, hj⟩ ≤ s i := hs.monotone hge
        linarith
    -- Adjacent step: (U0(s i) * v i) and (U0(s (i+1)) * v (i+1)) have the SAME sign!
    have hstep : ∀ (i : Fin r) (hi : i.1 + 1 < r),
        0 < (U0.eval (s i) * v i) * (U0.eval (s ⟨i.1 + 1, hi⟩) * v ⟨i.1 + 1, hi⟩) := by
      intro i hi
      let i' : Fin r := ⟨i.1 + 1, hi⟩
      -- Product of (s i - mid j) * (s i' - mid j) over j ∈ S:
      -- every j ≠ i has positive product; j = i has negative product!
      have hprod_eq : U0.eval (s i) * U0.eval (s i') =
          ∏ j ∈ S, ((s i - mid j) * (s i' - mid j)) := by
        unfold U0; rw [eval_prod, eval_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by simp
      have hother_pos : ∀ j ∈ S, j ≠ i → 0 < (s i - mid j) * (s i' - mid j) := by
        intro j hjS hji
        rcases hmid_btwn j hjS with ⟨hj, hlo, hhi⟩
        by_cases hlt : j < i
        · have hj1 : (⟨j.1 + 1, hj⟩ : Fin r) ≤ i := by simp only [Fin.le_def, Fin.lt_def] at hlt ⊢; omega
          have h1 : mid j < s i := lt_of_lt_of_le hhi (hs.monotone hj1)
          have h2 : mid j < s i' := lt_trans h1 (hs (by simp [Fin.lt_def, i']))
          exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
        · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hlt) hji.symm
          have hi'j : i' ≤ j := by simp only [Fin.le_def, Fin.lt_def, i'] at hij ⊢; omega
          have h2 : s i' < mid j := lt_of_le_of_lt (hs.monotone hi'j) hlo
          have h1 : s i < mid j := lt_trans (hs (by simp [Fin.lt_def, i'])) h2
          exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
      have hrew : (U0.eval (s i) * v i) * (U0.eval (s i') * v i') =
          (U0.eval (s i) * U0.eval (s i')) * (v i * v i') := by ring
      rw [hrew, hprod_eq]
      by_cases hiS : i ∈ S
      · have hvi_neg : v i * v i' < 0 := (Finset.mem_filter.mp hiS).2.choose_spec
        have hUi_neg : (∏ j ∈ S, ((s i - mid j) * (s i' - mid j))) < 0 := by
          rw [← Finset.mul_prod_erase S _ hiS]
          have hneg : (s i - mid i) * (s i' - mid i) < 0 := by
            rcases hmid_btwn i hiS with ⟨_, hlo, hhi⟩
            exact mul_neg_of_neg_of_pos (sub_neg.mpr hlo) (sub_pos.mpr hhi)
          have hpos : 0 < ∏ j ∈ S.erase i, ((s i - mid j) * (s i' - mid j)) :=
            Finset.prod_pos fun j hj =>
              hother_pos j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
          exact mul_neg_of_neg_of_pos hneg hpos
        exact mul_pos_of_neg_of_neg hUi_neg hvi_neg
      · have hvi_pos : 0 < v i * v i' := by
          have hne : v i * v i' ≠ 0 := mul_ne_zero (hv i) (hv i')
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exfalso; apply hiS
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hi, hlt⟩
          · exact hgt
        have hUi_pos : 0 < ∏ j ∈ S, ((s i - mid j) * (s i' - mid j)) :=
          Finset.prod_pos fun j hj => hother_pos j hj (fun h => hiS (h ▸ hj))
        exact mul_pos hUi_pos hvi_pos
    -- By induction on i.1, U0(s i) * v i has the same sign as U0(s 0) * v 0
    have h0 : (⟨0, by omega⟩ : Fin r) = ⟨0, by omega⟩ := rfl
    have hsign_all : ∀ i : Fin r, 0 < (U0.eval (s ⟨0, by omega⟩) * v ⟨0, by omega⟩) *
        (U0.eval (s i) * v i) := by
      intro ⟨n, hn⟩
      induction n with
      | zero => exact mul_self_pos.mpr (mul_ne_zero (hU0_ne _) (hv _))
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hstep ⟨k, by omega⟩ hn
        have hprod := mul_pos h1 h2
        have hsq : 0 < (U0.eval (s ⟨k, by omega⟩) * v ⟨k, by omega⟩) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero (hU0_ne _) (hv _))
        have hrew : ((U0.eval (s ⟨0, by omega⟩) * v ⟨0, by omega⟩) *
              (U0.eval (s ⟨k, by omega⟩) * v ⟨k, by omega⟩)) *
            ((U0.eval (s ⟨k, by omega⟩) * v ⟨k, by omega⟩) *
              (U0.eval (s ⟨k + 1, hn⟩) * v ⟨k + 1, hn⟩)) =
            (U0.eval (s ⟨k, by omega⟩) * v ⟨k, by omega⟩) ^ 2 *
            ((U0.eval (s ⟨0, by omega⟩) * v ⟨0, by omega⟩) *
              (U0.eval (s ⟨k + 1, hn⟩) * v ⟨k + 1, hn⟩)) := by ring
        rw [hrew] at hprod
        exact pos_of_mul_pos_right hprod (le_of_lt hsq)
    by_cases hpos0 : 0 < U0.eval (s ⟨0, by omega⟩) * v ⟨0, by omega⟩
    · refine ⟨U0, hU0_deg, fun i => pos_of_mul_pos_right (hsign_all i) (le_of_lt hpos0)⟩
    · have hneg0 : U0.eval (s ⟨0, by omega⟩) * v ⟨0, by omega⟩ < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos0) (mul_ne_zero (hU0_ne _) (hv _))
      refine ⟨-U0, by rwa [natDegree_neg], fun i => ?_⟩
      rw [eval_neg, neg_mul]
      have hni : U0.eval (s i) * v i < 0 := neg_of_mul_pos_right (hsign_all i) (le_of_lt hneg0)
      linarith

/-- **Lemma L1.4 (Alternation & `m` distinct roots in `(0, 1)` for any minimax optimizer).** -/
theorem minimax_alternation_and_roots {k e h m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (he : e = 0 ∨ e = 1) (hh : h = 2 ∨ h = 4)
    {Qstar : ℝ[X]} (hmon : Qstar.Monic) (hdeg : Qstar.natDegree = m)
    (hmin : ∀ Q : ℝ[X], Q.Monic → Q.natDegree = m → supF k e h Qstar ≤ supF k e h Q) :
    let L := supF k e h Qstar
    0 < L ∧
    ∃ (c : Fin (m + 1) → ℝ) (y : Fin m → ℝ),
      StrictMono c ∧ StrictMono y ∧
      (∀ i : Fin (m + 1), 0 < c i ∧ c i ≤ 1 ∧ (e = 1 → c i < 1) ∧
        (Fpoly k e h Qstar).eval (c i) = L) ∧
      (∀ i : Fin m, c i.castSucc < y i ∧ y i < c i.succ) ∧
      Qstar = ∏ i : Fin m, (X - C (y i)) := by
  intro L
  have hL_pos : 0 < L := supF_pos_of_monic hh hmon hdeg
  -- Contact set C = {t ∈ [0, 1] | F_{Q*}(t) = L} is finite and nonempty
  have hFL_ne : Fpoly k e h Qstar - C L ≠ 0 := by
    intro h0
    have hev := congrArg (eval 0) h0
    simp [Fpoly, zero_pow (show k ≠ 0 by omega)] at hev
    linarith
  let Cfin : Finset ℝ :=
    (Fpoly k e h Qstar - C L).roots.toFinset.filter (fun t => t ∈ Set.Icc (0 : ℝ) 1)
  have hmem_Cfin : ∀ t : ℝ, t ∈ Cfin ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ (Fpoly k e h Qstar).eval t = L := by
    intro t
    simp only [Cfin, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hFL_ne, IsRoot,
               eval_sub, eval_C, sub_eq_zero]
    tauto
  have hC_nonempty : Cfin.Nonempty := by
    obtain ⟨t0, ht0, hmax, _⟩ := exists_max_Fpoly k e h Qstar
    exact ⟨t0, (hmem_Cfin t0).mpr ⟨ht0, hmax⟩⟩
  have hC_props : ∀ t ∈ Cfin, 0 < t ∧ t ≤ 1 ∧ (e = 1 → t < 1) ∧ Qstar.eval t ≠ 0 := by
    intro t ht
    obtain ⟨htIcc, hFt⟩ := (hmem_Cfin t).mp ht
    have ht_pos : 0 < t := by
      refine lt_of_le_of_ne htIcc.1 ?_
      intro h0
      rw [← h0] at hFt
      simp [Fpoly, zero_pow (show k ≠ 0 by omega)] at hFt
      linarith
    have he1 : e = 1 → t < 1 := by
      intro heq
      refine lt_of_le_of_ne htIcc.2 ?_
      intro h1
      rw [h1, heq] at hFt
      simp [Fpoly] at hFt
      linarith
    have hQt : Qstar.eval t ≠ 0 := by
      intro h0
      have : (Fpoly k e h Qstar).eval t = 0 := by
        unfold Fpoly; simp [h0, zero_pow (show h ≠ 0 by omega)]
      linarith
    exact ⟨ht_pos, htIcc.2, he1, hQt⟩
  -- Enumerate Cfin strictly increasingly
  let r := Cfin.card
  have hr : 1 ≤ r := Finset.Nonempty.card_pos hC_nonempty
  let s : Fin r → ℝ := fun i => Cfin.orderEmbOfFin rfl i
  have hs_mono : StrictMono s := (Cfin.orderEmbOfFin rfl).strictMono
  have hs_mem : ∀ i : Fin r, s i ∈ Cfin := fun i => Cfin.orderEmbOfFin_mem rfl i
  let v : Fin r → ℝ := fun i => Qstar.eval (s i)
  have hv_ne : ∀ i : Fin r, v i ≠ 0 := fun i => (hC_props (s i) (hs_mem i)).2.2.2
  -- Apply sign_alternation_dichotomy
  rcases sign_alternation_dichotomy (m := m) hr s hs_mono v hv_ne with
    ⟨idx, hidx_mono, halt⟩ | ⟨U, hUdeg, hUpos⟩
  · -- Case 1: m + 1 alternating contacts → m roots by IVT!
    let c : Fin (m + 1) → ℝ := fun i => s (idx i)
    have hc_mono : StrictMono c := hs_mono.comp hidx_mono
    have hc_props : ∀ i : Fin (m + 1), 0 < c i ∧ c i ≤ 1 ∧ (e = 1 → c i < 1) ∧
        (Fpoly k e h Qstar).eval (c i) = L := by
      intro i
      have hmem := hs_mem (idx i)
      have hp := hC_props (c i) hmem
      exact ⟨hp.1, hp.2.1, hp.2.2.1, ((hmem_Cfin (c i)).mp hmem).2⟩
    have hex_y : ∀ i : Fin m, ∃ y : ℝ, c i.castSucc < y ∧ y < c i.succ ∧ Qstar.eval y = 0 := by
      intro i
      have hlt : c i.castSucc < c i.succ := hc_mono Fin.castSucc_lt_succ
      have hprod : Qstar.eval (c i.castSucc) * Qstar.eval (c i.succ) < 0 := halt i
      have hcont : ContinuousOn (fun t => Qstar.eval t) (Set.Icc (c i.castSucc) (c i.succ)) :=
        (poly_continuous Qstar).continuousOn
      rcases lt_or_gt_of_ne (hv_ne (idx i.castSucc)) with hneg | hpos
      · have hpos2 : 0 < Qstar.eval (c i.succ) := by nlinarith
        have hmem0 : (0 : ℝ) ∈ Set.Ioo (Qstar.eval (c i.castSucc)) (Qstar.eval (c i.succ)) :=
          ⟨hneg, hpos2⟩
        obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo (le_of_lt hlt) hcont hmem0
        exact ⟨y, hy.1, hy.2, hy0⟩
      · have hneg2 : Qstar.eval (c i.succ) < 0 := by nlinarith
        have hmem0 : (0 : ℝ) ∈ Set.Ioo (Qstar.eval (c i.succ)) (Qstar.eval (c i.castSucc)) :=
          ⟨hneg2, hpos⟩
        obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo' (le_of_lt hlt) hcont hmem0
        exact ⟨y, hy.1, hy.2, hy0⟩
    choose y hy_lo hy_hi hy_root using hex_y
    have hy_mono : StrictMono y := by
      intro a b hab
      have hle : c a.succ ≤ c b.castSucc := hc_mono.monotone (by
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
      exact lt_of_lt_of_le (hy_hi a) (le_trans hle (le_of_lt (hy_lo b)))
    -- Since Qstar is monic of deg m and vanishes at m distinct y_i, Qstar = ∏ (X - C (y i))!
    have hQ_fac : Qstar = ∏ i : Fin m, (X - C (y i)) := by
      let P : ℝ[X] := ∏ i : Fin m, (X - C (y i))
      have hPmon : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
      have hPdeg : P.natDegree = m := by
        rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]
        simp
      have hdiff_deg : (Qstar - P).natDegree ≤ m - 1 := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        rw [coeff_sub]
        by_cases hjm : j = m
        · rw [hjm]
          have hQm : Qstar.coeff m = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
          have hPm : P.coeff m = 1 := by rw [← hPdeg]; exact hPmon.leadingCoeff
          rw [hQm, hPm, sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
      have hm_eq : (m - 1) + 1 = m := by omega
      have hzero : Qstar - P = 0 := by
        let y' : Fin ((m - 1) + 1) → ℝ := fun k' => y (k'.cast hm_eq)
        refine poly_eq_zero_of_roots (x := y') hdiff_deg (fun a b h => Fin.ext (by
          have := congrArg Fin.val (hy_mono.injective h); simpa using this)) fun k' => ?_
        rw [eval_sub, hy_root (k'.cast hm_eq)]
        have hP0 : P.eval (y (k'.cast hm_eq)) = 0 := by
          unfold P; rw [eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ (k'.cast hm_eq)) (by simp)
        simp [y', hP0]
      exact sub_eq_zero.mp hzero
    exact ⟨hL_pos, c, y, hc_mono, hy_mono, hc_props, fun i => ⟨hy_lo i, hy_hi i⟩, hQ_fac⟩
  · -- Case 2: U with deg U < m and U(t) * Q*(t) > 0 on Cfin → contradict minimality!
    exfalso
    -- δ1 := min_{i : Fin r} (Q*(s i) * U(s i)) > 0
    have hne_fin : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let prodVal : Fin r → ℝ := fun i => Qstar.eval (s i) * U.eval (s i)
    let δ1 : ℝ := (Finset.univ.image prodVal).min' (hne_fin.image prodVal)
    have hδ1_pos : 0 < δ1 := by
      have hmem := Finset.min'_mem (Finset.univ.image prodVal) (hne_fin.image prodVal)
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      show 0 < (Finset.univ.image prodVal).min' (hne_fin.image prodVal)
      rw [← hi]; simp only [prodVal]; linarith [hUpos i]
    have hδ1_le : ∀ t ∈ Cfin, δ1 ≤ Qstar.eval t * U.eval t := by
      intro t ht
      have hmem_range : t ∈ Set.range s := by
        rw [Finset.range_orderEmbOfFin]; exact ht
      rcases hmem_range with ⟨i, rfl⟩
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem prodVal (Finset.mem_univ i))
    -- Open set V = {t | δ1 / 2 < Q*(t) * U(t)} contains Cfin
    let V : Set ℝ := { t : ℝ | δ1 / 2 < Qstar.eval t * U.eval t }
    have hV_open : IsOpen V :=
      isOpen_lt continuous_const ((poly_continuous Qstar).mul (poly_continuous U))
    let K : Set ℝ := Set.Icc (0 : ℝ) 1 \ V
    have hK_comp : IsCompact K := isCompact_Icc.diff hV_open
    -- On K, F_{Q*} is bounded by some LK < L
    have hLK : ∃ LK : ℝ, LK < L ∧ ∀ t ∈ K, (Fpoly k e h Qstar).eval t ≤ LK := by
      by_cases hKe : K.Nonempty
      · obtain ⟨tK, htK, hmaxK⟩ :=
          hK_comp.exists_isMaxOn hKe (poly_continuous (Fpoly k e h Qstar)).continuousOn
        have hltK : (Fpoly k e h Qstar).eval tK < L := by
          have hle := eval_Fpoly_le_supF k e h Qstar htK.1
          refine lt_of_le_of_ne hle ?_
          intro heq
          have htK_C : tK ∈ Cfin := (hmem_Cfin tK).mpr ⟨htK.1, heq⟩
          have hge := hδ1_le tK htK_C
          exact htK.2 (by show δ1 / 2 < Qstar.eval tK * U.eval tK; linarith)
        exact ⟨(Fpoly k e h Qstar).eval tK, hltK, fun t ht => hmaxK ht⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKe
        exact ⟨0, hL_pos, fun t ht => by simp [hKe] at ht⟩
    obtain ⟨LK, hLK_lt, hLK_le⟩ := hLK
    -- Uniform bounds on |Q*(t)| and |U(t)| on [0, 1]
    obtain ⟨tQ, _, hmaxQ⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      (continuous_abs.comp (poly_continuous Qstar)).continuousOn
    obtain ⟨tU, _, hmaxU⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      (continuous_abs.comp (poly_continuous U)).continuousOn
    let MQ : ℝ := |Qstar.eval tQ| + 1
    let MU : ℝ := |U.eval tU| + 1
    have hMQ_nn : 0 ≤ MQ := by dsimp [MQ]; positivity
    have hMU_nn : 0 ≤ MU := by dsimp [MU]; positivity
    have hMQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Qstar.eval t| ≤ MQ := fun t ht => by
      have := hmaxQ ht; dsimp at this; linarith
    have hMU : ∀ t ∈ Set.Icc (0 : ℝ) 1, |U.eval t| ≤ MU := fun t ht => by
      have := hmaxU ht; dsimp at this; linarith
    let B : ℝ := MQ + MU
    let Clip : ℝ := (h : ℝ) * B ^ (h - 1) * MU + 1
    have hClip_pos : 0 < Clip := by positivity
    -- Pick small ε > 0
    let ε : ℝ := min (min 1 (δ1 / (2 * MU ^ 2))) ((L - LK) / (2 * Clip))
    have hε_pos : 0 < ε := by
      refine lt_min (lt_min zero_lt_one ?_) ?_
      · exact div_pos hδ1_pos (by positivity)
      · exact div_pos (by linarith) (by positivity)
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ δ1 / (2 * MU ^ 2) := (min_le_left _ _).trans (min_le_right _ _)
    have hε3 : ε ≤ (L - LK) / (2 * Clip) := min_le_right _ _
    let Qε : ℝ[X] := Qstar - C ε * U
    have hQε_deg : Qε.natDegree = m := by
      have hU_lt : (C ε * U).natDegree < Qstar.natDegree := by
        rw [hdeg]; exact (natDegree_C_mul_le _ _).trans_lt hUdeg
      have hsub : Qε = Qstar + -(C ε * U) := sub_eq_add_neg _ _
      rw [hsub, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg]), hdeg]
    have hQε_mon : Qε.Monic := by
      have hU_lt : (C ε * U).natDegree < m := (natDegree_C_mul_le _ _).trans_lt hUdeg
      rw [Monic, leadingCoeff, hQε_deg]
      unfold Qε
      rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hU_lt, sub_zero, ← hdeg]
      exact hmon.leadingCoeff
    -- Show ∀ t ∈ [0, 1], F_{Qε}(t) < L
    have hstrict : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Fpoly k e h Qε).eval t < L := by
      intro t ht
      by_cases htV : t ∈ V
      · -- On V: Q*(t) * U(t) > δ1 / 2 and ε * U(t)^2 ≤ δ1 / 2 < 2 Q*(t) U(t)
        have hQU : δ1 / 2 < Qstar.eval t * U.eval t := htV
        have hεU2 : ε * (U.eval t) ^ 2 ≤ δ1 / 2 := by
          have hU2 : (U.eval t) ^ 2 ≤ MU ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hMU_nn]; exact hMU t ht)
          have h1 : ε * (U.eval t) ^ 2 ≤ ε * MU ^ 2 := mul_le_mul_of_nonneg_left hU2 (le_of_lt hε_pos)
          have h2 : ε * MU ^ 2 ≤ δ1 / 2 := by
            have hMU2_pos : 0 < 2 * MU ^ 2 := by positivity
            have := (le_div_iff₀ hMU2_pos).mp hε2
            linarith
          linarith
        have hsq_lt : (Qε.eval t) ^ 2 < (Qstar.eval t) ^ 2 := by
          have hval : Qε.eval t = Qstar.eval t - ε * U.eval t := by simp [Qε]
          rw [hval]
          have hdiff : (Qstar.eval t - ε * U.eval t) ^ 2 - (Qstar.eval t) ^ 2 =
              ε * (ε * (U.eval t) ^ 2 - 2 * (Qstar.eval t * U.eval t)) := by ring
          nlinarith
        have hpow_lt : (Qε.eval t) ^ h < (Qstar.eval t) ^ h := by
          rcases hh with rfl | rfl
          · exact hsq_lt
          · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul]
            nlinarith [sq_nonneg (Qε.eval t), sq_nonneg (Qstar.eval t)]
        have hw_nn : 0 ≤ t ^ k * (t - 1) ^ (2 * e) := by
          have h0 : 0 ≤ t := ht.1
          have h1 : 0 ≤ (t - 1) ^ (2 * e) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) e
          positivity
        by_cases hw0 : t ^ k * (t - 1) ^ (2 * e) = 0
        · unfold Fpoly; simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
          rw [hw0, zero_mul]; exact hL_pos
        · have hw_pos : 0 < t ^ k * (t - 1) ^ (2 * e) := lt_of_le_of_ne hw_nn (Ne.symm hw0)
          have hlt : (Fpoly k e h Qε).eval t < (Fpoly k e h Qstar).eval t := by
            unfold Fpoly; simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
            exact mul_lt_mul_of_pos_left hpow_lt hw_pos
          exact lt_of_lt_of_le hlt (eval_Fpoly_le_supF k e h Qstar ht)
      · -- On K = [0, 1] \ V: F_{Q*}(t) ≤ LK and |F_{Qε}(t) - F_{Q*}(t)| ≤ Clip * ε < L - LK
        have htK : t ∈ K := ⟨ht, htV⟩
        have hF_bd := Fpoly_diff_bound k e h hh Qε Qstar B (by positivity)
          (fun s hs => by
            have hval : Qε.eval s = Qstar.eval s - ε * U.eval s := by simp [Qε]
            rw [hval]
            calc |Qstar.eval s - ε * U.eval s| ≤ |Qstar.eval s| + |ε * U.eval s| := abs_sub _ _
              _ = |Qstar.eval s| + ε * |U.eval s| := by rw [abs_mul, abs_of_pos hε_pos]
              _ ≤ MQ + 1 * MU := add_le_add (hMQ s hs) (mul_le_mul hε1 (hMU s hs) (abs_nonneg _) zero_le_one)
              _ = B := by ring)
          (fun s hs => (hMQ s hs).trans (by linarith [show 0 ≤ MU by positivity]))
          (ε * MU)
          (fun s hs => by
            have hval : Qε.eval s - Qstar.eval s = -(ε * U.eval s) := by simp [Qε]
            rw [hval, abs_neg, abs_mul, abs_of_pos hε_pos]
            exact mul_le_mul_of_nonneg_left (hMU s hs) (le_of_lt hε_pos))
          t ht
        have hlip : (h : ℝ) * B ^ (h - 1) * (ε * MU) ≤ Clip * ε := by
          have : (h : ℝ) * B ^ (h - 1) * (ε * MU) = ((h : ℝ) * B ^ (h - 1) * MU) * ε := by ring
          rw [this]; nlinarith
        have hstep : Clip * ε < L - LK := by
          have h2 : 0 < 2 * Clip := by positivity
          have := (le_div_iff₀ h2).mp hε3
          linarith
        have habs := (abs_le.mp hF_bd).2
        have hKt := hLK_le t htK
        linarith
    obtain ⟨tε, htε, hmaxε, _⟩ := exists_max_Fpoly k e h Qε
    have hsup_lt : supF k e h Qε < L := by rw [← hmaxε]; exact hstrict tε htε
    have hmin_le := hmin Qε hQε_mon hQε_deg
    linarith

/-! ## 4. Rolle Peak Structure (Lemma L1.6) -/

/-- Helper: `deriv (fun t => P.eval t) t = (derivative P).eval t`. -/
lemma deriv_poly_eval (P : ℝ[X]) (t : ℝ) :
    deriv (fun x : ℝ => P.eval x) t = (derivative P).eval t :=
  (P.hasDerivAt t).deriv

/-- Helper: if `P : ℝ[X]` has `natDegree = d`, `leadingCoeff = a`, and vanishes at `d`
    distinct points `p : Fin d → ℝ`, then `P = C a * ∏ j, (X - C (p j))`. -/
lemma poly_eq_C_mul_prod_of_roots {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = d)
    {p : Fin d → ℝ} (hp : Function.Injective p) (hroots : ∀ j : Fin d, P.eval (p j) = 0) :
    P = C P.leadingCoeff * ∏ j : Fin d, (X - C (p j)) := by
  let R : ℝ[X] := C P.leadingCoeff * ∏ j : Fin d, (X - C (p j))
  by_cases hd0 : d = 0
  · subst hd0
    have hP0 := eq_C_of_natDegree_eq_zero hdeg
    simp [leadingCoeff, hdeg, ← hP0]
  · have hprod_mon : (∏ j : Fin d, (X - C (p j))).Monic :=
      monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (p j)
    have hprod_deg : (∏ j : Fin d, (X - C (p j))).natDegree = d := by
      rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (p j)]; simp
    have hdiff_deg : (P - R).natDegree ≤ d - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [coeff_sub]
      by_cases hid : i = d
      · rw [hid]
        have hPtop : P.coeff d = P.leadingCoeff := by rw [leadingCoeff, hdeg]
        have hRtop : R.coeff d = P.leadingCoeff := by
          let prodP : ℝ[X] := ∏ j : Fin d, (X - C (p j))
          have hpm : prodP.coeff d = 1 := by
            simpa [leadingCoeff, prodP, hprod_deg] using hprod_mon.leadingCoeff
          show (C P.leadingCoeff * prodP).coeff d = P.leadingCoeff
          rw [coeff_C_mul, hpm, mul_one]
        rw [hPtop, hRtop, sub_self]
      · have hgt : d < i := by omega
        have hRdeg : R.natDegree ≤ d := (natDegree_C_mul_le _ _).trans (by rw [hprod_deg])
        rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    have hd_eq : (d - 1) + 1 = d := by omega
    have hzero : P - R = 0 := by
      let p' : Fin ((d - 1) + 1) → ℝ := fun k' => p (k'.cast hd_eq)
      refine poly_eq_zero_of_roots (x := p') hdiff_deg (fun a b h => Fin.ext (by
        have := congrArg Fin.val (hp h); simpa using this)) fun k' => ?_
      rw [eval_sub, hroots (k'.cast hd_eq)]
      have hR0 : R.eval (p (k'.cast hd_eq)) = 0 := by
        unfold R; rw [eval_mul, eval_prod]
        rw [Finset.prod_eq_zero (Finset.mem_univ (k'.cast hd_eq)) (by simp), mul_zero]
      simp [p', hR0]
    exact sub_eq_zero.mp hzero

/-- **Lemma L1.6 (Complete Rolle peak structure for ANY monic `Q` with `m` distinct roots in `(0, 1)`).** -/
theorem rolle_peak_structure {k e h m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (he : e = 0 ∨ e = 1) (hh : h = 2 ∨ h = 4)
    {y : Fin m → ℝ} (hy_mono : StrictMono y) (hy_Ioo : ∀ i : Fin m, 0 < y i ∧ y i < 1) :
    let Q : ℝ[X] := ∏ i : Fin m, (X - C (y i))
    let N : ℕ := k + h * m + 2 * e
    ∃ p : Fin (m + e) → ℝ,
      StrictMono p ∧
      (∀ j : Fin (m + e), 0 < p j ∧ p j < 1) ∧
      (∀ i : Fin m, p ⟨i.1, by omega⟩ < y i) ∧
      (∀ i : Fin m, (hi : i.1 + 1 < m + e) → y i < p ⟨i.1 + 1, hi⟩) ∧
      Dpoly k e h Q = C (N : ℝ) * ∏ j : Fin (m + e), (X - C (p j)) ∧
      (let x : Fin (m + 1) → ℝ := fun i =>
        if hi : i.1 < m + e then p ⟨i.1, hi⟩ else 1
       StrictMono x ∧
       (∀ i : Fin (m + 1), 0 < x i ∧ x i ≤ 1) ∧
       (∀ i : Fin m, x i.castSucc < y i ∧ y i < x i.succ) ∧
       (e = 0 → x ⟨m, Nat.lt_succ_self m⟩ = 1) ∧
       (∀ i : Fin (m + 1), 0 < (Fpoly k e h Q).eval (x i)) ∧
       (∀ i : Fin (m + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * (Q.eval (x i) / Q.eval 0)) ∧
       (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin (m + 1),
         (Fpoly k e h Q).eval t ≤ (Fpoly k e h Q).eval (x i)) ∧
       -- Unique maximizer on each closed gap:
       (∀ t ∈ Set.Icc (0 : ℝ) (y ⟨0, by omega⟩),
         (Fpoly k e h Q).eval t ≤ (Fpoly k e h Q).eval (x ⟨0, Nat.zero_lt_succ m⟩)) ∧
       (∀ (i : Fin m) (hi : i.1 + 1 < m), ∀ t ∈ Set.Icc (y i) (y ⟨i.1 + 1, hi⟩),
         (Fpoly k e h Q).eval t ≤ (Fpoly k e h Q).eval (x ⟨i.1 + 1, by omega⟩)) ∧
       (∀ t ∈ Set.Icc (y ⟨m - 1, by omega⟩) 1,
         (Fpoly k e h Q).eval t ≤ (Fpoly k e h Q).eval (x ⟨m, Nat.lt_succ_self m⟩))) := by
  intro Q N
  have hQmon : Q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hQdeg : Q.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]; simp
  have hDdeg := Dpoly_natDegree_leadingCoeff (k := k) (e := e) (h := h) hk he hQmon hQdeg
  have hF' := derivative_Fpoly (e := e) (h := h) hk he (by omega) Q
  -- Helper: gap endpoints a_j < b_j for j : Fin (m + e)
  let gapLo : Fin (m + e) → ℝ := fun j =>
    if hj : j.1 = 0 then 0 else y ⟨j.1 - 1, by omega⟩
  let gapHi : Fin (m + e) → ℝ := fun j =>
    if hj : j.1 < m then y ⟨j.1, hj⟩ else 1
  have hgap_lt : ∀ j : Fin (m + e), gapLo j < gapHi j := by
    intro j; simp only [gapLo, gapHi]
    split_ifs with h1 h2 h2
    · exact (hy_Ioo ⟨j.1, h2⟩).1
    · exact zero_lt_one
    · exact hy_mono (by simp only [Fin.lt_def]; omega)
    · exact (hy_Ioo ⟨j.1 - 1, by omega⟩).2
  have hgap_zero : ∀ j : Fin (m + e),
      (Fpoly k e h Q).eval (gapLo j) = 0 ∧ (Fpoly k e h Q).eval (gapHi j) = 0 := by
    intro j
    have hFy : ∀ i : Fin m, (Fpoly k e h Q).eval (y i) = 0 := by
      intro i
      have hQi : Q.eval (y i) = 0 := by
        unfold Q; rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      unfold Fpoly; simp [hQi, zero_pow (show h ≠ 0 by omega)]
    constructor
    · simp only [gapLo]
      split_ifs with h1
      · unfold Fpoly; simp [zero_pow (show k ≠ 0 by omega)]
      · exact hFy _
    · simp only [gapHi]
      split_ifs with h2
      · exact hFy _
      · have he1 : e = 1 := by omega
        unfold Fpoly; rw [he1]; simp
  -- Apply Rolle's theorem on each open gap (gapLo j, gapHi j)
  have hW_ne : ∀ (j : Fin (m + e)) (t : ℝ), gapLo j < t → t < gapHi j →
      (Wpoly k e h Q).eval t ≠ 0 := by
    intro j t ht1 ht2
    have ht0 : 0 < t := by
      simp only [gapLo] at ht1
      split_ifs at ht1 with h1
      · exact ht1
      · exact lt_trans (hy_Ioo _).1 ht1
    have ht1' : t < 1 := by
      simp only [gapHi] at ht2
      split_ifs at ht2 with h2
      · exact lt_trans ht2 (hy_Ioo _).2
      · exact ht2
    have hQt : Q.eval t ≠ 0 := by
      unfold Q; rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      simp only [eval_sub, eval_X, eval_C]
      intro h0
      have hty : t = y i := sub_eq_zero.mp h0
      subst hty
      by_cases hij : i.1 < j.1
      · simp only [gapLo] at ht1
        have hj0 : j.1 ≠ 0 := by omega
        simp only [hj0, ↓reduceDIte] at ht1
        have hle : y i ≤ y ⟨j.1 - 1, by omega⟩ := hy_mono.monotone (by simp only [Fin.le_def]; omega)
        linarith
      · simp only [gapHi] at ht2
        have hjm : j.1 < m := by omega
        simp only [hjm, ↓reduceDIte] at ht2
        have hle : y ⟨j.1, hjm⟩ ≤ y i := hy_mono.monotone (by simp only [Fin.le_def]; omega)
        linarith
    unfold Wpoly
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht0.ne') (pow_ne_zero _ (by linarith)))
      (pow_ne_zero _ hQt)
  have hex_p : ∀ j : Fin (m + e), ∃ pj : ℝ, gapLo j < pj ∧ pj < gapHi j ∧ (Dpoly k e h Q).eval pj = 0 := by
    intro j
    obtain ⟨pj, hpj_mem, hpj_deriv⟩ := exists_deriv_eq_zero (hgap_lt j)
      (poly_continuous (Fpoly k e h Q)).continuousOn
      ((hgap_zero j).1.trans (hgap_zero j).2.symm)
    rw [deriv_poly_eval, hF', eval_mul] at hpj_deriv
    have hDp : (Dpoly k e h Q).eval pj = 0 :=
      (mul_eq_zero.mp hpj_deriv).resolve_left (hW_ne j pj hpj_mem.1 hpj_mem.2)
    exact ⟨pj, hpj_mem.1, hpj_mem.2, hDp⟩
  choose p hp_lo hp_hi hp_root using hex_p
  have hp_lt_y : ∀ i : Fin m, p ⟨i.1, by omega⟩ < y i := by
    intro i
    have := hp_hi ⟨i.1, by omega⟩
    simpa [gapHi, i.2] using this
  have hy_lt_p : ∀ i : Fin m, (hi : i.1 + 1 < m + e) → y i < p ⟨i.1 + 1, hi⟩ := by
    intro i hi
    have := hp_lo ⟨i.1 + 1, hi⟩
    simpa [gapLo] using this
  have hp_Ioo : ∀ j : Fin (m + e), 0 < p j ∧ p j < 1 := by
    intro j
    have hlo := hp_lo j
    have hhi := hp_hi j
    constructor
    · simp only [gapLo] at hlo
      split_ifs at hlo with h1
      · exact hlo
      · exact lt_trans (hy_Ioo _).1 hlo
    · simp only [gapHi] at hhi
      split_ifs at hhi with h2
      · exact lt_trans hhi (hy_Ioo _).2
      · exact hhi
  have hp_mono : StrictMono p := by
    intro a b hab
    have ham : a.1 < m := by omega
    have h1 : p a < y ⟨a.1, ham⟩ := hp_lt_y ⟨a.1, ham⟩
    have h2 : y ⟨a.1, ham⟩ ≤ y ⟨b.1 - 1, by omega⟩ :=
      hy_mono.monotone (by simp only [Fin.le_def]; omega)
    have h3 : y ⟨b.1 - 1, by omega⟩ < p b := by
      have := hp_lo b
      have hb0 : b.1 ≠ 0 := by omega
      simpa [gapLo, hb0] using this
    linarith
  have hD_fac : Dpoly k e h Q = C (N : ℝ) * ∏ j : Fin (m + e), (X - C (p j)) := by
    have := poly_eq_C_mul_prod_of_roots hDdeg.1 hp_mono.injective hp_root
    rwa [hDdeg.2] at this
  -- Define the m + 1 peak points x
  let x : Fin (m + 1) → ℝ := fun i => if hi : i.1 < m + e then p ⟨i.1, hi⟩ else 1
  have hx_lt_y : ∀ i : Fin m, x i.castSucc < y i := by
    intro i
    simp only [x, Fin.val_castSucc, show i.1 < m + e by omega, ↓reduceDIte]
    exact hp_lt_y i
  have hy_lt_x : ∀ i : Fin m, y i < x i.succ := by
    intro i
    simp only [x, Fin.val_succ]
    split_ifs with hi
    · exact hy_lt_p i hi
    · exact (hy_Ioo i).2
  have hx_mono : StrictMono x := by
    intro a b hab
    have ham : a.1 < m := by omega
    have h1 : x a < y ⟨a.1, ham⟩ := hx_lt_y ⟨a.1, ham⟩
    have h2 : y ⟨a.1, ham⟩ ≤ y ⟨b.1 - 1, by omega⟩ :=
      hy_mono.monotone (by simp only [Fin.le_def]; omega)
    have h3 : y ⟨b.1 - 1, by omega⟩ < x b := by
      have hb_eq : (⟨b.1 - 1, by omega⟩ : Fin m).succ = b := Fin.ext (by simp; omega)
      have h := hy_lt_x ⟨b.1 - 1, by omega⟩
      rwa [hb_eq] at h
    linarith
  have hx_Ioc : ∀ i : Fin (m + 1), 0 < x i ∧ x i ≤ 1 := by
    intro i
    simp only [x]
    split_ifs with hi
    · exact ⟨(hp_Ioo _).1, le_of_lt (hp_Ioo _).2⟩
    · exact ⟨zero_lt_one, le_rfl⟩
  have hx_e0 : e = 0 → x ⟨m, Nat.lt_succ_self m⟩ = 1 := by
    intro he0; simp [x, he0]
  -- Helper: Q(x i) ≠ 0 and exact sign (-1)^i * (Q(x i) / Q(0)) > 0
  have hQ_sign : ∀ i : Fin (m + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * (Q.eval (x i) / Q.eval 0) := by
    intro i
    have hQ0 : Q.eval 0 = ∏ j : Fin m, (-y j) := by
      unfold Q; rw [eval_prod]; refine Finset.prod_congr rfl fun j _ => by simp
    have hQxi : Q.eval (x i) = ∏ j : Fin m, (x i - y j) := by
      unfold Q; rw [eval_prod]; refine Finset.prod_congr rfl fun j _ => by simp
    rw [hQxi, hQ0, ← Finset.prod_div_distrib]
    -- Split Fin m into j < i (card = i, factor = (x i - y j)/(-y j) < 0) and j ≥ i (factor = (x i - y j)/(-y j) > 0)
    let sLt : Finset (Fin m) := Finset.univ.filter fun j => j.1 < i.1
    let sGe : Finset (Fin m) := Finset.univ.filter fun j => i.1 ≤ j.1
    have hdisj : Disjoint sLt sGe := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    have hunion : sLt ∪ sGe = Finset.univ := by
      ext j
      simp only [sLt, sGe, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge j.1 i.1
    have hcard : sLt.card = i.1 := by
      have hbij : sLt = Finset.image (fun l : Fin i.1 => (⟨l.1, by have hl' := l.2; have hi' := i.2; omega⟩ : Fin m)) Finset.univ := by
        ext j
        simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨l, hl⟩ => hl ▸ l.2⟩
      rw [hbij, Finset.card_image_of_injective, Finset.card_fin]
      intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
    rw [← hunion, Finset.prod_union hdisj, ← mul_assoc]
    have h1 : 0 < (-1 : ℝ) ^ (i : ℕ) * ∏ j ∈ sLt, (x i - y j) / (-y j) := by
      have heq : (-1 : ℝ) ^ (i : ℕ) * ∏ j ∈ sLt, (x i - y j) / (-y j) =
          ∏ j ∈ sLt, (x i - y j) / y j := by
        rw [← hcard, ← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by ring
      rw [heq]
      refine Finset.prod_pos fun j hj => ?_
      have hji : j.1 < i.1 := (Finset.mem_filter.mp hj).2
      have hy_lt : y j < x i := lt_of_lt_of_le (hy_lt_x j)
        (hx_mono.monotone (by simp only [Fin.le_def, Fin.val_succ]; omega))
      exact div_pos (sub_pos.mpr hy_lt) (hy_Ioo j).1
    have h2 : 0 < ∏ j ∈ sGe, (x i - y j) / (-y j) := by
      refine Finset.prod_pos fun j hj => ?_
      have hij : i.1 ≤ j.1 := (Finset.mem_filter.mp hj).2
      have hx_lt : x i < y j := lt_of_le_of_lt
        (hx_mono.monotone (by simp only [Fin.le_def, Fin.val_castSucc]; omega)) (hx_lt_y j)
      have hrew : (x i - y j) / (-y j) = (y j - x i) / y j := by ring
      rw [hrew]
      exact div_pos (sub_pos.mpr hx_lt) (hy_Ioo j).1
    exact mul_pos h1 h2
  have hQxi_ne : ∀ i : Fin (m + 1), Q.eval (x i) ≠ 0 := by
    intro i h0
    have := hQ_sign i
    rw [h0, zero_div, mul_zero] at this
    exact lt_irrefl 0 this
  have hFxi_pos : ∀ i : Fin (m + 1), 0 < (Fpoly k e h Q).eval (x i) := by
    intro i
    unfold Fpoly; simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    have hxi := hx_Ioc i
    have h1 : 0 < (x i - 1) ^ (2 * e) := by
      rcases he with rfl | rfl
      · simp
      · have hlt1 : x i < 1 := by
          simp only [x, show i.1 < m + 1 from i.2, ↓reduceDIte]
          exact (hp_Ioo _).2
        rw [show 2 * 1 = 2 from rfl]; exact sq_pos_of_ne_zero (by linarith)
    have h2 : 0 < (Q.eval (x i)) ^ h := by
      rcases hh with rfl | rfl
      · exact sq_pos_of_ne_zero (hQxi_ne i)
      · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
        exact sq_pos_of_ne_zero (sq_pos_of_ne_zero (hQxi_ne i)).ne'
    exact mul_pos (mul_pos (pow_pos hxi.1 k) h1) h2
  -- Key lemma: if t ∈ (0, 1) is a local max of Fpoly and F(t) > 0, then t = p j for some j!
  have hmax_is_root : ∀ (a b : ℝ) (hab : a < b), 0 ≤ a → b ≤ 1 →
      (∀ t ∈ Set.Ioo a b, (Wpoly k e h Q).eval t ≠ 0) →
      ∀ t0 ∈ Set.Ioo a b, IsMaxOn (fun t => (Fpoly k e h Q).eval t) (Set.Icc a b) t0 →
        ∃ j : Fin (m + e), t0 = p j := by
    intro a b _ _ _ hW t0 ht0 hmax
    have hloc : IsLocalMax (fun t => (Fpoly k e h Q).eval t) t0 :=
      hmax.isLocalMax (Icc_mem_nhds ht0.1 ht0.2)
    have hder : deriv (fun t => (Fpoly k e h Q).eval t) t0 = 0 := hloc.deriv_eq_zero
    rw [deriv_poly_eval, hF', eval_mul] at hder
    have hD0 : (Dpoly k e h Q).eval t0 = 0 := (mul_eq_zero.mp hder).resolve_left (hW t0 ht0)
    rw [hD_fac, eval_mul, eval_C, eval_prod] at hD0
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod0 := (mul_eq_zero.mp hD0).resolve_left hN_ne
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact ⟨j, sub_eq_zero.mp (by simpa using hj)⟩
  -- Maximum on each gap [gapLo j, gapHi j] is attained at p j
  have hmax_gap : ∀ j : Fin (m + e), ∀ t ∈ Set.Icc (gapLo j) (gapHi j),
      (Fpoly k e h Q).eval t ≤ (Fpoly k e h Q).eval (p j) := by
    intro j
    obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (le_of_lt (hgap_lt j)))
      (poly_continuous (Fpoly k e h Q)).continuousOn
    have hpj_mem : p j ∈ Set.Icc (gapLo j) (gapHi j) := ⟨le_of_lt (hp_lo j), le_of_lt (hp_hi j)⟩
    have hFt0_pos : 0 < (Fpoly k e h Q).eval t0 := by
      have hFp_pos : 0 < (Fpoly k e h Q).eval (p j) := by
        have hx_eq : x ⟨j.1, by omega⟩ = p j := by simp [x, j.2]
        rw [← hx_eq]; exact hFxi_pos ⟨j.1, by omega⟩
      exact lt_of_lt_of_le hFp_pos (hmax hpj_mem)
    have ht0_Ioo : t0 ∈ Set.Ioo (gapLo j) (gapHi j) := by
      refine ⟨lt_of_le_of_ne ht0.1 ?_, lt_of_le_of_ne ht0.2 ?_⟩
      · intro h0; rw [← h0, (hgap_zero j).1] at hFt0_pos; exact lt_irrefl 0 hFt0_pos
      · intro h0; rw [h0, (hgap_zero j).2] at hFt0_pos; exact lt_irrefl 0 hFt0_pos
    have ha0 : 0 ≤ gapLo j := by
      simp only [gapLo]; split_ifs
      · exact le_rfl
      · exact le_of_lt (hy_Ioo _).1
    have hb1 : gapHi j ≤ 1 := by
      simp only [gapHi]; split_ifs
      · exact le_of_lt (hy_Ioo _).2
      · exact le_rfl
    obtain ⟨l, rfl⟩ := hmax_is_root (gapLo j) (gapHi j) (hgap_lt j) ha0 hb1
      (fun t ht => hW_ne j t ht.1 ht.2) t0 ht0_Ioo hmax
    -- Must have l = j because p l ∈ (gapLo j, gapHi j)
    have hlj : l = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlm : l.1 < m := by omega
        have h1 : p l < y ⟨l.1, hlm⟩ := hp_lt_y ⟨l.1, hlm⟩
        have hj0 : j.1 ≠ 0 := by omega
        have h2 : y ⟨l.1, hlm⟩ ≤ gapLo j := by
          simp only [gapLo, hj0, ↓reduceDIte]
          exact hy_mono.monotone (by simp only [Fin.le_def]; omega)
        linarith [ht0_Ioo.1]
      · have hjm : j.1 < m := by omega
        have h1 : gapHi j = y ⟨j.1, hjm⟩ := by simp [gapHi, hjm]
        have h2 : y ⟨j.1, hjm⟩ ≤ y ⟨l.1 - 1, by omega⟩ :=
          hy_mono.monotone (by simp only [Fin.le_def]; omega)
        have hl0 : l.1 ≠ 0 := by omega
        have h3 : y ⟨l.1 - 1, by omega⟩ < p l := by
          have := hp_lo l; simpa [gapLo, hl0] using this
        linarith [ht0_Ioo.2]
    subst hlj
    exact fun t ht => hmax ht
  -- Maximum on last interval [y_{m-1}, 1]
  have hmax_last : ∀ t ∈ Set.Icc (y ⟨m - 1, by omega⟩) 1,
      (Fpoly k e h Q).eval t ≤ (Fpoly k e h Q).eval (x ⟨m, Nat.lt_succ_self m⟩) := by
    rcases he with rfl | rfl
    · -- e = 0: x m = 1, and D has NO roots in (y_{m-1}, 1)
      have hxm1 : x ⟨m, Nat.lt_succ_self m⟩ = 1 := by simp [x]
      rw [hxm1]
      obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (le_of_lt (hy_Ioo ⟨m - 1, by omega⟩).2))
        (poly_continuous (Fpoly k 0 h Q)).continuousOn
      have hF1_pos : 0 < (Fpoly k 0 h Q).eval 1 := by
        rw [← hxm1]; exact hFxi_pos ⟨m, Nat.lt_succ_self m⟩
      have hFt0_pos : 0 < (Fpoly k 0 h Q).eval t0 :=
        lt_of_lt_of_le hF1_pos (hmax ⟨le_of_lt (hy_Ioo _).2, le_rfl⟩)
      have ht0_eq1 : t0 = 1 := by
        refine le_antisymm ht0.2 ?_
        by_contra hlt1; push Not at hlt1
        have ht0_gt : y ⟨m - 1, by omega⟩ < t0 := by
          refine lt_of_le_of_ne ht0.1 ?_
          intro h0
          have hQy : Q.eval (y ⟨m - 1, by omega⟩) = 0 := by
            unfold Q; rw [eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m)) (by simp)
          have : (Fpoly k 0 h Q).eval t0 = 0 := by
            rw [← h0]; unfold Fpoly; simp [hQy, zero_pow (show h ≠ 0 by omega)]
          linarith
        have hW_last : ∀ t ∈ Set.Ioo (y ⟨m - 1, by omega⟩) 1, (Wpoly k 0 h Q).eval t ≠ 0 := by
          intro t ht
          have ht_pos : 0 < t := lt_trans (hy_Ioo _).1 ht.1
          have hQt : Q.eval t ≠ 0 := by
            unfold Q; rw [eval_prod]
            refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
            have hle : y i ≤ y ⟨m - 1, by omega⟩ :=
              hy_mono.monotone (by simp only [Fin.le_def]; omega)
            simp only [eval_sub, eval_X, eval_C]; linarith [ht.1]
          unfold Wpoly; simp only [pow_zero, mul_one, eval_mul, eval_pow, eval_X]
          exact mul_ne_zero (pow_ne_zero _ ht_pos.ne') (pow_ne_zero _ hQt)
        obtain ⟨j, rfl⟩ := hmax_is_root (y ⟨m - 1, by omega⟩) 1 (hy_Ioo _).2
          (le_of_lt (hy_Ioo _).1) le_rfl hW_last t0 ⟨ht0_gt, hlt1⟩ hmax
        have hj_lt : p j < y ⟨m - 1, by omega⟩ := by
          have h1 : p j < y ⟨j.1, by omega⟩ := hp_lt_y ⟨j.1, by omega⟩
          have h2 : y ⟨j.1, by omega⟩ ≤ y ⟨m - 1, by omega⟩ :=
            hy_mono.monotone (by simp only [Fin.le_def]; omega)
          linarith
        linarith
      intro t ht
      rw [← ht0_eq1]
      exact hmax ht
    · -- e = 1: gap m is [y_{m-1}, 1] and x m = p m!
      have hxm : x ⟨m, Nat.lt_succ_self m⟩ = p ⟨m, Nat.lt_succ_self m⟩ := by simp [x]
      rw [hxm]
      have hlo : gapLo ⟨m, Nat.lt_succ_self m⟩ = y ⟨m - 1, by omega⟩ := by
        simp [gapLo, show m ≠ 0 by omega]
      have hhi : gapHi ⟨m, Nat.lt_succ_self m⟩ = 1 := by simp [gapHi]
      intro t ht
      exact hmax_gap ⟨m, Nat.lt_succ_self m⟩ t (by rwa [hlo, hhi])
  -- Gap 0 and interior gaps
  have hmax_first : ∀ t ∈ Set.Icc (0 : ℝ) (y ⟨0, by omega⟩),
      (Fpoly k e h Q).eval t ≤ (Fpoly k e h Q).eval (x ⟨0, Nat.zero_lt_succ m⟩) := by
    have hx0 : x ⟨0, Nat.zero_lt_succ m⟩ = p ⟨0, by omega⟩ := by simp [x, show 0 < m + e by omega]
    rw [hx0]
    have hlo : gapLo ⟨0, by omega⟩ = 0 := by simp [gapLo]
    have hhi : gapHi ⟨0, by omega⟩ = y ⟨0, by omega⟩ := by simp [gapHi, show 0 < m by omega]
    intro t ht; exact hmax_gap ⟨0, by omega⟩ t (by rwa [hlo, hhi])
  have hmax_mid : ∀ (i : Fin m) (hi : i.1 + 1 < m), ∀ t ∈ Set.Icc (y i) (y ⟨i.1 + 1, hi⟩),
      (Fpoly k e h Q).eval t ≤ (Fpoly k e h Q).eval (x ⟨i.1 + 1, by omega⟩) := by
    intro i hi t ht
    have hxi : x ⟨i.1 + 1, by omega⟩ = p ⟨i.1 + 1, by omega⟩ := by
      simp [x, show i.1 + 1 < m + e by omega]
    rw [hxi]
    have hlo : gapLo ⟨i.1 + 1, by omega⟩ = y i := by simp [gapLo]
    have hhi : gapHi ⟨i.1 + 1, by omega⟩ = y ⟨i.1 + 1, hi⟩ := by simp [gapHi, hi]
    exact hmax_gap ⟨i.1 + 1, by omega⟩ t (by rwa [hlo, hhi])
  -- Cover [0, 1] by the m + 1 closed intervals
  have hcover : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin (m + 1),
      (Fpoly k e h Q).eval t ≤ (Fpoly k e h Q).eval (x i) := by
    intro t ht
    by_cases h0 : t ≤ y ⟨0, by omega⟩
    · exact ⟨⟨0, Nat.zero_lt_succ m⟩, hmax_first t ⟨ht.1, h0⟩⟩
    · push Not at h0
      -- Find largest i : Fin m with y i ≤ t
      let Sle : Finset (Fin m) := Finset.univ.filter fun i => y i ≤ t
      have hSle : Sle.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h0⟩⟩
      let i0 := Sle.max' hSle
      have hi0_le : y i0 ≤ t := (Finset.mem_filter.mp (Finset.max'_mem Sle hSle)).2
      by_cases hlast : i0.1 + 1 < m
      · have ht_lt : t < y ⟨i0.1 + 1, hlast⟩ := by
          by_contra hge; push Not at hge
          have hmem : (⟨i0.1 + 1, hlast⟩ : Fin m) ∈ Sle :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
          have hle := Finset.le_max' Sle _ hmem
          simp only [Fin.le_def] at hle; omega
        exact ⟨⟨i0.1 + 1, by omega⟩, hmax_mid i0 hlast t ⟨hi0_le, le_of_lt ht_lt⟩⟩
      · have hi0_eq : i0 = ⟨m - 1, by omega⟩ := Fin.ext (by change i0.1 = m - 1; have := i0.2; omega)
        rw [hi0_eq] at hi0_le
        exact ⟨⟨m, Nat.lt_succ_self m⟩, hmax_last t ⟨hi0_le, ht.2⟩⟩
  exact ⟨p, hp_mono, hp_Ioo, hp_lt_y, hy_lt_p, hD_fac,
    hx_mono, hx_Ioc, fun i => ⟨hx_lt_y i, hy_lt_x i⟩, hx_e0, hFxi_pos, hQ_sign,
    hcover, hmax_first, hmax_mid, hmax_last⟩

/-- **Corollary of L1.4 + L1.6:** For any global minimizer `Q_*` (`m ≥ 1`),
    its `m + 1` Rolle peaks ALL attain the exact same maximum `L = supF k e h Q_* > 0`! -/
theorem minimax_peaks_equal {k e h m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (he : e = 0 ∨ e = 1) (hh : h = 2 ∨ h = 4)
    {Qstar : ℝ[X]} (hmon : Qstar.Monic) (hdeg : Qstar.natDegree = m)
    (hmin : ∀ Q : ℝ[X], Q.Monic → Q.natDegree = m → supF k e h Qstar ≤ supF k e h Q) :
    let L := supF k e h Qstar
    let N : ℕ := k + h * m + 2 * e
    0 < L ∧
    ∃ (y : Fin m → ℝ) (p : Fin (m + e) → ℝ),
      StrictMono y ∧ (∀ i, 0 < y i ∧ y i < 1) ∧
      Qstar = ∏ i : Fin m, (X - C (y i)) ∧
      StrictMono p ∧ (∀ j, 0 < p j ∧ p j < 1) ∧
      Dpoly k e h Qstar = C (N : ℝ) * ∏ j : Fin (m + e), (X - C (p j)) ∧
      (∀ j : Fin (m + e), (Fpoly k e h Qstar).eval (p j) = L) ∧
      (e = 0 → (Fpoly k e h Qstar).eval 1 = L) := by
  intro L N
  obtain ⟨hL_pos, c, y, hc_mono, hy_mono, hc_props, hcy, hQ_fac⟩ :=
    minimax_alternation_and_roots hk hm he hh hmon hdeg hmin
  have hy_Ioo : ∀ i : Fin m, 0 < y i ∧ y i < 1 := fun i =>
    ⟨lt_trans (hc_props i.castSucc).1 (hcy i).1,
     lt_of_lt_of_le (hcy i).2 (hc_props i.succ).2.1⟩
  obtain ⟨p, hp_mono, hp_Ioo, hp_lt_y, hy_lt_p, hD_fac,
          hx_mono, hx_Ioc, hxy, hx_e0, _, _, _, hmax_first, hmax_mid, hmax_last⟩ :=
    rolle_peak_structure (k := k) (e := e) (h := h) hk hm he hh hy_mono hy_Ioo
  rw [← hQ_fac] at hD_fac hmax_first hmax_mid hmax_last
  let x : Fin (m + 1) → ℝ := fun i => if hi : i.1 < m + e then p ⟨i.1, hi⟩ else 1
  -- Show F(x i) = L for every i : Fin (m + 1)
  have hFx_eq : ∀ i : Fin (m + 1), (Fpoly k e h Qstar).eval (x i) = L := by
    intro i
    have hle : (Fpoly k e h Qstar).eval (x i) ≤ L :=
      eval_Fpoly_le_supF k e h Qstar ⟨le_of_lt (hx_Ioc i).1, (hx_Ioc i).2⟩
    have hge : L ≤ (Fpoly k e h Qstar).eval (x i) := by
      show supF k e h Qstar ≤ (Fpoly k e h Qstar).eval (x i)
      rw [← (hc_props i).2.2.2]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi0
        rw [hi_eq]
        refine hmax_first (c ⟨0, Nat.zero_lt_succ m⟩) ⟨le_of_lt (hc_props _).1, le_of_lt (hcy ⟨0, by omega⟩).1⟩
      · by_cases him : i.1 < m
        · let j : Fin m := ⟨i.1 - 1, by omega⟩
          have hj1 : j.1 + 1 < m := by simp [j]; omega
          have hi_eq : i = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
          have hci_lo : y j ≤ c i := le_of_lt (by
            have : j.succ = i := Fin.ext (by simp [j]; omega)
            rw [← this]; exact (hcy j).2)
          have hci_hi : c i ≤ y ⟨j.1 + 1, hj1⟩ := le_of_lt (by
            have : (⟨j.1 + 1, hj1⟩ : Fin m).castSucc = i := Fin.ext (by simp [j]; omega)
            rw [← this]; exact (hcy ⟨j.1 + 1, hj1⟩).1)
          rw [hi_eq]
          exact hmax_mid j hj1 (c ⟨j.1 + 1, by omega⟩) ⟨by simpa [hi_eq] using hci_lo, by simpa [hi_eq] using hci_hi⟩
        · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change i.1 = m; have := i.2; omega)
          rw [hi_eq]
          have hlo : y ⟨m - 1, by omega⟩ ≤ c ⟨m, Nat.lt_succ_self m⟩ := le_of_lt (by
            have : (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp; omega)
            rw [← this]; exact (hcy ⟨m - 1, by omega⟩).2)
          exact hmax_last (c ⟨m, Nat.lt_succ_self m⟩) ⟨hlo, (hc_props _).2.1⟩
    exact le_antisymm hle hge
  refine ⟨hL_pos, y, p, hy_mono, hy_Ioo, hQ_fac, hp_mono, hp_Ioo, hD_fac, ?_, ?_⟩
  · intro j
    have hxj : x ⟨j.1, by omega⟩ = p j := by simp [x, j.2]
    rw [← hxj]; exact hFx_eq ⟨j.1, by omega⟩
  · intro he0
    rw [← hx_e0 he0]; exact hFx_eq ⟨m, Nat.lt_succ_self m⟩

end SmoothProof
