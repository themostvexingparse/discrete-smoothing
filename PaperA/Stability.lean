import PaperA.TwoClasses

/-!
# Lagrange interpolation controls a polynomial everywhere

If `V` has degree at most `n` and the terms `V(x_i) w_i` of its Lagrange formula at `0` are bounded above by `u_i`, then
`|V(z)| ≤ (2 ∑ u_i - V(0)) ∏ (1 + |z|/x_i)` for all complex `z`. Applied to the difference of a competitor and the
minimizer, this bounds the difference in the whole plane by the excess of the competitor's weighted maximum.
-/

open Polynomial Filter Topology

namespace DiscreteSmoothing.Limit

/-- Evaluation of a real polynomial at a complex number. -/
noncomputable def evalC (P : ℝ[X]) (z : ℂ) : ℂ := aeval z P

lemma evalC_ofReal (P : ℝ[X]) (x : ℝ) : evalC P (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  unfold evalC
  have := aeval_algebraMap_apply ℂ x P
  simpa [coe_aeval_eq_eval] using this

lemma evalC_basis {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : ∀ i, 0 < x i) (i : Fin (n + 1)) (z : ℂ) :
    evalC (SmoothProof.lagrangeBasisPoly x i) z =
      (SmoothProof.lagrangeWeight0 x i : ℂ) * ∏ j ∈ Finset.univ.erase i, (1 - z / x j) := by
  unfold evalC SmoothProof.lagrangeBasisPoly SmoothProof.lagrangeWeight0
  rw [map_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : (x j : ℂ) ≠ 0 := by exact_mod_cast (hx j).ne'
  simp only [map_mul, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
  push_cast
  field_simp
  ring

/-- Lagrange interpolation at every complex point. -/
lemma lagrange_everywhere {n : ℕ} {V : ℝ[X]} (hV : V.natDegree ≤ n) {x : Fin (n + 1) → ℝ} (hx : ∀ i, 0 < x i)
    (hinj : Function.Injective x) (z : ℂ) :
    evalC V z = ∑ i, ((V.eval (x i) * SmoothProof.lagrangeWeight0 x i : ℝ) : ℂ) * ∏ j ∈ Finset.univ.erase i, (1 - z / x j) := by
  let R : ℝ[X] := ∑ i : Fin (n + 1), C (V.eval (x i)) * SmoothProof.lagrangeBasisPoly x i
  have hR : R.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (SmoothProof.lagrangeBasisPoly_natDegree_le x i)
  have h0 : V - R = 0 := by
    refine SmoothProof.poly_eq_zero_of_roots ((natDegree_sub_le _ _).trans (max_le hV hR)) hinj fun k => ?_
    rw [eval_sub, eval_finsetSum, Finset.sum_eq_single k]
    · rw [eval_mul, eval_C, SmoothProof.lagrangeBasisPoly_eval_self hinj, mul_one, sub_self]
    · intro i _ hik
      rw [eval_mul, SmoothProof.lagrangeBasisPoly_eval_other x (Ne.symm hik), mul_zero]
    · simp
  have h1 : V = R := sub_eq_zero.mp h0
  conv_lhs => rw [h1]
  have h2 : evalC R z = ∑ i, evalC (C (V.eval (x i)) * SmoothProof.lagrangeBasisPoly x i) z := by
    simp only [evalC, R, map_sum]
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : evalC (C (V.eval (x i)) * SmoothProof.lagrangeBasisPoly x i) z =
      ((V.eval (x i) : ℝ) : ℂ) * evalC (SmoothProof.lagrangeBasisPoly x i) z := by
    simp [evalC]
  rw [h3, evalC_basis hx]
  push_cast; ring

/-- The general bound. -/
lemma interpolation_bound {n : ℕ} {V : ℝ[X]} (hV : V.natDegree ≤ n) {x : Fin (n + 1) → ℝ} (hx : ∀ i, 0 < x i)
    (hinj : Function.Injective x) {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hle : ∀ i, V.eval (x i) * SmoothProof.lagrangeWeight0 x i ≤ u i) (z : ℂ) :
    ‖evalC V z‖ ≤ (2 * ∑ i, u i - V.eval 0) * ∏ j, (1 + ‖z‖ / x j) := by
  have h0 := SmoothProof.lagrange_interp_zero hV hinj
  set c : Fin (n + 1) → ℝ := fun i => V.eval (x i) * SmoothProof.lagrangeWeight0 x i with hc
  have habs : ∑ i, |c i| ≤ 2 * ∑ i, u i - V.eval 0 := by
    rw [h0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hle i
    have h2 := hu i
    change |c i| ≤ 2 * u i - c i
    rw [abs_le]; constructor <;> linarith
  have hprod : ∀ i, ‖∏ j ∈ Finset.univ.erase i, (1 - z / x j)‖ ≤ ∏ j, (1 + ‖z‖ / x j) := by
    intro i
    have hge : ∀ j, 1 ≤ 1 + ‖z‖ / x j := fun j => by
      have := hx j
      have : 0 ≤ ‖z‖ / x j := by positivity
      linarith
    rw [norm_prod]
    calc _ ≤ ∏ j ∈ Finset.univ.erase i, (1 + ‖z‖ / x j) := by
          refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (hx j).le]
      _ ≤ (1 + ‖z‖ / x i) * ∏ j ∈ Finset.univ.erase i, (1 + ‖z‖ / x j) :=
          le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => by linarith [hge j]) (hge i)
      _ = _ := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hP0 : 0 ≤ ∏ j, (1 + ‖z‖ / x j) := Finset.prod_nonneg fun j _ => by
    have := hx j; positivity
  rw [lagrange_everywhere hV hx hinj z]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ i, |c i| * ∏ j, (1 + ‖z‖ / x j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hprod i) (abs_nonneg _)
    _ = (∑ i, |c i|) * ∏ j, (1 + ‖z‖ / x j) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right habs hP0

/-- **Stability, first class.** Let `P` satisfy `(-1)^i x_i^b P(x_i) = L` at nodes `0 < x_0 < ... < x_n`, `P(0) = 1`, `L > 0`,
and let `R` have degree at most `n`, `R(0) = 1` and `x_i^b |R(x_i)| ≤ L'` with `L ≤ L'`. Then
`|R(z) - P(z)| ≤ 2 (L'/L - 1) ∏ (1 + |z|/x_j)`. -/
lemma stability_class1 {n : ℕ} {b L L' : ℝ} {P R : ℝ[X]} {x : Fin (n + 1) → ℝ} (hx : ∀ i, 0 < x i) (hmono : StrictMono x)
    (hPd : P.natDegree ≤ n) (hRd : R.natDegree ≤ n) (hP1 : P.eval 0 = 1) (hR1 : R.eval 0 = 1) (hL : 0 < L) (hLL : L ≤ L')
    (hP : ∀ i, x i ^ b * ((-1 : ℝ) ^ (i : ℕ) * P.eval (x i)) = L) (hR : ∀ i, x i ^ b * |R.eval (x i)| ≤ L') (z : ℂ) :
    ‖evalC (R - P) z‖ ≤ 2 * (L' / L - 1) * ∏ j, (1 + ‖z‖ / x j) := by
  set w := SmoothProof.lagrangeWeight0 x with hw
  have hsg : ∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * w i := fun i => SmoothProof.lagrangeWeight0_sign hx hmono i
  have hsq : ∀ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ)) = 1 := fun i => by rw [← mul_pow]; norm_num
  have hpw : ∀ i, 0 < x i ^ b := fun i => Real.rpow_pos_of_pos (hx i) b
  have hPw : ∀ i, P.eval (x i) * w i = L * ((x i ^ b)⁻¹ * ((-1 : ℝ) ^ (i : ℕ) * w i)) := by
    intro i
    rw [← hP i]
    have := (hpw i).ne'
    field_simp
    linear_combination (-(P.eval (x i) * w i)) * hsq i
  have hsum : ∑ i, (x i ^ b)⁻¹ * ((-1 : ℝ) ^ (i : ℕ) * w i) = 1 / L := by
    have h1 := SmoothProof.lagrange_interp_zero hPd hmono.injective
    rw [hP1, Finset.sum_congr rfl fun i _ => hPw i, ← Finset.mul_sum] at h1
    rw [eq_div_iff hL.ne', mul_comm]; exact h1.symm
  have h := interpolation_bound (V := R - P) ((natDegree_sub_le _ _).trans (max_le hRd hPd)) hx hmono.injective
    (u := fun i => (L' - L) * ((x i ^ b)⁻¹ * ((-1 : ℝ) ^ (i : ℕ) * w i)))
    (fun i => mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.mpr (hpw i).le) (hsg i).le)) (fun i => ?_) z
  · rw [← Finset.mul_sum, hsum, eval_sub, hP1, hR1, sub_self, sub_zero] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  · rw [eval_sub, sub_mul, hPw i, sub_mul]
    refine sub_le_sub_right ?_ _
    have h1 : R.eval (x i) * w i = ((-1 : ℝ) ^ (i : ℕ) * R.eval (x i)) * ((-1 : ℝ) ^ (i : ℕ) * w i) := by
      linear_combination (-(R.eval (x i) * w i)) * hsq i
    have h2 : (-1 : ℝ) ^ (i : ℕ) * R.eval (x i) ≤ L' * (x i ^ b)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hpw i), mul_comm]
      refine le_trans ?_ (hR i)
      have h3 : (-1 : ℝ) ^ (i : ℕ) * R.eval (x i) ≤ |R.eval (x i)| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_pow]; simp
      exact mul_le_mul_of_nonneg_left h3 (hpw i).le
    calc _ = ((-1 : ℝ) ^ (i : ℕ) * R.eval (x i)) * ((-1 : ℝ) ^ (i : ℕ) * w i) := h1
      _ ≤ (L' * (x i ^ b)⁻¹) * ((-1 : ℝ) ^ (i : ℕ) * w i) := mul_le_mul_of_nonneg_right h2 (hsg i).le
      _ = _ := by ring

/-- **Stability, second class.** At the even nodes `P` has the peaks `x_i^b P(x_i) = L`, at the odd nodes `P = 0 ≤ R`, and
`x_i^b R(x_i) ≤ L'` at the even nodes. -/
lemma stability_class2 {n : ℕ} {b L L' : ℝ} {P R : ℝ[X]} {x : Fin (n + 1) → ℝ} (hx : ∀ i, 0 < x i) (hmono : StrictMono x)
    (hPd : P.natDegree ≤ n) (hRd : R.natDegree ≤ n) (hP1 : P.eval 0 = 1) (hR1 : R.eval 0 = 1) (hL : 0 < L) (hLL : L ≤ L')
    (hP : ∀ i : Fin (n + 1), (i : ℕ) % 2 = 0 → x i ^ b * P.eval (x i) = L)
    (hP0 : ∀ i : Fin (n + 1), (i : ℕ) % 2 ≠ 0 → P.eval (x i) = 0)
    (hR0 : ∀ i : Fin (n + 1), (i : ℕ) % 2 ≠ 0 → 0 ≤ R.eval (x i))
    (hR : ∀ i : Fin (n + 1), (i : ℕ) % 2 = 0 → x i ^ b * R.eval (x i) ≤ L') (z : ℂ) :
    ‖evalC (R - P) z‖ ≤ 2 * (L' / L - 1) * ∏ j, (1 + ‖z‖ / x j) := by
  set w := SmoothProof.lagrangeWeight0 x with hw
  have hsg : ∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * w i := fun i => SmoothProof.lagrangeWeight0_sign hx hmono i
  have hpw : ∀ i, 0 < x i ^ b := fun i => Real.rpow_pos_of_pos (hx i) b
  have hev : ∀ i : Fin (n + 1), (i : ℕ) % 2 = 0 → 0 < w i := fun i hi => by
    have := hsg i; rwa [Even.neg_one_pow (Nat.even_iff.mpr hi), one_mul] at this
  have hod : ∀ i : Fin (n + 1), (i : ℕ) % 2 ≠ 0 → w i < 0 := fun i hi => by
    have := hsg i; rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))] at this; linarith
  have hsum : ∑ i, P.eval (x i) * w i = 1 := by
    rw [← SmoothProof.lagrange_interp_zero hPd hmono.injective, hP1]
  have hterm : ∀ i, 0 ≤ P.eval (x i) * w i := by
    intro i
    by_cases hi : (i : ℕ) % 2 = 0
    · have h1 : 0 < P.eval (x i) := by
        by_contra h2; push Not at h2
        have := hP i hi; have := hpw i; nlinarith
      exact (mul_pos h1 (hev i hi)).le
    · rw [hP0 i hi, zero_mul]
  have hq : 0 ≤ L' / L - 1 := by
    rw [sub_nonneg, one_le_div hL]; exact hLL
  have h := interpolation_bound (V := R - P) ((natDegree_sub_le _ _).trans (max_le hRd hPd)) hx hmono.injective
    (u := fun i => (L' / L - 1) * (P.eval (x i) * w i)) (fun i => mul_nonneg hq (hterm i)) (fun i => ?_) z
  · rw [← Finset.mul_sum, hsum, eval_sub, hP1, hR1, sub_self, sub_zero, mul_one] at h
    exact h
  · rw [eval_sub]
    by_cases hi : (i : ℕ) % 2 = 0
    · have h1 : R.eval (x i) ≤ L' / L * P.eval (x i) := by
        have h2 := hP i hi
        have h3 := hR i hi
        have h4 := hpw i
        rw [div_mul_eq_mul_div, le_div_iff₀ hL]
        have h5 : x i ^ b * (R.eval (x i) * L) ≤ x i ^ b * (L' * P.eval (x i)) := by
          calc _ = (x i ^ b * R.eval (x i)) * L := by ring
            _ ≤ L' * L := by gcongr
            _ = _ := by rw [← h2]; ring
        exact le_of_mul_le_mul_left h5 h4
      have h2 := mul_le_mul_of_nonneg_right h1 (hev i hi).le
      change (R.eval (x i) - P.eval (x i)) * w i ≤ _
      linarith
    · rw [hP0 i hi, sub_zero, zero_mul, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hR0 i hi) (hod i hi).le

/-- **Lemma 3.4, uniqueness of the minimizer** (the paper has it for integer orders in Proposition 2.6). -/
theorem polyMin_unique {b : ℝ} (hb : 0 < b) {n : ℕ} {P R : ℝ[X]} (hP : IsPolyMin b n P) (hR : IsPolyMin b n R) : R = P := by
  obtain ⟨_, t, _, ht, _, _, ht0, ht1, _, _, _, _, hth, hsg, _⟩ := lemma_finite_real hb hP
  have htpos : ∀ i, 0 < t i := fun i => ht0.trans_le (ht.monotone (Fin.zero_le i))
  have htle : ∀ i, t i ≤ 1 := fun i => (ht.monotone (Fin.le_last i)).trans ht1.le
  have hL := (polyMin_contacts hb hP).1
  have key := stability_class1 (b := b) htpos ht hP.deg hR.deg hP.one hR.one hL le_rfl (fun i => by
      rw [← hth i]
      have h1 : |P.eval (t i)| = (-1 : ℝ) ^ (i : ℕ) * P.eval (t i) := by
        rw [← abs_of_pos (hsg i), abs_mul, abs_pow]; simp
      rw [h1]) (fun i => hR.le _ ⟨(htpos i).le, htle i⟩)
  have h0 : R - P = 0 := by
    refine Polynomial.funext fun x => ?_
    have h1 := key (x : ℂ)
    rw [div_self hL.ne', sub_self, mul_zero, zero_mul, evalC_ofReal, Complex.norm_real] at h1
    simpa using norm_le_zero_iff.mp h1
  exact sub_eq_zero.mp h0

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.interpolation_bound
#print axioms DiscreteSmoothing.Limit.polyMin_unique
