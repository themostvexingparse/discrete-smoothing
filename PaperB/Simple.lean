import PaperB.A2Level

/-!
# Paper A, Proposition 2.7, Step 3: the solutions are simple (invertible Jacobian)

Over an algebraically closed field of characteristic `0`, for a solution `Q` (monic of degree `m ≥ 1`) of the division
system `F_Q = D_Q² H + L`, `H(1) = 0` if `e = 0` (`PaperB.SolvesWith`):

* `natDegree_Dpoly_ge`: `D_Q` has degree at least `m + e` (its coefficient of `t^{m+e}` is `k + 2e + hm ≠ 0`);
* `Dpoly_eval_one_ne`: for `e = 0`, `D_Q(1) ≠ 0`;
* `simple`: if `δQ` (of degree `< m`), `δH` and `δL` satisfy the linearized system
  `t^k (t-1)^{2e} h Q^{h-1} δQ = 2 D_Q D_{δQ} H + D_Q² δH + δL`, and `δH(1) = 0` if `e = 0`, then `δQ = 0`, `δL = 0` and
  `δH = 0`.

This is the statement that the Jacobian of the system is invertible; the translation is in Lean in `PaperB.Tangent` (`jacobian_injective`). A tangent vector `δQ` in its kernel induces
variations `δH`, `δL` of the quotient and of the constant remainder that satisfy the hypotheses, because division by
`D_Q²` is linear and the kernel condition says that the remainder stays constant and that `H(1)` stays `0`. The proof
is the paper's: `h L δQ - δL Q` has degree at most `m` and vanishes at the `d` roots of `D_Q` and, for `e = 0`, at
`t = 1`. That is `m + 1` distinct points, by (A2) (`PaperB.a2`).

Not in this file: the passage to ordered root coordinates (Step 4). The count (Step 5) is in
`PaperA/SolutionCount.lean`, by another route (weights, the Jacobian of `Tangent.lean`, no Bézout theorem).
-/

open Polynomial

namespace PaperB

variable {K : Type*} [Field K] [CharZero K]

lemma Dpoly_zero (k h e : ℕ) : Dpoly k h e (0 : K[X]) = 0 := by
  unfold Dpoly
  split_ifs <;> simp

/-- The coefficient of `t^{m+e}` in `D_Q` is `k + 2e + hm`. -/
lemma coeff_Dpoly {k h e m : ℕ} (he : e ≤ 1) (hm : 1 ≤ m) {Q : K[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = m) :
    (Dpoly k h e Q).coeff (m + e) = (k : K) + 2 * e + h * m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hc : Q.coeff (m' + 1) = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
  have hz : ∀ i, m' + 1 < i → Q.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  interval_cases e
  · simp only [Dpoly, ↓reduceIte, coeff_add, coeff_C_mul, mul_assoc, coeff_X_mul, coeff_derivative, hc, add_zero]
    push_cast
    ring
  · simp only [Dpoly, one_ne_zero, ↓reduceIte]
    have e1 : (C ((k + 2 : ℕ) : K) * X - C (k : K)) * Q + C (h : K) * X * (X - 1) * derivative Q =
        C ((k + 2 : ℕ) : K) * (X * Q) - C (k : K) * Q + C (h : K) * (X * (X * derivative Q)) -
          C (h : K) * (X * derivative Q) := by ring
    rw [e1]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, hc,
      hz (m' + 1 + 1) (by omega), show m' + 1 + 1 = m' + 2 from rfl]
    push_cast
    ring

lemma natDegree_Dpoly_ge {k h e m : ℕ} (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) {Q : K[X]} (hmon : Q.Monic)
    (hdeg : Q.natDegree = m) : m + e ≤ (Dpoly k h e Q).natDegree := by
  apply le_natDegree_of_ne_zero
  rw [coeff_Dpoly he hm hmon hdeg]
  exact_mod_cast (show k + 2 * e + h * m ≠ 0 by omega)

/-- For `e = 0`, `D_Q(1) ≠ 0`. -/
lemma Dpoly_eval_one_ne [IsAlgClosed K] {k h m : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (hm : 1 ≤ m) {Q H : K[X]} {L : K}
    (hmon : Q.Monic) (hdeg : Q.natDegree = m) (hs : SolvesWith k h 0 Q H L) : (Dpoly k h 0 Q).eval 1 ≠ 0 := by
  obtain ⟨hL0, -, hQ1, -⟩ := a2 hk hh (le_refl _ |>.trans (Nat.zero_le 1)) hm hmon hdeg hs
  intro h1
  apply no_sq_dvd_D hk hh (Nat.zero_le 1) hs hL0 (p := X - C 1) (not_isUnit_X_sub_C 1)
  have hDr : (X - C 1) ∣ Dpoly k h 0 Q := dvd_iff_isRoot.mpr h1
  have hHr : (X - C 1) ∣ H := dvd_iff_isRoot.mpr (hs.2 rfl)
  have h3 : (X - C 1) ^ 3 ∣ Fpoly k h 0 Q - C L := by
    rw [hs.1, add_sub_cancel_right, show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hDr 2) hHr
  have h2 := pow_sub_one_dvd_derivative_of_pow_dvd h3
  rw [derivative_sub, derivative_C, sub_zero, derivative_Fpoly hk hh (Nat.zero_le 1)] at h2
  have hW : ¬ (X - C 1) ∣ Wpoly k h 0 Q := by
    rw [dvd_iff_isRoot, IsRoot, Wpoly]
    simp only [eval_mul, eval_pow, eval_X, one_pow, pow_zero, mul_one, one_mul]
    exact pow_ne_zero _ hQ1
  have hcop : IsCoprime ((X - C (1 : K)) ^ (3 - 1)) (Wpoly k h 0 Q) :=
    ((irreducible_X_sub_C 1).coprime_iff_not_dvd.mpr hW).pow_left
  exact hcop.dvd_of_dvd_mul_left h2

/-- **Paper A, Proposition 2.7, Step 3**: the linearized system at a solution has only the zero solution. -/
theorem simple [IsAlgClosed K] {k h e m : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) {Q H : K[X]}
    {L : K} (hmon : Q.Monic) (hdeg : Q.natDegree = m) (hs : SolvesWith k h e Q H L) {δQ δH : K[X]} {δL : K}
    (hδdeg : δQ.degree < m)
    (hlin : X ^ k * (X - 1) ^ (2 * e) * (C (h : K) * Q ^ (h - 1) * δQ) =
      C 2 * Dpoly k h e Q * Dpoly k h e δQ * H + Dpoly k h e Q ^ 2 * δH + C δL)
    (h1 : e = 0 → δH.eval 1 = 0) : δQ = 0 ∧ δL = 0 ∧ δH = 0 := by
  classical
  obtain ⟨hL0, -, hQ1, -, hDsep, -⟩ := a2 hk hh he hm hmon hdeg hs
  set D := Dpoly k h e Q with hD
  set P : K[X] := C ((h : K) * L) * δQ - C δL * Q with hP
  have hh0 : (h : K) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  -- the value identity `h L δQ(z) = δL Q(z)` at a point where `F = L` and the linearized system reduces to `δF = δL`
  have hval : ∀ z : K, (Fpoly k h e Q).eval z = L →
      (X ^ k * (X - 1) ^ (2 * e) * (C (h : K) * Q ^ (h - 1) * δQ)).eval z = δL → P.eval z = 0 := by
    intro z hF hδ
    have hQh : Q ^ h = Q * Q ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh]
    rw [Fpoly, hQh] at hF
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C] at hF hδ
    rw [hP, eval_sub, eval_mul, eval_mul, eval_C, eval_C, ← hF, ← hδ]
    ring
  have hroot : ∀ ρ ∈ D.roots.toFinset, P.eval ρ = 0 := by
    intro ρ hρ
    rw [Multiset.mem_toFinset, mem_roots hDsep.ne_zero, IsRoot] at hρ
    apply hval
    · have := congrArg (eval ρ) hs.1
      rw [eval_add, eval_mul, eval_pow, ← hD, hρ, eval_C] at this
      simpa using this
    · have := congrArg (eval ρ) hlin
      rw [this]
      simp [← hD, hρ]
  have hPdeg : P.natDegree ≤ m := by
    rw [hP]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans ?_
      exact natDegree_le_of_degree_le (le_of_lt (lt_of_lt_of_le hδdeg (by exact_mod_cast le_refl m)))
    · exact (natDegree_C_mul_le _ _).trans hdeg.le
  have hcardD : D.roots.toFinset.card = D.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hDsep), IsAlgClosed.card_roots_eq_natDegree]
  have hDdeg : m + e ≤ D.natDegree := natDegree_Dpoly_ge hk he hm hmon hdeg
  have hP0 : P = 0 := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · subst he0
      have hD1 := Dpoly_eval_one_ne hk hh hm hmon hdeg hs
      have h1m : (1 : K) ∉ D.roots.toFinset := by
        rw [Multiset.mem_toFinset, mem_roots hDsep.ne_zero, IsRoot]
        exact hD1
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (insert 1 D.roots.toFinset)
      · intro z hz
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · apply hval
          · have := congrArg (eval 1) hs.1
            rw [eval_add, eval_mul, hs.2 rfl, mul_zero, zero_add, eval_C] at this
            exact this
          · rw [hlin]
            simp [h1 rfl, hs.2 rfl]
        · exact hroot z hz
      · rw [Finset.card_insert_of_notMem h1m, hcardD]
        omega
    · apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P D.roots.toFinset hroot
      rw [hcardD]
      omega
  -- coefficient of `t^m`
  have hcm : P.coeff m = 0 := by rw [hP0, coeff_zero]
  have hδm : δQ.coeff m = 0 := coeff_eq_zero_of_degree_lt hδdeg
  have hQm : Q.coeff m = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
  rw [hP, coeff_sub, coeff_C_mul, coeff_C_mul, hδm, hQm, mul_zero, zero_sub, mul_one, neg_eq_zero] at hcm
  have hδQ : δQ = 0 := by
    have h0 := hP0
    rw [hP, hcm, map_zero, zero_mul, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by rw [C_eq_zero]; exact mul_ne_zero hh0 hL0)
  refine ⟨hδQ, hcm, ?_⟩
  rw [hδQ, hcm, Dpoly_zero] at hlin
  simp only [mul_zero, zero_mul, zero_add, map_zero, add_zero] at hlin
  have hD0 : D ≠ 0 := hDsep.ne_zero
  exact (mul_eq_zero.mp hlin.symm).resolve_left (pow_ne_zero 2 hD0)

end PaperB

#print axioms PaperB.natDegree_Dpoly_ge
#print axioms PaperB.Dpoly_eval_one_ne
#print axioms PaperB.simple
