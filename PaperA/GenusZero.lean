import PaperA.Genus
import Mathlib.FieldTheory.Separable

/-!
# The Pell–Abel identities without a free zero (Proposition 8.1, the cases `n = 0, 1` of the second class)

Here `Q = 1`, and the extremal polynomials are `1` (`n = 0`) and `1 - t` (`n = 1`); see the main theorem, part (1).
-/

open Polynomial

namespace DiscreteSmoothing.Limit

/-- A polynomial `F` whose derivative is `M (a X - b)`, where `F = 0` at all zeros of `M`, and `F(b/a) = L ≠ 0`: then
`F - L = (a X - b)² H`, `H` has no repeated complex root, and `H ≠ 0` where `F = 0`. -/
lemma one_peak {F M : ℝ[X]} {a b : ℝ} (ha : a ≠ 0) (hF : derivative F = M * (C a * X - C b))
    (hM : ∀ ρ : ℂ, (M.map (algebraMap ℝ ℂ)).eval ρ = 0 → (F.map (algebraMap ℝ ℂ)).eval ρ = 0) (hL : F.eval (b / a) ≠ 0) :
    ∃ H : ℝ[X], F - C (F.eval (b / a)) = (C a * X - C b) ^ 2 * H ∧ Squarefree (H.map (algebraMap ℝ ℂ)) ∧
      ∀ r : ℝ, F.eval r = 0 → H.eval r ≠ 0 := by
  set L := F.eval (b / a) with hLd
  have hDlin : C a * X - C b = C a * (X - C (b / a)) := by rw [mul_sub, ← C_mul, mul_div_cancel₀ _ ha]
  obtain ⟨G, hG⟩ : X - C (b / a) ∣ F - C L := dvd_iff_isRoot.mpr (by simp [IsRoot, hLd])
  obtain ⟨H₀, hH₀⟩ : X - C (b / a) ∣ G := dvd_iff_isRoot.mpr (by
    have h1 := congrArg (fun p => (derivative p).eval (b / a)) hG
    simp only [derivative_sub, derivative_C, sub_zero, hF, hDlin, derivative_mul, derivative_X, eval_mul, eval_add, eval_sub, eval_X,
      eval_C, sub_self, mul_zero, one_mul, zero_mul, add_zero] at h1
    exact h1.symm)
  have hC : (C a : ℝ[X]) * C a⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
  set H : ℝ[X] := C a⁻¹ ^ 2 * H₀ with hH
  have hid : F - C L = (C a * X - C b) ^ 2 * H := by
    rw [hG, hH₀, hDlin, hH]
    linear_combination (-(X - C (b / a)) ^ 2 * H₀ * (C a * C a⁻¹ + 1)) * hC
  have hDne : C a * X - C b ≠ 0 := by rw [hDlin]; exact mul_ne_zero (C_ne_zero.mpr ha) (X_sub_C_ne_zero _)
  have hder : M = 2 * C a * H + (C a * X - C b) * derivative H := by
    have h1 := congrArg derivative hid
    rw [derivative_sub, derivative_C, sub_zero, hF, derivative_mul, derivative_pow] at h1
    refine mul_right_cancel₀ hDne ?_
    rw [h1]
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one, sub_zero, Nat.cast_ofNat, map_ofNat]
    ring
  refine ⟨H, hid, ?_, fun r hr h0 => hL ?_⟩
  · refine Separable.squarefree ?_
    rw [separable_def]
    refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr fun ρ => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [coe_aeval_eq_eval, derivative_map] at h1 h2
    have h3 := congrArg (fun p => (p.map (algebraMap ℝ ℂ)).eval ρ) hder
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, h1, h2, mul_zero, add_zero] at h3
    have h4 := congrArg (fun p => (p.map (algebraMap ℝ ℂ)).eval ρ) hid
    simp only [Polynomial.map_sub, Polynomial.map_mul, eval_sub, eval_mul, h1, hM ρ h3, mul_zero, map_C, eval_C, zero_sub, neg_eq_zero] at h4
    exact hL (by simpa using h4)
  · have h1 := congrArg (eval r) hid
    rw [eval_sub, eval_C, eval_mul, hr, h0, mul_zero, zero_sub, neg_eq_zero] at h1
    exact h1

lemma one_sub_natDegree : (1 - X : ℝ[X]).natDegree = 1 := by
  have : (1 - X : ℝ[X]) = -(X - C 1) := by rw [C_1]; ring
  rw [this, natDegree_neg, natDegree_X_sub_C]

lemma lin_natDegree {a b : ℝ} (ha : a ≠ 0) : (C a * X - C b : ℝ[X]).natDegree = 1 := by
  rw [natDegree_sub_C, natDegree_C_mul_X _ ha]

lemma quot_natDegree {F H : ℝ[X]} {a b L : ℝ} (ha : a ≠ 0) (h : F - C L = (C a * X - C b) ^ 2 * H) (hH : H ≠ 0) :
    F.natDegree = 2 + H.natDegree := by
  have h1 := congrArg natDegree h
  have h0 : C a * X - C b ≠ 0 := fun h => by have := lin_natDegree (b := b) ha; rw [h, natDegree_zero] at this; omega
  rwa [natDegree_sub_C, natDegree_mul (pow_ne_zero _ h0) hH, natDegree_pow, lin_natDegree ha, mul_one] at h1

/-- **Proposition 8.1, part (4), `n = 0`.** `F = t^k`, `L = 1`, `H = t^k - 1`, `G = t H` for odd `k`. -/
theorem genus_width_zero {k : ℕ} (hk : k % 2 = 1) :
    (2 * X ^ k - 1 : ℝ[X]) ^ 2 - 1 = (X * (X ^ k - 1)) * (2 * X ^ (k / 2)) ^ 2 ∧
      Squarefree ((X * (X ^ k - 1) : ℝ[X]).map (algebraMap ℝ ℂ)) ∧ (X * (X ^ k - 1) : ℝ[X]).natDegree = k + 1 ∧
      (X * (X ^ k - 1) : ℝ[X]).natDegree / 2 - 1 = (k - 1) / 2 := by
  have hk0 : k ≠ 0 := by omega
  have h1 : (X ^ k - 1 : ℝ[X]).natDegree = k := by rw [← C_1, natDegree_X_pow_sub_C]
  have hd : (X * (X ^ k - 1) : ℝ[X]).natDegree = k + 1 := by
    rw [natDegree_X_mul (fun h => by rw [h, natDegree_zero] at h1; omega), h1]
  refine ⟨?_, ?_, hd, by rw [hd]; omega⟩
  · have h3 : (X : ℝ[X]) * (X ^ (k / 2)) ^ 2 = X ^ k := by rw [← pow_mul, ← pow_succ']; congr 1; omega
    linear_combination (-4 * (X ^ k - 1 : ℝ[X])) * h3
  · have h2 : (X * (X ^ k - 1) : ℝ[X]).map (algebraMap ℝ ℂ) = X ^ 1 * (X ^ k - C (1 : ℂ)) := by simp
    rw [h2]
    refine squarefree_X_pow_mul one_lt_two ?_ (by simp [hk0])
    exact (separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hk0) one_ne_zero).squarefree

/-- **Proposition 8.1, part (4), `n = 1`.** `F = t^k (1-t)²`, `D = (k+2) t - k`, and `L` is the value of `F` at its peak
`k/(k+2)`; for odd `k`, `G = t H`. -/
theorem genus_width_one_odd {k : ℕ} (hk : k % 2 = 1) {L : ℝ} (hL : L = ((k : ℝ) / (k + 2)) ^ k * (2 / (k + 2)) ^ 2) :
    ∃ H : ℝ[X], X ^ k * (1 - X) ^ 2 - C L = (C ((k : ℝ) + 2) * X - C (k : ℝ)) ^ 2 * H ∧
      (C (2 / L) * (X ^ k * (1 - X) ^ 2) - 1) ^ 2 - 1 =
        (X * H) * (C (2 / L) * X ^ (k / 2) * (1 - X) * (C ((k : ℝ) + 2) * X - C (k : ℝ))) ^ 2 ∧
      Squarefree ((X * H).map (algebraMap ℝ ℂ)) ∧ (X * H).natDegree = k + 1 ∧ (X * H).natDegree / 2 - 1 = (k - 1) / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have ha : (k : ℝ) + 2 ≠ 0 := by positivity
  have hL0 : 0 < L := by rw [hL]; positivity
  have hev : (X ^ k * (1 - X) ^ 2 : ℝ[X]).eval ((k : ℝ) / (k + 2)) = L := by
    rw [hL]; simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]; congr 2; field_simp; ring
  obtain ⟨H, hH, hsq, hne⟩ := one_peak (F := X ^ k * (1 - X) ^ 2) (M := X ^ (k - 1) * (X - 1)) (b := k) ha (by
      have h3 : (X : ℝ[X]) ^ k = X ^ (k - 1) * X := by rw [← pow_succ, Nat.sub_add_cancel hk1]
      simp only [derivative_mul, derivative_X_pow, derivative_pow, derivative_sub, derivative_one, derivative_X, map_natCast,
        C_add, Nat.cast_ofNat, map_ofNat]
      rw [h3]; ring) (fun ρ h => by
      simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_sub, Polynomial.map_one, eval_mul, eval_pow, eval_X,
        eval_sub, eval_one, mul_eq_zero] at h ⊢
      rcases h with h | h
      · left; rw [eq_zero_of_pow_eq_zero h]; exact zero_pow (by omega)
      · right; rw [← sub_eq_zero.mp h]; simp) (by rw [hev]; exact hL0.ne')
  rw [hev] at hH
  have h0 : H.eval 0 ≠ 0 := hne 0 (by simp; omega)
  have hH0 : H ≠ 0 := by rintro rfl; simp at h0
  have hFd : (X ^ k * (1 - X) ^ 2 : ℝ[X]).natDegree = k + 2 := by
    have h1 : (1 - X : ℝ[X]) ≠ 0 := fun h => by have := one_sub_natDegree; rw [h, natDegree_zero] at this; omega
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h1), natDegree_X_pow, natDegree_pow, one_sub_natDegree]
  have hd := quot_natDegree ha hH hH0
  have hGd : (X * H).natDegree = k + 1 := by rw [natDegree_X_mul hH0]; omega
  refine ⟨H, hH, ?_, ?_, hGd, by rw [hGd]; omega⟩
  · have h2 : C (2 / L) * C L = (2 : ℝ[X]) := by rw [← C_mul, div_mul_cancel₀ _ hL0.ne']; exact map_ofNat C 2
    have h3 : (X : ℝ[X]) * (X ^ (k / 2)) ^ 2 = X ^ k := by rw [← pow_mul, ← pow_succ']; congr 1; omega
    have h4 : (X * H) * (C (2 / L) * X ^ (k / 2) * (1 - X) * (C ((k : ℝ) + 2) * X - C (k : ℝ))) ^ 2 =
        C (2 / L) ^ 2 * (X ^ k * (1 - X) ^ 2) * ((C ((k : ℝ) + 2) * X - C (k : ℝ)) ^ 2 * H) := by rw [← h3]; ring
    rw [h4, ← hH]
    linear_combination (C (2 / L) * (X ^ k * (1 - X) ^ 2)) * h2
  · have h5 : (X * H).map (algebraMap ℝ ℂ) = X ^ 1 * H.map (algebraMap ℝ ℂ) := by simp
    rw [h5]
    refine squarefree_X_pow_mul one_lt_two hsq ?_
    have h6 := Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) (0 : ℝ) (p := H)
    rw [map_zero] at h6
    rw [eval_map, h6]; simpa using h0

/-- **Proposition 8.1, part (3), `n = 1`.** Even order `k = 2l`: `A = t^l (1-t)`, `D = (l+1) t - l`, and `s = √L` is the value of
`A` at its peak `l/(l+1)`; `G = t^{l mod 2} (1-t) K`. -/
theorem genus_width_one_even {l : ℕ} (hl : 1 ≤ l) {s : ℝ} (hs : s = ((l : ℝ) / (l + 1)) ^ l * (1 / (l + 1))) :
    s ^ 2 = (((2 * l : ℕ) : ℝ) / ((2 * l : ℕ) + 2)) ^ (2 * l) * (2 / ((2 * l : ℕ) + 2)) ^ 2 ∧
    ∃ K : ℝ[X], X ^ l * (1 - X) - C s = (C ((l : ℝ) + 1) * X - C (l : ℝ)) ^ 2 * K ∧ K.natDegree = l - 1 ∧
      (C (2 / s) * (X ^ l * (1 - X)) - 1) ^ 2 - 1 =
        (X ^ (l % 2) * ((1 - X) * K)) * (C (2 / s) * X ^ (l / 2) * (C ((l : ℝ) + 1) * X - C (l : ℝ))) ^ 2 ∧
      Squarefree ((X ^ (l % 2) * ((1 - X) * K)).map (algebraMap ℝ ℂ)) ∧
      (X ^ (l % 2) * ((1 - X) * K)).natDegree = 2 * ((l + 1) / 2) ∧
      (X ^ (l % 2) * ((1 - X) * K)).natDegree / 2 - 1 = (l - 1) / 2 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have ha : (l : ℝ) + 1 ≠ 0 := by positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  refine ⟨?_, ?_⟩
  · have e1 : (((2 * l : ℕ) : ℝ) / ((2 * l : ℕ) + 2)) = (l : ℝ) / (l + 1) := by push_cast; field_simp
    have e2 : (2 / (((2 * l : ℕ) : ℝ) + 2)) = 1 / ((l : ℝ) + 1) := by push_cast; field_simp
    rw [e1, e2, hs, mul_pow, ← pow_mul, mul_comm l 2]
  have hev : (X ^ l * (1 - X) : ℝ[X]).eval ((l : ℝ) / (l + 1)) = s := by
    rw [hs]; simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]; congr 1; field_simp; ring
  obtain ⟨K, hK, hsq, hne⟩ := one_peak (F := X ^ l * (1 - X)) (M := -X ^ (l - 1)) (b := l) ha (by
      have h3 : (X : ℝ[X]) ^ l = X ^ (l - 1) * X := by rw [← pow_succ, Nat.sub_add_cancel hl]
      simp only [derivative_mul, derivative_X_pow, derivative_sub, derivative_one, derivative_X, map_natCast, C_add, C_1]
      rw [h3]; ring) (fun ρ h => by
      simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_pow, map_X, Polynomial.map_sub, Polynomial.map_one, eval_mul,
        eval_neg, eval_pow, eval_X, eval_sub, eval_one, neg_eq_zero] at h ⊢
      rw [eq_zero_of_pow_eq_zero h, zero_pow (by omega), zero_mul]) (by rw [hev]; exact hs0.ne')
  rw [hev] at hK
  have h0 : K.eval 0 ≠ 0 := hne 0 (by simp; omega)
  have h1 : K.eval 1 ≠ 0 := hne 1 (by simp)
  have hK0 : K ≠ 0 := by rintro rfl; simp at h0
  have h1X0 : (1 - X : ℝ[X]) ≠ 0 := fun h => by have := one_sub_natDegree; rw [h, natDegree_zero] at this; omega
  have hAd : (X ^ l * (1 - X) : ℝ[X]).natDegree = l + 1 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h1X0, natDegree_X_pow, one_sub_natDegree]
  have hd := quot_natDegree ha hK hK0
  have hGd : (X ^ (l % 2) * ((1 - X) * K)).natDegree = l % 2 + (1 + K.natDegree) := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (mul_ne_zero h1X0 hK0), natDegree_mul h1X0 hK0, natDegree_X_pow, one_sub_natDegree]
  refine ⟨K, hK, by omega, ?_, ?_, by rw [hGd]; omega, by rw [hGd]; omega⟩
  · have h2 : C (2 / s) * C s = (2 : ℝ[X]) := by rw [← C_mul, div_mul_cancel₀ _ hs0.ne']; exact map_ofNat C 2
    have h3 : (X : ℝ[X]) ^ (l % 2) * (X ^ (l / 2)) ^ 2 = X ^ l := by rw [← pow_mul, ← pow_add]; congr 1; omega
    have h4 : (X ^ (l % 2) * ((1 - X) * K)) * (C (2 / s) * X ^ (l / 2) * (C ((l : ℝ) + 1) * X - C (l : ℝ))) ^ 2 =
        C (2 / s) ^ 2 * (X ^ l * (1 - X)) * ((C ((l : ℝ) + 1) * X - C (l : ℝ)) ^ 2 * K) := by rw [← h3]; ring
    rw [h4, ← hK]
    linear_combination (C (2 / s) * (X ^ l * (1 - X))) * h2
  · have hKe : ∀ x : ℝ, K.eval x ≠ 0 → (K.map (algebraMap ℝ ℂ)).eval (x : ℂ) ≠ 0 := by
      intro x hx
      have h2 : eval₂ (algebraMap ℝ ℂ) (x : ℂ) K = ((K.eval x : ℝ) : ℂ) := Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) x (p := K)
      rw [eval_map, h2]; exact_mod_cast hx
    have h2 : ((1 - X) * K : ℝ[X]).map (algebraMap ℝ ℂ) = (-1 : ℂ[X]) * ((X - C 1) * K.map (algebraMap ℝ ℂ)) := by
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_X, C_1]; ring
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X]
    refine squarefree_X_pow_mul (Nat.mod_lt _ two_pos) ?_ ?_
    · rw [h2, squarefree_mul_iff]
      refine ⟨(isCoprime_of_isUnit_left' (isUnit_one.neg)).isRelPrime, (isUnit_one.neg).squarefree, ?_⟩
      rw [squarefree_mul_iff]
      exact ⟨(coprime_of_eval (by simpa using hKe 1 h1)).isRelPrime, (irreducible_X_sub_C _).squarefree, hsq⟩
    · rw [h2]
      have := hKe 0 h0
      simpa using this

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.genus_width_zero
#print axioms DiscreteSmoothing.Limit.genus_width_one_odd
#print axioms DiscreteSmoothing.Limit.genus_width_one_even
