import PaperA.Scaling
import DiscreteSmoothing.Ruleset
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Proposition 2.7: the number of solutions

The division system `(S_{k,n,j})` has exactly `binom(N - d - 1, m)` complex solutions, `N = k + 2e + hm`, `d = m + e`.
-/

open Polynomial DualNumber TrivSqZeroExt

namespace DiscreteSmoothing.Count

section
variable {K : Type*} [Field K] [CharZero K] {k h e m : ℕ}

lemma Fw_one {B : Type*} [CommRing B] (Q : B[X]) : Fw k h e 1 Q = PaperB.FpolyR k h e Q := by unfold Fw PaperB.FpolyR; rw [C_1]

lemma Dw_one {B : Type*} [CommRing B] (Q : B[X]) : Dw k h e 1 Q = PaperB.DpolyR k h e Q := by
  unfold Dw PaperB.DpolyR; rw [C_1, mul_one]

omit [CharZero K] in
lemma QQ_injective : Function.Injective (QQ m : (Fin m → K) → K[X]) := fun x y hxy => by
  funext i
  have := congrArg (fun P => P.coeff (i : ℕ)) hxy
  simp only [QQ_coeff, i.2, dite_true] at this
  exact this

omit [CharZero K] in
lemma QQ_surj {Q : K[X]} (hQ : Q.Monic) (hd : Q.natDegree = m) : QQ m (fun i => Q.coeff i) = Q := by
  ext n
  rw [QQ_coeff]
  split_ifs with h1 h2
  · rfl
  · rw [h2, ← hd]; exact hQ.coeff_natDegree.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

omit [CharZero K] in
lemma QQ_natDegree_eq (x : Fin m → K) : (QQ m x).natDegree = m :=
  le_antisymm (QQ_natDegree x) (le_natDegree_of_ne_zero (by rw [QQ_coeff, dite_eq_right (by omega), ite_eq_left rfl]; exact one_ne_zero))

/-! ## No solutions at infinity -/

/-- If `D² ∣ t^k Q^h` with `D = k Q + h t Q'`, then `Q = t^m`. -/
lemma only_power [IsAlgClosed K] (hk : 1 ≤ k) (hh : 1 ≤ h) (hm : 1 ≤ m) {Q G : K[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = m)
    (heq : PaperB.Fpoly k h 0 Q = PaperB.Dpoly k h 0 Q ^ 2 * G) {ρ : K} (hρ : ρ ≠ 0) : Q.eval ρ ≠ 0 := by
  classical
  have hQ0 : Q ≠ 0 := hmon.ne_zero
  set D := PaperB.Dpoly k h 0 Q with hD
  have hdegD : m + 0 ≤ D.natDegree := PaperB.natDegree_Dpoly_ge hk (by omega) hm hmon hdeg
  have hD0 : D ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdegD; omega
  have hAB : D = Q * C (k : K) + C (h : K) * X * derivative Q := by rw [hD]; simp only [PaperB.Dpoly, ↓reduceIte]; ring
  have hle : D.roots ≤ Q.roots - Q.roots.dedup.filter (fun ρ => ρ ≠ 0) := by
    rw [Multiset.le_iff_count]
    intro σ
    rw [count_roots, Multiset.count_sub, count_roots, Multiset.count_filter]
    by_cases hP : σ ≠ 0
    · rw [ite_eq_left hP, Multiset.count_dedup]
      by_cases hr : Q.IsRoot σ
      · rw [ite_eq_left ((mem_roots hQ0).mpr hr)]
        refine PaperB.rootMultiplicity_le_of_root hQ0 hr hAB ?_ hD0
        rw [eval_mul, eval_C, eval_X]
        exact mul_ne_zero (by exact_mod_cast (show h ≠ 0 by omega)) hP
      · rw [ite_eq_right (fun h' => hr ((mem_roots hQ0).mp h')), Nat.sub_zero]
        have hDρ : ¬ D.IsRoot σ := by
          intro hDρ
          have h1 := congrArg (eval σ) heq
          rw [eval_mul, eval_pow, hDρ.eq_zero, zero_pow two_ne_zero, zero_mul] at h1
          simp only [PaperB.Fpoly, mul_zero, pow_zero, mul_one, eval_mul, eval_pow, eval_X] at h1
          exact mul_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hr) h1
        rw [rootMultiplicity_eq_zero hDρ]
        exact Nat.zero_le _
    · rw [ite_eq_right hP, Nat.sub_zero]
      obtain rfl : σ = 0 := not_not.mp hP
      refine PaperB.rootMultiplicity_le_of_special (A := C (k : K)) (B₀ := C (h : K)) hQ0 (by rw [hAB, C_0, sub_zero]; ring) ?_
      rw [eval_C, eval_C]
      exact_mod_cast (show k + rootMultiplicity 0 Q * h ≠ 0 by omega)
  have hcard := Multiset.card_le_card hle
  rw [IsAlgClosed.card_roots_eq_natDegree, Multiset.card_sub ((Multiset.filter_le _ _).trans (Multiset.dedup_le _)),
    IsAlgClosed.card_roots_eq_natDegree, hdeg] at hcard
  have hf0 : Multiset.card (Q.roots.dedup.filter fun ρ => ρ ≠ 0) = 0 := by omega
  intro hq
  have hmem : ρ ∈ Q.roots.dedup.filter (fun ρ => ρ ≠ 0) := Multiset.mem_filter.mpr ⟨Multiset.mem_dedup.mpr ((mem_roots hQ0).mpr hq), hρ⟩
  rw [Multiset.card_eq_zero.mp hf0] at hmem
  exact Multiset.notMem_zero _ hmem

omit [CharZero K] in
lemma eq_X_pow [IsAlgClosed K] {Q : K[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = m) (h : ∀ ρ, ρ ≠ 0 → Q.eval ρ ≠ 0) : Q = X ^ m := by
  have h1 : Q.roots = Multiset.replicate m 0 := by
    refine Multiset.eq_replicate.mpr ⟨by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg], fun σ hσ => ?_⟩
    by_contra h0
    exact h σ h0 ((mem_roots hmon.ne_zero).mp hσ)
  have h2 := (IsAlgClosed.splits Q).eq_prod_roots_of_monic hmon
  rw [h2, h1]; simp

lemma const_of_S {w : K} {x : Fin m → K} (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) (hS : Sw K k h e m w x = 0) :
    ∃ L, Rw K k h e m w x = C L := by
  have h1 := R_deriv (K := K) (h := h) hk hh he hm w x
  rw [hS, mul_zero] at h1
  exact ⟨_, eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero h1)⟩

lemma eval_eqn (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) (x : Fin m → K) (i : Fin m) :
    MvPolynomial.eval x (feq K k h e m i) = eqn K k h e m 1 x i ∧ MvPolynomial.eval x (geq K k h e m i) = eqn K k h e m 0 x i := by
  unfold feq geq
  constructor
  · rw [eqn_map hk he hm (MvPolynomial.eval x) (fun c => by rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]; rfl), map_one]
    simp
  · rw [eqn_map hk he hm (MvPolynomial.eval x) (fun c => by rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]; rfl), map_zero]
    simp

lemma infinity [IsAlgClosed K] (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) (x : Fin m → K)
    (hx : ∀ i, MvPolynomial.eval x (geq K k h e m i) = 0) : x = 0 := by
  obtain ⟨hS, hH⟩ := (eqn_zero_iff (K := K) hk hh he hm 0 x).mp fun i => by rw [← (eval_eqn hk he hm x i).2]; exact hx i
  obtain ⟨L, hL⟩ := const_of_S hk hh he hm hS
  have hdiv := division (K := K) (h := h) hk he hm 0 x
  rw [hL] at hdiv
  set Q := QQ m x with hQ
  set H := Hw K k h e m 0 x with hHd
  have hD : Dw k h e 0 Q = X ^ e * PaperB.Dpoly (k + 2 * e) h 0 Q := by
    unfold Dw PaperB.Dpoly
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · simp
    · simp only [one_ne_zero, ↓reduceIte, mul_zero, C_0, sub_zero, mul_one, pow_one]; ring
  have hL0 : L = 0 := by
    have h1 := congrArg (eval 0) hdiv
    simp only [Fw, eval_mul, eval_pow, eval_X, eval_add, eval_C, zero_pow (show k ≠ 0 by omega), zero_mul] at h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · rw [hH rfl, mul_zero, zero_add] at h1; exact h1.symm
    · rw [hD, eval_mul, pow_one, eval_X, zero_mul, zero_pow two_ne_zero, zero_mul, zero_add] at h1; exact h1.symm
  have h2 : PaperB.Fpoly (k + 2 * e) h 0 Q = PaperB.Dpoly (k + 2 * e) h 0 Q ^ 2 * (X ^ (2 * e) * H) := by
    rw [hL0, C_0, add_zero, hD] at hdiv
    have h3 : Fw k h e 0 Q = PaperB.Fpoly (k + 2 * e) h 0 Q := by unfold Fw PaperB.Fpoly; rw [C_0, sub_zero, mul_zero, pow_zero, mul_one, pow_add]
    rw [← h3, hdiv]; ring
  have h4 : Q = X ^ m := eq_X_pow (QQ_monic x) (QQ_natDegree_eq x) fun ρ hρ =>
    only_power (by omega) hh hm (QQ_monic x) (QQ_natDegree_eq x) h2 hρ
  funext i
  have h5 := congrArg (fun P => P.coeff (i : ℕ)) h4
  simp only [hQ, QQ_coeff, i.2, dite_true, coeff_X_pow] at h5
  rw [ite_eq_right (by have := i.2; omega)] at h5
  exact h5

/-! ## The solutions -/

lemma solution_iff (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) (x : Fin m → K) :
    (∀ i, MvPolynomial.eval x (feq K k h e m i) = 0) ↔ PaperB.IsSolution k h e m (QQ m x) := by
  have h0 : (∀ i, MvPolynomial.eval x (feq K k h e m i) = 0) ↔ ∀ i, eqn K k h e m 1 x i = 0 :=
    forall_congr' fun i => by rw [(eval_eqn hk he hm x i).1]
  rw [h0, eqn_zero_iff hk hh he hm]
  constructor
  · rintro ⟨hS, hH⟩
    obtain ⟨L, hL⟩ := const_of_S hk hh he hm hS
    refine ⟨QQ_monic x, QQ_natDegree_eq x, Hw K k h e m 1 x, L, ?_, hH⟩
    have hdiv := division (K := K) (h := h) hk he hm 1 x
    rwa [hL, Fw_one, Dw_one] at hdiv
  · rintro ⟨_, _, H, L, hF, hH⟩
    have hE := (Ew_monic (K := K) (h := h) hk he hm 1 x).1
    have hd : (C L : K[X]).degree < (Ew K k h e m 1 x ^ 2).degree := by
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_eq_natDegree (hE.pow 2).ne_zero, hE.natDegree_pow, Ew_natDegree hk he hm]
      exact_mod_cast (show 0 < 2 * (m + e) by omega)
    obtain ⟨h1, h2⟩ := division_unique (K := K) (h := h) hk he hm (w := 1) (x := x) (H := H) (R := C L) hd (by rw [Fw_one, Dw_one]; exact hF)
    refine ⟨?_, fun h => by rw [h1]; exact hH h⟩
    have h3 := R_deriv (K := K) (h := h) hk hh he hm 1 x
    rw [h2, derivative_C] at h3
    refine (mul_eq_zero.mp h3.symm).resolve_left fun hD => ?_
    exact hE.ne_zero (by unfold Ew; rw [hD, mul_zero])

/-! ## The Jacobian -/

lemma jac_unit [IsAlgClosed K] (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) (x : Fin m → K)
    (hx : ∀ i, MvPolynomial.eval x (feq K k h e m i) = 0) : IsUnit (jac (feq K k h e m) x) := by
  have hsol := (solution_iff hk hh he hm x).mp hx
  have hker : ∀ δ : Fin m → K, (jac (feq K k h e m) x).mulVec δ = 0 → δ = 0 := by
    intro δ hδ
    let v : Fin m → K[ε] := fun l => ε * algebraMap K K[ε] (δ l)
    let y : Fin m → K[ε] := fun l => algebraMap K K[ε] (x l) + v l
    let δQ : K[X] := ∑ l : Fin m, C (δ l) * X ^ (l : ℕ)
    have hδc : ∀ n, δQ.coeff n = if h : n < m then δ ⟨n, h⟩ else 0 := fun n => by
      simp only [δQ, finsetSum_coeff, coeff_C_mul_X_pow]
      split_ifs with h1
      · rw [Finset.sum_eq_single ⟨n, h1⟩ (fun i _ hi => ite_eq_right fun h => hi (Fin.ext h.symm)) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega)
    have hlift : QQ m y = PaperB.lift (QQ m x) δQ := by
      refine Polynomial.ext fun n => ?_
      rw [PaperB.coeff_lift, QQ_coeff, QQ_coeff, hδc]
      split_ifs with h1 h2
      · simp only [y, v, algebraMap_eq_inl]
      · simp
      · simp
    have hI : (Ideal.span {(ε : K[ε])}) ^ 2 = ⊥ := by
      rw [Ideal.span_singleton_pow, pow_two, eps_mul_eps]; simp
    have heq : ∀ i, eqn K k h e m (1 : K[ε]) y i = 0 := fun i => by
      have h1 := eqn_map (K := K) (h := h) hk he hm (MvPolynomial.aeval y : MvPolynomial (Fin m) K →ₐ[K] K[ε]).toRingHom
        (fun c => (MvPolynomial.aeval y : MvPolynomial (Fin m) K →ₐ[K] K[ε]).commutes c) 1 MvPolynomial.X i
      have h2 : (fun l => (MvPolynomial.aeval y : MvPolynomial (Fin m) K →ₐ[K] K[ε]).toRingHom (MvPolynomial.X l)) = y :=
        funext fun l => MvPolynomial.aeval_X y l
      rw [map_one, h2] at h1
      rw [← h1]
      have h3 := taylor (Ideal.span {(ε : K[ε])}) x (v := v) (fun l => Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)) (feq K k h e m i)
      rw [hI, Ideal.mem_bot, hx i, map_zero, sub_zero, sub_eq_zero] at h3
      change MvPolynomial.aeval y (feq K k h e m i) = 0
      rw [h3]
      have h4 := congrFun hδ i
      simp only [Matrix.mulVec, dotProduct, jac, Matrix.of_apply, Pi.zero_apply] at h4
      have h5 : ∀ l, algebraMap K K[ε] (MvPolynomial.eval x (MvPolynomial.pderiv l (feq K k h e m i))) * v l =
          ε * algebraMap K K[ε] (MvPolynomial.eval x (MvPolynomial.pderiv l (feq K k h e m i)) * δ l) := fun l => by
        simp only [v, map_mul]; ring
      rw [Finset.sum_congr rfl fun l _ => h5 l, ← Finset.mul_sum, ← map_sum, h4, map_zero, mul_zero]
    obtain ⟨hS, hH⟩ := (eqn_zero_iff (K := K) hk hh he hm (1 : K[ε]) y).mp heq
    have hdiv := division (K := K) (h := h) hk he hm (1 : K[ε]) y
    have hR := R_deriv (K := K) (h := h) hk hh he hm (1 : K[ε]) y
    rw [Fw_one, Dw_one, hlift] at hdiv
    rw [Dw_one, hlift] at hR
    have hδ0 := PaperB.jacobian_injective hk hh he hm hsol (δQ := δQ) (by
      rw [degree_lt_iff_coeff_zero]; intro n hn; rw [hδc, dite_eq_right (by omega)]) hdiv hR hS hH
    funext l
    have := hδc l
    rw [hδ0, coeff_zero, dite_eq_left l.2] at this
    exact this.symm
  exact Matrix.mulVec_injective_iff_isUnit.mp fun a b hab =>
    sub_eq_zero.mp (hker (a - b) (by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hab))

/-! ## The count -/

/-- The number of solutions over an algebraically closed field of characteristic `0`, `h ≥ 2`, if there is one. -/
theorem solution_count_of_exists [IsAlgClosed K] (hk : 1 ≤ k) (hh : 2 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m)
    (hne : ∃ Q : K[X], PaperB.IsSolution k h e m Q) :
    {Q : K[X] | PaperB.IsSolution k h e m Q}.Finite ∧ {Q : K[X] | PaperB.IsSolution k h e m Q}.ncard = (T0 k h e m).choose m := by
  have hmT : m ≤ T0 k h e m := by
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 2 := ⟨h - 2, by omega⟩
    unfold T0
    have : (j + 2 - 1) * m = j * m + m := by rw [show j + 2 - 1 = j + 1 by omega]; ring
    omega
  obtain ⟨h1, h2⟩ := weighted_count (K := K) (a := fun l : Fin m => m - (l : ℕ)) (d := fun l : Fin m => T0 k h e m - l) (f := feq K k h e m)
    (g := geq K k h e m) (fun l => by have := l.2; omega) (fun l => by have := l.2; omega) (fun i => (feq_leading hk hh he hm i).1)
    (fun i => (feq_leading hk hh he hm i).2) (infinity hk (by omega) he hm) (jac_unit hk (by omega) he hm) (by
      obtain ⟨Q, hQ⟩ := hne
      refine ⟨fun i => Q.coeff i, (solution_iff hk (by omega) he hm _).mpr ?_⟩
      rw [QQ_surj hQ.1 hQ.2.1]; exact hQ)
  set Z := {x : Fin m → K | ∀ i, MvPolynomial.eval x (feq K k h e m i) = 0}
  have himg : {Q : K[X] | PaperB.IsSolution k h e m Q} = QQ m '' Z := by
    ext Q
    constructor
    · intro hQ
      refine ⟨fun i => Q.coeff i, (solution_iff hk (by omega) he hm _).mpr ?_, QQ_surj hQ.1 hQ.2.1⟩
      rw [QQ_surj hQ.1 hQ.2.1]; exact hQ
    · rintro ⟨x, hx, rfl⟩
      exact (solution_iff hk (by omega) he hm x).mp hx
  rw [himg]
  refine ⟨h1.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ QQ_injective]
  rw [Fin.prod_univ_eq_prod_range (fun l => m - l) m, Fin.prod_univ_eq_prod_range (fun l => T0 k h e m - l) m, ← Nat.descFactorial_eq_prod_range,
    ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) h2

end

lemma isSolution_map {k h e m : ℕ} {Q : ℝ[X]} (hQ : PaperB.IsSolution k h e m Q) :
    PaperB.IsSolution k h e m (Q.map (algebraMap ℝ ℂ)) := by
  obtain ⟨h1, h2, H, L, h3, h4⟩ := hQ
  refine ⟨h1.map _, by rw [natDegree_map, h2], H.map (algebraMap ℝ ℂ), (L : ℂ), ?_, fun h5 => ?_⟩
  · have h6 := congrArg (Polynomial.map (algebraMap ℝ ℂ)) h3
    unfold PaperB.Fpoly PaperB.Dpoly at h6 ⊢
    split_ifs at h6 ⊢ with h5
    · simpa [Polynomial.map_mul, Polynomial.map_pow, derivative_map] using h6
    · simpa [Polynomial.map_mul, Polynomial.map_pow, derivative_map] using h6
  · have h6 := Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) (1 : ℝ) (p := H)
    rw [map_one, h4 h5, map_zero] at h6
    rw [eval_map]; exact h6

/-- **Proposition 2.7, the number of solutions.** For `k ≥ 1`, `m ≥ 1` and the parameters of Theorem 2.1, `(h, e) = (2, 0)` for the first
class and `(4, 0)`, `(4, 1)` for the second, the system has exactly `binom(N - d - 1, m)` complex solutions `Q`, where
`N = k + hm + 2e` and `d = m + e`. (`m = 0`: only `Q = 1`.) The other statements of the proposition are `PaperB.a2` and
`PaperB.jacobian_injective`. -/
theorem solution_count {k h e m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hhe : (h = 2 ∧ e = 0) ∨ (h = 4 ∧ e ≤ 1)) :
    {Q : ℂ[X] | PaperB.IsSolution k h e m Q}.Finite ∧
      {Q : ℂ[X] | PaperB.IsSolution k h e m Q}.ncard = ((k + h * m + 2 * e) - (m + e) - 1).choose m := by
  have hT : T0 k h e m = (k + h * m + 2 * e) - (m + e) - 1 := by
    unfold T0
    rcases hhe with ⟨rfl, rfl⟩ | ⟨rfl, he⟩ <;> omega
  rw [← hT]
  refine solution_count_of_exists hk (by omega) (by omega) hm ?_
  rcases hhe with ⟨rfl, rfl⟩ | ⟨rfl, he⟩
  · obtain ⟨Q, ⟨h1, h2, _, H, L, h3, h4⟩, _⟩ := (ruleset_class1 k hk m hm).1
    refine ⟨_, isSolution_map (Q := Q) ⟨h1, h2, H, L, ?_, fun _ => h4⟩⟩
    simp only [PaperB.Fpoly, PaperB.Dpoly, ↓reduceIte, mul_zero, pow_zero, mul_one]
    exact_mod_cast h3
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · obtain ⟨Q, ⟨h1, h2, _, H, L, h3, h4⟩, _⟩ := (ruleset_class2_even k hk m hm).1
      refine ⟨_, isSolution_map (Q := Q) ⟨h1, h2, H, L, ?_, fun _ => h4⟩⟩
      simp only [PaperB.Fpoly, PaperB.Dpoly, ↓reduceIte, mul_zero, pow_zero, mul_one]
      exact_mod_cast h3
    · obtain ⟨Q, ⟨h1, h2, _, H, L, h3⟩, _⟩ := (ruleset_class2_odd k hk m hm).1
      refine ⟨_, isSolution_map (Q := Q) ⟨h1, h2, H, L, ?_, fun h => absurd h one_ne_zero⟩⟩
      simp only [PaperB.Fpoly, PaperB.Dpoly, one_ne_zero, ↓reduceIte, mul_one]
      exact_mod_cast h3

end DiscreteSmoothing.Count

#print axioms DiscreteSmoothing.Count.solution_count_of_exists
#print axioms DiscreteSmoothing.Count.solution_count
