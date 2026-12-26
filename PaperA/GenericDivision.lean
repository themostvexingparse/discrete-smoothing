import PaperB.Tangent
import PaperA.WeightedBezout3

/-!
# The division system with a homogenizing parameter (for Proposition 2.7)

`Q = t^m + ∑ x_i t^i` over a commutative `K`-algebra `B`; `F = t^k (t - w)^{2e} Q^h`, `D` as in the paper with `t - w` in place of `t - 1`,
`F = D² H + R`, `R' = D S`. The equations are the coefficients of `S`, and `H(w) = 0` if `e = 0`.
-/

open Polynomial

namespace DiscreteSmoothing.Count

section
variable {B : Type*} [CommRing B] (k h e m : ℕ)

/-- The generic monic polynomial. -/
noncomputable def QQ (x : Fin m → B) : B[X] := X ^ m + ∑ i, C (x i) * X ^ (i : ℕ)

noncomputable def Fw (w : B) (Q : B[X]) : B[X] := X ^ k * (X - C w) ^ (2 * e) * Q ^ h

noncomputable def Dw (w : B) (Q : B[X]) : B[X] :=
  if e = 0 then C (k : B) * Q + C (h : B) * X * derivative Q
  else (C ((k + 2 : ℕ) : B) * X - C ((k : B) * w)) * Q + C (h : B) * X * (X - C w) * derivative Q

noncomputable def Ww (w : B) (Q : B[X]) : B[X] := X ^ (k - 1) * (X - C w) ^ (2 * e - 1) * Q ^ (h - 1)

variable {k h e m}

lemma Fw_deriv (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (w : B) (Q : B[X]) : derivative (Fw k h e w Q) = Ww k h e w Q * Dw k h e w Q := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  interval_cases e
  · simp only [Fw, Ww, Dw, ↓reduceIte, derivative_mul, derivative_X, derivative_pow, mul_zero, pow_zero, Nat.add_sub_cancel, derivative_one,
      Nat.zero_sub, mul_one, add_zero]
    push_cast; ring
  · simp only [Fw, Ww, Dw, one_ne_zero, ↓reduceIte, derivative_mul, derivative_X_pow, derivative_pow, derivative_sub, derivative_X, derivative_C,
      Nat.add_sub_cancel, mul_one, sub_zero]
    push_cast
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    ring

lemma QQ_coeff (x : Fin m → B) (n : ℕ) : (QQ m x).coeff n = if h : n < m then x ⟨n, h⟩ else if n = m then 1 else 0 := by
  unfold QQ
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h1 : n < m
  · rw [dite_eq_left h1, ite_eq_right (by omega), Finset.sum_eq_single ⟨n, h1⟩ (fun i _ hi => ite_eq_right fun h => hi (Fin.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, zero_add]
  · rw [dite_eq_right h1, Finset.sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega), add_zero]

lemma QQ_natDegree (x : Fin m → B) : (QQ m x).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by rw [QQ_coeff, dite_eq_right (by omega), ite_eq_right (by omega)]

lemma QQ_monic (x : Fin m → B) : (QQ m x).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (QQ_natDegree x) (by rw [QQ_coeff, dite_eq_right (by omega), ite_eq_left rfl])

lemma QQ_map {B' : Type*} [CommRing B'] (ρ : B →+* B') (x : Fin m → B) : (QQ m x).map ρ = QQ m (fun i => ρ (x i)) := by
  unfold QQ; simp [Polynomial.map_sum]

lemma Fw_map {B' : Type*} [CommRing B'] (ρ : B →+* B') (w : B) (Q : B[X]) : (Fw k h e w Q).map ρ = Fw k h e (ρ w) (Q.map ρ) := by
  unfold Fw; simp

lemma Ww_map {B' : Type*} [CommRing B'] (ρ : B →+* B') (w : B) (Q : B[X]) : (Ww k h e w Q).map ρ = Ww k h e (ρ w) (Q.map ρ) := by
  unfold Ww; simp

lemma Dw_map {B' : Type*} [CommRing B'] (ρ : B →+* B') (w : B) (Q : B[X]) : (Dw k h e w Q).map ρ = Dw k h e (ρ w) (Q.map ρ) := by
  unfold Dw; split_ifs <;>
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, derivative_map, map_natCast, Polynomial.map_natCast, map_mul]

/-- Degree and leading coefficient of `D`. -/
lemma Dw_lead (he : e ≤ 1) (hm : 1 ≤ m) (w : B) (x : Fin m → B) :
    (Dw k h e w (QQ m x)).natDegree ≤ m + e ∧ (Dw k h e w (QQ m x)).coeff (m + e) = ((k + 2 * e + h * m : ℕ) : B) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hc : (QQ (m' + 1) x).coeff (m' + 1) = 1 := by rw [QQ_coeff, dite_eq_right (by omega), ite_eq_left rfl]
  have hz : ∀ i, m' + 1 < i → (QQ (m' + 1) x).coeff i = 0 := fun i hi => by rw [QQ_coeff, dite_eq_right (by omega), ite_eq_right (by omega)]
  set Q := QQ (m' + 1) x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
  · have e0 : Dw k h 0 w Q = C (k : B) * Q + C (h : B) * (X * derivative Q) := by simp only [Dw, ↓reduceIte]; ring
    rw [e0]
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_, ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_derivative, hz _ (by omega)]; ring
    · rw [add_zero, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_derivative, hc]; push_cast; ring
  · have e0 : Dw k h 1 w Q = C ((k + 2 : ℕ) : B) * (X * Q) - C ((k : B) * w) * Q + C (h : B) * (X * (X * derivative Q)) - C ((h : B) * w) * (X * derivative Q) := by
      simp only [Dw, one_ne_zero, ↓reduceIte, C_mul]; ring
    rw [e0]
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_, ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 + 1 := ⟨n - 2, by omega⟩
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative]
      rw [hz (n + 1) (by omega), hz (n + 1 + 1) (by omega)]; ring
    · simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative]
      rw [hc, hz (m' + 1 + 1) (by omega)]; push_cast; ring

end

section
variable {K : Type*} [Field K] [CharZero K] {B : Type*} [CommRing B] [Algebra K B] (k h e m : ℕ)

/-- `N = k + 2e + hm` in `K`. -/
noncomputable def nu (K : Type*) [Field K] (k h e m : ℕ) : K := ((k + 2 * e + h * m : ℕ) : K)

variable (K) in
/-- `D/N`, monic. -/
noncomputable def Ew (w : B) (x : Fin m → B) : B[X] := C (algebraMap K B (nu K k h e m)⁻¹) * Dw k h e w (QQ m x)

variable (K) in
noncomputable def Hw (w : B) (x : Fin m → B) : B[X] :=
  C (algebraMap K B ((nu K k h e m)⁻¹ ^ 2)) * (Fw k h e w (QQ m x) /ₘ Ew K k h e m w x ^ 2)

variable (K) in
noncomputable def Rw (w : B) (x : Fin m → B) : B[X] := Fw k h e w (QQ m x) %ₘ Ew K k h e m w x ^ 2

variable (K) in
noncomputable def Sw (w : B) (x : Fin m → B) : B[X] :=
  Ww k h e w (QQ m x) - C 2 * derivative (Dw k h e w (QQ m x)) * Hw K k h e m w x - Dw k h e w (QQ m x) * derivative (Hw K k h e m w x)

variable (K) in
/-- The `m` equations. -/
noncomputable def eqn (w : B) (x : Fin m → B) (i : Fin m) : B :=
  if e = 0 ∧ (i : ℕ) + 1 = m then (Hw K k h e m w x).eval w else (Sw K k h e m w x).coeff i

variable {k h e m}

omit [CharZero K] in
lemma nu_alg [CharZero K] (hk : 1 ≤ k) : algebraMap K B (nu K k h e m)⁻¹ * ((k + 2 * e + h * m : ℕ) : B) = 1 := by
  have h1 : (nu K k h e m) ≠ 0 := by unfold nu; exact_mod_cast (show k + 2 * e + h * m ≠ 0 by omega)
  have h2 : ((k + 2 * e + h * m : ℕ) : B) = algebraMap K B (nu K k h e m) := by unfold nu; rw [map_natCast]
  rw [h2, ← map_mul, inv_mul_cancel₀ h1, map_one]

lemma Ew_monic (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) (w : B) (x : Fin m → B) : (Ew K k h e m w x).Monic ∧ (Ew K k h e m w x).natDegree ≤ m + e := by
  obtain ⟨h1, h2⟩ := Dw_lead (k := k) (h := h) he hm w x
  have h3 : (Ew K k h e m w x).natDegree ≤ m + e := (natDegree_C_mul_le _ _).trans h1
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ h3 (by unfold Ew; rw [coeff_C_mul, h2, nu_alg hk]), h3⟩

lemma Ew_natDegree [Nontrivial B] (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) (w : B) (x : Fin m → B) : (Ew K k h e m w x).natDegree = m + e := by
  obtain ⟨h1, h2⟩ := Dw_lead (k := k) (h := h) he hm w x
  refine le_antisymm (Ew_monic hk he hm w x).2 (le_natDegree_of_ne_zero ?_)
  unfold Ew; rw [coeff_C_mul, h2, nu_alg hk]; exact one_ne_zero

lemma D_eq (hk : 1 ≤ k) (w : B) (x : Fin m → B) : Dw k h e w (QQ m x) = C ((k + 2 * e + h * m : ℕ) : B) * Ew K k h e m w x := by
  unfold Ew; rw [← mul_assoc, ← C_mul, mul_comm (_ : B), nu_alg hk, C_1, one_mul]

/-- The division. -/
lemma division (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) (w : B) (x : Fin m → B) :
    Fw k h e w (QQ m x) = Dw k h e w (QQ m x) ^ 2 * Hw K k h e m w x + Rw K k h e m w x := by
  have h1 := modByMonic_add_div (Fw k h e w (QQ m x)) (Ew K k h e m w x ^ 2)
  have h2 : Dw k h e w (QQ m x) ^ 2 * Hw K k h e m w x = Ew K k h e m w x ^ 2 * (Fw k h e w (QQ m x) /ₘ Ew K k h e m w x ^ 2) := by
    unfold Hw; rw [D_eq (K := K) hk]
    have h3 : (C ((k + 2 * e + h * m : ℕ) : B)) ^ 2 * C (algebraMap K B ((nu K k h e m)⁻¹ ^ 2)) = 1 := by
      rw [← C_pow, ← C_mul, map_pow, ← mul_pow, mul_comm, nu_alg hk, one_pow, C_1]
    linear_combination (Ew K k h e m w x ^ 2 * (Fw k h e w (QQ m x) /ₘ Ew K k h e m w x ^ 2)) * h3
  rw [h2]; unfold Rw; rw [add_comm]; exact h1.symm

lemma R_deriv (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) (w : B) (x : Fin m → B) :
    derivative (Rw K k h e m w x) = Dw k h e w (QQ m x) * Sw K k h e m w x := by
  have h1 := congrArg derivative (division (K := K) (h := h) hk he hm w x)
  rw [Fw_deriv hk hh he, derivative_add, derivative_mul, derivative_pow] at h1
  unfold Sw
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h1
  linear_combination -h1

lemma R_degree [Nontrivial B] (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) (w : B) (x : Fin m → B) :
    (Rw K k h e m w x).degree < (Ew K k h e m w x ^ 2).degree := degree_modByMonic_lt _ ((Ew_monic hk he hm w x).1.pow 2)

/-- Uniqueness of the division. -/
lemma division_unique [Nontrivial B] (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) {w : B} {x : Fin m → B} {H R : B[X]}
    (hd : R.degree < (Ew K k h e m w x ^ 2).degree) (hF : Fw k h e w (QQ m x) = Dw k h e w (QQ m x) ^ 2 * H + R) :
    Hw K k h e m w x = H ∧ Rw K k h e m w x = R := by
  have h3 : C (algebraMap K B ((nu K k h e m)⁻¹ ^ 2)) * (C ((k + 2 * e + h * m : ℕ) : B)) ^ 2 = 1 := by
    rw [← C_pow, ← C_mul, map_pow, ← mul_pow, nu_alg hk, one_pow, C_1]
  obtain ⟨h1, h2⟩ := div_modByMonic_unique (C ((k + 2 * e + h * m : ℕ) : B) ^ 2 * H) R ((Ew_monic (K := K) (h := h) hk he hm w x).1.pow 2)
    (f := Fw k h e w (QQ m x)) ⟨by rw [hF, D_eq (K := K) hk]; ring, hd⟩
  refine ⟨?_, h2⟩
  unfold Hw; rw [h1, ← mul_assoc, h3, one_mul]

/-- `deg S ≤ d - 2`. -/
lemma S_coeff [Nontrivial B] (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) (w : B) (x : Fin m → B) {n : ℕ} (hn : m + e ≤ n + 1) :
    (Sw K k h e m w x).coeff n = 0 := by
  by_contra h0
  have hS : Sw K k h e m w x ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  obtain ⟨hE, _⟩ := Ew_monic (K := K) (h := h) hk he hm w x
  have hEd := Ew_natDegree (K := K) (h := h) hk he hm w x
  have h1 : C (algebraMap K B (nu K k h e m)⁻¹) * derivative (Rw K k h e m w x) = Ew K k h e m w x * Sw K k h e m w x := by
    rw [R_deriv hk hh he hm]; unfold Ew; ring
  have h2 : (Ew K k h e m w x * Sw K k h e m w x).natDegree = m + e + (Sw K k h e m w x).natDegree := by rw [hE.natDegree_mul' hS, hEd]
  have h3 : n ≤ (Sw K k h e m w x).natDegree := le_natDegree_of_ne_zero h0
  have h4 : (Rw K k h e m w x).natDegree < (m + e) * 2 := by
    have h5 := natDegree_modByMonic_lt (Fw k h e w (QQ m x)) (hE.pow 2) (fun h => by
      have := congrArg natDegree h
      rw [hE.natDegree_pow, hEd, natDegree_one] at this; omega)
    rw [hE.natDegree_pow, hEd] at h5; unfold Rw; omega
  have h6 : (Ew K k h e m w x * Sw K k h e m w x).natDegree ≤ (Rw K k h e m w x).natDegree - 1 := by
    rw [← h1]; exact (natDegree_C_mul_le _ _).trans (natDegree_derivative_le _)
  omega

lemma eqn_zero_iff [Nontrivial B] (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) (w : B) (x : Fin m → B) :
    (∀ i, eqn K k h e m w x i = 0) ↔ Sw K k h e m w x = 0 ∧ (e = 0 → (Hw K k h e m w x).eval w = 0) := by
  constructor
  · intro h1
    have h2 : e = 0 → (Hw K k h e m w x).eval w = 0 := fun h0 => by
      have := h1 ⟨m - 1, by omega⟩
      unfold eqn at this; rwa [ite_eq_left ⟨h0, by simp only; omega⟩] at this
    refine ⟨Polynomial.ext fun n => ?_, h2⟩
    rw [coeff_zero]
    by_cases hn : m + e ≤ n + 1
    · exact S_coeff hk hh he hm w x hn
    · have := h1 ⟨n, by omega⟩
      unfold eqn at this; rwa [ite_eq_right (by simp only; omega)] at this
  · rintro ⟨h1, h2⟩ i
    unfold eqn
    split_ifs with h3
    · exact h2 h3.1
    · rw [h1, coeff_zero]

/-- The equations are natural. -/
lemma eqn_map {B' : Type*} [CommRing B'] [Algebra K B'] (hk : 1 ≤ k) (he : e ≤ 1) (hm : 1 ≤ m) (ρ : B →+* B')
    (hρ : ∀ c : K, ρ (algebraMap K B c) = algebraMap K B' c) (w : B) (x : Fin m → B) (i : Fin m) :
    ρ (eqn K k h e m w x i) = eqn K k h e m (ρ w) (fun i => ρ (x i)) i := by
  have hE : (Ew K k h e m w x).map ρ = Ew K k h e m (ρ w) fun i => ρ (x i) := by
    unfold Ew; rw [Polynomial.map_mul, map_C, hρ, Dw_map, QQ_map]
  have hH : (Hw K k h e m w x).map ρ = Hw K k h e m (ρ w) fun i => ρ (x i) := by
    unfold Hw
    rw [Polynomial.map_mul, map_C, hρ, map_divByMonic ρ ((Ew_monic hk he hm w x).1.pow 2), Polynomial.map_pow, hE, Fw_map, QQ_map]
  have hS : (Sw K k h e m w x).map ρ = Sw K k h e m (ρ w) fun i => ρ (x i) := by
    have h2 : (C (2 : B)).map ρ = C 2 := by rw [map_C, map_ofNat]
    unfold Sw
    simp only [Polynomial.map_sub, Polynomial.map_mul, h2, ← derivative_map, hH, Dw_map, Ww_map, QQ_map]
  unfold eqn
  split_ifs
  · rw [← hH, eval_map, eval₂_at_apply]
  · rw [← hS, coeff_map]

end

end DiscreteSmoothing.Count

#print axioms DiscreteSmoothing.Count.eqn_map
#print axioms DiscreteSmoothing.Count.eqn_zero_iff
#print axioms DiscreteSmoothing.Count.division_unique
