import PaperA.SeriesQuotient

/-!
# The linearized equation (Paper A, Section 5)

Write `k = q + 1`, `D = k G + 2 X G'`, and `2 D' V + D V' + ρ X^q G = 0`. This is the derivative of `D² V + ρ X^k G² = E²`.

* `linearized`: if `(g, v)` solves the linearized equation, then `g = e G + D p` and `v = 2 X V' p - 2 k V p - 4 X V p'`, where the
  coefficients of `p` are `O(2^j)`.
* `contraction`: if `V` is monic of degree `q` with small lower coefficients and `v` has degree less than `q`, then `p = 0`.
* `first_order_solution`: if `v = u - X V` with `u` of degree less than `q`, then `p = (X - w)/6` with `w` the coefficient of
  `X^{q-1}` in `V`.
-/

open PowerSeries

namespace DiscreteSmoothing.Limit

lemma const_of_deriv {f : ℂ⟦X⟧} (h : d⁄dX f = 0) : f = C (coeff 0 f) := by
  refine derivative.ext (by rw [h, derivative_C]) ?_
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_C]

lemma deriv_X_pow_succ (q : ℕ) : d⁄dX (X ^ (q + 1) : ℂ⟦X⟧) = C ((q : ℂ) + 1) * X ^ q := by
  rw [Derivation.leibniz_pow, derivative_X, Nat.add_sub_cancel]
  simp only [smul_eq_mul, mul_one, nsmul_eq_mul]
  rw [Nat.cast_succ, map_add, map_one, map_natCast]

lemma dmul (f g : ℂ⟦X⟧) : d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma dsq (f : ℂ⟦X⟧) : d⁄dX (f ^ 2) = 2 * f * d⁄dX f := by rw [pow_two, dmul]; ring

lemma C_two : (C (2 : ℂ) : ℂ⟦X⟧) = 2 := map_ofNat C 2

lemma C_four : (C (4 : ℂ) : ℂ⟦X⟧) = 4 := map_ofNat C 4

section
variable {q : ℕ} {ρ : ℂ} {G D V : ℂ⟦X⟧}

lemma energy_const (hD : D = C ((q : ℂ) + 1) * G + 2 * X * d⁄dX G) (h1 : 2 * d⁄dX D * V + D * d⁄dX V + C ρ * X ^ q * G = 0) :
    D ^ 2 * V + C ρ * X ^ (q + 1) * G ^ 2 = C (coeff 0 (D ^ 2 * V)) := by
  have h2 : d⁄dX (D ^ 2 * V + C ρ * X ^ (q + 1) * G ^ 2) = 0 := by
    have h3 : d⁄dX (D ^ 2 * V + C ρ * X ^ (q + 1) * G ^ 2) = D * (2 * d⁄dX D * V + D * d⁄dX V + C ρ * X ^ q * G) := by
      simp only [map_add, dmul, dsq, deriv_X_pow_succ, derivative_C]
      generalize d⁄dX D = D'
      generalize d⁄dX V = V'
      rw [hD]; simp only [map_add]; ring
    rw [h3, h1, mul_zero]
  have h4 := const_of_deriv h2
  rw [h4]; congr 1
  rw [map_add]
  have : coeff 0 (C ρ * X ^ (q + 1) * G ^ 2) = 0 := by simp
  rw [this, add_zero]

lemma linear_const {g d v : ℂ⟦X⟧} (hD : D = C ((q : ℂ) + 1) * G + 2 * X * d⁄dX G) (hd : d = C ((q : ℂ) + 1) * g + 2 * X * d⁄dX g)
    (h1 : 2 * d⁄dX D * V + D * d⁄dX V + C ρ * X ^ q * G = 0)
    (h2 : 2 * d⁄dX d * V + d * d⁄dX V + 2 * d⁄dX D * v + D * d⁄dX v + C ρ * X ^ q * g = 0) :
    ∃ c : ℂ, 2 * D * d * V + D ^ 2 * v + 2 * C ρ * X ^ (q + 1) * G * g = C c := by
  refine ⟨_, const_of_deriv ?_⟩
  have h2' : d⁄dX (2 : ℂ⟦X⟧) = 0 := by
    rw [← C_two, derivative_C]
  have h3 : d⁄dX (2 * D * d * V + D ^ 2 * v + 2 * C ρ * X ^ (q + 1) * G * g) =
      D * (2 * d⁄dX d * V + d * d⁄dX V + 2 * d⁄dX D * v + D * d⁄dX v + C ρ * X ^ q * g) +
        d * (2 * d⁄dX D * V + D * d⁄dX V + C ρ * X ^ q * G) := by
    simp only [map_add, dmul, dsq, deriv_X_pow_succ, derivative_C, h2']
    generalize d⁄dX D = D'
    generalize d⁄dX V = V'
    generalize d⁄dX d = d'
    generalize d⁄dX v = v'
    rw [hD, hd]; simp only [map_add]; ring
  rw [h3, h1, h2]; ring

/-- The first-order equation for `p`. -/
lemma linear_algebra {g d v p : ℂ⟦X⟧} {e c c0 : ℂ} (hD : D = C ((q : ℂ) + 1) * G + 2 * X * d⁄dX G)
    (hd : d = C ((q : ℂ) + 1) * g + 2 * X * d⁄dX g) (hD0 : D ≠ 0) (h1 : 2 * d⁄dX D * V + D * d⁄dX V + C ρ * X ^ q * G = 0)
    (h3 : D ^ 2 * V + C ρ * X ^ (q + 1) * G ^ 2 = C c0) (h4 : 2 * D * d * V + D ^ 2 * v + 2 * C ρ * X ^ (q + 1) * G * g = C c)
    (he : c = 2 * e * c0) (hp : D * p = g - C e * G) :
    v = 2 * X * d⁄dX V * p - 2 * C ((q : ℂ) + 1) * V * p - 4 * X * V * d⁄dX p := by
  have hg : g = C e * G + D * p := by rw [hp]; ring
  have hdg : d⁄dX g = C e * d⁄dX G + (d⁄dX D * p + D * d⁄dX p) := by
    rw [hg, map_add, Derivation.leibniz, Derivation.leibniz, derivative_C]
    simp only [smul_eq_mul]; ring
  have hd2 : d = C e * D + C ((q : ℂ) + 1) * D * p + 2 * X * (d⁄dX D * p + D * d⁄dX p) := by
    rw [hd, hdg, hg]
    linear_combination (-(C e)) * hD
  have h5 : (C c : ℂ⟦X⟧) = 2 * C e * C c0 := by rw [he, map_mul, map_mul, C_two]
  refine mul_left_cancel₀ (pow_ne_zero 2 hD0) ?_
  rw [h5, ← h3, hd2, hg, pow_succ X q] at h4
  rw [pow_succ X q] at h3
  linear_combination h4 - 2 * D * X * p * h1

/-- Solutions of the linearized equation. -/
theorem linearized {g d v : ℂ⟦X⟧} (hD : D = C ((q : ℂ) + 1) * G + 2 * X * d⁄dX G) (hd : d = C ((q : ℂ) + 1) * g + 2 * X * d⁄dX g)
    (hG : Conv G) (hg : Conv g) (hV : Conv V) (hv : Conv v) (h0 : coeff 0 (D ^ 2 * V) ≠ 0)
    (h1 : 2 * d⁄dX D * V + D * d⁄dX V + C ρ * X ^ q * G = 0)
    (h2 : 2 * d⁄dX d * V + d * d⁄dX V + 2 * d⁄dX D * v + D * d⁄dX v + C ρ * X ^ q * g = 0) :
    ∃ (p : ℂ⟦X⟧) (e : ℂ), (∃ B : ℝ, ∀ j, ‖coeff j p‖ ≤ B * 2 ^ j) ∧ D * p = g - C e * G ∧
      v = 2 * X * d⁄dX V * p - 2 * C ((q : ℂ) + 1) * V * p - 4 * X * V * d⁄dX p := by
  obtain ⟨c, h4⟩ := linear_const hD hd h1 h2
  have h3 := energy_const hD h1
  set c0 := coeff 0 (D ^ 2 * V) with hc0
  have c2 : Conv (2 : ℂ⟦X⟧) := C_two ▸ conv_C 2
  have hvC2 : ∀ x, val (2 : ℂ⟦X⟧) x = 2 := fun x => by rw [← C_two, val_C]
  have cX : Conv (X : ℂ⟦X⟧) := by simpa using conv_X_pow 1
  have cD : Conv D := by rw [hD]; exact ((conv_C _).mul hG).add ((c2.mul cX).mul hG.deriv)
  have cd : Conv d := by rw [hd]; exact ((conv_C _).mul hg).add ((c2.mul cX).mul hg.deriv)
  have hD0 : D ≠ 0 := by rintro rfl; simp [hc0] at h0
  have he : c = 2 * (c / (2 * c0)) * c0 := by field_simp
  have cn : Conv (C (-(c / (2 * c0))) * G) := (conv_C _).mul hG
  have hneg : g - C (c / (2 * c0)) * G = g + C (-(c / (2 * c0))) * G := by rw [map_neg]; ring
  obtain ⟨p, hp, B, hB⟩ := quotient_bound (hg.add cn) cD fun x hx hx0 => by
    -- the three identities at a zero of `D`
    have e3 : ρ * x ^ (q + 1) * val G x ^ 2 = c0 := by
      have := congrArg (val · x) h3
      beta_reduce at this
      rw [pow_two, pow_two, val_add ((cD.mul cD).mul hV) (((conv_C _).mul (conv_X_pow _)).mul (hG.mul hG)) hx,
        val_mul (cD.mul cD) hV hx, val_mul cD cD hx, val_mul ((conv_C _).mul (conv_X_pow _)) (hG.mul hG) hx,
        val_mul (conv_C _) (conv_X_pow _) hx, val_mul hG hG hx, val_C, val_C, val_X_pow, hx0] at this
      linear_combination this
    have e4 : 2 * ρ * x ^ (q + 1) * val G x * val g x = c := by
      have := congrArg (val · x) h4
      beta_reduce at this
      rw [pow_two, val_add (((c2.mul cD).mul cd |>.mul hV).add ((cD.mul cD).mul hv))
          ((((c2.mul (conv_C _)).mul (conv_X_pow _)).mul hG).mul hg) hx,
        val_add ((c2.mul cD).mul cd |>.mul hV) ((cD.mul cD).mul hv) hx, val_mul ((c2.mul cD).mul cd) hV hx,
        val_mul (c2.mul cD) cd hx, val_mul c2 cD hx, val_mul (cD.mul cD) hv hx, val_mul cD cD hx,
        val_mul (((c2.mul (conv_C _)).mul (conv_X_pow _)).mul hG) hg hx, val_mul ((c2.mul (conv_C _)).mul (conv_X_pow _)) hG hx,
        val_mul (c2.mul (conv_C _)) (conv_X_pow _) hx, val_mul c2 (conv_C _) hx, val_C, val_C, val_X_pow, hx0, hvC2] at this
      linear_combination this
    have e1 : 2 * val (d⁄dX D) x * val V x + ρ * x ^ q * val G x = 0 := by
      have := congrArg (val · x) h1
      beta_reduce at this
      rw [val_add (((c2.mul cD.deriv).mul hV).add (cD.mul hV.deriv)) (((conv_C _).mul (conv_X_pow _)).mul hG) hx,
        val_add ((c2.mul cD.deriv).mul hV) (cD.mul hV.deriv) hx, val_mul (c2.mul cD.deriv) hV hx, val_mul c2 cD.deriv hx,
        val_mul cD hV.deriv hx, val_mul ((conv_C _).mul (conv_X_pow _)) hG hx, val_mul (conv_C _) (conv_X_pow _) hx, val_C,
        val_X_pow, hx0, hvC2] at this
      have h0' : val (0 : ℂ⟦X⟧) x = 0 := by simpa using val_C 0 x
      rw [h0'] at this
      linear_combination this
    have hne : ρ * x ^ (q + 1) * val G x ≠ 0 := by
      intro h; apply h0; rw [← e3]; linear_combination val G x * h
    constructor
    · rw [val_add hg cn hx, val_mul (conv_C _) hG hx, val_C]
      refine (mul_eq_zero.mp ?_).resolve_left hne
      field_simp
      linear_combination c0 * e4 - c * e3
    · intro h
      rw [h] at e1
      apply hne
      rw [pow_succ]; linear_combination x * e1
  rw [← hneg] at hp
  exact ⟨p, c / (2 * c0), ⟨B, hB⟩, hp, linear_algebra hD hd hD0 h1 h3 h4 he hp⟩

end

/-- The coefficients of `2 X V' p - 2 k V p - 4 X V p'`. -/
lemma rhs_coeff (q : ℕ) (V p : ℂ⟦X⟧) (n : ℕ) :
    coeff n (2 * X * d⁄dX V * p - 2 * C ((q : ℂ) + 1) * V * p - 4 * X * V * d⁄dX p) =
      ∑ i ∈ Finset.range (n + 1), (2 * (i : ℂ) - 2 * (q + 1) - 4 * ((n - i : ℕ) : ℂ)) * coeff i V * coeff (n - i) p := by
  have hX : ∀ (f : ℂ⟦X⟧) (i : ℕ), coeff i (X * d⁄dX f) = i * coeff i f := by
    intro f i
    cases i with
    | zero => simp
    | succ i => rw [mul_comm, coeff_succ_mul_X, coeff_derivative]; push_cast; ring
  have h : 2 * X * d⁄dX V * p - 2 * C ((q : ℂ) + 1) * V * p - 4 * X * V * d⁄dX p =
      (C 2 * (X * d⁄dX V) - C (2 * ((q : ℂ) + 1)) * V) * p - V * (C 4 * (X * d⁄dX p)) := by
    rw [map_mul C 2]
    rw [C_two, C_four]; ring
  rw [h, map_sub, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (2 * (i : ℂ) - 2 * (q + 1) - 4 * (j : ℂ)) * coeff i V * coeff j p)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, hX, hX]; ring

lemma contraction_step {q : ℕ} {V p : ℂ⟦X⟧} (hq : coeff q V = 1) (hV : ∀ i, q < i → coeff i V = 0) {θ K : ℝ}
    (hθ : (1 + 3 * (q : ℝ)) * ∑ i ∈ Finset.range q, ‖coeff i V‖ * 2 ^ (q - i) ≤ θ) (hK : 0 ≤ K)
    (h : ∀ n, q ≤ n → coeff n (2 * X * d⁄dX V * p - 2 * C ((q : ℂ) + 1) * V * p - 4 * X * V * d⁄dX p) = 0)
    (hp : ∀ j, ‖coeff j p‖ ≤ K * 2 ^ j) (m : ℕ) : ‖coeff m p‖ ≤ (K * θ) * 2 ^ m := by
  have h1 := h (m + q) (by omega)
  rw [rhs_coeff] at h1
  have h2 : ∑ i ∈ Finset.range (m + q + 1), (2 * (i : ℂ) - 2 * (q + 1) - 4 * ((m + q - i : ℕ) : ℂ)) * coeff i V * coeff (m + q - i) p =
      ∑ i ∈ Finset.range (q + 1), (2 * (i : ℂ) - 2 * (q + 1) - 4 * ((m + q - i : ℕ) : ℂ)) * coeff i V * coeff (m + q - i) p := by
    symm
    refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
    · simp only [Finset.mem_range] at hi ⊢; omega
    · rw [hV i (by simpa using hi)]; ring
  rw [h2, Finset.sum_range_succ, Nat.add_sub_cancel, hq] at h1
  have h3 : ((2 + 4 * m : ℕ) : ℂ) * coeff m p =
      ∑ i ∈ Finset.range q, (2 * (i : ℂ) - 2 * (q + 1) - 4 * ((m + q - i : ℕ) : ℂ)) * coeff i V * coeff (m + q - i) p := by
    push_cast; linear_combination -h1
  have h4 : (2 + 4 * (m : ℝ)) * ‖coeff m p‖ ≤ (2 + 4 * (m : ℝ)) * (K * θ * 2 ^ m) := by
    have h5 := congrArg norm h3
    rw [norm_mul, Complex.norm_natCast] at h5
    push_cast at h5
    rw [h5]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range q, (2 + 4 * (m : ℝ)) * (1 + 3 * q) * (‖coeff i V‖ * 2 ^ (q - i)) * (K * 2 ^ m) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < q := by simpa using hi
          obtain ⟨j, rfl⟩ : ∃ j, q = i + j := ⟨q - i, by omega⟩
          have e1 : m + (i + j) - i = m + j := by omega
          have e2 : i + j - i = j := by omega
          rw [e1, e2, norm_mul, norm_mul]
          have h6 : ‖(2 * (i : ℂ) - 2 * (((i + j : ℕ) : ℂ) + 1) - 4 * ((m + j : ℕ) : ℂ))‖ = 2 + 4 * m + 6 * j := by
            have : (2 * (i : ℂ) - 2 * (((i + j : ℕ) : ℂ) + 1) - 4 * ((m + j : ℕ) : ℂ)) = -((2 + 4 * m + 6 * j : ℕ) : ℂ) := by
              push_cast; ring
            rw [this, norm_neg, Complex.norm_natCast]; push_cast; ring
          rw [h6]
          have h7 : (2 + 4 * (m : ℝ) + 6 * j) ≤ (2 + 4 * m) * (1 + 3 * ((i + j : ℕ) : ℝ)) := by
            push_cast
            have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
            have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) i),
              mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) j)]
          calc _ ≤ (2 + 4 * (m : ℝ)) * (1 + 3 * ((i + j : ℕ) : ℝ)) * ‖coeff i V‖ * (K * 2 ^ (m + j)) := by
                gcongr; exact hp _
            _ = _ := by rw [pow_add]; ring
      _ = (2 + 4 * (m : ℝ)) * (((1 + 3 * (q : ℝ)) * ∑ i ∈ Finset.range q, ‖coeff i V‖ * 2 ^ (q - i)) * (K * 2 ^ m)) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (2 + 4 * (m : ℝ)) * (θ * (K * 2 ^ m)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem contraction {q : ℕ} {V p : ℂ⟦X⟧} (hq : coeff q V = 1) (hV : ∀ i, q < i → coeff i V = 0)
    (hθ : (1 + 3 * (q : ℝ)) * ∑ i ∈ Finset.range q, ‖coeff i V‖ * 2 ^ (q - i) ≤ 1 / 2)
    (h : ∀ n, q ≤ n → coeff n (2 * X * d⁄dX V * p - 2 * C ((q : ℂ) + 1) * V * p - 4 * X * V * d⁄dX p) = 0)
    (hp : ∃ K : ℝ, ∀ j, ‖coeff j p‖ ≤ K * 2 ^ j) : p = 0 := by
  obtain ⟨K, hK⟩ := hp
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have h1 : ∀ N : ℕ, ∀ j, ‖coeff j p‖ ≤ (K * (1 / 2) ^ N) * 2 ^ j := by
    intro N
    induction N with
    | zero => simpa using hK
    | succ N ih =>
      intro j
      have := contraction_step hq hV hθ (by positivity) h ih j
      rw [pow_succ]; linarith
  ext j
  rw [map_zero, ← norm_le_zero_iff]
  have h2 : Filter.Tendsto (fun N : ℕ => (K * (1 / 2 : ℝ) ^ N) * 2 ^ j) Filter.atTop (nhds ((K * 0) * 2 ^ j)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul K).mul_const _
  rw [mul_zero, zero_mul] at h2
  exact ge_of_tendsto' h2 fun N => h1 N j

/-- The solution of the first-order equation with the source term `-X V`. -/
theorem first_order_solution {q : ℕ} {V p u : ℂ⟦X⟧} (hq : coeff q V = 1) (hV : ∀ i, q < i → coeff i V = 0)
    (hθ : (1 + 3 * (q : ℝ)) * ∑ i ∈ Finset.range q, ‖coeff i V‖ * 2 ^ (q - i) ≤ 1 / 2) (hu : ∀ n, q ≤ n → coeff n u = 0) {w : ℂ}
    (hw : w = if q = 0 then 0 else coeff (q - 1) V)
    (h : u - X * V = 2 * X * d⁄dX V * p - 2 * C ((q : ℂ) + 1) * V * p - 4 * X * V * d⁄dX p)
    (hp : ∃ K : ℝ, ∀ j, ‖coeff j p‖ ≤ K * 2 ^ j) : p = C (1 / 6) * (X - C w) := by
  set p0 : ℂ⟦X⟧ := C (1 / 6) * (X - C w) with hp0
  have c0 : coeff 0 p0 = -w / 6 := by rw [hp0, coeff_C_mul, map_sub]; simp; ring
  have c1 : coeff 1 p0 = 1 / 6 := by rw [hp0, coeff_C_mul, map_sub, coeff_C]; simp
  have c2 : ∀ j, 2 ≤ j → coeff j p0 = 0 := fun j hj => by
    rw [hp0, coeff_C_mul, map_sub, coeff_X, coeff_C, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  obtain ⟨K, hK⟩ := hp
  refine sub_eq_zero.mp (contraction (p := p - p0) hq hV hθ (fun n hn => ?_) ⟨K + ‖w‖ + 1, fun j => ?_⟩)
  · have e1 : 2 * X * d⁄dX V * (p - p0) - 2 * C ((q : ℂ) + 1) * V * (p - p0) - 4 * X * V * d⁄dX (p - p0) =
        (u - X * V) - (2 * X * d⁄dX V * p0 - 2 * C ((q : ℂ) + 1) * V * p0 - 4 * X * V * d⁄dX p0) := by
      rw [h, map_sub]; ring
    rw [e1, map_sub, map_sub, hu n hn, rhs_coeff]
    -- only the terms `n - i = 0` and `n - i = 1` remain
    have hsum : ∑ i ∈ Finset.range (n + 1), (2 * (i : ℂ) - 2 * (q + 1) - 4 * ((n - i : ℕ) : ℂ)) * coeff i V * coeff (n - i) p0 =
        (2 * (n : ℂ) - 2 * (q + 1)) * coeff n V * (-w / 6) +
          (if n = 0 then 0 else (2 * ((n - 1 : ℕ) : ℂ) - 2 * (q + 1) - 4) * coeff (n - 1) V * (1 / 6)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, c0]
      rcases n with _ | n
      · simp
      · rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_]
        · have : n + 1 - n = 1 := by omega
          rw [this, c1]; simp; ring
        · have : i < n := by simpa using hi
          rw [c2 _ (by omega), mul_zero]
    rw [hsum]
    rcases n with _ | n
    · have hq0 : q = 0 := by omega
      subst hq0
      simp [hw]
    · rw [mul_comm X V, coeff_succ_mul_X, ite_eq_right (by omega), Nat.add_sub_cancel]
      rcases Nat.lt_or_ge q (n + 1) with h1 | h1
      · rw [hV _ h1]
        rcases Nat.lt_or_ge q n with h2 | h2
        · rw [hV _ h2]; ring
        · have : n = q := by omega
          subst this; rw [hq]; ring
      · have : q = n + 1 := by omega
        subst this
        rw [hq, hw, ite_eq_right (by omega), Nat.add_sub_cancel]; push_cast; ring
  · rw [map_sub]
    have h1 : ‖coeff j p0‖ ≤ (‖w‖ + 1) * 2 ^ j := by
      have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have h3 : ‖coeff j p0‖ ≤ ‖w‖ + 1 := by
        rcases j with _ | _ | j
        · rw [c0, norm_div, norm_neg]
          have : ‖(6 : ℂ)‖ = 6 := by norm_num
          rw [this]; linarith [norm_nonneg w]
        · rw [zero_add, c1]
          have : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
          rw [this]; linarith [norm_nonneg w]
        · rw [c2 _ (by omega), norm_zero]; positivity
      nlinarith [norm_nonneg w]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ K * 2 ^ j + (‖w‖ + 1) * 2 ^ j := add_le_add (hK j) h1
      _ = _ := by ring

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.linearized
#print axioms DiscreteSmoothing.Limit.contraction
#print axioms DiscreteSmoothing.Limit.first_order_solution
