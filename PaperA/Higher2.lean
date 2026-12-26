import PaperA.Higher

/-!
# The coefficients of the expansion, second part (Paper A, Section 5)
-/

open PowerSeries Filter Topology Asymptotics

namespace DiscreteSmoothing.Limit

open Flow

/-- The value of `recMap` as a coefficient of a real power series. -/
lemma recMap_real (q : ℕ) (ρ ε : ℝ) (b : Seq) (t : ℕ) : ((t : ℝ) + 1) * recMap q ρ (ε, b) t =
    coeff t (2 * d⁄dX (mk (dc q b)) * mk (fun i => wc q b i - ε * wc' q b i) + mk (dc q b) * d⁄dX (mk fun i => wc q b i - ε * wc' q b i) +
      C ρ * X ^ q * mk fun j => dc q b j / (q + 1 + 2 * j)) := by
  have h := recMap_coeff q ρ ε b t
  have e : 2 * d⁄dX (ser (dc q b)) * ser (fun i => wc q b i - ε * wc' q b i) +
      ser (dc q b) * d⁄dX (ser fun i => wc q b i - ε * wc' q b i) + C (ρ : ℂ) * X ^ q * gser q (dc q b) =
      cpx (2 * d⁄dX (mk (dc q b)) * mk (fun i => wc q b i - ε * wc' q b i) + mk (dc q b) * d⁄dX (mk fun i => wc q b i - ε * wc' q b i) +
      C ρ * X ^ q * mk fun j => dc q b j / (q + 1 + 2 * j)) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, ← cpx_d, cpx_mk, gser]
    simp [cpx]
  rw [e, cpx_coeff] at h
  exact_mod_cast h

/-- Agreement of a polynomial in `ε` with a power series in `ε` up to the order `μ`. -/
def Agr (μ : ℕ) (f : Polynomial ℝ⟦X⟧) (F : ℝ⟦X⟧⟦X⟧) : Prop := ∀ i < μ + 1, f.coeff i = coeff i F

lemma Agr.add {μ : ℕ} {f g : Polynomial ℝ⟦X⟧} {F G : ℝ⟦X⟧⟦X⟧} (hf : Agr μ f F) (hg : Agr μ g G) : Agr μ (f + g) (F + G) := fun i hi => by
  rw [Polynomial.coeff_add, map_add, hf i hi, hg i hi]

lemma Agr.mul {μ : ℕ} {f g : Polynomial ℝ⟦X⟧} {F G : ℝ⟦X⟧⟦X⟧} (hf : Agr μ f F) (hg : Agr μ g G) : Agr μ (f * g) (F * G) := fun i hi => by
  rw [Polynomial.coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  rw [hf _ (by omega), hg _ (by omega)]

lemma agr_C (μ : ℕ) (c : ℝ⟦X⟧) : Agr μ (Polynomial.C c) (C c) := fun i _ => by rw [Polynomial.coeff_C, coeff_C]

/-- The polynomial `∑_{r≤μ} ε^r f_r`. -/
noncomputable def cut (μ : ℕ) (f : ℕ → ℝ⟦X⟧) : Polynomial ℝ⟦X⟧ := ∑ r ∈ Finset.range (μ + 1), Polynomial.C (f r) * Polynomial.X ^ r

lemma cut_coeff {μ : ℕ} (f : ℕ → ℝ⟦X⟧) (i : ℕ) (hi : i < μ + 1) : (cut μ f).coeff i = f i := by
  unfold cut
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i (fun r _ hr => by rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hr)])
    (fun h => absurd (Finset.mem_range.mpr hi) h), Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]

lemma agr_cut (μ : ℕ) (F : ℝ⟦X⟧⟦X⟧) : Agr μ (cut μ fun r => coeff r F) F := fun i hi => cut_coeff _ i hi

lemma cut_eval (μ : ℕ) (f : ℕ → ℝ⟦X⟧) (ε : ℝ) : (cut μ f).eval (C ε) = ∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * f r := by
  unfold cut
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun r _ => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow, mul_comm]

lemma d_cut (μ : ℕ) (f : ℕ → ℝ⟦X⟧) (ε : ℝ) : d⁄dX (∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * f r) = ∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * d⁄dX (f r) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [dmul_gen, derivative_C, mul_zero, add_zero]

lemma coeff_cut (μ : ℕ) (f : ℕ → ℝ⟦X⟧) (ε : ℝ) (j : ℕ) : coeff j (∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * f r) =
    ∑ r ∈ Finset.range (μ + 1), ε ^ r * coeff j (f r) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun r _ => by rw [coeff_C_mul]

/-- `∑_{i ≤ r} X^{r-i} V_i`, the coefficient of `ε^r` in `V/(1 - ε X)`. -/
noncomputable def wr (V : ℕ → ℝ⟦X⟧) (r : ℕ) : ℝ⟦X⟧ := ∑ i ∈ Finset.range (r + 1), X ^ (r - i) * V i

lemma wr_succ (V : ℕ → ℝ⟦X⟧) (r : ℕ) : wr V (r + 1) = X * wr V r + V (r + 1) := by
  unfold wr
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have : r + 1 - i = (r - i) + 1 := by have := Finset.mem_range.mp hi; omega
  rw [this, pow_succ]; ring

lemma wr_zero (V : ℕ → ℝ⟦X⟧) : wr V 0 = V 0 := by simp [wr]

lemma wr_coeff_zero (V : ℕ → ℝ⟦X⟧) (r : ℕ) : coeff 0 (wr V r) = coeff 0 (V r) := by
  cases r with
  | zero => rw [wr_zero]
  | succ r => rw [wr_succ, map_add, mul_comm, coeff_zero_mul_X, zero_add]

/-- `(1 - ε X) ∑ ε^r W_r` against `V`. -/
lemma telescope (μ : ℕ) (V : ℕ → ℝ⟦X⟧) (ε : ℝ) : (1 - C ε * X) * ∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * wr V r =
    ∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * V r - C (ε ^ (μ + 1)) * (X * wr V μ) := by
  induction μ with
  | zero => rw [Finset.sum_range_one, Finset.sum_range_one, wr_zero]; simp only [map_pow, zero_add, pow_one, pow_zero, map_one]; ring
  | succ μ ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ _ (μ + 1), wr_succ]
    simp only [map_pow]; ring

section
variable {q : ℕ} {ρ : ℝ} {b : Seq}

/-- The coefficient of `X^{q-s}` in `W`, and `0` for `s > q`. -/
noncomputable def wt (q : ℕ) (w : ℕ → ℝ) (s : ℕ) : ℝ := if s ≤ q then w (q - s) else 0

/-- The coefficients of `P`. -/
noncomputable def ac (q : ℕ) (b : Seq) (r j : ℕ) : ℝ :=
  pc (wt q (wc q b) 1) (wt q (wc q b) 2) (wt q (wc q b) 3) (wt q (wc q b) 4) j r

/-- The flow equation for `V`, with the coefficients `a r j` of `ε^r X^j` in `P`, `j ≤ r + 1`. -/
def Flows (q : ℕ) (a : ℕ → ℕ → ℝ) (V : ℕ → ℝ⟦X⟧) : Prop := ∀ (r : ℕ) (m : ℤ), ((r : ℝ) + 1) * cz (V (r + 1)) m =
  ∑ p ∈ Finset.antidiagonal r, ∑ j ∈ Finset.range (p.2 + 2), (2 * ((m : ℝ) - ((q : ℝ) + 1)) - 6 * j) * cz (V p.1) (m - j) * a p.2 j

/-- Up to the order `μ`, `V/(1 - ε X)` has degree less than `q` in all terms with `ε`. -/
def Shapes (q μ : ℕ) (V : ℕ → ℝ⟦X⟧) : Prop := ∀ r, 1 ≤ r → r ≤ μ → ∀ n, q ≤ n → coeff n (wr V r) = 0

/-- A formal solution. -/
structure FS (a : ℕ → ℕ → ℝ) (q : ℕ) (ρ : ℝ) (b : Seq) (V G D : ℝ⟦X⟧⟦X⟧) : Prop where
  of ::
  V0 : coeff 0 V = mk (wc q b)
  D0 : coeff 0 D = mk (dc q b)
  Dj : ∀ r j, coeff j (coeff r D) = (q + 1 + 2 * j) * coeff j (coeff r G)
  N : 2 * dX D * V + D * dX V + C (C ρ) * C (X ^ q) * G = 0
  G00 : ∀ r, coeff 0 (coeff (r + 1) G) = 0
  bdd : ∀ r, ∃ K : ℝ, ∀ j, |coeff j (coeff r D)| ≤ K
  step : Flows q a fun r => coeff r V

lemma geo_G0 (hgeo : ∃ M : ℝ, ∀ t, |b t| ≤ M * (1 / 2) ^ t) : Geo (mk fun j => dc q b j / ((q : ℝ) + 1 + 2 * j)) := by
  set k : ℝ := (q : ℝ) + 1 with hk
  obtain ⟨M, hM⟩ := hgeo
  have hM0 : 0 ≤ M := by have := (abs_nonneg _).trans (hM 0); simpa using this
  refine geo_of_bound (M := k + 2 * M) fun j => ?_
  have h1 : |dc q b j| ≤ (k + 2 * M) * (1 / 2) ^ j := by
    unfold dc
    split_ifs with h
    · subst h; rw [abs_of_nonneg (by positivity), pow_zero, mul_one, hk]; linarith
    · refine (hM _).trans ?_
      have h2 : (1 / 2 : ℝ) ^ (j - 1 + q) ≤ (1 / 2) ^ (j - 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : (1 / 2 : ℝ) ^ (j - 1) = 2 * (1 / 2) ^ j := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ]; ring
      have h4 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
      have h5 : 0 ≤ k := by rw [hk]; positivity
      calc M * (1 / 2) ^ (j - 1 + q) ≤ M * (2 * (1 / 2) ^ j) := by rw [← h3]; gcongr
        _ ≤ _ := by nlinarith [mul_nonneg h5 h4]
  have h2 : (1 : ℝ) ≤ k + 2 * j := by rw [hk]; have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  rw [coeff_mk]
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < k + 2 * j)]
  exact (div_le_self (abs_nonneg _) h2).trans h1

lemma exists_FS (a : ℕ → ℕ → ℝ) (hb : Base q ρ b) (hgeo : ∃ M : ℝ, ∀ t, |b t| ≤ M * (1 / 2) ^ t) : ∃ V G D, FS a q ρ b V G D := by
  set k : ℝ := (q : ℝ) + 1 with hk
  have hk0 : k ≠ 0 := by rw [hk]; positivity
  let P : ℝ⟦X⟧⟦X⟧ := mk fun r => pol (r + 2) (a r)
  let e : ℝ⟦X⟧⟦X⟧ := mk fun r => C (-(k * a r 0))
  let G0 : ℝ⟦X⟧ := mk fun j => dc q b j / (q + 1 + 2 * j)
  obtain ⟨V, G, hV0, hG0, hV, hG⟩ := exists_flow k (mk (wc q b)) G0 P e
  set D : ℝ⟦X⟧⟦X⟧ := C (C k) * G + 2 * C X * dX G with hD
  have two' : (2 : ℝ⟦X⟧⟦X⟧) = C 2 := (map_ofNat C 2).symm
  have hDr : ∀ r, coeff r D = C k * coeff r G + 2 * (X * d⁄dX (coeff r G)) := fun r => by
    have : D = C (C k) * G + C (2 * X) * dX G := by rw [hD, map_mul, two']
    rw [this, map_add, coeff_C_mul, coeff_C_mul, coeff_dX]; ring
  have hDj : ∀ r j, coeff j (coeff r D) = (q + 1 + 2 * j) * coeff j (coeff r G) := fun r j => by
    have h2 : (2 : ℝ⟦X⟧) = C 2 := (map_ofNat C 2).symm
    rw [hDr, map_add, coeff_C_mul, h2, coeff_C_mul, coeff_X_d, hk]; ring
  have hD0 : coeff 0 D = mk (dc q b) := by
    ext j
    rw [hDj, hG0, coeff_mk, coeff_mk]
    have : ((q : ℝ) + 1 + 2 * j) ≠ 0 := by positivity
    field_simp
  have hdc0 : dc q b 0 = k := by simp [dc, hk]
  -- the identity holds to all orders
  have hN : 2 * dX D * V + D * dX V + C (C ρ) * C (X ^ q) * G = 0 := by
    refine flow hD (by rw [hV]) hG ?_ ?_ ?_
    · ext1 r; rw [coeff_dX, coeff_mk, derivative_C, map_zero]
    · intro h
      have h1 : coeff 0 (coeff 0 D) = 0 := by rw [h]; simp
      rw [hD0, coeff_mk, hdc0] at h1; exact hk0 h1
    · have c0 : ∀ f g : ℝ⟦X⟧⟦X⟧, coeff 0 (f * g) = coeff 0 f * coeff 0 g := fun f g => by
        simp only [coeff_zero_eq_constantCoeff_apply, map_mul]
      have cC : ∀ c : ℝ⟦X⟧, coeff 0 (C c) = c := fun c => by simp [coeff_zero_eq_constantCoeff_apply]
      rw [map_add, map_add, c0, c0, c0, c0, c0, two', cC, cC, cC, coeff_dX, coeff_dX, hD0, hV0, hG0]
      ext t
      have h1 := recMap_real q ρ 0 b t
      rw [hb.zero] at h1
      simp only [zero_mul, sub_zero] at h1
      rw [map_zero, ← h1]; simp
  -- constant terms
  have hP0 : ∀ r, coeff 0 (coeff r P) = a r 0 := fun r => by
    simp only [P, coeff_mk, pol, map_sum, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), mul_zero]) (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
    simp
  have hrecG : ∀ r : ℕ, coeff (r + 1) G * ((r : ℝ⟦X⟧) + 1) =
      ∑ p ∈ Finset.antidiagonal r, (coeff p.1 D * coeff p.2 P + coeff p.1 G * coeff p.2 e) := fun r => by
    have h1 := congrArg (coeff r) hG
    have h2 : D * P + e * G = D * P + G * e := by ring
    rw [coeff_derivative, h2, map_add, coeff_mul, coeff_mul, ← Finset.sum_add_distrib] at h1
    exact h1
  have hcast : ∀ r : ℕ, ((r : ℝ⟦X⟧) + 1) = C ((r : ℝ) + 1) := fun r => by simp
  have hG00 : ∀ r, coeff 0 (coeff (r + 1) G) = 0 := fun r => by
    have h1 := congrArg (coeff 0) (hrecG r)
    rw [hcast, mul_comm, coeff_C_mul, map_sum, Finset.sum_eq_zero fun p _ => ?_] at h1
    · exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    · have c0 : ∀ f g : ℝ⟦X⟧, coeff 0 (f * g) = coeff 0 f * coeff 0 g := fun f g => by
        simp only [coeff_zero_eq_constantCoeff_apply, map_mul]
      rw [map_add, c0, c0, hDj, hP0]
      simp only [e, coeff_mk, coeff_C, ite_true]
      rw [← hk]; push_cast; ring
  have g2 : Geo (2 : ℝ⟦X⟧) := by have := geo_C 2; rwa [map_ofNat] at this
  have hgeoG : ∀ r, Geo (coeff r G) ∧ Geo (coeff r D) := by
    have hd : ∀ r, Geo (coeff r G) → Geo (coeff r D) := fun r h => by
      rw [hDr]; exact ((geo_C _).mul h).add (g2.mul (geo_X.mul h.deriv))
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rcases r with _ | r
      · have : Geo (coeff 0 G) := by rw [hG0]; exact geo_G0 hgeo
        exact ⟨this, hd 0 this⟩
      · have h1 : coeff (r + 1) G = C (((r : ℝ) + 1)⁻¹) * ∑ p ∈ Finset.antidiagonal r, (coeff p.1 D * coeff p.2 P + coeff p.1 G * coeff p.2 e) := by
          rw [← hrecG, hcast, mul_comm (coeff (r + 1) G), ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero r), map_one, one_mul]
        have h2 : Geo (coeff (r + 1) G) := by
          rw [h1]
          refine (geo_C _).mul (Geo.sum _ fun p hp => ?_)
          have hp' := Finset.mem_antidiagonal.mp hp
          obtain ⟨h3, h4⟩ := ih p.1 (by omega)
          refine (h4.mul ?_).add (h3.mul ?_)
          · simp only [P, coeff_mk]; exact geo_pol _ _
          · simp only [e, coeff_mk]; exact geo_C _
        exact ⟨h2, hd _ h2⟩
  have hu : ∀ (r : ℕ) (m : ℤ), ((r : ℝ) + 1) * cz (coeff (r + 1) V) m =
      ∑ p ∈ Finset.antidiagonal r, ∑ j ∈ Finset.range (p.2 + 2), (2 * ((m : ℝ) - k) - 6 * j) * cz (coeff p.1 V) (m - j) * a p.2 j := by
    intro r m
    have h1 := congrArg (coeff r) hV
    have e1 : 2 * C X * dX V * P - 2 * C (C k) * V * P - 4 * C X * V * dX P =
        C (2 * X) * (dX V * P) - C (2 * C k) * (V * P) - C (4 * X) * (V * dX P) := by
      have c4 : (4 : ℝ⟦X⟧⟦X⟧) = C 4 := (map_ofNat C 4).symm
      simp only [map_mul]; rw [← two', ← c4]; ring
    rw [coeff_derivative, e1, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul, coeff_mul, coeff_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, hcast] at h1
    have h2 := congrArg (fun f => cz f m) h1
    beta_reduce at h2
    rw [mul_comm, cz_C_mul, cz_sum] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← cz_term]
    congr 1
    simp only [coeff_dX, P, coeff_mk]; ring
  exact ⟨V, G, D, hV0, hD0, hDj, hN, hG00, fun r => (hgeoG r).2.bounded, hu⟩

lemma pc_range (w1 w2 w3 w4 : ℝ) (r : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (r + 2), f j * pc w1 w2 w3 w4 j r = ∑ j ∈ Finset.range 5, f j * pc w1 w2 w3 w4 j r := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | rfl | rfl | hr
  · simp [Finset.sum_range_succ, pc]
  · simp [Finset.sum_range_succ, pc]
  · simp [Finset.sum_range_succ, pc]
  · simp [Finset.sum_range_succ, pc]
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
    have h : ∀ j, pc w1 w2 w3 w4 j (s + 4) = 0 := fun j => by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j) with rfl | rfl | rfl | rfl | rfl | hj
      all_goals first | rfl | (obtain ⟨i, rfl⟩ : ∃ i, j = i + 5 := ⟨j - 5, by omega⟩; rfl)
    simp only [h, mul_zero, Finset.sum_const_zero]

/-- The coefficients of `FlowTable.lean` give the required shape up to the order `4`. -/
lemma shape_ac {v : ℕ → ℝ⟦X⟧} (hv0 : v 0 = mk (wc q b)) (h : Flows q (ac q b) v) : Shapes q 4 v := by
  set w := wt q (wc q b) with hw
  let u : ℕ → ℤ → ℝ := fun r x => cz (v r) ((q : ℤ) + 1 + x)
  have hr : ∀ (r : ℕ) (x : ℤ), ((r : ℝ) + 1) * u (r + 1) x =
      ∑ p ∈ Finset.antidiagonal r, ∑ j ∈ Finset.range 5, (2 * (x : ℝ) - 6 * j) * u p.1 (x - j) * pc (w 1) (w 2) (w 3) (w 4) j p.2 := by
    intro r x
    simp only [u]
    rw [h]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Eq.trans ?_ (pc_range (w 1) (w 2) (w 3) (w 4) p.2 fun j => (2 * (x : ℝ) - 6 * j) * cz (v p.1) ((q : ℤ) + 1 + (x - j)))
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (q : ℤ) + 1 + x - j = (q : ℤ) + 1 + (x - j) := by ring
    rw [this]; simp only [ac]; push_cast; ring
  have hu0 : ∀ x : ℤ, 0 ≤ x → u 0 x = 0 := fun x hx => by
    simp only [u, hv0, cz]
    rw [ite_eq_left (by omega), coeff_mk, wc_zero b (by omega)]
  have hum : ∀ s : ℕ, 1 ≤ s → u 0 (-(s : ℤ) - 1) = w s := fun s hs => by
    simp only [u, hv0, cz, hw, wt]
    by_cases h' : s ≤ q
    · rw [ite_eq_left (by omega), ite_eq_left h', coeff_mk]; congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right h']
  have hu1 : u 0 (-1) = 1 := by
    simp only [u, hv0, cz]
    rw [ite_eq_left (by omega), coeff_mk]
    have : ((q : ℤ) + 1 + -1).toNat = q := by omega
    rw [this]; simp [wc]
  have hshape := Flow.shape hr hu0 hu1 (hum 1 le_rfl) (hum 2 (by norm_num)) (hum 3 (by norm_num)) (hum 4 (by norm_num))
  intro r h1 h4 n hn
  rw [← cz_nat, wr, cz_sum, ← hshape r h1 h4 ((n : ℤ) - (q + 1)) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cz_X_pow_mul]
  simp only [u]; congr 1; ring

lemma FS.residual {a : ℕ → ℕ → ℝ} {V G D : ℝ⟦X⟧⟦X⟧} (h : FS a q ρ b V G D) (μ : ℕ) : ∃ R : Polynomial ℝ⟦X⟧, ∀ (ε : ℝ) (B : Seq) (t : ℕ),
    (∀ i, wc q B i = ∑ r ∈ Finset.range (μ + 1), ε ^ r * coeff i (wr (fun r => coeff r V) r)) →
    (∀ j, dc q B j = ∑ r ∈ Finset.range (μ + 1), ε ^ r * coeff j (coeff r D)) →
    ((t : ℝ) + 1) * recMap q ρ (ε, B) t = ε ^ (μ + 1) * coeff t (R.eval (C ε)) := by
  have two' : (2 : ℝ⟦X⟧⟦X⟧) = C 2 := (map_ofNat C 2).symm
  let pV : Polynomial ℝ⟦X⟧ := cut μ (fun r => coeff r V) + Polynomial.C (-(X * wr (fun r => coeff r V) μ)) * Polynomial.X ^ (μ + 1)
  let pV' : Polynomial ℝ⟦X⟧ := cut μ (fun r => d⁄dX (coeff r V)) + Polynomial.C (-(d⁄dX (X * wr (fun r => coeff r V) μ))) * Polynomial.X ^ (μ + 1)
  let N : Polynomial ℝ⟦X⟧ := Polynomial.C 2 * cut μ (fun r => d⁄dX (coeff r D)) * pV + cut μ (fun r => coeff r D) * pV' +
    Polynomial.C (C ρ) * Polynomial.C (X ^ q) * cut μ (fun r => coeff r G)
  have h5 : ∀ (c : ℝ⟦X⟧) (i : ℕ), i < μ + 1 → (Polynomial.C c * Polynomial.X ^ (μ + 1)).coeff i = 0 := fun c i hi => by
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have aV : Agr μ pV V := fun i hi => by rw [Polynomial.coeff_add, h5 _ i hi, add_zero, cut_coeff _ i hi]
  have aV' : Agr μ pV' (dX V) := fun i hi => by rw [Polynomial.coeff_add, h5 _ i hi, add_zero, cut_coeff _ i hi, coeff_dX]
  have aD' : Agr μ (cut μ fun r => d⁄dX (coeff r D)) (dX D) := fun i hi => by rw [cut_coeff _ i hi, coeff_dX]
  have aN : Agr μ N 0 := by
    rw [← h.N, two']
    exact ((((agr_C μ 2).mul aD').mul aV).add ((agr_cut μ D).mul aV')).add (((agr_C μ _).mul (agr_C μ _)).mul (agr_cut μ G))
  obtain ⟨R, hR⟩ := Polynomial.X_pow_dvd_iff.mpr fun i hi => by
    have := aN i hi; rwa [map_zero] at this
  refine ⟨R, fun ε B t hwb hdb => ?_⟩
  have eD : mk (dc q (B)) = ∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * coeff r D := by
    ext j; rw [coeff_mk, hdb, coeff_cut]
  have eG : (mk fun j => dc q (B) j / (q + 1 + 2 * j)) = ∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * coeff r G := by
    ext j
    rw [coeff_mk, hdb, coeff_cut, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : ((q : ℝ) + 1 + 2 * j) ≠ 0 := by positivity
    rw [h.Dj]; field_simp
  have eW : mk (wc q (B)) = ∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * wr (fun r => coeff r V) r := by
    ext j; rw [coeff_mk, hwb, coeff_cut]
  have eV : (mk fun i => wc q (B) i - ε * wc' q (B) i) =
      ∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * coeff r V + C (ε ^ (μ + 1)) * (-(X * wr (fun r => coeff r V) μ)) := by
    have h1 := telescope μ (fun r => coeff r V) ε
    rw [← eW] at h1
    have h2 : (mk fun i => wc q (B) i - ε * wc' q (B) i) = (1 - C ε * X) * mk (wc q (B)) := by
      ext i
      have : (1 - C ε * X) * mk (wc q (B)) = mk (wc q (B)) - C ε * (mk (wc q (B)) * X) := by ring
      rw [this, map_sub, coeff_C_mul, coeff_mk, coeff_mk]
      cases i with
      | zero => simp [wc']
      | succ i => rw [coeff_succ_mul_X, coeff_mk]; simp [wc']
    rw [h2, h1]; ring
  have eR : N.eval (C ε) = C (ε ^ (μ + 1)) * R.eval (C ε) := by rw [hR]; simp
  have hd5 : d⁄dX (C (ε ^ (μ + 1)) * (-(X * wr (fun r => coeff r V) μ))) = C (ε ^ (μ + 1)) * -(d⁄dX (X * wr (fun r => coeff r V) μ)) := by
    rw [dmul_gen, derivative_C, mul_zero, add_zero, map_neg]
  have hdV : d⁄dX (∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * coeff r V + C (ε ^ (μ + 1)) * (-(X * wr (fun r => coeff r V) μ))) =
      ∑ r ∈ Finset.range (μ + 1), C (ε ^ r) * d⁄dX (coeff r V) + C (ε ^ (μ + 1)) * -(d⁄dX (X * wr (fun r => coeff r V) μ)) := by
    rw [map_add, d_cut, hd5]
  rw [recMap_real, eD, eG, eV, ← coeff_C_mul, ← eR, hdV, d_cut]
  congr 1
  simp only [N, pV, pV', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, cut_eval,
    map_pow]
  ring

/-- A polynomial function whose values are divisible by `ε^{μ+1}` is `O(ε^{μ+1})`. -/
lemma isBigO_of_div {μ : ℕ} {f : ℝ → Seq} (hf : IsPol f) {R : Polynomial ℝ⟦X⟧}
    (hval : ∀ (ε : ℝ) (t : ℕ), ((t : ℝ) + 1) * f ε t = ε ^ (μ + 1) * coeff t (R.eval (C ε))) : f =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by
  obtain ⟨M', c, hc⟩ := hf
  have hc0 : ∀ m < μ + 1, c m = 0 ∨ M' ≤ m := by
    intro m hm
    rcases Nat.lt_or_ge m M' with h | h
    · left
      ext t
      let Q : Polynomial ℝ := ∑ m ∈ Finset.range M', Polynomial.C (c m t) * Polynomial.X ^ m
      let S : Polynomial ℝ := ∑ i ∈ Finset.range (R.natDegree + 1), Polynomial.C (coeff t (R.coeff i)) * Polynomial.X ^ i
      have hQ : Polynomial.C ((t : ℝ) + 1) * Q = Polynomial.X ^ (μ + 1) * S := by
        refine Polynomial.funext fun ε => ?_
        have h1 := hval ε t
        rw [hc ε, seq_sum_apply] at h1
        have h2 : coeff t (R.eval (C ε)) = S.eval ε := by
          rw [Polynomial.eval_eq_sum_range, map_sum]
          simp only [S, Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← map_pow, mul_comm, coeff_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
        rw [h2] at h1
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← h1]
        congr 1
        simp only [Q, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ = ε ^ i * c i t
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      have h3 := congrArg (fun p : Polynomial ℝ => p.coeff m) hQ
      beta_reduce at h3
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)] at h3
      have h4 := (mul_eq_zero.mp h3).resolve_left (by positivity)
      simp only [Q] at h4
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m (fun r _ hr => by
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hr)]) (fun h' => absurd (Finset.mem_range.mpr h) h'),
        Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at h4
      exact h4
    · exact Or.inr h
  have hfin : f = fun ε => ∑ m ∈ Finset.range M', ε ^ m • c m := funext hc
  rw [hfin]
  refine IsBigO.fun_sum fun m hm => ?_
  rcases Nat.lt_or_ge m (μ + 1) with h | h
  · have := (hc0 m h).resolve_right (by have := Finset.mem_range.mp hm; omega)
    rw [this]; simp only [smul_zero]; exact isBigO_zero _ _
  · exact mono_isBigO (E := Seq) h (c m)

/-- **The approximate solution.** -/
theorem approx (hb : Base q ρ b) (hgeo : ∃ M : ℝ, ∀ t, |b t| ≤ M * (1 / 2) ^ t) {a : ℕ → ℕ → ℝ} {μ : ℕ}
    (hsh : ∀ v : ℕ → ℝ⟦X⟧, v 0 = mk (wc q b) → Flows q a v → Shapes q μ v) :
    ∃ (β : ℕ → Seq) (v : ℕ → ℝ⟦X⟧), β 0 = b ∧ v 0 = mk (wc q b) ∧ Flows q a v ∧
      (∀ (ε : ℝ) (i : ℕ), wc q (∑ r ∈ Finset.range (μ + 1), ε ^ r • β r) i = ∑ r ∈ Finset.range (μ + 1), ε ^ r * coeff i (wr v r)) ∧
      (fun ε : ℝ => recMap q ρ (ε, ∑ r ∈ Finset.range (μ + 1), ε ^ r • β r)) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by
  obtain ⟨V, G, D, h⟩ := exists_FS a hb hgeo
  let v : ℕ → ℝ⟦X⟧ := fun r => coeff r V
  have hshape := hsh v h.V0 h.step
  have hex : ∀ r, ∃ β : Seq, ∀ t, β t = if t < q then coeff t (wr v r) else coeff (t + 1 - q) (coeff r D) := by
    intro r
    obtain ⟨K, hK⟩ := h.bdd r
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
    have hS0 : 0 ≤ ∑ t ∈ Finset.range q, |coeff t (wr v r)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun t => if t < q then coeff t (wr v r) else coeff (t + 1 - q) (coeff r D)) (K + ∑ t ∈ Finset.range q, |coeff t (wr v r)|) fun t => ?_, fun _ => rfl⟩
    rw [Real.norm_eq_abs]
    split_ifs with h'
    · have := Finset.single_le_sum (f := fun t => |coeff t (wr v r)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr h')
      beta_reduce at this
      linarith
    · linarith [hK (t + 1 - q)]
  choose β hβ using hex
  let bt : ℝ → Seq := fun ε => ∑ r ∈ Finset.range (μ + 1), ε ^ r • β r
  have hbt : ∀ ε t, bt ε t = ∑ r ∈ Finset.range (μ + 1), ε ^ r * β r t := fun ε t => by simp only [bt]; rw [seq_sum_apply]; rfl
  have hwb : ∀ ε i, wc q (bt ε) i = ∑ r ∈ Finset.range (μ + 1), ε ^ r * coeff i (wr v r) := by
    intro ε i
    rcases Nat.lt_or_ge i q with h' | h'
    · rw [wc, ite_eq_left h', hbt]
      exact Finset.sum_congr rfl fun r _ => by rw [hβ, ite_eq_left h']
    · rw [Finset.sum_eq_single 0 (fun r hr hr0 => by
        have := Finset.mem_range.mp hr
        rw [hshape r (by omega) (by omega) i h', mul_zero]) (fun h'' => absurd (Finset.mem_range.mpr (by omega)) h''), pow_zero, one_mul, wr_zero]
      change _ = coeff i (coeff 0 V)
      rw [h.V0, coeff_mk]
      simp only [wc, not_lt.mpr h', ite_false]
  have hdb : ∀ ε j, dc q (bt ε) j = ∑ r ∈ Finset.range (μ + 1), ε ^ r * coeff j (coeff r D) := by
    intro ε j
    rcases Nat.eq_zero_or_pos j with rfl | h'
    · rw [Finset.sum_eq_single 0 (fun r _ hr0 => by
        obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        rw [h.Dj, h.G00, mul_zero, mul_zero]) (fun h'' => absurd (Finset.mem_range.mpr (by omega)) h''), pow_zero, one_mul, h.D0, coeff_mk]
      simp [dc]
    · rw [dc, ite_eq_right (by omega), hbt]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hβ, ite_eq_right (by omega)]
      congr 2; congr 1; omega
  refine ⟨β, v, ?_, h.V0, h.step, hwb, ?_⟩
  · ext t
    rw [hβ, wr_zero, show v 0 = mk (wc q b) from h.V0, h.D0, coeff_mk, coeff_mk]
    split_ifs with h'
    · rw [wc, ite_eq_left h']
    · rw [dc, ite_eq_right (by omega)]; congr 1; omega
  · obtain ⟨R, hR⟩ := h.residual μ
    exact isBigO_of_div (recMap_isPol (IsPol.sum _ fun r _ => isPol_mono r (β r))) fun ε t => hR ε (bt ε) t (hwb ε) (hdb ε)

/-- The constant terms of a solution of the flow equation. -/
lemma Flows.zero {a : ℕ → ℕ → ℝ} {v : ℕ → ℝ⟦X⟧} (h : Flows q a v) (r : ℕ) : ((r : ℝ) + 1) * coeff 0 (v (r + 1)) =
    ∑ p ∈ Finset.antidiagonal r, -(2 * ((q : ℝ) + 1)) * coeff 0 (v p.1) * a p.2 0 := by
  have h1 := h r 0
  have h2 : ∀ f : ℝ⟦X⟧, cz f 0 = coeff 0 f := fun f => cz_nat _ 0
  rw [h2] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single 0 (fun j _ hj => by
    have : cz (v p.1) (0 - (j : ℤ)) = 0 := by unfold cz; rw [ite_eq_right (by omega)]
    rw [this]; ring) (fun h'' => absurd (Finset.mem_range.mpr (by omega)) h'')]
  simp only [Nat.cast_zero, sub_zero, h2]; push_cast; ring

end

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.approx
