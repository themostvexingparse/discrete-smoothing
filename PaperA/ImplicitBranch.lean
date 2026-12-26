import PaperA.RecurrenceMap

/-!
# The analytic branch of solutions (Paper A, Section 5)

* `recMap_formal`, `fderiv_formal`: the zeros of `recMap` and of its derivative, as identities between power series.
* `recDeriv_injective`, `recDeriv_isUnit`: at a solution for `ε = 0` with `W(0) ≠ 0`, small lower coefficients of `W` and
  `b t = O(1/t)`, the derivative in `b` is invertible. This is the main step of Proposition 5.6 of the paper.
* `branch`: the implicit function theorem.
* `branch_deriv`: the first-order term.
-/

open PowerSeries Filter Topology

namespace DiscreteSmoothing.Limit

/-- The complex power series with the given real coefficients. -/
noncomputable def ser (a : ℕ → ℝ) : ℂ⟦X⟧ := mk fun j => (a j : ℂ)

/-- The series `G` with `(q + 1) G + 2 X G' = D`. -/
noncomputable def gser (q : ℕ) (d : ℕ → ℝ) : ℂ⟦X⟧ := ser fun j => d j / (q + 1 + 2 * j)

@[simp] lemma coeff_ser (a : ℕ → ℝ) (j : ℕ) : coeff j (ser a) = a j := by simp [ser]

lemma ser_eq (q : ℕ) (d : ℕ → ℝ) : ser d = C ((q : ℂ) + 1) * gser q d + 2 * X * d⁄dX (gser q d) := by
  ext j
  have h : (2 : ℂ⟦X⟧) * X * d⁄dX (gser q d) = C 2 * (X * d⁄dX (gser q d)) := by rw [C_two]; ring
  have hne : ((q : ℂ) + 1 + 2 * j) ≠ 0 := by
    have : ((q : ℂ) + 1 + 2 * j) = ((q + 1 + 2 * j : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  rw [h, map_add, coeff_C_mul, coeff_C_mul]
  have h1 : coeff j (X * d⁄dX (gser q d)) = j * coeff j (gser q d) := by
    cases j with
    | zero => simp
    | succ i => rw [mul_comm, coeff_succ_mul_X, coeff_derivative]; push_cast; ring
  rw [h1]
  simp only [gser, coeff_ser]
  push_cast; field_simp; try ring

/-- The coefficient of `X^t` in `2 A' B + A B'`. -/
lemma coeff_rec (a b : ℕ → ℝ) (t : ℕ) : coeff t (2 * d⁄dX (ser a) * ser b + ser a * d⁄dX (ser b)) =
    ((∑ i ∈ Finset.range (t + 2), (2 * ((t : ℝ) + 1) - i) * b i * a (t + 1 - i) : ℝ) : ℂ) := by
  have hX : ∀ (f : ℂ⟦X⟧) (i : ℕ), coeff i (X * d⁄dX f) = i * coeff i f := by
    intro f i
    cases i with
    | zero => simp
    | succ i => rw [mul_comm, coeff_succ_mul_X, coeff_derivative]; push_cast; ring
  have h1 : coeff t (2 * d⁄dX (ser a) * ser b + ser a * d⁄dX (ser b)) =
      coeff (t + 1) (ser b * (C 2 * (X * d⁄dX (ser a))) + (X * d⁄dX (ser b)) * ser a) := by
    have : ser b * (C 2 * (X * d⁄dX (ser a))) + (X * d⁄dX (ser b)) * ser a =
        (2 * d⁄dX (ser a) * ser b + ser a * d⁄dX (ser b)) * X := by rw [C_two]; ring
    rw [this, coeff_succ_mul_X]
  rw [h1, map_add, coeff_mul, coeff_mul, ← Finset.sum_add_distrib,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (ser b) * coeff j (C 2 * (X * d⁄dX (ser a))) +
      coeff i (X * d⁄dX (ser b)) * coeff j (ser a))]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ t + 1 := by have := Finset.mem_range.mp hi; omega
  rw [coeff_C_mul, hX, hX, coeff_ser, coeff_ser, Nat.cast_sub hi']
  push_cast; ring

lemma coeff_tail (q : ℕ) (ρ : ℝ) (d : ℕ → ℝ) (t : ℕ) : coeff t (C (ρ : ℂ) * X ^ q * gser q d) =
    ((if q + 1 ≤ t + 1 then ρ * d (t + 1 - (q + 1)) / (2 * ((t : ℝ) + 1) - (q + 1)) else 0 : ℝ) : ℂ) := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : q ≤ t
  · have h1 : q + 1 ≤ t + 1 := by omega
    have h2 : t + 1 - (q + 1) = t - q := by omega
    rw [ite_eq_left h, ite_eq_left h1, h2]
    have h3 : (2 * ((t : ℝ) + 1) - (q + 1)) = q + 1 + 2 * ((t - q : ℕ) : ℝ) := by rw [Nat.cast_sub h]; ring
    rw [h3, gser, coeff_ser]; push_cast; ring
  · have h1 : ¬ (q + 1 ≤ t + 1) := by omega
    rw [ite_eq_right h, ite_eq_right h1]; simp

/-- The homogeneous version of `dc`. -/
noncomputable def dh (q : ℕ) (β : Seq) (j : ℕ) : ℝ := if j = 0 then 0 else β (j - 1 + q)

lemma wc_zero {q i : ℕ} (b : Seq) (h : q < i) : wc q b i = 0 := by
  unfold wc; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma wc'_zero {q i : ℕ} (b : Seq) (h : q + 1 < i) : wc' q b i = 0 := by
  unfold wc'; rw [ite_eq_right (by omega), wc_zero b (by omega)]

lemma lw_zero {q i : ℕ} (b : Seq) (h : q ≤ i) : lw q i b = 0 := by
  rw [lw_apply, ite_eq_right (by omega)]

lemma sum_filter_range {q t : ℕ} (f : ℕ → ℝ) (h : ∀ i, q + 1 < i → f i = 0) :
    ∑ i ∈ (Finset.range (q + 2)).filter (· ≤ t + 1), f i = ∑ i ∈ Finset.range (t + 2), f i := by
  refine Finset.sum_subset_zero_on_sdiff (fun i hi => ?_) (fun i hi => ?_) fun _ _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
  · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hi
    exact h i (by omega)

/-- The value of `recMap` is the coefficient of the identity `2 D' V + D V' + ρ X^q G`. -/
lemma recMap_coeff (q : ℕ) (ρ ε : ℝ) (b : Seq) (t : ℕ) : ((((t : ℝ) + 1) * recMap q ρ (ε, b) t : ℝ) : ℂ) =
    coeff t (2 * d⁄dX (ser (dc q b)) * ser (fun i => wc q b i - ε * wc' q b i) +
      ser (dc q b) * d⁄dX (ser fun i => wc q b i - ε * wc' q b i) + C (ρ : ℂ) * X ^ q * gser q (dc q b)) := by
  rw [map_add, coeff_rec, coeff_tail, recMap_apply, sum_filter_range]
  · push_cast; rfl
  · intro i hi; rw [wc_zero b (by omega), wc'_zero b hi]; ring

theorem recMap_formal {q : ℕ} {ρ ε : ℝ} {b : Seq} : recMap q ρ (ε, b) = 0 ↔
    2 * d⁄dX (ser (dc q b)) * ser (fun i => wc q b i - ε * wc' q b i) + ser (dc q b) * d⁄dX (ser fun i => wc q b i - ε * wc' q b i) +
      C (ρ : ℂ) * X ^ q * gser q (dc q b) = 0 := by
  constructor
  · intro h
    ext t
    rw [← recMap_coeff, h]; simp
  · intro h
    ext t
    have h1 := recMap_coeff q ρ ε b t
    rw [h, map_zero, Complex.ofReal_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)

lemma shiftOp_apply (q i : ℕ) (β : Seq) (t : ℕ) : shiftOp q i β t =
    if i ≤ t + 1 then (2 - (i : ℝ) / ((t : ℝ) + 1)) * dh q β (t + 1 - i) else 0 := by
  change (if i < t + 1 then 2 - (i : ℝ) / ((t + 1 : ℕ) : ℝ) else 0) * β (t + 1 - i - 1 + q) = _
  unfold dh
  rcases lt_trichotomy i (t + 1) with h | h | h
  · have h1 : t + 1 - i ≠ 0 := by omega
    simp [h, h.le, h1]
  · subst h; simp
  · simp [not_lt.mpr h.le, not_le.mpr h]

lemma tailOp_apply (q : ℕ) (ρ : ℝ) (β : Seq) (t : ℕ) : tailOp q ρ β t =
    if q + 1 ≤ t + 1 then ρ / (((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1))) * dh q β (t + 1 - (q + 1)) else 0 := by
  change (if q + 1 < t + 1 then ρ / (((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1))) else 0) * β (t + 1 - (q + 1) - 1 + q) = _
  unfold dh
  rcases lt_trichotomy (q + 1) (t + 1) with h | h | h
  · have h1 : t + 1 - (q + 1) ≠ 0 := by omega
    simp only [h, h.le, h1, ite_true, ite_false]
  · have h1 : ¬ (q + 1 < t + 1) := by omega
    have h2 : t + 1 - (q + 1) = 0 := by omega
    simp only [h1, h2, ite_true, ite_false, zero_mul, mul_zero, ite_self]
  · have h1 : ¬ (q + 1 < t + 1) := by omega
    have h2 : ¬ (q + 1 ≤ t + 1) := by omega
    simp only [h1, h2, ite_false, zero_mul]

/-- The value of the derivative, written out. -/
lemma fderiv_apply (q : ℕ) (ρ : ℝ) (b β : Seq) (h : ℝ) (t : ℕ) :
    ((t : ℝ) + 1) * fderiv ℝ (recMap q ρ) (0, b) (h, β) t =
      ∑ i ∈ Finset.range (t + 2), (2 * ((t : ℝ) + 1) - i) * wc q b i * dh q β (t + 1 - i) +
      ∑ i ∈ Finset.range (t + 2), (2 * ((t : ℝ) + 1) - i) * (lw q i β - h * wc' q b i) * dc q b (t + 1 - i) +
      if q + 1 ≤ t + 1 then ρ * dh q β (t + 1 - (q + 1)) / (2 * ((t : ℝ) + 1) - (q + 1)) else 0 := by
  have h0 : ((t : ℝ) + 1) ≠ 0 := by positivity
  rw [recMap_partial]
  have h1 : (recDeriv q ρ b β - h • ∑ i ∈ Finset.range (q + 2), wc' q b i • (shiftOp q i b + shiftConst q i)) t =
      ∑ i ∈ Finset.range (q + 2), (wc q b i * shiftOp q i β t + (lw q i β - h * wc' q b i) * (shiftOp q i b + shiftConst q i) t) +
        tailOp q ρ β t := by
    have e1 : recDeriv q ρ b β = ∑ i ∈ Finset.range (q + 2), (wc q b i • shiftOp q i β + lw q i β • (shiftOp q i b + shiftConst q i)) +
        tailOp q ρ β := by
      unfold recDeriv
      rw [add_apply, sum_apply]; rfl
    rw [e1]
    change (∑ i ∈ Finset.range (q + 2), (wc q b i • shiftOp q i β + lw q i β • (shiftOp q i b + shiftConst q i))) t + tailOp q ρ β t -
      h * (∑ i ∈ Finset.range (q + 2), wc' q b i • (shiftOp q i b + shiftConst q i)) t = _
    rw [seq_sum_apply, seq_sum_apply, Finset.mul_sum]
    have e2 : ∀ x y z : ℝ, x + y - z = (x - z) + y := fun x y z => by ring
    rw [e2, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change wc q b i * shiftOp q i β t + lw q i β * (shiftOp q i b + shiftConst q i) t - h * (wc' q b i * (shiftOp q i b + shiftConst q i) t) = _
    ring
  rw [h1, mul_add, Finset.mul_sum, ← sum_filter_range (q := q) (t := t) (fun i => (2 * ((t : ℝ) + 1) - i) * wc q b i * dh q β (t + 1 - i)),
    ← sum_filter_range (q := q) (t := t) (fun i => (2 * ((t : ℝ) + 1) - i) * (lw q i β - h * wc' q b i) * dc q b (t + 1 - i)),
    ← Finset.sum_add_distrib,
    Finset.sum_filter, tailOp_apply]
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [shift_apply, shiftOp_apply]
      split_ifs
      · field_simp
      · simp
    · split_ifs with h
      · have h2 : (2 * ((t : ℝ) + 1) - (q + 1)) ≠ 0 := by
          have : (q : ℝ) ≤ t := by exact_mod_cast (by omega : q ≤ t)
          have h3 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
          nlinarith
        field_simp
      · simp
  · intro i hi; rw [lw_zero β (by omega), wc'_zero b hi]; ring
  · intro i hi; rw [wc_zero b (by omega)]; ring

theorem fderiv_formal {q : ℕ} {ρ h : ℝ} {b β : Seq} (h0 : fderiv ℝ (recMap q ρ) (0, b) (h, β) = 0) :
    2 * d⁄dX (ser (dh q β)) * ser (wc q b) + ser (dh q β) * d⁄dX (ser (wc q b)) +
      2 * d⁄dX (ser (dc q b)) * ser (fun i => lw q i β - h * wc' q b i) + ser (dc q b) * d⁄dX (ser fun i => lw q i β - h * wc' q b i) +
      C (ρ : ℂ) * X ^ q * gser q (dh q β) = 0 := by
  ext t
  have h1 := fderiv_apply q ρ b β h t
  rw [h0] at h1
  have h2 : ((t : ℝ) + 1) * (0 : Seq) t = 0 := by simp
  rw [h2] at h1
  have e : ∀ a b c d e : ℂ⟦X⟧, a + b + c + d + e = (a + b) + (c + d) + e := by intros; ring
  rw [e, map_add, map_add, coeff_rec, coeff_rec, coeff_tail, map_zero, ← Complex.ofReal_add, ← Complex.ofReal_add, ← h1]
  simp

/-- The assumptions on the solution at `ε = 0`. -/
structure Base (q : ℕ) (ρ : ℝ) (b : Seq) : Prop where
  zero : recMap q ρ (0, b) = 0
  small : (1 + 3 * (q : ℝ)) * ∑ i ∈ Finset.range q, |b i| * 2 ^ (q - i) ≤ 1 / 2
  ne : wc q b 0 ≠ 0
  decay : ∃ K : ℝ, ∀ t : ℕ, ((t : ℝ) + 1) * |b t| ≤ K

lemma conv_ser {a : ℕ → ℝ} {K : ℝ} (h : ∀ j, |a j| ≤ K) : Conv (ser a) :=
  conv_of_bound (K := K) fun j => by rw [coeff_ser, Complex.norm_real]; exact h j

lemma conv_dc (q : ℕ) (b : Seq) : Conv (ser (dc q b)) := conv_ser (K := q + 1 + ‖b‖) fun j => by
  unfold dc
  split_ifs
  · rw [abs_of_nonneg (by positivity)]; linarith [norm_nonneg b]
  · have := Seq.le_norm b (j - 1 + q); have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith

lemma conv_gser (q : ℕ) {d : ℕ → ℝ} {K : ℝ} (h : ∀ j, |d j| ≤ K) : Conv (gser q d) := conv_ser (K := K) fun j => by
  have h1 : (1 : ℝ) ≤ q + 1 + 2 * j := by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < q + 1 + 2 * j)]
  exact (div_le_self (abs_nonneg _) h1).trans (h j)

lemma dh_le (q : ℕ) (β : Seq) (j : ℕ) : |dh q β j| ≤ ‖β‖ := by
  unfold dh; split_ifs
  · simp
  · exact Seq.le_norm β _

lemma dc_le (q : ℕ) (b : Seq) (j : ℕ) : |dc q b j| ≤ q + 1 + ‖b‖ := by
  unfold dc
  split_ifs
  · rw [abs_of_nonneg (by positivity)]; linarith [norm_nonneg b]
  · have := Seq.le_norm b (j - 1 + q); have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith

lemma wc_le (q : ℕ) (b : Seq) (i : ℕ) : |wc q b i| ≤ 1 + ‖b‖ := by
  unfold wc
  split_ifs
  · linarith [Seq.le_norm b i]
  · simp
  · simp; positivity

lemma lw_le (q : ℕ) (β : Seq) (i : ℕ) : |lw q i β| ≤ ‖β‖ := by
  rw [lw_apply]; split_ifs
  · exact Seq.le_norm β i
  · simp

section
variable {q : ℕ} {ρ : ℝ} {b : Seq}

lemma Base.small' (hb : Base q ρ b) :
    (1 + 3 * (q : ℝ)) * ∑ i ∈ Finset.range q, ‖coeff i (ser (wc q b))‖ * 2 ^ (q - i) ≤ 1 / 2 := by
  refine le_trans (le_of_eq ?_) hb.small
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_ser, Complex.norm_real, wc, ite_eq_left (Finset.mem_range.mp hi), Real.norm_eq_abs]

lemma wc_top (q : ℕ) (b : Seq) : coeff q (ser (wc q b)) = 1 := by simp [wc]

lemma wc_above (q : ℕ) (b : Seq) (i : ℕ) (h : q < i) : coeff i (ser (wc q b)) = 0 := by rw [coeff_ser, wc_zero b h]; simp

/-- A solution of the linearized equation in terms of `p`. -/
lemma kernel_form (hb : Base q ρ b) {β : Seq} {h : ℝ} (h0 : fderiv ℝ (recMap q ρ) (0, b) (h, β) = 0) :
    ∃ (p : ℂ⟦X⟧) (e : ℂ), (∃ B : ℝ, ∀ j, ‖coeff j p‖ ≤ B * 2 ^ j) ∧ ser (dc q b) * p = gser q (dh q β) - C e * gser q (dc q b) ∧
      ser (fun i => lw q i β - h * wc' q b i) = 2 * X * d⁄dX (ser (wc q b)) * p - 2 * C ((q : ℂ) + 1) * ser (wc q b) * p -
        4 * X * ser (wc q b) * d⁄dX p := by
  have h1 := recMap_formal.mp hb.zero
  simp only [zero_mul, sub_zero] at h1
  refine linearized (ser_eq q _) (ser_eq q _) (conv_gser q (dc_le q b)) (conv_gser q (dh_le q β)) (conv_ser (wc_le q b))
    (conv_ser (K := ‖β‖ + |h| * (1 + ‖b‖)) fun i => ?_) ?_ h1 (fderiv_formal h0)
  · refine (abs_sub _ _).trans (add_le_add (lw_le q β i) ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
    unfold wc'; split_ifs
    · simp; positivity
    · exact wc_le q b _
  · have h2 : coeff 0 (ser (dc q b) ^ 2 * ser (wc q b)) = ((q : ℂ) + 1) ^ 2 * wc q b 0 := by
      simp only [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow]
      simp only [← coeff_zero_eq_constantCoeff_apply, coeff_ser]
      simp [dc]
    rw [h2]
    refine mul_ne_zero (pow_ne_zero 2 (Nat.cast_add_one_ne_zero q)) (by exact_mod_cast hb.ne)

theorem recDeriv_injective (hb : Base q ρ b) {β : Seq} (h0 : recDeriv q ρ b β = 0) : β = 0 := by
  have h1 : fderiv ℝ (recMap q ρ) (0, b) (0, β) = 0 := by rw [recMap_partial, h0, zero_smul, sub_zero]
  obtain ⟨p, e, hp, hg, hv⟩ := kernel_form hb h1
  have hp0 : p = 0 := by
    refine contraction (wc_top q b) (wc_above q b) hb.small' (fun n hn => ?_) hp
    rw [← hv, coeff_ser, lw_zero β hn]; simp
  rw [hp0] at hv hg
  have hv0 : ∀ i, lw q i β = 0 := by
    intro i
    have := congrArg (coeff i) hv
    simpa using this
  have hg1 : ∀ j, ((dh q β j / (q + 1 + 2 * j) : ℝ) : ℂ) = e * ((dc q b j / (q + 1 + 2 * j) : ℝ) : ℂ) := by
    intro j
    have := congrArg (coeff j) hg
    rw [mul_zero, map_zero, map_sub, coeff_C_mul, gser, gser, coeff_ser, coeff_ser] at this
    linear_combination -this
  have he : e = 0 := by
    have := hg1 0
    have h2 : ((q : ℝ) + 1 + 2 * ((0 : ℕ) : ℝ)) ≠ 0 := by positivity
    simp only [dh, dc, ite_true, zero_div, Complex.ofReal_zero] at this
    have h3 : (((q : ℝ) + 1) / ((q : ℝ) + 1 + 2 * ((0 : ℕ) : ℝ)) : ℝ) = 1 := by
      rw [Nat.cast_zero, mul_zero, add_zero]; exact div_self (by positivity)
    rw [h3, Complex.ofReal_one, mul_one] at this
    exact this.symm
  ext t
  change β t = 0
  rcases Nat.lt_or_ge t q with h | h
  · have := hv0 t; rwa [lw_apply, ite_eq_left h] at this
  · have h2 := hg1 (t - q + 1)
    rw [he, zero_mul, Complex.ofReal_eq_zero, div_eq_zero_iff] at h2
    have h3 : ((q : ℝ) + 1 + 2 * ((t - q + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have h4 := h2.resolve_right h3
    unfold dh at h4
    rw [ite_eq_right (by omega)] at h4
    have h5 : t - q + 1 - 1 + q = t := by omega
    rwa [h5] at h4

/-- Operators with `(t + 1) |U x t| ≤ K ‖x‖`. -/
def Dec (U : Seq →L[ℝ] Seq) : Prop := ∃ K : ℝ, ∀ (x : Seq) (t : ℕ), ((t : ℝ) + 1) * |U x t| ≤ K * ‖x‖

lemma Dec.add {U V : Seq →L[ℝ] Seq} (hU : Dec U) (hV : Dec V) : Dec (U + V) := by
  obtain ⟨K, hK⟩ := hU
  obtain ⟨M, hM⟩ := hV
  refine ⟨K + M, fun x t => ?_⟩
  have h1 : (U + V) x t = U x t + V x t := rfl
  rw [h1]
  have h2 := hK x t
  have h3 := hM x t
  have h4 := mul_le_mul_of_nonneg_left (abs_add_le (U x t) (V x t)) (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
  linarith

lemma Dec.sum {f : ℕ → Seq →L[ℝ] Seq} (s : Finset ℕ) (h : ∀ i ∈ s, Dec (f i)) : Dec (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun x t => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The left shift by `j`, times `c`. -/
noncomputable def lshift (j : ℕ) : Seq →L[ℝ] Seq := Seq.pull (fun _ => 1) (fun t => t + j) 1 fun _ => by simp

lemma lshift_norm (j : ℕ) : ‖lshift j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
  change |1 * x (t + j)| ≤ _
  rw [one_mul, one_mul]; exact Seq.le_norm x _

lemma dec_shift {i : ℕ} (hi : i ≤ q) (c : ℝ) : Dec (c • shiftOp q i - (2 * c) • lshift (q - i)) := by
  refine ⟨2 * |c| * (q + 1), fun x t => ?_⟩
  have h1 : (c • shiftOp q i - (2 * c) • lshift (q - i)) x t = c * ((if i < t + 1 then 2 - (i : ℝ) / ((t + 1 : ℕ) : ℝ) else 0) *
      x (t + 1 - i - 1 + q)) - 2 * c * (1 * x (t + (q - i))) := rfl
  have hx := Seq.le_norm x (t + (q - i))
  have hq : (i : ℝ) ≤ q := by exact_mod_cast hi
  have hs : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  rw [h1]
  by_cases h : i < t + 1
  · have h2 : t + 1 - i - 1 + q = t + (q - i) := by omega
    rw [ite_eq_left h, h2]
    have h3 : ((t : ℝ) + 1) * |c * ((2 - (i : ℝ) / ((t + 1 : ℕ) : ℝ)) * x (t + (q - i))) - 2 * c * (1 * x (t + (q - i)))| =
        |c| * i * |x (t + (q - i))| := by
      have : c * ((2 - (i : ℝ) / ((t + 1 : ℕ) : ℝ)) * x (t + (q - i))) - 2 * c * (1 * x (t + (q - i))) =
          -(c * i * x (t + (q - i))) / ((t : ℝ) + 1) := by push_cast; field_simp; ring
      rw [this, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hs, Nat.abs_cast]; field_simp
    rw [h3]
    calc |c| * i * |x (t + (q - i))| ≤ |c| * i * ‖x‖ := by gcongr
      _ ≤ 2 * |c| * (q + 1) * ‖x‖ := by
          have : |c| * i ≤ 2 * |c| * (q + 1) := by nlinarith [abs_nonneg c]
          gcongr
  · rw [ite_eq_right h]
    have h2 : (t : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : t + 1 ≤ q)
    have h3 : |c * (0 * x (t + 1 - i - 1 + q)) - 2 * c * (1 * x (t + (q - i)))| = 2 * |c| * |x (t + (q - i))| := by
      have : c * (0 * x (t + 1 - i - 1 + q)) - 2 * c * (1 * x (t + (q - i))) = -(2 * c * x (t + (q - i))) := by ring
      rw [this, abs_neg, abs_mul, abs_mul, abs_two]
    rw [h3]
    calc ((t : ℝ) + 1) * (2 * |c| * |x (t + (q - i))|) ≤ (q + 1) * (2 * |c| * ‖x‖) := by gcongr; linarith
      _ = _ := by ring

lemma dec_rank_one {i : ℕ} (hi : i ≤ q) (hb : ∃ K : ℝ, ∀ t : ℕ, ((t : ℝ) + 1) * |b t| ≤ K) :
    Dec ((lw q i).smulRight (shiftOp q i b + shiftConst q i)) := by
  obtain ⟨K, hK⟩ := hb
  have hK0 : 0 ≤ K := le_trans (by positivity) (hK 0)
  refine ⟨2 * K + (q + 1) * (q + 1), fun x t => ?_⟩
  have h1 : (lw q i).smulRight (shiftOp q i b + shiftConst q i) x t = lw q i x * ((if i < t + 1 then 2 - (i : ℝ) / ((t + 1 : ℕ) : ℝ) else 0) *
      b (t + 1 - i - 1 + q) + (if i = t + 1 then (q : ℝ) + 1 else 0)) := rfl
  have hs : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hx := lw_le q x i
  have h2 : ((t : ℝ) + 1) * |(if i < t + 1 then 2 - (i : ℝ) / ((t + 1 : ℕ) : ℝ) else 0) *
      b (t + 1 - i - 1 + q) + (if i = t + 1 then (q : ℝ) + 1 else 0)| ≤ 2 * K + (q + 1) * (q + 1) := by
    rcases lt_trichotomy i (t + 1) with h | h | h
    · have h3 : t + 1 - i - 1 + q = t + (q - i) := by omega
      rw [ite_eq_left h, ite_eq_right h.ne, add_zero, h3, abs_mul]
      have h4 := abs_two_sub_div h.le
      have h5 := hK (t + (q - i))
      have h6 : ((t : ℝ) + 1) * |b (t + (q - i))| ≤ K := by
        refine le_trans ?_ h5
        have : (0 : ℝ) ≤ ((q - i : ℕ) : ℝ) := Nat.cast_nonneg _
        push_cast [Nat.cast_add]
        gcongr; linarith
      calc _ = |(2 - (i : ℝ) / ((t + 1 : ℕ) : ℝ))| * (((t : ℝ) + 1) * |b (t + (q - i))|) := by ring
        _ ≤ 2 * K := by gcongr
        _ ≤ _ := by nlinarith [mul_self_nonneg ((q : ℝ) + 1)]
    · rw [ite_eq_right (by omega), ite_eq_left h, zero_mul, zero_add, abs_of_nonneg (by positivity)]
      have h2 : (t : ℝ) + 1 ≤ q + 1 := by exact_mod_cast (by omega : t + 1 ≤ q + 1)
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp; positivity
  rw [h1, abs_mul]
  calc _ = |lw q i x| * (((t : ℝ) + 1) * |(if i < t + 1 then 2 - (i : ℝ) / ((t + 1 : ℕ) : ℝ) else 0) *
      b (t + 1 - i - 1 + q) + (if i = t + 1 then (q : ℝ) + 1 else 0)|) := by ring
    _ ≤ ‖x‖ * (2 * K + (q + 1) * (q + 1)) := mul_le_mul hx h2 (by positivity) (norm_nonneg x)
    _ = _ := by ring

lemma dec_tail (q : ℕ) (ρ : ℝ) : Dec (tailOp q ρ) := by
  refine ⟨|ρ|, fun x t => ?_⟩
  have h1 : tailOp q ρ x t = (if q + 1 < t + 1 then ρ / (((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1))) else 0) *
      x (t + 1 - (q + 1) - 1 + q) := rfl
  rw [h1]
  have hx := Seq.le_norm x (t + 1 - (q + 1) - 1 + q)
  split_ifs with h
  · have h2 : (q : ℝ) ≤ t := by exact_mod_cast (by omega : q ≤ t)
    have h3 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h4 : 1 ≤ 2 * ((t : ℝ) + 1) - (q + 1) := by linarith
    have h5 : ((t : ℝ) + 1) * |ρ / (((t : ℝ) + 1) * (2 * ((t : ℝ) + 1) - (q + 1))) * x (t + 1 - (q + 1) - 1 + q)| =
        |ρ| / (2 * ((t : ℝ) + 1) - (q + 1)) * |x (t + 1 - (q + 1) - 1 + q)| := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (t : ℝ) + 1),
        abs_of_pos (by linarith : (0 : ℝ) < 2 * ((t : ℝ) + 1) - (q + 1))]
      field_simp
    rw [h5]
    exact mul_le_mul (div_le_self (abs_nonneg _) h4) hx (abs_nonneg _) (abs_nonneg _)
  · simp; positivity

lemma op_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ℕ) (f : ℕ → E →L[ℝ] E) (g : ℕ → ℝ)
    (h : ∀ i ∈ s, ‖f i‖ ≤ g i) : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, g i := norm_sum_le_of_le s h

theorem recDeriv_isUnit (hb : Base q ρ b) : IsUnit (recDeriv q ρ b) := by
  set S : Seq →L[ℝ] Seq := ∑ i ∈ Finset.range (q + 1), (2 * wc q b i) • lshift (q - i) with hS
  set U : Seq →L[ℝ] Seq := ∑ i ∈ Finset.range (q + 1), ((wc q b i • shiftOp q i - (2 * wc q b i) • lshift (q - i)) +
    (lw q i).smulRight (shiftOp q i b + shiftConst q i)) + tailOp q ρ with hU
  have hsum : recDeriv q ρ b = S + U := by
    have h1 : lw q (q + 1) = 0 := by unfold lw; rw [ite_eq_right (by omega)]
    have h2 : (0 : Seq →L[ℝ] ℝ).smulRight (shiftOp q (q + 1) b + shiftConst q (q + 1)) = 0 := by
      ext x t
      change (0 : ℝ) * _ = (0 : ℝ)
      rw [zero_mul]
    unfold recDeriv
    rw [Finset.sum_range_succ, wc_zero b (Nat.lt_succ_self q), h1, h2, zero_smul, add_zero, add_zero, hU, ← add_assoc, hS,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by abel
  rw [hsum]
  refine isUnit_of_injective S U ?_ ?_ fun x hx => ?_
  · have h1 : S - (2 : ℝ) • (1 : Seq →L[ℝ] Seq) = ∑ i ∈ Finset.range q, (2 * wc q b i) • lshift (q - i) := by
      have h2 : lshift (q - q) = 1 := by
        ext x t
        change 1 * x (t + (q - q)) = x t
        simp
      have h3 : wc q b q = 1 := by simp [wc]
      rw [hS, Finset.sum_range_succ, h2, h3, mul_one]
      exact add_sub_cancel_right (G := Seq →L[ℝ] Seq) _ _
    rw [h1]
    have h4 : ‖∑ i ∈ Finset.range q, (2 * wc q b i) • lshift (q - i)‖ ≤ ∑ i ∈ Finset.range q, 2 * (|b i| * 2 ^ (q - i)) := by
      refine op_sum_le _ _ _ fun i hi => ?_
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      have h5 : wc q b i = b i := by rw [wc, ite_eq_left (Finset.mem_range.mp hi)]
      rw [h5, Real.norm_eq_abs, abs_mul, abs_two]
      have h6 : (1 : ℝ) ≤ 2 ^ (q - i) := one_le_pow₀ (by norm_num)
      calc 2 * |b i| * ‖lshift (q - i)‖ ≤ 2 * |b i| * 1 := by gcongr; exact lshift_norm _
        _ ≤ 2 * (|b i| * 2 ^ (q - i)) := by nlinarith [abs_nonneg (b i)]
    rw [← Finset.mul_sum] at h4
    have h7 := hb.small
    have h8 : 0 ≤ ∑ i ∈ Finset.range q, |b i| * 2 ^ (q - i) := Finset.sum_nonneg fun i _ => by positivity
    have h9 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith [mul_nonneg h9 h8]
  · obtain ⟨K, hK⟩ : Dec U := by
      rw [hU]
      refine Dec.add (Dec.sum _ fun i hi => ?_) (dec_tail q ρ)
      have hi' : i ≤ q := by have := Finset.mem_range.mp hi; omega
      exact (dec_shift hi' _).add (dec_rank_one hi' hb.decay)
    exact Seq.compact_of_decay U hK
  · rw [← hsum] at hx; exact recDeriv_injective hb hx

/-- **The analytic branch.** There is a map `ψ`, analytic at `0`, with `ψ 0 = b`, such that near `(0, b)` the zeros of the
recurrence map are exactly the points `(ε, ψ ε)`. -/
theorem branch (hb : Base q ρ b) : ∃ ψ : ℝ → Seq, AnalyticAt ℝ ψ 0 ∧ ψ 0 = b ∧
    ∀ᶠ x : ℝ × Seq in 𝓝 (0, b), recMap q ρ x = 0 ↔ ψ x.1 = x.2 := by
  have hc : ContDiffAt ℝ ⊤ (recMap q ρ) (0, b) := (recMap_contDiff q ρ).contDiffAt
  have hinv : (fderiv ℝ (recMap q ρ) (0, b) ∘L .inr ℝ ℝ Seq).IsInvertible := by
    have h1 : fderiv ℝ (recMap q ρ) (0, b) ∘L .inr ℝ ℝ Seq = recDeriv q ρ b := by
      ext1 β
      change fderiv ℝ (recMap q ρ) (0, b) (0, β) = _
      rw [recMap_partial, zero_smul, sub_zero]
    rw [h1]
    obtain ⟨u, hu⟩ := recDeriv_isUnit hb
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ Seq u, by rw [← hu]; rfl⟩
  refine ⟨hc.implicitFunction (by simp) hinv, ?_, hc.implicitFunction_apply_self (by simp) hinv, ?_⟩
  · exact (hc.contDiffAt_implicitFunction (by simp) hinv).analyticAt
  · have h := hc.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    rw [hb.zero] at h; exact h

/-- **The first-order term.** The derivative `β` of the branch at `0` satisfies
`β - X W = 2 X W' p - 2 k W p - 4 X W p'` with `p = (X - w)/6`, where `β` stands for the lower coefficients of `W`, `k = q + 1` and
`w` is the coefficient of `X^{q-1}` in `W`. -/
theorem branch_deriv (hb : Base q ρ b) {ψ : ℝ → Seq} (hψ : AnalyticAt ℝ ψ 0) (h0 : ψ 0 = b)
    (hz : ∀ᶠ ε : ℝ in 𝓝 0, recMap q ρ (ε, ψ ε) = 0) :
    ser (fun i => lw q i (deriv ψ 0) - 1 * wc' q b i) =
      2 * X * d⁄dX (ser (wc q b)) * (C (1 / 6) * (X - C ((if q = 0 then 0 else wc q b (q - 1) : ℝ) : ℂ))) -
        2 * C ((q : ℂ) + 1) * ser (wc q b) * (C (1 / 6) * (X - C ((if q = 0 then 0 else wc q b (q - 1) : ℝ) : ℂ))) -
        4 * X * ser (wc q b) * d⁄dX (C (1 / 6) * (X - C ((if q = 0 then 0 else wc q b (q - 1) : ℝ) : ℂ))) := by
  have hF : HasFDerivAt (recMap q ρ) (fderiv ℝ (recMap q ρ) (0, b)) (0, ψ 0) := by
    rw [h0]; exact ((recMap_contDiff q ρ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hd : HasDerivAt (fun ε : ℝ => (ε, ψ ε)) (1, deriv ψ 0) 0 := (hasDerivAt_id (0 : ℝ)).prodMk hψ.differentiableAt.hasDerivAt
  have h1 : HasDerivAt (recMap q ρ ∘ fun ε : ℝ => (ε, ψ ε)) (fderiv ℝ (recMap q ρ) (0, b) (1, deriv ψ 0)) 0 := hF.comp_hasDerivAt 0 hd
  have h2 : fderiv ℝ (recMap q ρ) (0, b) (1, deriv ψ 0) = 0 := by
    have h3 : HasDerivAt (recMap q ρ ∘ fun ε : ℝ => (ε, ψ ε)) 0 0 := (hasDerivAt_const (0 : ℝ) (0 : Seq)).congr_of_eventuallyEq hz
    exact h1.unique h3
  obtain ⟨p, e, hp, _, hv⟩ := kernel_form hb h2
  have hp1 : p = C (1 / 6) * (X - C ((if q = 0 then 0 else wc q b (q - 1) : ℝ) : ℂ)) := by
    refine first_order_solution (u := ser fun i => lw q i (deriv ψ 0)) (wc_top q b) (wc_above q b) hb.small' (fun n hn => ?_) ?_ ?_ hp
    · rw [coeff_ser, lw_zero _ hn]; simp
    · split_ifs <;> simp
    · rw [← hv]
      ext i
      rw [map_sub, coeff_ser, coeff_ser]
      cases i with
      | zero => simp [wc']
      | succ i => rw [mul_comm, coeff_succ_mul_X, coeff_ser]; simp [wc']
  rw [← hp1]; exact hv

end

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.branch
#print axioms DiscreteSmoothing.Limit.branch_deriv
