import PaperA.Higher3
import PaperA.FlowAll

/-!
# All sequences of solutions lie on one analytic branch (Paper A, Section 5)

`Solves q ε E2 w g` is the identity `E² - X^k G² = D² (1 - ε X) W` with `k = q + 1`, `D = k G + 2 X G'`, for the coefficient
sequences `w` of `W` and `g` of `G`. `Admissible` collects what is needed of a sequence of solutions with `ε → 0`. The main result
`universal` says: if there is one admissible sequence, then there are functions `Ω i`, analytic at `0`, such that for every
admissible sequence with the same limit the coefficients of `W` are `Ω i (ε_n)` for all large `n`; and it gives the first derivative.
-/

open PowerSeries Filter Topology Asymptotics

namespace DiscreteSmoothing.Limit

/-- The identity `E² - X^k G² = D² (1 - ε X) W`, with `W` monic of degree `q = k - 1` and `G(0) = 1`. -/
structure Solves (q : ℕ) (ε E2 : ℝ) (w g : ℕ → ℝ) : Prop where
  top : w q = 1
  above : ∀ i, q < i → w i = 0
  one : g 0 = 1
  eq : C (E2 : ℂ) - X ^ (q + 1) * ser g ^ 2 = ser (fun j => (q + 1 + 2 * j) * g j) ^ 2 * ((1 - C (ε : ℂ) * X) * ser w)

lemma exists_seq {f : ℕ → ℝ} {K : ℝ} (h : ∀ t, |f t| ≤ K) : ∃ b : Seq, ∀ t, b t = f t :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f K h, fun _ => rfl⟩

/-- Pointwise convergence with a uniform geometric bound is convergence in the supremum norm. -/
lemma tendsto_seq {f : ℕ → Seq} {L : ℕ → ℝ} {M : ℝ} (h : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (L t)))
    (hM : ∀ n t, |f n t| ≤ M * (1 / 2) ^ t) : ∃ b : Seq, (∀ t, b t = L t) ∧ Tendsto f atTop (𝓝 b) ∧ ∀ t, |b t| ≤ M * (1 / 2) ^ t := by
  have hL : ∀ t, |L t| ≤ M * (1 / 2) ^ t := fun t => le_of_tendsto' (h t).abs fun n => hM n t
  have hM0 : 0 ≤ M := by have := (abs_nonneg _).trans (hM 0 0); simpa using this
  obtain ⟨b, hb⟩ := exists_seq (f := L) (K := M) fun t => (hL t).trans
    (mul_le_of_le_one_right hM0 (pow_le_one₀ (by norm_num) (by norm_num)))
  refine ⟨b, hb, ?_, fun t => by rw [hb]; exact hL t⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h1 : Tendsto (fun t : ℕ => 2 * M * (1 / 2 : ℝ) ^ t) atTop (𝓝 (2 * M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h1
  obtain ⟨T, hT⟩ := (h1.eventually_lt_const (half_pos hδ)).exists_forall_of_atTop
  have h2 : ∀ᶠ n in atTop, ∀ t ∈ Finset.range T, |f n t - L t| < δ / 2 := by
    rw [Filter.eventually_all_finset]
    intro t _
    have := (Metric.tendsto_atTop.mp (h t)) (δ / 2) (half_pos hδ)
    obtain ⟨N, hN⟩ := this
    filter_upwards [eventually_ge_atTop N] with n hn
    have := hN n hn; rwa [Real.dist_eq] at this
  obtain ⟨N, hN⟩ := h2.exists_forall_of_atTop
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self hδ)⟩
  rw [dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr fun t => ?_
  change |f n t - b t| ≤ _
  rw [hb]
  rcases Nat.lt_or_ge t T with ht | ht
  · exact (hN n hn t (Finset.mem_range.mpr ht)).le
  · refine (abs_sub _ _).trans ((add_le_add (hM n t) (hL t)).trans ?_)
    have := hT t ht
    linarith

section
variable {q : ℕ} {ρ : ℝ}

lemma wc_tendsto {b : ℕ → Seq} {l : ℕ → ℝ} (hl : ∀ i < q, Tendsto (fun n => b n i) atTop (𝓝 (l i))) (i : ℕ) :
    Tendsto (fun n => wc q (b n) i) atTop (𝓝 (if i < q then l i else if i = q then 1 else 0)) := by
  unfold wc
  split_ifs with h h1
  · exact hl i h
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

/-- The recurrence determines the limits of all coefficients from those of `W`. -/
lemma pointwise_limits {b : ℕ → Seq} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hz : ∀ n, recMap q ρ (e n, b n) = 0) {l : ℕ → ℝ}
    (hl : ∀ i < q, Tendsto (fun n => b n i) atTop (𝓝 (l i))) (h0 : (if 0 < q then l 0 else 1) ≠ 0) (t : ℕ) :
    ∃ L, Tendsto (fun n => b n t) atTop (𝓝 L) := by
  have hw := wc_tendsto (q := q) hl
  have hw' : ∀ i, ∃ L, Tendsto (fun n => wc' q (b n) i) atTop (𝓝 L) := fun i => by
    unfold wc'
    split_ifs
    · exact ⟨_, tendsto_const_nhds⟩
    · exact ⟨_, hw (i - 1)⟩
  choose l' hl' using hw'
  have hv : ∀ i, Tendsto (fun n => wc q (b n) i - e n * wc' q (b n) i) atTop
      (𝓝 ((if i < q then l i else if i = q then 1 else 0) - 0 * l' i)) := fun i => (hw i).sub (he.mul (hl' i))
  have hd : ∀ j, ∃ L, Tendsto (fun n => dc q (b n) j) atTop (𝓝 L) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact ⟨q + 1, by simp only [dc, ite_true]; exact tendsto_const_nhds⟩
      · obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
        choose! D hD using ih
        set F := (Finset.range (q + 2)).filter (· ≤ t + 1) with hF
        have h0F : 0 ∈ F := by simp [hF]
        -- the other terms converge
        have hsum : ∃ L, Tendsto (fun n => ∑ i ∈ F.erase 0, (2 * ((t : ℝ) + 1) - i) * (wc q (b n) i - e n * wc' q (b n) i) *
            dc q (b n) (t + 1 - i)) atTop (𝓝 L) := by
          refine ⟨_, tendsto_finsetSum _ fun i hi => (((hv i).const_mul _).mul (hD (t + 1 - i) ?_))⟩
          have h1 := Finset.ne_of_mem_erase hi
          have h2 := Finset.mem_of_mem_erase hi
          rw [hF, Finset.mem_filter] at h2
          omega
        have htail : ∃ L, Tendsto (fun n => if q + 1 ≤ t + 1 then ρ * dc q (b n) (t + 1 - (q + 1)) / (2 * ((t : ℝ) + 1) - (q + 1)) else 0)
            atTop (𝓝 L) := by
          split_ifs
          · exact ⟨_, ((hD (t + 1 - (q + 1)) (by omega)).const_mul ρ).div_const _⟩
          · exact ⟨_, tendsto_const_nhds⟩
        obtain ⟨L1, hL1⟩ := hsum
        obtain ⟨L2, hL2⟩ := htail
        have hv0 : ∀ n, wc q (b n) 0 - e n * wc' q (b n) 0 = wc q (b n) 0 := fun n => by simp [wc']
        have hlim0 : (if 0 < q then l 0 else if 0 = q then 1 else 0) ≠ 0 := by
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · simp
          · rw [ite_eq_left hq] at h0 ⊢; exact h0
        have hq0 : ∀ᶠ n in atTop, wc q (b n) 0 ≠ 0 := (hw 0).eventually_ne hlim0
        refine ⟨-(L1 + L2) / (2 * ((t : ℝ) + 1) * (if 0 < q then l 0 else if 0 = q then 1 else 0)),
          (((hL1.add hL2).neg).div ((hw 0).const_mul _) (mul_ne_zero (by positivity) hlim0)).congr' ?_⟩
        filter_upwards [hq0] with n hn
        have h1 := recMap_apply q ρ (e n) (b n) t
        rw [hz n] at h1
        have h2 : ((t : ℝ) + 1) * (0 : Seq) t = 0 := by simp
        rw [h2, ← hF, ← Finset.add_sum_erase F _ h0F, hv0, Nat.sub_zero] at h1
        have h3 : (2 * ((t : ℝ) + 1) * wc q (b n) 0) ≠ 0 := mul_ne_zero (by positivity) hn
        change _ / (2 * ((t : ℝ) + 1) * wc q (b n) 0) = _
        rw [div_eq_iff h3]
        rw [Nat.cast_zero, sub_zero] at h1
        linear_combination h1
  rcases Nat.lt_or_ge t q with h | h
  · exact ⟨_, hl t h⟩
  · obtain ⟨L, hL⟩ := hd (t - q + 1)
    refine ⟨L, hL.congr fun n => ?_⟩
    unfold dc
    rw [ite_eq_right (by omega)]
    congr 1; omega

/-- The same with a prescribed solution at `ε = 0` as the limit. -/
lemma pointwise_to {b : ℕ → Seq} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hz : ∀ n, recMap q ρ (e n, b n) = 0) {b' : Seq}
    (hb' : recMap q ρ (0, b') = 0) (hl : ∀ i < q, Tendsto (fun n => b n i) atTop (𝓝 (b' i))) (h0 : wc q b' 0 ≠ 0) (t : ℕ) :
    Tendsto (fun n => b n t) atTop (𝓝 (b' t)) := by
  -- interleave the sequence with the constant sequence `b'`
  let c : ℕ → Seq := fun n => if n % 2 = 0 then b (n / 2) else b'
  let e' : ℕ → ℝ := fun n => if n % 2 = 0 then e (n / 2) else 0
  have hhalf : Tendsto (fun n : ℕ => n / 2) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  have h1 : Tendsto e' atTop (𝓝 0) := by
    refine Tendsto.if' (he.comp hhalf) tendsto_const_nhds
  have h2 : ∀ n, recMap q ρ (e' n, c n) = 0 := fun n => by
    simp only [e', c]; split_ifs
    · exact hz _
    · exact hb'
  have h3 : ∀ i < q, Tendsto (fun n => c n i) atTop (𝓝 (b' i)) := fun i hi => by
    have : (fun n => c n i) = fun n => if n % 2 = 0 then b (n / 2) i else b' i := by
      funext n; simp only [c]; split_ifs <;> rfl
    rw [this]
    exact Tendsto.if' ((hl i hi).comp hhalf) tendsto_const_nhds
  have h4 : (if 0 < q then b' 0 else 1) ≠ 0 := by
    unfold wc at h0
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · rw [ite_eq_left hq] at h0 ⊢; exact h0
  obtain ⟨L, hL⟩ := pointwise_limits h1 h2 h3 h4 t
  have h5 : L = b' t := by
    have h6 : Tendsto (fun n : ℕ => c (2 * n + 1) t) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
    have h7 : (fun n : ℕ => c (2 * n + 1) t) = fun _ => b' t := by
      funext n; simp only [c]; rw [ite_eq_right (by omega)]
    rw [h7] at h6
    exact tendsto_nhds_unique h6 tendsto_const_nhds |>.symm ▸ rfl
  have h6 : Tendsto (fun n : ℕ => c (2 * n) t) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  rw [h5] at h6
  refine h6.congr fun n => ?_
  simp only [c]
  rw [ite_eq_left (by omega)]
  congr 2; omega

end

/-- The equation of first order from the identity. -/
lemma deriv_of_energy {q : ℕ} {ρ c : ℂ} {G D V : ℂ⟦X⟧} (hD : D = C ((q : ℂ) + 1) * G + 2 * X * d⁄dX G) (hD0 : D ≠ 0)
    (h : D ^ 2 * V + C ρ * X ^ (q + 1) * G ^ 2 = C c) : 2 * d⁄dX D * V + D * d⁄dX V + C ρ * X ^ q * G = 0 := by
  have h3 : d⁄dX (D ^ 2 * V + C ρ * X ^ (q + 1) * G ^ 2) = D * (2 * d⁄dX D * V + D * d⁄dX V + C ρ * X ^ q * G) := by
    simp only [map_add, dmul, dsq, deriv_X_pow_succ, derivative_C]
    generalize d⁄dX D = D'
    generalize d⁄dX V = V'
    rw [hD]; simp only [map_add]; ring
  rw [h, derivative_C] at h3
  exact (mul_eq_zero.mp h3.symm).resolve_left hD0

lemma rescale_C' (R c : ℂ) : rescale R (C c : ℂ⟦X⟧) = C c := by
  ext j; rw [coeff_rescale, coeff_C]; split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

lemma rescale_ser (R : ℝ) (a : ℕ → ℝ) : rescale (R : ℂ) (ser a) = ser fun j => R ^ j * a j := by
  ext j; rw [coeff_rescale, coeff_ser, coeff_ser]; push_cast; ring

/-- A solution, rescaled to the variable `X = R Y`, is a zero of the recurrence map. -/
lemma rec_of_solves {q : ℕ} {ε E2 R : ℝ} (hR : 0 < R) {w g : ℕ → ℝ} (h : Solves q ε E2 w g) {b : Seq}
    (hb1 : ∀ i < q, b i = w i * R ^ i / R ^ q) (hb2 : ∀ t, q ≤ t → b t = (q + 1 + 2 * ((t + 1 - q : ℕ) : ℝ)) * g (t + 1 - q) * R ^ (t + 1 - q)) :
    (∀ i, wc q b i = w i * R ^ i / R ^ q) ∧ recMap q R (R * ε, b) = 0 := by
  have hRq : R ^ q ≠ 0 := (pow_pos hR q).ne'
  have hw : ∀ i, wc q b i = w i * R ^ i / R ^ q := by
    intro i
    unfold wc
    split_ifs with h1 h2
    · exact hb1 i h1
    · subst h2; rw [h.top, one_mul, div_self hRq]
    · rw [h.above i (by omega), zero_mul, zero_div]
  have hd : ∀ j, dc q b j = R ^ j * ((q + 1 + 2 * j) * g j) := by
    intro j
    unfold dc
    split_ifs with h1
    · subst h1; rw [h.one]; simp
    · rw [hb2 _ (by omega)]
      have : j - 1 + q + 1 - q = j := by omega
      rw [this]; ring
  refine ⟨hw, recMap_formal.mpr ?_⟩
  have eD : ser (dc q b) = rescale (R : ℂ) (ser fun j => (q + 1 + 2 * j) * g j) := by
    rw [rescale_ser]; congr 1; funext j; exact hd j
  have eG : gser q (dc q b) = rescale (R : ℂ) (ser g) := by
    rw [rescale_ser, gser]; congr 1; funext j
    rw [hd]
    have : ((q : ℝ) + 1 + 2 * j) ≠ 0 := by positivity
    field_simp
  have eV : ser (fun i => wc q b i - R * ε * wc' q b i) = C (((R ^ q)⁻¹ : ℝ) : ℂ) * rescale (R : ℂ) ((1 - C (ε : ℂ) * X) * ser w) := by
    rw [map_mul, map_sub, map_mul, map_one, rescale_C', rescale_X, rescale_ser]
    ext i
    have e1 : C (((R ^ q)⁻¹ : ℝ) : ℂ) * ((1 - C (ε : ℂ) * (C (R : ℂ) * X)) * ser fun j => R ^ j * w j) =
        C (((R ^ q)⁻¹ : ℝ) : ℂ) * (ser fun j => R ^ j * w j) - C ((((R ^ q)⁻¹ * (R * ε)) : ℝ) : ℂ) * ((ser fun j => R ^ j * w j) * X) := by
      push_cast; simp only [map_mul]; ring
    rw [e1, map_sub, coeff_C_mul, coeff_C_mul, coeff_ser, coeff_ser, hw]
    cases i with
    | zero => simp [wc']; ring
    | succ i =>
      rw [coeff_succ_mul_X, coeff_ser, wc', ite_eq_right (by omega), Nat.add_sub_cancel, hw]
      push_cast; ring
  refine deriv_of_energy (c := ((E2 / R ^ q : ℝ) : ℂ)) (ser_eq q _) ?_ ?_
  · intro h0
    have := congrArg (coeff 0) h0
    rw [coeff_ser, map_zero] at this
    simp only [dc, ite_true] at this
    have h1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    exact h1 (by exact_mod_cast this)
  · have h1 := congrArg (rescale (R : ℂ)) h.eq
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, rescale_C', rescale_X] at h1
    rw [eD, eG, eV]
    have h2 : C (((R ^ q)⁻¹ : ℝ) : ℂ) * C ((R : ℂ)) ^ (q + 1) = C (R : ℂ) := by
      rw [← map_pow, ← map_mul]; congr 1
      push_cast; rw [pow_succ]
      have : (R : ℂ) ^ q ≠ 0 := by exact_mod_cast hRq
      field_simp
    have h3 : (C ((E2 / R ^ q : ℝ) : ℂ) : ℂ⟦X⟧) = C (((R ^ q)⁻¹ : ℝ) : ℂ) * C (E2 : ℂ) := by
      rw [← map_mul]; congr 1; push_cast; ring
    rw [h3]
    rw [mul_pow] at h1
    linear_combination (-(C (((R ^ q)⁻¹ : ℝ) : ℂ))) * h1 - X ^ (q + 1) * rescale (R : ℂ) (ser g) ^ 2 * h2

/-- A sequence of solutions with `ε → 0`, convergent `W`, and `g n j = O(S^{-j})` uniformly in `n`, for one `S`. -/
structure AdmissibleAt (S : ℝ) (q : ℕ) (w0 : ℕ → ℝ) (ε E2 : ℕ → ℝ) (w g : ℕ → ℕ → ℝ) : Prop where
  solves : ∀ n, Solves q (ε n) (E2 n) (w n) (g n)
  eps : Tendsto ε atTop (𝓝 0)
  lim : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (w0 i))
  decay : ∃ B : ℝ, ∀ n j, |g n j| * S ^ j ≤ B

/-- A sequence of solutions (for large `n`) with `ε → 0`, convergent `W`, and, for every `S`, `g n j = O(S^{-j})` uniformly in all
large `n`. -/
structure Admissible (q : ℕ) (w0 : ℕ → ℝ) (ε E2 : ℕ → ℝ) (w g : ℕ → ℕ → ℝ) : Prop where
  solves : ∀ᶠ n in atTop, Solves q (ε n) (E2 n) (w n) (g n)
  eps : Tendsto ε atTop (𝓝 0)
  lim : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (w0 i))
  decay : ∀ S : ℝ, 0 < S → ∃ B : ℝ, ∀ᶠ n in atTop, ∀ j, |g n j| * S ^ j ≤ B

lemma Admissible.shift {q : ℕ} {w0 ε E2 : ℕ → ℝ} {w g : ℕ → ℕ → ℝ} (h : Admissible q w0 ε E2 w g) {S : ℝ} (hS : 0 < S) :
    ∃ N : ℕ, AdmissibleAt S q w0 (fun n => ε (n + N)) (fun n => E2 (n + N)) (fun n => w (n + N)) (fun n => g (n + N)) := by
  obtain ⟨B, hB⟩ := h.decay S hS
  obtain ⟨N, hN⟩ := (h.solves.and hB).exists_forall_of_atTop
  exact ⟨N, fun n => (hN (n + N) (by omega)).1, h.eps.comp (tendsto_add_atTop_nat N), fun i => (h.lim i).comp (tendsto_add_atTop_nat N),
    B, fun n => (hN (n + N) (by omega)).2⟩

/-- The rescaled sequences, with a uniform geometric bound. -/
lemma encode {q : ℕ} {w0 ε E2 : ℕ → ℝ} {w g : ℕ → ℕ → ℝ} {R : ℝ} (h : AdmissibleAt (4 * R) q w0 ε E2 w g) (hR : 0 < R) :
    ∃ (b : ℕ → Seq) (M : ℝ), (∀ n i, wc q (b n) i = w n i * R ^ i / R ^ q) ∧ (∀ n, recMap q R (R * ε n, b n) = 0) ∧
      (∀ n t, |b n t| ≤ M * (1 / 2) ^ t) ∧ ∀ n, ∀ i < q, b n i = w n i * R ^ i / R ^ q := by
  have hRq : 0 < R ^ q := pow_pos hR q
  obtain ⟨B, hB⟩ := h.decay
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 0)
  have hwB : ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ∀ i < q, |w n i * R ^ i / R ^ q| ≤ A := by
    have h1 : ∀ i, ∃ A : ℝ, ∀ n, |w n i * R ^ i / R ^ q| ≤ A := fun i => by
      obtain ⟨A, hA⟩ := (((h.lim i).mul_const (R ^ i)).div_const (R ^ q)).abs.bddAbove_range
      exact ⟨A, fun n => hA ⟨n, rfl⟩⟩
    choose A hA using h1
    have hA0 : ∀ i, 0 ≤ A i := fun i => (abs_nonneg _).trans (hA i 0)
    exact ⟨∑ i ∈ Finset.range q, A i, Finset.sum_nonneg fun i _ => hA0 i, fun n i hi =>
      (hA i n).trans (Finset.single_le_sum (fun i _ => hA0 i) (Finset.mem_range.mpr hi))⟩
  obtain ⟨A, hA0, hA⟩ := hwB
  set M := (A + (q + 3) * B) * 2 ^ q with hM
  have h2q : ∀ t < q, (1 : ℝ) ≤ 2 ^ q * (1 / 2) ^ t := fun t ht => by
    obtain ⟨s, rfl⟩ : ∃ s, q = t + s := ⟨q - t, by omega⟩
    rw [pow_add, one_div, inv_pow, mul_comm (2 ^ t : ℝ), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    exact one_le_pow₀ (by norm_num)
  let f : ℕ → ℕ → ℝ := fun n t => if t < q then w n t * R ^ t / R ^ q else
    (q + 1 + 2 * ((t + 1 - q : ℕ) : ℝ)) * g n (t + 1 - q) * R ^ (t + 1 - q)
  have hf : ∀ n t, |f n t| ≤ M * (1 / 2) ^ t := by
    intro n t
    simp only [f]
    split_ifs with ht
    · calc _ ≤ A := hA n t ht
        _ ≤ (A + (q + 3) * B) * 1 := by rw [mul_one]; have : 0 ≤ (q + 3) * B := by positivity
                                        linarith
        _ ≤ (A + (q + 3) * B) * (2 ^ q * (1 / 2) ^ t) := by gcongr; exact h2q t ht
        _ = _ := by rw [hM]; ring
    · obtain ⟨j, hj, hj1, htj⟩ : ∃ j, j = t + 1 - q ∧ 1 ≤ j ∧ t + 1 = q + j := ⟨t + 1 - q, rfl, by omega, by omega⟩
      rw [← hj, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q + 1 + 2 * (j : ℝ)), abs_of_pos (pow_pos hR j)]
      have h1 := hB n j
      have h2 : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
      have h2' : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have h3 : ((q : ℝ) + 1 + 2 * j) ≤ (q + 3) * 2 ^ j := by
        have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        nlinarith
      have h4 : (2 : ℝ) ^ q * (1 / 2) ^ t = 2 * (1 / 2) ^ j := by
        have : (1 / 2 : ℝ) ^ t * (1 / 2) = (1 / 2) ^ q * (1 / 2) ^ j := by rw [← pow_succ, htj, pow_add]
        have h5 : (2 : ℝ) ^ q * (1 / 2) ^ q = 1 := by rw [← mul_pow]; norm_num
        linear_combination (2 * 2 ^ q) * this + 2 * (1 / 2) ^ j * h5
      have h6 : (4 * R) ^ j = 2 ^ j * 2 ^ j * R ^ j := by rw [← mul_pow, ← mul_pow]; norm_num
      have h7 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
      rw [h6] at h1
      calc ((q : ℝ) + 1 + 2 * j) * |g n j| * R ^ j ≤ ((q + 3) * 2 ^ j) * |g n j| * R ^ j := by gcongr
        _ = (q + 3) * (|g n j| * (2 ^ j * 2 ^ j * R ^ j)) * (1 / 2) ^ j := by
            linear_combination (-((q : ℝ) + 3) * 2 ^ j * |g n j| * R ^ j) * h7
        _ ≤ (q + 3) * B * (1 / 2) ^ j := by gcongr
        _ ≤ (A + (q + 3) * B) * (2 * (1 / 2) ^ j) := by
            have h8 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
            have h9 : 0 ≤ (q + 3) * B := by positivity
            nlinarith [mul_nonneg hA0 h8, mul_nonneg h9 h8]
        _ = _ := by rw [hM]; linear_combination (-(A + (q + 3) * B)) * h4
  have hM0 : 0 ≤ M := by positivity
  have hex : ∀ n, ∃ b : Seq, ∀ t, b t = f n t := fun n => exists_seq (K := M) fun t =>
    (hf n t).trans (mul_le_of_le_one_right hM0 (pow_le_one₀ (by norm_num) (by norm_num)))
  choose b hb using hex
  have hb1 : ∀ n, ∀ i < q, b n i = w n i * R ^ i / R ^ q := fun n i hi => by rw [hb]; simp only [f, hi, ite_true]
  have h1 := fun n => rec_of_solves hR (h.solves n) (hb1 n) (b := b n)
    fun t ht => by rw [hb]; simp only [f, not_lt.mpr ht, ite_false]
  exact ⟨b, M, fun n => (h1 n).1, fun n => (h1 n).2, fun n t => by rw [hb]; exact hf n t, hb1⟩

lemma wc_self (q : ℕ) (b : Seq) : wc q b q = 1 := by simp [wc]

/-- The coefficients of the first-order term. -/
lemma branch_coeff {q : ℕ} {b β : Seq} {w : ℝ} (hd : ser (fun i => lw q i β - 1 * wc' q b i) =
      2 * X * d⁄dX (ser (wc q b)) * (C (1 / 6) * (X - C ((if q = 0 then 0 else w : ℝ) : ℂ))) -
        2 * C ((q : ℂ) + 1) * ser (wc q b) * (C (1 / 6) * (X - C ((if q = 0 then 0 else w : ℝ) : ℂ))) -
        4 * X * ser (wc q b) * d⁄dX (C (1 / 6) * (X - C ((if q = 0 then 0 else w : ℝ) : ℂ)))) (hq : q ≠ 0) {i : ℕ} (hi : i < q) :
    β i = ((q : ℝ) + 1 - i) * (w * wc q b i - wc' q b i) / 3 := by
  rw [ite_eq_right hq] at hd
  have hX : ∀ (f : ℂ⟦X⟧) (i : ℕ), coeff i (X * d⁄dX f) = i * coeff i f := by
    intro f i
    cases i with
    | zero => simp
    | succ i => rw [mul_comm, coeff_succ_mul_X, coeff_derivative]; push_cast; ring
  have hXs : ∀ (f : ℂ⟦X⟧) (i : ℕ), coeff i (X * f) = if i = 0 then 0 else coeff (i - 1) f := by
    intro f i
    cases i with
    | zero => simp
    | succ i => rw [mul_comm, coeff_succ_mul_X]; simp
  have hdp : d⁄dX (C (1 / 6 : ℂ) * (X - C (w : ℂ))) = C (1 / 6 : ℂ) := by
    rw [dmul, map_sub, derivative_X, derivative_C, derivative_C]; ring
  have e1 : 2 * X * d⁄dX (ser (wc q b)) * (C (1 / 6) * (X - C (w : ℂ))) -
        2 * C ((q : ℂ) + 1) * ser (wc q b) * (C (1 / 6) * (X - C (w : ℂ))) - 4 * X * ser (wc q b) * C (1 / 6) =
      C (1 / 3 : ℂ) * (X * (X * d⁄dX (ser (wc q b)))) - C (w / 3 : ℂ) * (X * d⁄dX (ser (wc q b))) -
        C (((q : ℂ) + 1) / 3 + 2 / 3) * (X * ser (wc q b)) + C (((q : ℂ) + 1) * w / 3) * ser (wc q b) := by
    have a1 : (C (1 / 3 : ℂ) : ℂ⟦X⟧) = 2 * C (1 / 6) := by rw [← C_two, ← map_mul]; norm_num
    have a2 : (C (w / 3 : ℂ) : ℂ⟦X⟧) = 2 * C (1 / 6) * C (w : ℂ) := by rw [← C_two, ← map_mul, ← map_mul]; congr 1; ring
    have a3 : (C (((q : ℂ) + 1) / 3 + 2 / 3) : ℂ⟦X⟧) = 2 * C (1 / 6) * C ((q : ℂ) + 1) + 4 * C (1 / 6) := by
      rw [← C_two, ← C_four, ← map_mul, ← map_mul, ← map_mul, ← map_add]; congr 1; ring
    have a4 : (C (((q : ℂ) + 1) * w / 3) : ℂ⟦X⟧) = 2 * C (1 / 6) * C ((q : ℂ) + 1) * C (w : ℂ) := by
      rw [← C_two, ← map_mul, ← map_mul, ← map_mul]; congr 1; ring
    rw [a1, a2, a3, a4]; ring
  rw [hdp, e1] at hd
  have h1 := congrArg (coeff i) hd
  rw [map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, hXs (X * d⁄dX (ser (wc q b))), hXs (ser (wc q b)),
    hX, hX, coeff_ser, coeff_ser, coeff_ser, lw_apply, ite_eq_left hi] at h1
  have h2 : ((β i : ℝ) : ℂ) = ((((q : ℝ) + 1 - i) * (w * wc q b i - wc' q b i) / 3 : ℝ) : ℂ) := by
    rcases i with _ | i
    · simp only [wc', ite_true] at h1 ⊢
      push_cast at h1 ⊢; linear_combination h1
    · simp only [wc', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h1 ⊢
      push_cast at h1 ⊢; linear_combination h1
  exact_mod_cast h2

lemma exists_scale (q : ℕ) (w0 : ℕ → ℝ) : ∃ R : ℝ, 0 < R ∧
    (1 + 3 * (q : ℝ)) * ∑ i ∈ Finset.range q, |w0 i * R ^ i / R ^ q| * 2 ^ (q - i) ≤ 1 / 2 := by
  have h1 : Tendsto (fun R : ℝ => (1 + 3 * (q : ℝ)) * ∑ i ∈ Finset.range q, |w0 i * (R⁻¹) ^ (q - i)| * 2 ^ (q - i)) atTop
      (𝓝 ((1 + 3 * (q : ℝ)) * ∑ i ∈ Finset.range q, |w0 i * 0 ^ (q - i)| * 2 ^ (q - i))) :=
    (tendsto_finsetSum _ fun i _ => (((tendsto_inv_atTop_zero.pow (q - i)).const_mul (w0 i)).abs.mul_const _)).const_mul _
  have h2 : (1 + 3 * (q : ℝ)) * ∑ i ∈ Finset.range q, |w0 i * 0 ^ (q - i)| * 2 ^ (q - i) = 0 := by
    rw [Finset.sum_eq_zero fun i hi => ?_, mul_zero]
    have : q - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    rw [zero_pow this]; simp
  rw [h2] at h1
  obtain ⟨R, hR, hR0⟩ := ((h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_gt_atTop 0)).exists
  refine ⟨R, hR0, le_trans (le_of_eq ?_) hR⟩
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < q := Finset.mem_range.mp hi
  have : R ^ i / R ^ q = (R⁻¹) ^ (q - i) := by
    rw [inv_pow, div_eq_iff (pow_pos hR0 q).ne', ← one_div, div_mul_eq_mul_div, one_mul, eq_div_iff (pow_pos hR0 _).ne', ← pow_add]
    congr 1; omega
  rw [mul_div_assoc, this]

/-- **One analytic branch for all admissible sequences.** If an admissible sequence with limit `w0` exists and `w0 0 ≠ 0`, there are
functions `Ω i`, analytic at `0` with `Ω i 0 = w0 i`, such that every admissible sequence with limit `w0` satisfies `w n i = Ω i (ε n)`
for all large `n`. With `w = w0 (q - 1)` (and `w = 0` for `q = 0`), `(Ω i)' (0) = (k - i) (w W_i - W_{i-1}) / 3`; these are the
coefficients of `(X (X - w) W' - ((k - 1) X - k w) W) / 3`. The last two statements give
`log (Ω 0 (ε)/W_0)` up to `O(ε⁵)`, and all `Ω i` and this logarithm to every order by the recursion of `flow_recursion`. -/
theorem universal {q : ℕ} {w0 : ℕ → ℝ} (h0 : w0 0 ≠ 0) {ε₀ E₀ : ℕ → ℝ} {w₀ g₀ : ℕ → ℕ → ℝ} (h₀ : Admissible q w0 ε₀ E₀ w₀ g₀) :
    ∃ Ω : ℕ → ℝ → ℝ, (∀ i, AnalyticAt ℝ (Ω i) 0) ∧ (∀ i, Ω i 0 = w0 i) ∧
      (∀ (ε' E2' : ℕ → ℝ) (w' g' : ℕ → ℕ → ℝ), Admissible q w0 ε' E2' w' g' → ∀ᶠ n in atTop, ∀ i, w' n i = Ω i (ε' n)) ∧
      (∀ i, deriv (Ω i) 0 = ((q : ℝ) + 1 - i) * ((if q = 0 then 0 else w0 (q - 1)) * w0 i - (if i = 0 then 0 else w0 (i - 1))) / 3) ∧
      (fun ε => Real.log (Ω 0 ε / w0 0) - 2 * ((q : ℝ) + 1) * logSeries (wt q w0 1) (wt q w0 2) (wt q w0 3) (wt q w0 4) ε) =O[𝓝 0]
        (fun ε : ℝ => ε ^ 5) ∧
      ∀ (a : ℕ → ℕ → ℝ) (V : ℕ → ℝ⟦X⟧), V 0 = mk w0 → Flows q a V → (∀ μ, Shapes q μ V) → ∀ μ,
        (∀ i, (fun ε => Ω i ε - ∑ r ∈ Finset.range (μ + 1), ε ^ r * coeff i (wr V r)) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1)) ∧
        (fun ε => Real.log (Ω 0 ε / w0 0) + 2 * ((q : ℝ) + 1) * ∑ r ∈ Finset.range μ, a r 0 / (r + 1) * ε ^ (r + 1))
          =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by
  obtain ⟨R, hR, hsmall⟩ := exists_scale q w0
  have hRq : 0 < R ^ q := pow_pos hR q
  obtain ⟨N₀, h⟩ := h₀.shift (S := 4 * R) (by positivity)
  set ε := fun n => ε₀ (n + N₀)
  set w := fun n => w₀ (n + N₀)
  obtain ⟨b, M, hw, hz, hbd, hb1⟩ := encode h hR
  have hlimw : ∀ i, Tendsto (fun n => wc q (b n) i) atTop (𝓝 (w0 i * R ^ i / R ^ q)) := fun i => by
    simp only [hw]; exact ((h.lim i).mul_const _).div_const _
  have hlim : ∀ i < q, Tendsto (fun n => b n i) atTop (𝓝 (w0 i * R ^ i / R ^ q)) := fun i hi => by
    simp only [fun n => hb1 n i hi]; exact ((h.lim i).mul_const _).div_const _
  have he : Tendsto (fun n => R * ε n) atTop (𝓝 0) := by simpa using h.eps.const_mul R
  have h00 : w0 0 * R ^ 0 / R ^ q ≠ 0 := div_ne_zero (by simpa using h0) hRq.ne'
  have hpt := pointwise_limits he hz hlim (by split_ifs; exacts [h00, one_ne_zero])
  choose L hL using hpt
  obtain ⟨bs, hbs, hbt, hbd'⟩ := tendsto_seq hL hbd
  have hws : ∀ i, wc q bs i = w0 i * R ^ i / R ^ q := fun i => by
    refine tendsto_nhds_unique ?_ (hlimw i)
    have := ((wc_contDiff q i).continuous.tendsto ((0 : ℝ), bs)).comp (tendsto_const_nhds.prodMk_nhds hbt)
    exact this
  have hzero : recMap q R (0, bs) = 0 := by
    have h1 := ((recMap_contDiff q R).continuous.tendsto ((0 : ℝ), bs)).comp (he.prodMk_nhds hbt)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    exact (hz n).symm
  have hbase : Base q R bs := by
    refine ⟨hzero, le_trans (le_of_eq ?_) hsmall, by rw [hws]; exact h00, ?_⟩
    · congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hws i
      rw [wc, ite_eq_left (Finset.mem_range.mp hi)] at this
      rw [this]
    · have hM0 : 0 ≤ M := by have := (abs_nonneg _).trans (hbd 0 0); simpa using this
      refine ⟨M, fun t => ?_⟩
      have h1 : ((t : ℝ) + 1) ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self
      calc ((t : ℝ) + 1) * |bs t| ≤ 2 ^ t * (M * (1 / 2) ^ t) := mul_le_mul h1 (hbd' t) (abs_nonneg _) (by positivity)
        _ = M * (2 ^ t * (1 / 2) ^ t) := by ring
        _ = M := by rw [← mul_pow]; norm_num
  obtain ⟨ψ, hψ, hψ0, hψz⟩ := branch hbase
  have hψR : AnalyticAt ℝ (fun x : ℝ => ψ (R * x)) 0 := by
    have h1 : AnalyticAt ℝ (fun x : ℝ => R * x) 0 := analyticAt_const.mul analyticAt_id
    exact AnalyticAt.comp (g := ψ) (f := fun x : ℝ => R * x) (by simpa using hψ) h1
  have hwcA : ∀ i, AnalyticAt ℝ (fun x : ℝ => wc q (ψ (R * x)) i) 0 := fun i => by
    unfold wc
    split_ifs
    · exact AnalyticAt.comp (g := ev i) (f := fun x : ℝ => ψ (R * x)) ((ev i).analyticAt _) hψR
    · exact analyticAt_const
    · exact analyticAt_const
  have hgen : ∀ (ε' E2' : ℕ → ℝ) (w' g' : ℕ → ℕ → ℝ), AdmissibleAt (4 * R) q w0 ε' E2' w' g' → ∀ᶠ n in atTop,
      recMap q R (R * ε' n, ψ (R * ε' n)) = 0 ∧ ∀ i, w' n i = R ^ q / R ^ i * wc q (ψ (R * ε' n)) i := by
    intro ε' E2' w' g' h'
    obtain ⟨b', M', hw', hz', hbd2, hb1'⟩ := encode h' hR
    have he' : Tendsto (fun n => R * ε' n) atTop (𝓝 0) := by simpa using h'.eps.const_mul R
    have hl' : ∀ i < q, Tendsto (fun n => b' n i) atTop (𝓝 (bs i)) := fun i hi => by
      have h1 := hws i
      rw [wc, ite_eq_left hi] at h1
      rw [h1]
      simp only [fun n => hb1' n i hi]; exact ((h'.lim i).mul_const _).div_const _
    have hp := pointwise_to he' hz' hzero hl' hbase.ne
    obtain ⟨bs', hbs', hbt', _⟩ := tendsto_seq hp hbd2
    have heq : bs' = bs := by ext t; exact hbs' t
    rw [heq] at hbt'
    filter_upwards [(he'.prodMk_nhds hbt').eventually hψz] with n hn
    have h1 : ψ (R * ε' n) = b' n := hn.mp (hz' n)
    refine ⟨by rw [h1]; exact hz' n, fun i => ?_⟩
    rw [h1, hw']
    have : R ^ i ≠ 0 := (pow_pos hR i).ne'
    field_simp
  refine ⟨fun i x => R ^ q / R ^ i * wc q (ψ (R * x)) i, fun i => analyticAt_const.mul (hwcA i), fun i => ?_, fun ε' E2' w' g' h' => ?_, ?_, ?_, ?_⟩
  · simp only [mul_zero, hψ0, hws]
    have : R ^ i ≠ 0 := (pow_pos hR i).ne'
    field_simp
  · obtain ⟨N, h1⟩ := h'.shift (S := 4 * R) (by positivity)
    obtain ⟨K, hK⟩ := (hgen _ _ _ _ h1).exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop (K + N)] with n hn
    have h2 := (hK (n - N) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega : N ≤ n)] at h2
  · -- the recurrence holds along the whole branch
    have hzψ : ∀ᶠ x : ℝ in 𝓝 0, recMap q R (x, ψ x) = 0 := by
      have h1 : Tendsto (fun x : ℝ => (x, ψ x)) (𝓝 0) (𝓝 (0, bs)) := by
        have := (continuousAt_id (x := (0 : ℝ))).prodMk hψ.continuousAt
        simpa [ContinuousAt, hψ0] using this
      exact (h1.eventually hψz).mono fun x hx => hx.mpr rfl
    have hd := branch_deriv hbase hψ hψ0 hzψ
    have hw0 : ∀ i, w0 i = wc q bs i * R ^ q / R ^ i := fun i => by
      have : R ^ i ≠ 0 := (pow_pos hR i).ne'
      rw [hws]; field_simp
    intro i
    change deriv (fun x : ℝ => R ^ q / R ^ i * wc q (ψ (R * x)) i) 0 = _
    rcases Nat.lt_or_ge i q with hi | hi
    · have hq' : q ≠ 0 := by omega
      have h1 := branch_coeff hd hq' hi
      have h4 : HasDerivAt (fun x : ℝ => R ^ q / R ^ i * wc q (ψ (R * x)) i) (R ^ q / R ^ i * (deriv ψ 0 i * R)) 0 := by
        have h5 : HasDerivAt (fun x : ℝ => ψ x i) (deriv ψ 0 i) (R * 0) := by
          rw [mul_zero]
          exact (ev i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ.differentiableAt.hasDerivAt
        have h6 : HasDerivAt (fun x : ℝ => R * x) R 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul R
        have h7 := (HasDerivAt.comp (0 : ℝ) (h₂ := fun x : ℝ => ψ x i) (h := fun x : ℝ => R * x) h5 h6).const_mul (R ^ q / R ^ i)
        refine h7.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
        simp only [wc, hi, ite_true, Function.comp]
      rw [h4.deriv, h1, hw0 i, hw0 (i - 1), hw0 (q - 1), ite_eq_right hq', wc']
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      have : R ^ r ≠ 0 := (pow_pos hR r).ne'
      rcases i with _ | i
      · simp only [ite_true, Nat.add_sub_cancel, pow_zero, pow_succ R r]
        field_simp
        try ring
      · have : R ^ i ≠ 0 := (pow_pos hR i).ne'
        simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, pow_succ R r, pow_succ R i]
        field_simp
        try ring
    · have hc : (fun x : ℝ => R ^ q / R ^ i * wc q (ψ (R * x)) i) = fun _ => R ^ q / R ^ i * (if i = q then 1 else 0) := by
        funext x; rw [wc, ite_eq_right (by omega)]
      rw [hc, deriv_const]
      rcases Nat.lt_or_ge (q + 1) i with h1 | h1
      · rw [hw0 i, hw0 (i - 1), wc_zero bs (by omega), wc_zero bs (by omega)]; simp
      · rcases Nat.lt_or_ge q i with h2 | h2
        · have : i = q + 1 := by omega
          subst this; push_cast; ring
        · have : i = q := by omega
          subst this
          have h3 : w0 i = 1 := by rw [hw0, wc_self, one_mul, div_self hRq.ne']
          rw [h3]; ring
  · -- the first four coefficients, in the variable `R ε`
    have hzψ : ∀ᶠ x : ℝ in 𝓝 0, recMap q R (x, ψ x) = 0 := by
      have h1 : Tendsto (fun x : ℝ => (x, ψ x)) (𝓝 0) (𝓝 (0, bs)) := by
        have := (continuousAt_id (x := (0 : ℝ))).prodMk hψ.continuousAt
        simpa [ContinuousAt, hψ0] using this
      exact (h1.eventually hψz).mono fun x hx => hx.mpr rfl
    have h1 := branch_expansion hbase ⟨M, hbd'⟩ hψ.continuousAt hψ0 hzψ
    have h2 : Tendsto (fun x : ℝ => R * x) (𝓝 0) (𝓝 0) := by simpa using (continuous_const_mul R).tendsto (0 : ℝ)
    have h3 := h1.comp_tendsto h2
    have h4 : (fun ε : ℝ => ε ^ 5) ∘ (fun x : ℝ => R * x) = fun x => R ^ 5 * x ^ 5 := by funext x; simp only [Function.comp]; ring
    rw [h4] at h3
    refine (h3.trans (isBigO_const_mul_self _ _ _)).congr_left fun x => ?_
    simp only [Function.comp]
    have hwt : ∀ s, wt q (wc q bs) s = wt q w0 s / R ^ s := fun s => by
      unfold wt
      split_ifs with h
      · rw [hws, div_eq_div_iff hRq.ne' (pow_pos hR s).ne', mul_assoc, ← pow_add]; congr 2; omega
      · rw [zero_div]
    have hlog : logSeries (wt q (wc q bs) 1) (wt q (wc q bs) 2) (wt q (wc q bs) 3) (wt q (wc q bs) 4) (R * x) =
        logSeries (wt q w0 1) (wt q w0 2) (wt q w0 3) (wt q w0 4) x := by
      rw [hwt, hwt, hwt, hwt]; unfold logSeries; field_simp
    rw [hlog, hws 0, pow_zero, mul_one, div_one]
    congr 2
    field_simp
  · -- every order
    intro a V hV0 hV hs μ
    have hzψ : ∀ᶠ x : ℝ in 𝓝 0, recMap q R (x, ψ x) = 0 := by
      have h1 : Tendsto (fun x : ℝ => (x, ψ x)) (𝓝 0) (𝓝 (0, bs)) := by
        have := (continuousAt_id (x := (0 : ℝ))).prodMk hψ.continuousAt
        simpa [ContinuousAt, hψ0] using this
      exact (h1.eventually hψz).mono fun x hx => hx.mpr rfl
    have hsc : ∀ v : ℕ → ℝ⟦X⟧, v 0 = mk (wc q bs) → Flows q (fun r j => a r j * R ^ j / R ^ (r + 1)) v →
        ∀ r n, coeff n (wr V r) = coeff n (wr v r) * (R ^ q * R ^ r / R ^ n) := fun v h1 h2 =>
      flows_scale hR (fun n => by rw [h1, hV0, coeff_mk, coeff_mk, hws]) hV h2
    obtain ⟨v, hv0, hv, h1, h2⟩ := branch_expansion_gen hbase ⟨M, hbd'⟩ hψ.continuousAt hψ0 hzψ
      (a := fun r j => a r j * R ^ j / R ^ (r + 1)) (μ := μ) fun v h1 h2 r h3 h4 n hn => by
        have h5 := hsc v h1 h2 r n
        rw [hs r r h3 le_rfl n hn] at h5
        exact (mul_eq_zero.mp h5.symm).resolve_right (by have := pow_pos hR r; have := pow_pos hR n; positivity)
    have ht : Tendsto (fun x : ℝ => R * x) (𝓝 0) (𝓝 0) := by simpa using (continuous_const_mul R).tendsto (0 : ℝ)
    have hp : (fun ε : ℝ => ε ^ (μ + 1)) ∘ (fun x : ℝ => R * x) = fun x => R ^ (μ + 1) * x ^ (μ + 1) := by
      funext x; simp only [Function.comp]; rw [mul_pow]
    constructor
    · intro i
      have h3 := (h1 i).comp_tendsto ht
      rw [hp] at h3
      refine ((h3.trans (isBigO_const_mul_self _ _ _)).const_mul_left (R ^ q / R ^ i)).congr_left fun x => ?_
      simp only [Function.comp]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsc v hv0 hv r i, mul_pow]; ring
    · have h3 := h2.comp_tendsto ht
      rw [hp] at h3
      refine (h3.trans (isBigO_const_mul_self _ _ _)).congr_left fun x => ?_
      simp only [Function.comp]
      have e1 : wc q (ψ (R * x)) 0 / wc q bs 0 = R ^ q / R ^ 0 * wc q (ψ (R * x)) 0 / w0 0 := by
        rw [hws 0, pow_zero, mul_one, div_one]; field_simp
      rw [e1]
      congr 2
      refine Finset.sum_congr rfl fun r _ => ?_
      have : R ^ (r + 1) ≠ 0 := (pow_pos hR _).ne'
      rw [mul_pow]; field_simp

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.universal
