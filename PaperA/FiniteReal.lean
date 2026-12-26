import DiscreteSmoothing.Interpolation
import DiscreteSmoothing.Minimax
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The finite problem with a real exponent (Lemma 3.4)

For real `b > 0` (in the paper `b = a/2`) and `n ≥ 1`: the minimum of `max_{[0,1]} t^b |P(t)|` over the real polynomials of
degree at most `n` with `P(0) = 1` is attained, and every minimizer has `n` simple zeros in `(0, 1)`, one critical point of
`t^b |P|` before each of them, and equal peaks.
-/

open Polynomial Filter Topology

namespace DiscreteSmoothing.Limit

/-- `S` bounds `t^b |P(t)|` on `[0, 1]`, and `P` has degree at most `n` and `P(0) = 1`. -/
structure PolyBound (b : ℝ) (n : ℕ) (P : ℝ[X]) (S : ℝ) : Prop where
  deg : P.natDegree ≤ n
  one : P.eval 0 = 1
  le : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ^ b * |P.eval t| ≤ S

/-- The minimum of `max_{[0,1]} t^b |P(t)|`. -/
noncomputable def polyConst (b : ℝ) (n : ℕ) : ℝ := sInf {S : ℝ | ∃ P : ℝ[X], PolyBound b n P S}

/-- `P` is a minimizer. -/
def IsPolyMin (b : ℝ) (n : ℕ) (P : ℝ[X]) : Prop := PolyBound b n P (polyConst b n)

lemma PolyBound.nonneg {b S : ℝ} {n : ℕ} {P : ℝ[X]} (h : PolyBound b n P S) : 0 ≤ S :=
  (by positivity : (0 : ℝ) ≤ (1 : ℝ) ^ b * |P.eval 1|).trans (h.le 1 ⟨zero_le_one, le_rfl⟩)

lemma polySet_bddBelow (b : ℝ) (n : ℕ) : BddBelow {S : ℝ | ∃ P : ℝ[X], PolyBound b n P S} :=
  ⟨0, by rintro S ⟨P, h⟩; exact h.nonneg⟩

lemma polySet_nonempty {b : ℝ} (hb : 0 < b) (n : ℕ) : {S : ℝ | ∃ P : ℝ[X], PolyBound b n P S}.Nonempty := by
  refine ⟨1, 1, by simp, by simp, fun t ht => ?_⟩
  simpa using Real.rpow_le_one ht.1 ht.2 hb.le

/-! ## Existence -/

/-- `1 + ∑ c_i X^{i+1}`. -/
noncomputable def polyOne {n : ℕ} (c : Fin n → ℝ) : ℝ[X] := 1 + ∑ i : Fin n, C (c i) * X ^ ((i : ℕ) + 1)

lemma polyOne_eval {n : ℕ} (c : Fin n → ℝ) (t : ℝ) : (polyOne c).eval t = 1 + ∑ i : Fin n, c i * t ^ ((i : ℕ) + 1) := by
  simp [polyOne, eval_finsetSum]

lemma polyOne_deg {n : ℕ} (c : Fin n → ℝ) : (polyOne c).natDegree ≤ n := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]; exact i.2

lemma exists_polyOne {n : ℕ} {P : ℝ[X]} (hd : P.natDegree ≤ n) (h1 : P.eval 0 = 1) : ∃ c : Fin n → ℝ, P = polyOne c := by
  refine ⟨fun i => P.coeff ((i : ℕ) + 1), ?_⟩
  have h2 : P = ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ i := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
  have h3 : P.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, h1]
  conv_lhs => rw [h2]
  rw [Finset.sum_range_succ', polyOne, h3, Fin.sum_univ_eq_sum_range (fun i => C (P.coeff (i + 1)) * X ^ (i + 1)) n]
  simp [add_comm]

/-- The values `∑ c_i t^{i+1}` at the points `t = (j+1)/(n+1)` determine `c`, linearly. -/
lemma coeff_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : Fin n → ℝ) (B : ℝ), 0 ≤ B →
    (∀ j : Fin n, |∑ i : Fin n, c i * (((j : ℝ) + 1) / (n + 1)) ^ ((i : ℕ) + 1)| ≤ B) → ‖c‖ ≤ K * B := by
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c j => ∑ i : Fin n, c i * (((j : ℝ) + 1) / (n + 1)) ^ ((i : ℕ) + 1)
      map_add' := fun c d => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hzero : polyOne c - 1 = 0 := by
      refine SmoothProof.poly_eq_zero_of_roots (n := n) (x := fun j : Fin (n + 1) => (j : ℝ) / (n + 1)) ?_ ?_ ?_
      · exact (natDegree_sub_le _ _).trans (max_le (polyOne_deg c) (by simp))
      · intro i j hij
        have : (i : ℝ) = j := by field_simp at hij; exact hij
        exact Fin.ext (by exact_mod_cast this)
      · intro j
        rw [eval_sub, polyOne_eval, eval_one, add_sub_cancel_left]
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · have := congrFun hc j
          simpa [f] using this
    ext i
    have h1 := congrArg (fun p : ℝ[X] => p.coeff ((i : ℕ) + 1)) hzero
    simp only [polyOne, add_sub_cancel_left, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h => hk (Fin.ext h).symm
      simp [this]
    · simp
  obtain ⟨K, _, hK⟩ := f.exists_antilipschitzWith hf
  refine ⟨K, K.2, fun c B hB h => ?_⟩
  have h1 := hK.le_mul_dist c 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  rw [pi_norm_le_iff_of_nonneg hB]
  exact fun j => h j

/-- **Lemma 3.4, existence:** the minimum is attained. -/
theorem exists_polyMin {b : ℝ} (hb : 0 < b) (n : ℕ) : ∃ P : ℝ[X], IsPolyMin b n P := by
  set L := polyConst b n with hL
  have hL0 : 0 ≤ L := Real.sInf_nonneg (by rintro S ⟨P, h⟩; exact h.nonneg)
  have hseq : ∀ m : ℕ, ∃ c : Fin n → ℝ, PolyBound b n (polyOne c) (L + 1 / ((m : ℝ) + 1)) := by
    intro m
    obtain ⟨S, ⟨P, hP⟩, hS⟩ := exists_lt_of_csInf_lt (polySet_nonempty hb n)
      (show sInf _ < L + 1 / ((m : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
    obtain ⟨c, rfl⟩ := exists_polyOne hP.deg hP.one
    exact ⟨c, hP.deg, hP.one, fun t ht => (hP.le t ht).trans hS.le⟩
  choose c hc using hseq
  obtain ⟨K, hK0, hK⟩ := coeff_bound n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set R : ℝ := K * (1 + (L + 1) * ((n : ℝ) + 1) ^ b) with hR
  have hmem : ∀ m, c m ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
    intro m
    rw [mem_closedBall_zero_iff]
    refine hK _ _ (by positivity) fun j => ?_
    set t : ℝ := ((j : ℝ) + 1) / (n + 1) with ht
    have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have ht0 : (n + 1 : ℝ)⁻¹ ≤ t := by rw [ht, inv_eq_one_div]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hn1]; linarith
    have htp : 0 < t := (inv_pos.mpr hn1).trans_le ht0
    have h1 := (hc m).le t ⟨htp.le, ht1⟩
    rw [polyOne_eval] at h1
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h3 : 1 ≤ t ^ b * ((n : ℝ) + 1) ^ b := by
      rw [← Real.mul_rpow htp.le hn1.le]
      refine Real.one_le_rpow ?_ hb.le
      calc (1 : ℝ) = (n + 1 : ℝ)⁻¹ * (n + 1) := by field_simp
        _ ≤ _ := by gcongr
    set s := ∑ i : Fin n, c m i * t ^ ((i : ℕ) + 1) with hs
    have h4 : |1 + s| ≤ (L + 1) * ((n : ℝ) + 1) ^ b := by
      have h5 : 0 ≤ ((n : ℝ) + 1) ^ b := by positivity
      calc |1 + s| ≤ (t ^ b * ((n : ℝ) + 1) ^ b) * |1 + s| := le_mul_of_one_le_left (abs_nonneg _) h3
        _ = (t ^ b * |1 + s|) * ((n : ℝ) + 1) ^ b := by ring
        _ ≤ (L + 1) * ((n : ℝ) + 1) ^ b := by gcongr; linarith
    have := abs_sub_abs_le_abs_sub s (-1)
    rw [abs_neg, abs_one, sub_neg_eq_add, add_comm s 1] at this
    linarith
  obtain ⟨d, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).tendsto_subseq hmem
  refine ⟨polyOne d, polyOne_deg d, by simp [polyOne_eval], fun t ht => ?_⟩
  have h1 : Tendsto (fun m => t ^ b * |(polyOne (c (φ m))).eval t|) atTop (𝓝 (t ^ b * |(polyOne d).eval t|)) := by
    have hcont : Continuous fun e : Fin n → ℝ => t ^ b * |(polyOne e).eval t| := by
      simp only [polyOne_eval]; fun_prop
    exact (hcont.tendsto d).comp hlim
  have h2 : Tendsto (fun m => L + 1 / ((φ m : ℝ) + 1)) atTop (𝓝 (L + 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto' h1 h2 fun m => (hc (φ m)).le t ht

/-! ## The derivative -/

/-- `b P + t P'`, half of the polynomial `a P + 2 t P'` of the paper for `b = a/2`. -/
noncomputable def critPoly (b : ℝ) (P : ℝ[X]) : ℝ[X] := C b * P + X * derivative P

lemma critPoly_eval (b : ℝ) (P : ℝ[X]) (t : ℝ) : (critPoly b P).eval t = b * P.eval t + t * (derivative P).eval t := by
  simp [critPoly]

lemma critPoly_deg {b : ℝ} {n : ℕ} {P : ℝ[X]} (h : P.natDegree ≤ n) : (critPoly b P).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have h1 : P.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp [critPoly, coeff_X_mul, coeff_derivative, h1]

lemma critPoly_ne {b : ℝ} (hb : 0 < b) {P : ℝ[X]} (h : P.eval 0 = 1) : critPoly b P ≠ 0 := by
  intro h0
  have := critPoly_eval b P 0
  rw [h0, h] at this
  simp at this
  linarith

lemma weight_hasDeriv (b : ℝ) (P : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ b * P.eval s) (t ^ (b - 1) * (critPoly b P).eval t) t := by
  have h1 := (Real.hasDerivAt_rpow_const (p := b) (Or.inl ht.ne')).mul (P.hasDerivAt t)
  refine h1.congr_deriv ?_
  rw [critPoly_eval]
  have : t ^ b = t ^ (b - 1) * t := by
    rw [← Real.rpow_add_one ht.ne']; congr 1; ring
  rw [this]; ring

lemma weight_continuous {b : ℝ} (hb : 0 < b) (P : ℝ[X]) : Continuous fun s : ℝ => s ^ b * P.eval s :=
  (Real.continuous_rpow_const hb.le).mul (SmoothProof.poly_continuous P)

/-- A point of `(0, 1)` where `t^b |P(t)|` has the largest value `L > 0` is a zero of `b P + t P'`. -/
lemma contact_crit {b L : ℝ} {P : ℝ[X]} (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ^ b * |P.eval t| ≤ L)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hL : t ^ b * |P.eval t| = L) : (critPoly b P).eval t = 0 := by
  have hd := weight_hasDeriv b P h0
  have hnh : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds h0 h1
  have habs : ∀ s ∈ Set.Icc (0 : ℝ) 1, |s ^ b * P.eval s| = s ^ b * |P.eval s| := fun s hs => by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1 b)]
  have hz : t ^ (b - 1) * (critPoly b P).eval t = 0 := by
    rcases le_total 0 (P.eval t) with hp | hp
    · refine IsLocalMax.hasDerivAt_eq_zero (f := fun s : ℝ => s ^ b * P.eval s) ?_ hd
      filter_upwards [hnh] with s hs
      rw [abs_of_nonneg hp] at hL
      rw [hL]
      exact (le_abs_self _).trans ((habs s hs).le.trans (hle s hs))
    · refine IsLocalMin.hasDerivAt_eq_zero (f := fun s : ℝ => s ^ b * P.eval s) ?_ hd
      filter_upwards [hnh] with s hs
      rw [abs_of_nonpos hp] at hL
      have h2 := (neg_abs_le _).trans' (neg_le_neg ((habs s hs).le.trans (hle s hs)))
      show t ^ b * P.eval t ≤ s ^ b * P.eval s
      linarith
  exact (mul_eq_zero.mp hz).resolve_left (Real.rpow_pos_of_pos h0 _).ne'

/-! ## Alternation -/

/-- The alternating contacts of a minimizer. -/
lemma polyMin_contacts {b : ℝ} (hb : 0 < b) {n : ℕ} {P : ℝ[X]} (h : IsPolyMin b n P) :
    0 < polyConst b n ∧ ∃ c : Fin (n + 1) → ℝ, StrictMono c ∧ (∀ i, 0 < c i ∧ c i ≤ 1) ∧
      (∀ i, c i ^ b * |P.eval (c i)| = polyConst b n) ∧
      ∀ i : Fin n, P.eval (c i.castSucc) * P.eval (c i.succ) < 0 := by
  set L := polyConst b n with hL
  have hLpos : 0 < L := by
    refine lt_of_le_of_ne h.nonneg fun h0 => ?_
    have hz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, P.eval t = 0 := fun t ht => by
      have h1 := h.le t ⟨ht.1.le, ht.2.le⟩
      rw [← hL, ← h0] at h1
      have h2 : 0 < t ^ b := Real.rpow_pos_of_pos ht.1 b
      have h3 : |P.eval t| ≤ 0 := by by_contra h4; push Not at h4; nlinarith
      exact abs_nonpos_iff.mp h3
    have : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P ((Set.Ioo_infinite zero_lt_one).mono hz)
    have h1 := h.one
    rw [this] at h1; simp at h1
  refine ⟨hLpos, ?_⟩
  -- the finite contact set
  let Cf : Finset ℝ := (insert 1 (critPoly b P).roots.toFinset).filter fun t => 0 < t ∧ t ≤ 1 ∧ t ^ b * |P.eval t| = L
  have hCf : ∀ t : ℝ, t ∈ Cf ↔ 0 < t ∧ t ≤ 1 ∧ t ^ b * |P.eval t| = L := by
    intro t
    simp only [Cf, Finset.mem_filter, Finset.mem_insert, Multiset.mem_toFinset, mem_roots (critPoly_ne hb h.one), IsRoot]
    refine ⟨fun h1 => h1.2, fun h1 => ⟨?_, h1⟩⟩
    rcases h1.2.1.eq_or_lt with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (contact_crit h.le h1.1 h2 h1.2.2)
  have hcont : Continuous fun t : ℝ => t ^ b * |P.eval t| :=
    (Real.continuous_rpow_const hb.le).mul (SmoothProof.poly_continuous P).abs
  -- no polynomial of smaller weighted maximum
  have hbest : ∀ Q : ℝ[X], Q.natDegree ≤ n → Q.eval 0 = 1 → ∃ t ∈ Set.Icc (0 : ℝ) 1, L ≤ t ^ b * |Q.eval t| := by
    intro Q hQ hQ1
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (zero_le_one' ℝ))
      ((Real.continuous_rpow_const hb.le).mul (SmoothProof.poly_continuous Q).abs).continuousOn
    exact ⟨t, ht, csInf_le (polySet_bddBelow b n) ⟨Q, hQ, hQ1, fun s hs => hmax hs⟩⟩
  have hne : Cf.Nonempty := by
    obtain ⟨t, ht, h1⟩ := hbest P h.deg h.one
    have h2 := le_antisymm (h.le t ht) h1
    refine ⟨t, (hCf t).mpr ⟨lt_of_le_of_ne ht.1 ?_, ht.2, h2⟩⟩
    rintro rfl
    rw [Real.zero_rpow hb.ne', zero_mul] at h2
    exact hLpos.ne h2
  let s : Fin Cf.card → ℝ := fun i => Cf.orderEmbOfFin rfl i
  have hs_mono : StrictMono s := (Cf.orderEmbOfFin rfl).strictMono
  have hs_mem : ∀ i, s i ∈ Cf := fun i => Cf.orderEmbOfFin_mem rfl i
  have hv : ∀ i, P.eval (s i) ≠ 0 := by
    intro i h0
    have := ((hCf _).mp (hs_mem i)).2.2
    rw [h0, abs_zero, mul_zero] at this
    exact hLpos.ne this
  rcases SmoothProof.sign_alternation_dichotomy (m := n) (Finset.Nonempty.card_pos hne) s hs_mono _ hv with
    ⟨idx, hidx, halt⟩ | ⟨U, hUdeg, hUpos⟩
  · refine ⟨fun i => s (idx i), hs_mono.comp hidx, fun i => ?_, fun i => ?_, halt⟩
    · have := (hCf _).mp (hs_mem (idx i)); exact ⟨this.1, this.2.1⟩
    · exact ((hCf _).mp (hs_mem (idx i))).2.2
  · -- the improvement `P - ε t U`
    exfalso
    have hUC : ∀ t ∈ Cf, 0 < P.eval t * (t * U.eval t) := by
      intro t ht
      have h1 : t ∈ Set.range s := by rw [Finset.range_orderEmbOfFin]; exact ht
      obtain ⟨i, rfl⟩ := h1
      have := mul_pos ((hCf _).mp (hs_mem i)).1 (hUpos i)
      linarith
    let V : Set ℝ := {t : ℝ | 0 < P.eval t * (t * U.eval t)}
    have hVo : IsOpen V := isOpen_lt continuous_const ((SmoothProof.poly_continuous P).mul (continuous_id.mul (SmoothProof.poly_continuous U)))
    let W : ℕ → ℝ[X] := fun m => P - C (1 / ((m : ℝ) + 1)) * (X * U)
    have hWe : ∀ m t, (W m).eval t = P.eval t - 1 / ((m : ℝ) + 1) * (t * U.eval t) := fun m t => by simp [W]
    have hWdeg : ∀ m, (W m).natDegree ≤ n := fun m => by
      refine (natDegree_sub_le _ _).trans (max_le h.deg ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)))
      rw [natDegree_X]; omega
    have hW1 : ∀ m, (W m).eval 0 = 1 := fun m => by rw [hWe, h.one]; ring
    choose x hx hxL using fun m => hbest (W m) (hWdeg m) (hW1 m)
    obtain ⟨z, hz, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
    have he : Tendsto (fun m : ℕ => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hPz : Tendsto (fun m => (W (φ m)).eval (x (φ m))) atTop (𝓝 (P.eval z)) := by
      have h1 := ((SmoothProof.poly_continuous P).tendsto z).comp hlim
      have h2 := ((continuous_id.mul (SmoothProof.poly_continuous U)).tendsto z).comp hlim
      have h3 := h1.sub (he.mul h2)
      rw [zero_mul, sub_zero] at h3
      refine h3.congr fun m => ?_
      rw [hWe]; rfl
    have hzL : L ≤ z ^ b * |P.eval z| := by
      refine ge_of_tendsto' ((((Real.continuous_rpow_const hb.le).tendsto z).comp hlim).mul hPz.abs) fun m => hxL (φ m)
    have hzC : z ∈ Cf := by
      have h2 := le_antisymm (h.le z hz) hzL
      refine (hCf z).mpr ⟨lt_of_le_of_ne hz.1 ?_, hz.2, h2⟩
      rintro rfl
      rw [Real.zero_rpow hb.ne', zero_mul] at h2
      exact hLpos.ne h2
    -- near `z` the new polynomial is smaller in absolute value
    set q := P.eval z * (z * U.eval z) with hq
    have hqpos : 0 < q := hUC z hzC
    have h1 : Tendsto (fun m => P.eval (x (φ m)) * (x (φ m) * U.eval (x (φ m)))) atTop (𝓝 q) :=
      (((SmoothProof.poly_continuous P).mul (continuous_id.mul (SmoothProof.poly_continuous U))).tendsto z).comp hlim
    have h2 : Tendsto (fun m => 1 / ((φ m : ℝ) + 1) * (x (φ m) * U.eval (x (φ m))) ^ 2) atTop (𝓝 0) := by
      have := he.mul ((((continuous_id.mul (SmoothProof.poly_continuous U)).pow 2).tendsto z).comp hlim)
      rwa [zero_mul] at this
    obtain ⟨m, hm1, hm2⟩ := ((h1.eventually (lt_mem_nhds (half_lt_self hqpos))).and
      (h2.eventually (gt_mem_nhds hqpos))).exists
    set t := x (φ m) with ht
    set ε : ℝ := 1 / ((φ m : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have h3 : |(W (φ m)).eval t| < |P.eval t| := by
      rw [← sq_lt_sq, hWe, ← hε]
      nlinarith
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne (hx (φ m)).1 fun h4 => ?_
      change 0 = t at h4
      rw [← h4] at hm1; simp at hm1; linarith
    have h5 : t ^ b * |(W (φ m)).eval t| < t ^ b * |P.eval t| := by
      have := Real.rpow_pos_of_pos ht0 b
      gcongr
    linarith [hxL (φ m), h.le t (hx (φ m))]

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.exists_polyMin
#print axioms DiscreteSmoothing.Limit.polyMin_contacts
