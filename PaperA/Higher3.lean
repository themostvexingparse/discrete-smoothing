import PaperA.Higher2
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# The first four coefficients of the expansion, third part (Paper A, Section 5)
-/

open Filter Topology Asymptotics

namespace DiscreteSmoothing.Limit

/-- `c₁ ε + c₂ ε² + c₃ ε³ + c₄ ε⁴`: `log 𝓔(ε)/𝓔(0)` divided by `k`, up to `O(ε⁵)`. -/
noncomputable def logSeries (w1 w2 w3 w4 ε : ℝ) : ℝ :=
  w1 / 6 * ε + (7 * w1 ^ 2 + 2 * w2) / 180 * ε ^ 2 + (62 * w1 ^ 3 + 67 * w1 * w2 + 6 * w3) / 5670 * ε ^ 3 +
    (1143 * w1 ^ 4 + 2404 * w1 ^ 2 * w2 + 446 * w2 ^ 2 + 696 * w1 * w3 + 36 * w4) / 340200 * ε ^ 4

/-- Two nearby points are at most a constant times the difference of the values of the recurrence map apart. -/
lemma stab {q : ℕ} {ρ : ℝ} {b : Seq} (hb : Base q ρ b) {f g : ℝ → Seq} (hf : Tendsto f (𝓝 0) (𝓝 b)) (hg : Tendsto g (𝓝 0) (𝓝 b)) :
    (fun ε => f ε - g ε) =O[𝓝 0] fun ε => recMap q ρ (ε, f ε) - recMap q ρ (ε, g ε) := by
  obtain ⟨U, hU⟩ := recDeriv_isUnit hb
  set K : ℝ := ‖((U⁻¹ : (Seq →L[ℝ] Seq)ˣ) : Seq →L[ℝ] Seq)‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hinv : ∀ β : Seq, ‖β‖ ≤ K * ‖recDeriv q ρ b β‖ := fun β => by
    have h1 : ((U⁻¹ : (Seq →L[ℝ] Seq)ˣ) : Seq →L[ℝ] Seq) (recDeriv q ρ b β) = β := by
      rw [← hU]
      have := congrArg (fun T : Seq →L[ℝ] Seq => T β) (Units.inv_mul U)
      exact this
    calc ‖β‖ = ‖((U⁻¹ : (Seq →L[ℝ] Seq)ˣ) : Seq →L[ℝ] Seq) (recDeriv q ρ b β)‖ := by rw [h1]
      _ ≤ ‖((U⁻¹ : (Seq →L[ℝ] Seq)ˣ) : Seq →L[ℝ] Seq)‖ * ‖recDeriv q ρ b β‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by gcongr; rw [hK]; linarith
  have hs : HasStrictFDerivAt (recMap q ρ) (fderiv ℝ (recMap q ρ) (0, b)) (0, b) :=
    ((recMap_contDiff q ρ).contDiffAt (x := (0, b))).hasStrictFDerivAt_fderiv (by simp)
  have h1 := hs.isLittleO.def (c := 1 / (2 * K)) (by positivity)
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0) := tendsto_id
  have h2 : Tendsto (fun ε : ℝ => ((ε, f ε), (ε, g ε))) (𝓝 0) (𝓝 ((0, b), (0, b))) := (hid.prodMk_nhds hf).prodMk_nhds (hid.prodMk_nhds hg)
  refine IsBigO.of_bound (2 * K) ?_
  filter_upwards [h2.eventually h1] with ε hε
  have e1 : ((ε, f ε) : ℝ × Seq) - (ε, g ε) = (0, f ε - g ε) := by simp
  simp only [e1] at hε
  have e2 : fderiv ℝ (recMap q ρ) (0, b) (0, f ε - g ε) = recDeriv q ρ b (f ε - g ε) := by
    rw [recMap_partial, zero_smul, sub_zero]
  have e3 : ‖((0 : ℝ), f ε - g ε)‖ = ‖f ε - g ε‖ := by simp [Prod.norm_def]
  rw [e2, e3] at hε
  set A := recMap q ρ (ε, f ε) - recMap q ρ (ε, g ε)
  set β := f ε - g ε
  have h3 : ‖recDeriv q ρ b β‖ ≤ ‖A‖ + 1 / (2 * K) * ‖β‖ := by
    have : recDeriv q ρ b β = A - (A - recDeriv q ρ b β) := by abel
    calc _ = ‖A - (A - recDeriv q ρ b β)‖ := by rw [← this]
      _ ≤ ‖A‖ + ‖A - recDeriv q ρ b β‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have h4 : ‖β‖ ≤ K * ‖A‖ + ‖β‖ / 2 := by
    refine (hinv β).trans ((mul_le_mul_of_nonneg_left h3 hK0.le).trans (le_of_eq ?_))
    field_simp
  linarith

section
open Polynomial

/-- The logarithm of a function with the Taylor coefficients of the flow. -/
lemma log_expand {T p : ℕ → ℝ} {κ : ℝ} {μ : ℕ} (hT0 : T 0 ≠ 0)
    (hrec : ∀ r < μ, ((r : ℝ) + 1) * T (r + 1) = ∑ x ∈ Finset.antidiagonal r, -κ * T x.1 * p x.2) {y : ℝ → ℝ}
    (hy : (fun ε => y ε - ∑ r ∈ Finset.range (μ + 1), ε ^ r * T r) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1)) :
    (fun ε => Real.log (y ε / T 0) + κ * ∑ r ∈ Finset.range μ, p r / (r + 1) * ε ^ (r + 1)) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by
  let S : ℝ[X] := ∑ r ∈ Finset.range (μ + 1), C (T r) * X ^ r
  let Q : ℝ[X] := ∑ r ∈ Finset.range μ, C (κ * (p r / (r + 1))) * X ^ (r + 1)
  have hSe : ∀ ε, S.eval ε = ∑ r ∈ Finset.range (μ + 1), ε ^ r * T r := fun ε => by
    simp only [S, eval_finsetSum]; exact Finset.sum_congr rfl fun r _ => by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have hQe : ∀ ε, Q.eval ε = κ * ∑ r ∈ Finset.range μ, p r / (r + 1) * ε ^ (r + 1) := fun ε => by
    simp only [Q, eval_finsetSum]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [eval_mul, eval_C, eval_pow, eval_X]; ring
  have hSc : ∀ i < μ + 1, S.coeff i = T i := fun i hi => by
    simp only [S, finsetSum_coeff]
    rw [Finset.sum_eq_single i (fun r _ hr => by rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hr)])
      (fun h => absurd (Finset.mem_range.mpr hi) h), coeff_C_mul_X_pow, ite_eq_left rfl]
  have hQc : ∀ i < μ, (derivative Q).coeff i = κ * p i := fun i hi => by
    rw [coeff_derivative]
    simp only [Q, finsetSum_coeff]
    rw [Finset.sum_eq_single i (fun r _ hr => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)])
      (fun h => absurd (Finset.mem_range.mpr hi) h), coeff_C_mul_X_pow, ite_eq_left rfl]
    have : ((i : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  obtain ⟨Z, hZ⟩ : X ^ μ ∣ derivative S + derivative Q * S := X_pow_dvd_iff.mpr fun i hi => by
    rw [coeff_add, coeff_derivative, hSc (i + 1) (by omega), coeff_mul, mul_comm, hrec i hi, Finset.Nat.sum_antidiagonal_swap.symm,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := Finset.mem_antidiagonal.mp hx
    rw [Prod.fst_swap, Prod.snd_swap, hQc _ (by omega), hSc _ (by omega)]; ring
  have hpc : ∀ P : ℝ[X], Continuous fun x => P.eval x := fun P => Polynomial.continuous P
  have hS0 : S.eval 0 = T 0 := by rw [← coeff_zero_eq_eval_zero, hSc 0 (by omega)]
  have hSt : Tendsto (fun x => S.eval x) (𝓝 0) (𝓝 (T 0)) := by have := (hpc S).tendsto 0; rwa [hS0] at this
  have hy' : (fun ε => y ε - S.eval ε) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by simp only [hSe]; exact hy
  have hyt : Tendsto y (𝓝 0) (𝓝 (T 0)) := by
    have h5 : Tendsto (fun ε : ℝ => ε ^ (μ + 1)) (𝓝 0) (𝓝 0) := by simpa using (continuous_pow (μ + 1)).tendsto (0 : ℝ)
    have := (hy'.trans_tendsto h5).add hSt
    rw [zero_add] at this
    exact this.congr fun ε => by ring
  -- replace `y` by `S`
  have hA : (fun ε => Real.log (y ε / T 0) - Real.log (S.eval ε / T 0)) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by
    have h5 := (Real.hasStrictDerivAt_log (one_ne_zero)).hasStrictFDerivAt.isBigO_sub
    have h6 : Tendsto (fun ε => (y ε / T 0, S.eval ε / T 0)) (𝓝 0) (𝓝 ((1 : ℝ), (1 : ℝ))) := by
      have := (hyt.div_const (T 0)).prodMk_nhds (hSt.div_const (T 0))
      rwa [div_self hT0] at this
    refine (h5.comp_tendsto h6).trans ?_
    have h7 : ((fun p : ℝ × ℝ => p.1 - p.2) ∘ fun ε => (y ε / T 0, S.eval ε / T 0)) = fun ε => (T 0)⁻¹ * (y ε - S.eval ε) := by
      funext ε; simp only [Function.comp]; ring
    rw [h7]
    exact hy'.const_mul_left _
  -- the function `S`
  have hB : (fun ε => Real.log (S.eval ε / T 0) + Q.eval ε) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by
    have hne : ∀ᶠ ε in 𝓝 (0 : ℝ), S.eval ε ≠ 0 := hSt.eventually_ne hT0
    have hbd : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖Z.eval ε / S.eval ε‖ ≤ ‖Z.eval 0 / T 0‖ + 1 := by
      have := (((hpc Z).tendsto 0).div hSt hT0).norm
      exact (this.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hne.and hbd)
    refine IsBigO.of_bound (‖Z.eval 0 / T 0‖ + 1) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
    have hε' : |ε| < δ := by simpa using hε
    have hder : ∀ x ∈ Metric.closedBall (0 : ℝ) |ε|, HasDerivWithinAt (fun ε => Real.log (S.eval ε / T 0) + Q.eval ε)
        (x ^ μ * (Z.eval x / S.eval x)) (Metric.closedBall (0 : ℝ) |ε|) x := by
      intro x hx
      have hx' : |x| ≤ |ε| := by simpa using hx
      have hSx : S.eval x ≠ 0 := (hball (by simpa using lt_of_le_of_lt hx' hε')).1
      have d3 := (((Polynomial.hasDerivAt S x).div_const (T 0)).log (div_ne_zero hSx hT0)).add (Polynomial.hasDerivAt Q x)
      refine (d3.congr_deriv ?_).hasDerivWithinAt
      have key := congrArg (eval x) hZ
      rw [eval_add, eval_mul, eval_mul, eval_pow, eval_X] at key
      rw [mul_div_assoc', eq_div_iff hSx, ← key]
      field_simp
    have hbound : ∀ x ∈ Metric.closedBall (0 : ℝ) |ε|, ‖x ^ μ * (Z.eval x / S.eval x)‖ ≤ (‖Z.eval 0 / T 0‖ + 1) * |ε| ^ μ := by
      intro x hx
      have hx' : |x| ≤ |ε| := by simpa using hx
      rw [norm_mul, norm_pow, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hball (by simpa using lt_of_le_of_lt hx' hε')).2 (pow_le_pow_left₀ (abs_nonneg _) hx' μ) (by positivity) (by positivity)
    have h5 := (convex_closedBall (0 : ℝ) |ε|).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
      (Metric.mem_closedBall_self (abs_nonneg _)) (show ε ∈ Metric.closedBall (0 : ℝ) |ε| by simp)
    have h6 : Real.log (S.eval 0 / T 0) + Q.eval 0 = 0 := by
      rw [hS0, div_self hT0, Real.log_one, hQe, zero_add, Finset.sum_eq_zero fun r _ => by simp, mul_zero]
    rw [h6, sub_zero, sub_zero] at h5
    refine h5.trans (le_of_eq ?_)
    simp only [norm_pow, Real.norm_eq_abs]; ring
  refine (hA.add hB).congr_left fun ε => ?_
  rw [← hQe]; ring

end

/-- **Every order.** If the coefficients `a` give the required shape up to the order `μ`, then along the branch the coefficients of
`W` and the logarithm of its constant term are given by the flow up to `O(ε^{μ+1})`. -/
theorem branch_expansion_gen {q : ℕ} {ρ : ℝ} {b : Seq} (hb : Base q ρ b) (hgeo : ∃ M : ℝ, ∀ t, |b t| ≤ M * (1 / 2) ^ t) {ψ : ℝ → Seq}
    (hψ : ContinuousAt ψ 0) (h0 : ψ 0 = b) (hz : ∀ᶠ ε : ℝ in 𝓝 0, recMap q ρ (ε, ψ ε) = 0) {a : ℕ → ℕ → ℝ} {μ : ℕ}
    (hsh : ∀ v : ℕ → PowerSeries ℝ, v 0 = PowerSeries.mk (wc q b) → Flows q a v → Shapes q μ v) :
    ∃ v : ℕ → PowerSeries ℝ, v 0 = PowerSeries.mk (wc q b) ∧ Flows q a v ∧
      (∀ i, (fun ε => wc q (ψ ε) i - ∑ r ∈ Finset.range (μ + 1), ε ^ r * PowerSeries.coeff i (wr v r)) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1)) ∧
      (fun ε => Real.log (wc q (ψ ε) 0 / wc q b 0) + 2 * ((q : ℝ) + 1) * ∑ r ∈ Finset.range μ, a r 0 / (r + 1) * ε ^ (r + 1))
        =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by
  obtain ⟨β, v, hβ0, hv0, hv, hw, hO⟩ := approx hb hgeo hsh
  set bt : ℝ → Seq := fun ε => ∑ r ∈ Finset.range (μ + 1), ε ^ r • β r with hbt
  have hbtc : Tendsto bt (𝓝 0) (𝓝 b) := by
    have hc : Continuous bt := by
      simp only [hbt]
      exact continuous_finsetSum _ fun r _ => (continuous_pow r).smul continuous_const
    have h1 : bt 0 = b := by
      simp only [hbt]
      rw [Finset.sum_eq_single 0 (fun r _ hr => by rw [zero_pow hr]; exact zero_smul ℝ _) (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
        pow_zero, one_smul, hβ0]
    have := hc.tendsto 0; rwa [h1] at this
  have hψt : Tendsto ψ (𝓝 0) (𝓝 b) := by have := hψ.tendsto; rwa [h0] at this
  have h1 : (fun ε => ψ ε - bt ε) =O[𝓝 0] fun ε : ℝ => ε ^ (μ + 1) := by
    refine (stab hb hψt hbtc).trans ?_
    refine (hO.neg_left).congr' ?_ EventuallyEq.rfl
    filter_upwards [hz] with ε hε
    rw [hε, zero_sub]
  have h2 : ∀ i, (fun ε => wc q (ψ ε) i - ∑ r ∈ Finset.range (μ + 1), ε ^ r * PowerSeries.coeff i (wr v r)) =O[𝓝 0]
      fun ε : ℝ => ε ^ (μ + 1) := fun i => by
    refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun ε => ?_)) h1
    rw [← hw ε i, one_mul]
    unfold wc
    split_ifs
    · exact Seq.le_norm (ψ ε - bt ε) i
    · simp
    · simp
  refine ⟨v, hv0, hv, h2, ?_⟩
  have hT0 : PowerSeries.coeff 0 (v 0) = wc q b 0 := by rw [hv0, PowerSeries.coeff_mk]
  have h3 := h2 0
  simp only [wr_coeff_zero] at h3
  have h5 := log_expand (κ := 2 * ((q : ℝ) + 1)) (T := fun r => PowerSeries.coeff 0 (v r)) (p := fun r => a r 0) (by rw [hT0]; exact hb.ne)
    (fun r _ => hv.zero r) h3
  rwa [hT0] at h5

/-- **The first four coefficients along the branch.** -/
theorem branch_expansion {q : ℕ} {ρ : ℝ} {b : Seq} (hb : Base q ρ b) (hgeo : ∃ M : ℝ, ∀ t, |b t| ≤ M * (1 / 2) ^ t) {ψ : ℝ → Seq}
    (hψ : ContinuousAt ψ 0) (h0 : ψ 0 = b) (hz : ∀ᶠ ε : ℝ in 𝓝 0, recMap q ρ (ε, ψ ε) = 0) :
    (fun ε => Real.log (wc q (ψ ε) 0 / wc q b 0) -
      2 * ((q : ℝ) + 1) * logSeries (wt q (wc q b) 1) (wt q (wc q b) 2) (wt q (wc q b) 3) (wt q (wc q b) 4) ε) =O[𝓝 0] fun ε : ℝ => ε ^ 5 := by
  obtain ⟨_, _, _, _, h⟩ := branch_expansion_gen hb hgeo hψ h0 hz (a := ac q b) (μ := 4) fun v h1 h2 => shape_ac h1 h2
  refine h.congr_left fun ε => ?_
  simp only [ac, Flow.pc, logSeries, Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.branch_expansion_gen
#print axioms DiscreteSmoothing.Limit.branch_expansion
