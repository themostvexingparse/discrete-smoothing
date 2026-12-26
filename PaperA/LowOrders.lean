import PaperA.Extremal3
import DiscreteSmoothing.Ruleset

/-!
# Orders one and two: closed values

* `C_{1,n,1} = 2/(2n+1)` for every `n ≥ 0`, and `E₁(1) = 1`;
* `E₂(2) = 4` and `C_{2,n,2} = 4/(n+1)²` for every `n ≥ 0` (the theorem of Kravitz and Steinerberger, here from
  Theorem 3.2, parts (1) and (2), as remarked after Theorem 3.3).
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- `sin(ξ/2) (1 + 2 ∑_{r=1}^n cos(rξ)) = sin((2n+1)ξ/2)`. -/
lemma dirichlet_identity (n : ℕ) (ξ : ℝ) :
    Real.sin (ξ / 2) * (1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos (r * ξ)) = Real.sin ((2 * n + 1) * (ξ / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : Real.sin (ξ / 2) * (1 + 2 * (∑ r ∈ Finset.Icc 1 n, Real.cos (r * ξ) + Real.cos (((n + 1 : ℕ) : ℝ) * ξ))) =
        Real.sin (ξ / 2) * (1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos (r * ξ)) +
          2 * Real.sin (ξ / 2) * Real.cos (((n + 1 : ℕ) : ℝ) * ξ) := by ring
    rw [h1, ih]
    have e1 : (2 * (n : ℝ) + 1) * (ξ / 2) = ((n + 1 : ℕ) : ℝ) * ξ - ξ / 2 := by push_cast; ring
    have e2 : (2 * ((n + 1 : ℕ) : ℝ) + 1) * (ξ / 2) = ((n + 1 : ℕ) : ℝ) * ξ + ξ / 2 := by push_cast; ring
    rw [e1, e2, Real.sin_sub, Real.sin_add]; ring

/-- The uniform kernel. -/
noncomputable def uniformKernel (n : ℕ) : ℤ → ℝ := fun r => if r.natAbs ≤ n then (2 * n + 1 : ℝ)⁻¹ else 0

lemma uniformKernel_transform (n : ℕ) (ξ : ℝ) :
    fourierTransformR n (uniformKernel n) ξ = (2 * n + 1 : ℝ)⁻¹ * (1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos (r * ξ)) := by
  unfold fourierTransformR
  have h0 : uniformKernel n 0 = (2 * n + 1 : ℝ)⁻¹ := by simp [uniformKernel]
  have h1 : ∀ r ∈ Finset.Icc 1 n, uniformKernel n (r : ℤ) * Real.cos (r * ξ) = (2 * n + 1 : ℝ)⁻¹ * Real.cos (r * ξ) := by
    intro r hr
    have h2 : ((r : ℤ)).natAbs ≤ n := by rw [Int.natAbs_natCast]; exact (Finset.mem_Icc.mp hr).2
    unfold uniformKernel
    rw [ite_eq_left h2]
  rw [h0, Finset.sum_congr rfl h1, ← Finset.mul_sum]; ring

lemma uniformKernel_class1 (n : ℕ) : IsClass1Kernel n (uniformKernel n) := by
  have hs : ∀ r : ℤ, uniformKernel n (-r) = uniformKernel n r := fun r => by simp [uniformKernel]
  refine ⟨fun r hr => by simp [uniformKernel, not_le.mpr hr], hs, ?_⟩
  rw [sum_eq_transform_zero hs, uniformKernel_transform]
  have : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  simp; field_simp; ring

lemma uniformKernel_value (n : ℕ) (ξ : ℝ) :
    2 * Real.sin (ξ / 2) * fourierTransformR n (uniformKernel n) ξ = 2 / (2 * n + 1) * Real.sin ((2 * n + 1) * (ξ / 2)) := by
  rw [uniformKernel_transform, ← dirichlet_identity n ξ]; ring

/-- **`C_{1,n,1} = 2/(2n+1)`** for every `n ≥ 0`. -/
theorem order_one (n : ℕ) : finiteConst 1 n .class1 = 2 / (2 * n + 1) := by
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  apply le_antisymm
  · refine csInf_le (finiteSet_bddBelow 1 n _) ⟨uniformKernel n, uniformKernel_class1 n, fun ξ => ?_⟩
    unfold trigValue
    rw [Real.rpow_one, ← abs_mul, uniformKernel_value, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · refine le_csInf (finiteSet_nonempty zero_le_one n _) ?_
    rintro S ⟨u, hu, hS⟩
    by_contra hlt
    push Not at hlt
    -- the nodes `ξ_i = (2i+1)π/(2n+1)`, where the uniform kernel has its peaks
    let ξ : Fin (n + 1) → ℝ := fun i => (2 * (i : ℕ) + 1) * Real.pi / (2 * n + 1)
    let x : Fin (n + 1) → ℝ := fun i => (1 - Real.cos (ξ i)) / 2
    have hπ := Real.pi_pos
    have hin : ∀ i : Fin (n + 1), ((i : ℕ) : ℝ) ≤ n := fun i => by exact_mod_cast (by have := i.2; omega : (i : ℕ) ≤ n)
    have hξ0 : ∀ i, 0 < ξ i := fun i => by simp only [ξ]; positivity
    have hξ1 : ∀ i, ξ i ≤ Real.pi := fun i => by
      simp only [ξ]; rw [div_le_iff₀ hn]; have := hin i; nlinarith
    have hξm : StrictMono ξ := fun i j hij => by
      simp only [ξ]
      have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      gcongr
    have hxm : StrictMono x := fun i j hij => by
      have := Real.strictAntiOn_cos ⟨(hξ0 i).le, hξ1 i⟩ ⟨(hξ0 j).le, hξ1 j⟩ (hξm hij)
      simp only [x]; linarith
    have hx0 : ∀ i, 0 < x i := fun i => by
      have := Real.strictAntiOn_cos ⟨le_rfl, hπ.le⟩ ⟨(hξ0 i).le, hξ1 i⟩ (hξ0 i)
      rw [Real.cos_zero] at this
      simp only [x]; linarith
    have hval : ∀ v : ℤ → ℝ, ∀ i, (SmoothProof.polyOfKernel n v).eval (x i) = fourierTransformR n v (ξ i) := fun v i =>
      SmoothProof.polyOfKernel_eval_half_sub_cos n v (ξ i)
    have hsinpos : ∀ i, 0 < 2 * Real.sin (ξ i / 2) := fun i => by
      have := Real.sin_pos_of_pos_of_lt_pi (x := ξ i / 2) (by linarith [hξ0 i]) (by linarith [hξ1 i])
      linarith
    have heq := SmoothProof.class1_sharp_bound_and_uniqueness (P := SmoothProof.polyOfKernel n u)
      (Pstar := SmoothProof.polyOfKernel n (uniformKernel n)) (M := 2 / (2 * n + 1)) (x := x)
      (wt := fun i => 2 * Real.sin (ξ i / 2)) (SmoothProof.polyOfKernel_natDegree_le n u)
      (SmoothProof.polyOfKernel_natDegree_le n _) (polyOfKernel_zero hu) (polyOfKernel_zero (uniformKernel_class1 n)) hx0 hxm hsinpos
      (fun i => by
        rw [hval, uniformKernel_value, mul_comm]
        congr 1
        have e : (2 * (n : ℝ) + 1) * (ξ i / 2) = (i : ℕ) * Real.pi + Real.pi / 2 := by simp only [ξ]; field_simp
        rw [e, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi])
      (fun i => by
        have h1 := hS (ξ i)
        unfold trigValue at h1
        rw [Real.rpow_one, ← abs_mul] at h1
        rw [hval]; exact h1.trans hlt.le)
    -- so `u` has the transform of the uniform kernel, whose value at `ξ_0` is `2/(2n+1)`
    have h1 := hS (ξ 0)
    unfold trigValue at h1
    rw [Real.rpow_one, ← abs_mul, ← hval u 0, heq, hval, uniformKernel_value] at h1
    have e : (2 * (n : ℝ) + 1) * (ξ 0 / 2) = Real.pi / 2 := by simp only [ξ]; simp; field_simp
    rw [e, Real.sin_pi_div_two, mul_one, abs_of_pos (by positivity)] at h1
    linarith

/-- **`E₁(1) = 1`** (Theorem 4.3, the case `a = 1`). -/
theorem limit_one : limitConst 1 .class1 = 1 := by
  have h1 := theoremA_limit one_pos .class1
  refine tendsto_nhds_unique h1 ?_
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1 / 2)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1 / 2)
  refine h2.congr fun n => ?_
  rw [order_one, Real.rpow_one]
  field_simp

/-- `E₂(2) = 4`. -/
theorem limit_two_class2 : limitConst 2 .class2 = 4 := by
  rw [theoremB_limit two_pos, show (2 : ℝ) / 2 = 1 by norm_num, limit_one]
  norm_num

/-- **`C_{2,n,2} = 4/(n+1)²` for every `n ≥ 0`** (Kravitz and Steinerberger), from parts (1) and (2) of Theorem 3.2. -/
theorem order_two_class2 (n : ℕ) : finiteConst 2 n .class2 = 4 / ((n : ℝ) + 1) ^ 2 := by
  have h1 := theoremA_part2 (le_refl (2 : ℝ)) n
  have h2 := theoremA_part1 two_pos n .class2
  rw [limit_two_class2, Real.rpow_two] at h1
  rw [limit_two_class2, show (2 : ℝ) / 2 = 1 by norm_num, Nat.ceil_one, Nat.cast_one, Real.rpow_two] at h2
  refine le_antisymm h1 ?_
  rw [div_le_iff₀ (by positivity), mul_comm]; exact h2

/-- The same in the terms of the smoothing problem on `ℓ²(ℤ)`. -/
theorem order_one_two_smoothing (n : ℕ) :
    sInf {r : ℝ | ∃ u : ℤ → ℝ, IsClass1Kernel n u ∧ r = smoothingRatio 1 n u} = 2 / (2 * n + 1) ∧
    sInf {r : ℝ | ∃ u : ℤ → ℝ, IsClass2Kernel n u ∧ r = smoothingRatio 2 n u} = 4 / ((n : ℝ) + 1) ^ 2 := by
  constructor
  · rw [← order_one n]
    have := finiteConst_eq_smoothing 1 le_rfl n .class1
    rw [Nat.cast_one] at this; exact this.symm
  · rw [← order_two_class2 n]
    have := finiteConst_eq_smoothing 2 (by norm_num) n .class2
    rw [Nat.cast_ofNat] at this; exact this.symm

/-- **`C_{8,1,2} = 65536/3125`** (Section 8.2). -/
theorem order_eight_width_one : ∀ u : ℤ → ℝ, IsClass2Kernel 1 u →
    (65536 / 3125 : ℝ) ≤ smoothingRatio 8 1 u ∧ (smoothingRatio 8 1 u = 65536 / 3125 ↔ u = kernelFromPoly 1 (1 - X)) := by
  have h : (2 : ℝ) ^ 8 * Real.sqrt (((8 : ℕ) / ((8 + 2 : ℕ) : ℝ)) ^ 8 * ((2 : ℝ) / ((8 + 2 : ℕ) : ℝ)) ^ 2) = 65536 / 3125 := by
    have : (((8 : ℕ) : ℝ) / ((8 + 2 : ℕ) : ℝ)) ^ 8 * ((2 : ℝ) / ((8 + 2 : ℕ) : ℝ)) ^ 2 = (256 / 3125) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]; norm_num
  intro u hu
  have := (without_unknown 8 (by norm_num)).2 u hu
  rwa [h] at this

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.order_one
#print axioms DiscreteSmoothing.Limit.limit_one
#print axioms DiscreteSmoothing.Limit.order_two_class2
#print axioms DiscreteSmoothing.Limit.order_one_two_smoothing
#print axioms DiscreteSmoothing.Limit.order_eight_width_one
