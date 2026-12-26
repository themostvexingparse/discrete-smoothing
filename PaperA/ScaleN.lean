import PaperA.Extremal5

/-!
# The convergence in Theorem 4.1 at the scale `n`

`extremal_class1` has `P_n(sin²(z/2(n+1))) → g(z)`. The paper writes `P_n(sin²(z/2n))`; both hold.
-/

open Complex Filter Topology Polynomial

namespace DiscreteSmoothing.Limit

/-- **Theorem 4.1, the convergence with the scale `n` of the paper.** -/
theorem extremal_convergence {a : ℝ} (ha : 0 < a) {g : ℂ → ℂ} (hg : IsExtremal a .class1 g) {P : ℕ → ℝ[X]}
    (hP : ∀ n, IsPolyMin (a / 2) n (P n)) :
    TendstoLocallyUniformly (fun (n : ℕ) (z : ℂ) => evalC (P n) (Complex.sin (z / (2 * n)) ^ 2)) g atTop := by
  obtain ⟨g₀, _, huniq, hconv⟩ := extremal_class1 ha
  obtain rfl : g = g₀ := huniq g hg
  have hlim := hconv P hP
  have hgc := hg.1.type.diff.continuous
  refine tlu_of_joint hgc fun z₀ => ?_
  -- `P_n(sin²(z/2n))` is the function of scale `n + 1` at the point `z (n+1)/n`
  have h1 : Tendsto (fun n : ℕ => (((((n : ℝ) + 1) / n : ℝ)) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto 1).comp ?_
    have h2 := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
    rw [inv_one] at h2
    exact h2.congr fun n => inv_div _ _
  have h2 : Tendsto (fun p : ℕ × ℂ => (((((p.1 : ℝ) + 1) / p.1 : ℝ)) : ℂ) * p.2) (atTop ×ˢ 𝓝 z₀) (𝓝 z₀) := by
    have h3 := (h1.comp tendsto_fst).mul (tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 z₀))
    rw [Complex.ofReal_one, one_mul] at h3
    exact h3
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs, h3⟩ := (Metric.tendstoLocallyUniformly_iff.mp hlim) (ε / 2) (half_pos hε) z₀
  have h4 := (Metric.tendsto_nhds.mp (hgc.tendsto z₀)) (ε / 2) (half_pos hε)
  have h5 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, ∀ y ∈ s, dist (g y) (gfun (P p.1) ((p.1 : ℝ) + 1) y) < ε / 2 :=
    tendsto_fst.eventually h3
  have h6 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, 1 ≤ p.1 := tendsto_fst.eventually (eventually_ge_atTop 1)
  filter_upwards [h5, h2.eventually hs, h2.eventually h4, h6] with p hp1 hp2 hp3 hp4
  set y : ℂ := (((((p.1 : ℝ) + 1) / p.1 : ℝ)) : ℂ) * p.2 with hy
  have h7 : evalC (P p.1) (Complex.sin (p.2 / (2 * p.1)) ^ 2) = gfun (P p.1) ((p.1 : ℝ) + 1) y := by
    unfold gfun
    congr 3
    have h8 : (p.1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : p.1 ≠ 0)
    have h9 : (p.1 : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero p.1)
    rw [hy]; push_cast; field_simp
  rw [h7]
  calc dist (gfun (P p.1) ((p.1 : ℝ) + 1) y) (g z₀) ≤ dist (gfun (P p.1) ((p.1 : ℝ) + 1) y) (g y) + dist (g y) (g z₀) :=
        dist_triangle _ _ _
    _ < ε := by have := hp1 y hp2; rw [dist_comm] at this; linarith

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.extremal_convergence
