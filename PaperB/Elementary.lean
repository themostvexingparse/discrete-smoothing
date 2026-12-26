import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Paper B, Lemma 2.5 (Elementary facts), parts (1) and (2)

* `elementary_one` (Lemma 2.5(1)): if `α` has degree `q` over a field `K`, a polynomial over `K` of degree less than
  `q` that vanishes at `α` is zero.
* `elementary_two` (Lemma 2.5(2)): if `f ∈ ℤ[X]` is nonzero with leading coefficient `d` and no complex root of `f`
  is a fourth root of unity, then `|d|⁴ ∏_α |α⁴ - 1| ≥ 1`, the product over the complex roots of `f` counted with
  multiplicity (for `f` without repeated roots, over its root set). The paper's hypothesis that `f` is primitive is
  not needed. The proof does not use resultants: `d⁴ ∏_α (α⁴ - 1) = f(1) f(-1) f(i) f(-i)`, and each factor is a
  nonzero Gaussian integer, of absolute value at least `1`.

Not in Lean: Lemma 2.5(3) (an estimate from analytic number theory).
-/

open Polynomial

namespace PaperB

/-- **Lemma 2.5(1).** -/
theorem elementary_one {K L : Type*} [Field K] [Field L] [Algebra K L] {α : L} {p : K[X]}
    (hp : p.natDegree < (minpoly K α).natDegree) (h : aeval α p = 0) : p = 0 := by
  by_contra hp0
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K α hp0 h)
  omega

/-- A nonzero Gaussian integer has absolute value at least `1`. -/
lemma one_le_norm_gaussian {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  have h1 : (1 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast GaussianInt.norm_pos.mpr hz
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (z : ℂ)]

lemma eval_gaussian (f : ℤ[X]) (w : GaussianInt) :
    (f.map (Int.castRingHom ℂ)).eval (w : ℂ) = (((f.map (Int.castRingHom GaussianInt)).eval w : GaussianInt) : ℂ) := by
  have hmap : f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom GaussianInt)).map GaussianInt.toComplex := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [hmap, eval_map, eval₂_hom]

/-- **Lemma 2.5(2).** -/
theorem elementary_two (f : ℤ[X]) (hf : f ≠ 0)
    (hroot : ∀ α ∈ (f.map (Int.castRingHom ℂ)).roots, α ^ 4 ≠ 1) :
    1 ≤ ‖(f.leadingCoeff : ℂ)‖ ^ 4 * ((f.map (Int.castRingHom ℂ)).roots.map (fun α => ‖α ^ 4 - 1‖)).prod := by
  set g := f.map (Int.castRingHom ℂ) with hg
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hf
  have hlc : g.leadingCoeff = (f.leadingCoeff : ℂ) := by
    rw [hg, leadingCoeff_map_of_injective hinj]
    rfl
  set d : ℂ := (f.leadingCoeff : ℂ)
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have heval : ∀ ω : ℂ, g.eval ω = d * (g.roots.map (fun α => ω - α)).prod := by
    intro ω
    conv_lhs => rw [← hsplit]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, hlc]
    congr 2
    apply Multiset.map_congr rfl
    intro α _
    simp
  -- the identity `d⁴ ∏ (α⁴ - 1) = g(1) g(-1) g(i) g(-i)`
  have hfac : ∀ α : ℂ, α ^ 4 - 1 = (1 - α) * (-1 - α) * (Complex.I - α) * (-Complex.I - α) := by
    intro α
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (α ^ 2 - 1) * hI
  have hid : d ^ 4 * (g.roots.map (fun α => α ^ 4 - 1)).prod =
      g.eval 1 * g.eval (-1) * g.eval Complex.I * g.eval (-Complex.I) := by
    rw [heval, heval, heval, heval]
    have : (g.roots.map (fun α => α ^ 4 - 1)) =
        (g.roots.map (fun α => (1 - α) * (-1 - α) * (Complex.I - α) * (-Complex.I - α))) := by
      congr 1
      funext α
      exact hfac α
    rw [this, Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.prod_map_mul]
    ring
  -- each of the four values is a nonzero Gaussian integer
  have hne : ∀ w : GaussianInt, (w : ℂ) ^ 4 = 1 → 1 ≤ ‖g.eval (w : ℂ)‖ := by
    intro w hw
    rw [hg, eval_gaussian]
    apply one_le_norm_gaussian
    intro h0
    have : g.eval (w : ℂ) = 0 := by rw [hg, eval_gaussian, h0, GaussianInt.toComplex_zero]
    exact hroot _ ((mem_roots hg0).mpr this) hw
  have h1 : ((1 : GaussianInt) : ℂ) = 1 := GaussianInt.toComplex_one
  have hm1 : ((-1 : GaussianInt) : ℂ) = -1 := by rw [GaussianInt.toComplex_neg, h1]
  have hi : ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I := by rw [GaussianInt.toComplex_def']; simp
  have hmi : ((⟨0, -1⟩ : GaussianInt) : ℂ) = -Complex.I := by rw [GaussianInt.toComplex_def']; simp
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have e1 := hne 1 (by rw [h1]; norm_num)
  have e2 := hne (-1) (by rw [hm1]; norm_num)
  have e3 := hne ⟨0, 1⟩ (by rw [hi]; exact hI4)
  have e4 := hne ⟨0, -1⟩ (by rw [hmi, neg_pow, hI4]; norm_num)
  rw [h1] at e1
  rw [hm1] at e2
  rw [hi] at e3
  rw [hmi] at e4
  have hnorm : ‖d‖ ^ 4 * (g.roots.map (fun α => ‖α ^ 4 - 1‖)).prod =
      ‖g.eval 1‖ * ‖g.eval (-1)‖ * ‖g.eval Complex.I‖ * ‖g.eval (-Complex.I)‖ := by
    have hm : (g.roots.map (fun α => ‖α ^ 4 - 1‖)).prod = ‖(g.roots.map (fun α => α ^ 4 - 1)).prod‖ := by
      rw [show ‖(g.roots.map (fun α => α ^ 4 - 1)).prod‖ = normHom (g.roots.map (fun α => α ^ 4 - 1)).prod from rfl,
        map_multiset_prod, Multiset.map_map]
      rfl
    rw [hm, ← norm_pow, ← norm_mul, hid, norm_mul, norm_mul, norm_mul]
  rw [hnorm]
  have := mul_le_mul (mul_le_mul (mul_le_mul e1 e2 zero_le_one (by linarith)) e3 zero_le_one (by positivity))
    e4 zero_le_one (by positivity)
  simpa using this

end PaperB

#print axioms PaperB.elementary_one
#print axioms PaperB.elementary_two
