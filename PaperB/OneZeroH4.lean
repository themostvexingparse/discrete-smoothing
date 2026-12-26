import PaperB.Dumas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Paper B, Theorem 5.1(2) for `h = 4`: the irreducibility

For odd `k ≥ 3` the polynomial `f(z) = (4 z^{k+4} - (k+4) z^4 + k)/(z - 1)^2` is irreducible over `ℚ`. The `2`-adic Newton polygon has an edge
of horizontal length `k` and height `2` (`PaperB.Dumas`), so a second factor has degree at most `2` and is, up to the sign, monic; the bounds
for the complex roots exclude it.
-/

open Polynomial Finset

namespace PaperB

/-- `(4 z^{k+4} - (k+4) z^4 + k)/(z - 1)^2`. -/
noncomputable def f4 (k : ℕ) : ℤ[X] :=
  ∑ i ∈ range (k + 3), C (if i < 4 then ((i : ℤ) + 1) * k else 4 * ((k : ℤ) + 3 - i)) * X ^ i

lemma f4_coeff (k i : ℕ) : (f4 k).coeff i = if i < k + 3 then (if i < 4 then ((i : ℤ) + 1) * k else 4 * ((k : ℤ) + 3 - i)) else 0 := by
  unfold f4
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h h1
  · rw [sum_eq_single i (fun j _ hj => ite_eq_right (Ne.symm hj)) (fun h' => absurd (mem_range.mpr h) h'), ite_eq_left rfl, ite_eq_left h1]
  · rw [sum_eq_single i (fun j _ hj => ite_eq_right (Ne.symm hj)) (fun h' => absurd (mem_range.mpr h) h'), ite_eq_left rfl, ite_eq_right h1]
  · exact sum_eq_zero fun j hj => ite_eq_right (by have := mem_range.mp hj; omega)

lemma f4_natDegree {k : ℕ} (hk : 3 ≤ k) : (f4 k).natDegree = k + 2 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · rw [f4_coeff, ite_eq_right (by omega)]
  · rw [f4_coeff, ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; omega

lemma f4_identity {k : ℕ} (hk : 3 ≤ k) : (X - 1) ^ 2 * f4 k = C 4 * X ^ (k + 4) - C ((k : ℤ) + 4) * X ^ 4 + C (k : ℤ) := by
  have e : (X - 1) ^ 2 * f4 k = X * (X * f4 k) - C 2 * (X * f4 k) + f4 k := by
    have : (C 2 : ℤ[X]) = 2 := rfl
    rw [this]; ring
  rw [e]
  ext n
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
  have c4 : ∀ i, 4 ≤ i → i < k + 3 → (f4 k).coeff i = 4 * ((k : ℤ) + 3 - i) := fun i h1 h2 => by
    rw [f4_coeff, ite_eq_left h2, ite_eq_right (by omega)]
  have cz : ∀ i, k + 3 ≤ i → (f4 k).coeff i = 0 := fun i h1 => by rw [f4_coeff, ite_eq_right (by omega)]
  have cl : ∀ i, i < 4 → (f4 k).coeff i = ((i : ℤ) + 1) * k := fun i h1 => by rw [f4_coeff, ite_eq_left (by omega), ite_eq_left h1]
  rcases n with _ | _ | n
  · simp [cl 0 (by omega)]
  · simp [cl 0 (by omega), cl 1 (by omega), coeff_X_mul]
  · rw [coeff_X_mul, coeff_X_mul, coeff_X_mul, ite_eq_right (by omega : ¬ n + 1 + 1 = 0)]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ (4 ≤ n ∧ n ≤ k) ∨ n = k + 1 ∨ n = k + 2 ∨ k + 3 ≤ n) with
      h | h | h | h | h | h | h | h
    · subst h
      rw [cl 0 (by omega), cl _ (by omega), cl _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast; ring
    · subst h
      rw [cl 1 (by omega), cl _ (by omega), cl _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast; ring
    · subst h
      rw [cl 2 (by omega), cl _ (by omega), c4 _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; ring
    · subst h
      rw [cl 3 (by omega), c4 _ (by omega) (by omega), c4 _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      push_cast; ring
    · rw [c4 _ h.1 (by omega), c4 _ (by omega) (by omega), c4 _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      push_cast; ring
    · subst h
      rw [c4 _ (by omega) (by omega), c4 _ (by omega) (by omega), cz _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      push_cast; ring
    · subst h
      rw [c4 _ (by omega) (by omega), cz _ (by omega), cz _ (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      push_cast; ring
    · rw [cz _ h, cz _ (by omega), cz _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring

/-- The equation for the roots in a field. -/
lemma f4_root {K : Type*} [Field K] {k : ℕ} (hk : 3 ≤ k) {z : K} (hz : aeval z (f4 k) = 0) : 4 * z ^ (k + 4) = (k + 4) * z ^ 4 - k := by
  have h := congrArg (aeval z) (f4_identity hk)
  rw [map_mul, hz, mul_zero] at h
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_natCast] at h
  linear_combination -h

/-- `f` is positive for positive real arguments. -/
lemma f4_pos {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) : 0 < aeval r (f4 k) := by
  unfold f4
  rw [map_sum]
  refine sum_pos (fun i hi => ?_) ⟨0, mem_range.mpr (by omega)⟩
  rw [map_mul, map_pow, aeval_X, aeval_C]
  refine mul_pos ?_ (pow_pos hr i)
  have hi' := mem_range.mp hi
  have : 0 < (if i < 4 then ((i : ℤ) + 1) * k else 4 * ((k : ℤ) + 3 - i)) := by
    split_ifs
    · have : (0 : ℤ) < k := by omega
      positivity
    · omega
  simpa using (Int.cast_pos (R := ℝ)).mpr this

lemma pow_bound {k : ℕ} (hk : 3 ≤ k) : 1 + (k : ℝ) / 2 < (7 / 5) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ]; push_cast; nlinarith

section
variable {k : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : aeval z (f4 k) = 0)
include hk hz

lemma root_ne_one : z ≠ 1 := by
  rintro rfl
  have h := f4_pos hk one_pos
  have h1 : aeval (1 : ℂ) (f4 k) = ((aeval (1 : ℝ) (f4 k) : ℝ) : ℂ) := by
    have := aeval_algebraMap_apply ℂ (1 : ℝ) (f4 k)
    simpa using this
  rw [h1] at hz
  exact h.ne' (by exact_mod_cast hz)

lemma root_lt : ‖z‖ < 7 / 5 := by
  by_contra hcon
  push Not at hcon
  have h := congrArg norm (f4_root hk hz)
  have h1 : ‖((k : ℂ) + 4) * z ^ 4 - k‖ ≤ (k + 4) * ‖z‖ ^ 4 + k := by
    refine (norm_sub_le _ _).trans ?_
    have : ‖(k : ℂ) + 4‖ = k + 4 := by
      have : (k : ℂ) + 4 = ((k + 4 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    rw [norm_mul, norm_pow, this, Complex.norm_natCast]
  rw [← h, norm_mul, norm_pow, pow_add] at h1
  have h2 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h2] at h1
  have h3 : (7 / 5 : ℝ) ^ k ≤ ‖z‖ ^ k := pow_le_pow_left₀ (by norm_num) hcon k
  have h4 : (1 : ℝ) ≤ ‖z‖ ^ 4 := one_le_pow₀ (by linarith)
  have h5 := pow_bound hk
  have h6 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h7 : 4 * (1 + (k : ℝ) / 2) * ‖z‖ ^ 4 < 4 * (‖z‖ ^ k * ‖z‖ ^ 4) := by
    have := mul_lt_mul_of_pos_right (h5.trans_le h3) (by linarith : (0 : ℝ) < ‖z‖ ^ 4); linarith
  nlinarith

lemma root_norm_ne (hodd : Odd k) : ‖z‖ ≠ 1 := by
  intro h1
  have h := f4_root hk hz
  set t := z ^ 4 with ht
  have ht1 : Complex.normSq t = 1 := by rw [Complex.normSq_eq_norm_sq, ht, norm_pow, h1]; norm_num
  have h2 : Complex.normSq (((k : ℂ) + 4) * t - k) = 16 := by
    rw [← h, Complex.normSq_eq_norm_sq, norm_mul, norm_pow, h1]; norm_num
  have hre : t.re = 1 := by
    rw [Complex.normSq_apply] at h2 ht1
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.re_ofNat, Complex.add_im, Complex.natCast_im,
      Complex.im_ofNat, Complex.sub_im, Complex.mul_im] at h2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h3 : 2 * (k : ℝ) * (k + 4) * (1 - t.re) = 0 := by linear_combination h2 - ((k : ℝ) + 4) ^ 2 * ht1
    have h4 := (mul_eq_zero.mp h3).resolve_left (by positivity)
    linarith
  have him : t.im = 0 := by
    rw [Complex.normSq_apply, hre] at ht1
    have : t.im * t.im = 0 := by linarith
    exact mul_self_eq_zero.mp this
  have ht' : z ^ 4 = 1 := by rw [← ht]; exact Complex.ext hre him
  have h' := f4_root hk hz
  rw [pow_add, ht', mul_one, mul_one] at h'
  have h5 : z ^ k = 1 := by linear_combination (1 / 4 : ℂ) * h'
  obtain ⟨j, hj⟩ := hodd
  have h6 : z ^ 2 = 1 := by
    rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
    · have : k = 4 * i + 1 := by omega
      rw [this, pow_add, pow_mul, ht', one_pow, one_mul, pow_one] at h5; rw [h5]; ring
    · have : k = 4 * i + 3 := by omega
      rw [this, pow_add, pow_mul, ht', one_pow, one_mul] at h5
      have : z = 1 := by linear_combination ht' - z * h5
      rw [this]; ring
  have h7 : z = 1 := by
    rw [hj, pow_add, pow_mul, h6, one_pow, one_mul, pow_one] at h5; exact h5
  exact root_ne_one hk hz h7

end

/-- There is at most one real root. -/
lemma real_unique {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) {r s : ℝ} (hr : aeval r (f4 k) = 0) (hs : aeval s (f4 k) = 0) : r = s := by
  have hneg : ∀ {u : ℝ}, aeval u (f4 k) = 0 → u ≤ 0 := fun {u} hu => by
    by_contra h; push Not at h; exact (f4_pos hk h).ne' hu
  have key : ∀ {u v : ℝ}, aeval u (f4 k) = 0 → aeval v (f4 k) = 0 → ¬ u < v := fun {u v} hu hv huv => by
    have h1 : u ^ (k + 4) < v ^ (k + 4) := (Odd.strictMono_pow (by rcases hodd with ⟨j, rfl⟩; exact ⟨j + 2, by ring⟩)) huv
    have h2 : v ^ 4 ≤ u ^ 4 := by
      have h3 := pow_le_pow_left₀ (neg_nonneg.mpr (hneg hv)) (neg_le_neg huv.le) 4
      have e1 : (-v) ^ 4 = v ^ 4 := by ring
      have e2 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [e1, e2] at h3
    have h4 := f4_root hk hu
    have h5 := f4_root hk hv
    have : (0 : ℝ) ≤ (k : ℝ) + 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 this]
  exact le_antisymm (not_lt.mp (key hs hr)) (not_lt.mp (key hr hs))

lemma aeval_real (P : ℤ[X]) (r : ℝ) : aeval (r : ℂ) P = ((aeval r P : ℝ) : ℂ) := by
  have := aeval_algebraMap_apply ℂ r P
  simpa using this

/-- No quadratic factor `z² + u z + w` with odd `w`. -/
lemma no_quadratic {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) {u w : ℤ} (hw : Odd w) (h : ∀ z : ℂ, z ^ 2 + u * z + w = 0 → aeval z (f4 k) = 0) : False := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 + u * z + w = 0 := by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (((u : ℂ)) ^ 2 - 4 * w) two_pos
    exact ⟨(-u + d) / 2, by linear_combination (1 / 4 : ℂ) * hd⟩
  have hz' : (-u - z) ^ 2 + u * (-u - z) + w = 0 := by linear_combination hz
  have hprod : z * (-u - z) = w := by linear_combination -hz
  have r1 := h z hz
  have r2 := h _ hz'
  -- `|w| = 1`
  have hw1 : ‖(w : ℂ)‖ < 2 := by
    rw [← hprod, norm_mul]
    have h1 := root_lt hk r1
    have h2 := root_lt hk r2
    nlinarith [norm_nonneg z, norm_nonneg (-(u : ℂ) - z)]
  have hw2 : |w| = 1 := by
    rw [Complex.norm_intCast] at hw1
    have h1 : |w| < 2 := by exact_mod_cast hw1
    have h2 : w ≠ 0 := by rintro rfl; exact absurd hw (by decide)
    have := abs_pos.mpr h2
    omega
  have hn : ‖z‖ * ‖-(u : ℂ) - z‖ = 1 := by
    rw [← norm_mul, hprod, Complex.norm_intCast]; exact_mod_cast hw2
  by_cases him : z.im = 0
  · -- two real roots
    have e1 : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have e2 : -(u : ℂ) - z = ((-(u : ℝ) - z.re : ℝ) : ℂ) := by rw [e1]; push_cast; simp
    have h1 : aeval z.re (f4 k) = 0 := by rw [e1, aeval_real] at r1; exact_mod_cast r1
    have h2 : aeval (-(u : ℝ) - z.re) (f4 k) = 0 := by rw [e2, aeval_real] at r2; exact_mod_cast r2
    have h3 := real_unique hk hodd h1 h2
    rw [e2, ← h3, ← e1] at hn
    have : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    exact root_norm_ne hk r1 hodd this
  · -- two conjugate roots
    have hc : (starRingEnd ℂ z) ^ 2 + u * starRingEnd ℂ z + w = 0 := by
      have := congrArg (starRingEnd ℂ) hz
      simpa using this
    have hne : starRingEnd ℂ z - z ≠ 0 := fun h0 => him (Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h0))
    have h1 : starRingEnd ℂ z = -u - z := by
      have h2 : (starRingEnd ℂ z - z) * (starRingEnd ℂ z + z + u) = 0 := by linear_combination hc - hz
      have := (mul_eq_zero.mp h2).resolve_left hne
      linear_combination this
    rw [← h1, Complex.norm_conj] at hn
    have : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    exact root_norm_ne hk r1 hodd this

/-- The factor that does not contain the edge is a unit. -/
lemma small_factor {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) {g h : ℤ[X]} (hgh : f4 k = g * h) {a a' b' : ℕ}
    (ha : g.coeff a ≠ 0) (hb' : h.coeff b' ≠ 0) (hsum : a + a' ≤ 2) (hedge : (k : ℤ) ≤ (b' : ℤ) - a')
    (hv : padicValInt 2 ((g * h).coeff (a + a')) = padicValInt 2 (g.coeff a) + padicValInt 2 (h.coeff a'))
    (hom : Dumas.om 2 k 2 (g * h) (a + a') = Dumas.om 2 k 2 (g * h) 2) : IsUnit g := by
  have hf0 : f4 k ≠ 0 := fun h0 => by have := f4_natDegree hk; rw [h0, natDegree_zero] at this; omega
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hf0 hgh
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hf0 hgh
  have hdeg : g.natDegree + h.natDegree = k + 2 := by rw [← natDegree_mul hg0 hh0, ← hgh, f4_natDegree hk]
  have h1 : a ≤ g.natDegree := le_natDegree_of_ne_zero ha
  have h2 : b' ≤ h.natDegree := le_natDegree_of_ne_zero hb'
  have hval : ∀ i ≤ 2, padicValInt 2 ((f4 k).coeff 2) = 0 := fun _ _ => by
    rw [f4_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]
    refine padicValInt.eq_zero_of_not_dvd fun hd => ?_
    obtain ⟨j, rfl⟩ := hodd
    push_cast at hd; omega
  have hv2 := hval 0 (by omega)
  have ha2 : a + a' = 2 := by
    unfold Dumas.om at hom
    rw [← hgh, hv2] at hom
    have hk0 : (0 : ℤ) ≤ (k : ℤ) * (padicValInt 2 ((f4 k).coeff (a + a')) : ℤ) := by positivity
    push_cast at hom; omega
  have hga : a = g.natDegree := by omega
  rw [ha2, ← hgh, hv2] at hv
  have hvg : padicValInt 2 g.leadingCoeff = 0 := by unfold leadingCoeff; rw [← hga]; omega
  have hlead : g.leadingCoeff * h.leadingCoeff = 4 := by
    rw [← leadingCoeff_mul, ← hgh, leadingCoeff, f4_natDegree hk, f4_coeff, ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; ring
  have hlodd : ¬ (2 : ℤ) ∣ g.leadingCoeff := fun hd => by
    have h3 := ((padicValInt_dvd_iff (p := 2) 1 g.leadingCoeff).mp (by simpa using hd)).resolve_left (leadingCoeff_ne_zero.mpr hg0)
    omega
  have hl1 : g.leadingCoeff = 1 ∨ g.leadingCoeff = -1 := by
    have h3 : g.leadingCoeff ∣ 4 := ⟨_, hlead.symm⟩
    have h4 : IsCoprime g.leadingCoeff ((2 : ℤ) ^ 2) := by
      refine IsCoprime.pow_right ?_
      exact ((Int.prime_two.coprime_iff_not_dvd).mpr hlodd).symm
    exact Int.isUnit_iff.mp (h4.isUnit_of_dvd' dvd_rfl (by norm_num; exact h3))
  have hc0 : Odd (g.coeff 0) := by
    have h3 : g.coeff 0 * h.coeff 0 = k := by rw [← mul_coeff_zero, ← hgh, f4_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]; push_cast; ring
    have h4 : Odd (g.coeff 0 * h.coeff 0) := by rw [h3]; exact_mod_cast hodd
    exact (Int.odd_mul.mp h4).1
  have hroot : ∀ z : ℂ, aeval z g = 0 → aeval z (f4 k) = 0 := fun z hz => by rw [hgh, map_mul, hz, zero_mul]
  have hd2 : g.natDegree ≤ 2 := by omega
  have heval : ∀ z : ℂ, aeval z g = g.coeff 0 + g.coeff 1 * z + g.coeff 2 * z ^ 2 := fun z => by
    rw [aeval_eq_sum_range' (n := 3) (by omega)]
    simp [sum_range_succ]
  have hcl : g.coeff g.natDegree = 1 ∨ g.coeff g.natDegree = -1 := hl1
  rcases (by omega : g.natDegree = 0 ∨ g.natDegree = 1 ∨ g.natDegree = 2) with h3 | h3 | h3
  · rw [eq_C_of_natDegree_eq_zero h3, isUnit_C, Int.isUnit_iff]; rw [h3] at hcl; exact hcl
  · -- a linear factor: consider its square
    exfalso
    rw [h3] at hcl
    have h4 : g.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hsg : g.coeff 1 * g.coeff 1 = 1 := by rcases hcl with h | h <;> rw [h] <;> norm_num
    refine no_quadratic hk hodd (u := 2 * (g.coeff 1 * g.coeff 0)) (w := g.coeff 0 * g.coeff 0) (hc0.mul hc0) fun z hz => hroot z ?_
    rw [heval, h4]
    have hsg' : ((g.coeff 1 : ℂ)) * g.coeff 1 = 1 := by exact_mod_cast hsg
    have h5 : ((g.coeff 0 : ℂ) + g.coeff 1 * z) ^ 2 = 0 := by push_cast at hz; linear_combination hz + z ^ 2 * hsg'
    have h6 := pow_eq_zero_iff two_ne_zero |>.mp h5
    push_cast; linear_combination h6
  · exfalso
    rw [h3] at hcl
    have hsg : g.coeff 2 * g.coeff 2 = 1 := by rcases hcl with h | h <;> rw [h] <;> norm_num
    have hsg' : ((g.coeff 2 : ℂ)) * g.coeff 2 = 1 := by exact_mod_cast hsg
    have hodd2 : Odd (g.coeff 2 * g.coeff 0) := by
      refine Odd.mul ?_ hc0
      rcases hcl with h | h <;> rw [h] <;> decide
    refine no_quadratic hk hodd (u := g.coeff 2 * g.coeff 1) (w := g.coeff 2 * g.coeff 0) hodd2 fun z hz => hroot z ?_
    rw [heval]
    push_cast at hz
    linear_combination (g.coeff 2 : ℂ) * hz - (g.coeff 0 + g.coeff 1 * z) * hsg'

/-- **Irreducibility over `ℤ` for odd `k ≥ 3`.** -/
theorem f4_irreducible_int {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) : Irreducible (f4 k) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf0 : f4 k ≠ 0 := fun h0 => by have := f4_natDegree hk; rw [h0, natDegree_zero] at this; omega
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    rw [f4_natDegree hk] at this; omega
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hf0 hgh
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hf0 hgh
  have hkodd : ¬ (2 : ℤ) ∣ k := fun hd => by obtain ⟨j, rfl⟩ := hodd; push_cast at hd; omega
  have hcop : IsCoprime (k : ℤ) 2 := ((Int.prime_two.coprime_iff_not_dvd).mpr hkodd).symm
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  have c2 : (f4 k).coeff 2 = 3 * k := by rw [f4_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]; push_cast; ring
  have ct : (f4 k).coeff (k + 2) = 4 := by rw [f4_coeff, ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; ring
  have v2 : padicValInt 2 ((f4 k).coeff 2) = 0 := padicValInt.eq_zero_of_not_dvd fun hd => by rw [c2] at hd; push_cast at hd; omega
  have vt : padicValInt 2 ((f4 k).coeff (k + 2)) = 2 := by
    rw [ct]
    have : (4 : ℤ) = ((2 ^ 2 : ℕ) : ℤ) := by norm_num
    rw [this, padicValInt.of_nat, padicValNat.prime_pow]
  have o2 : Dumas.om 2 k 2 (f4 k) 2 = -4 := by unfold Dumas.om; rw [v2]; push_cast; ring
  have ot : Dumas.om 2 k 2 (f4 k) (k + 2) = -4 := by unfold Dumas.om; rw [vt]; push_cast; ring
  have hmin : ∀ j, (f4 k).coeff j ≠ 0 → Dumas.om 2 k 2 (f4 k) 2 ≤ Dumas.om 2 k 2 (f4 k) j := fun j hj => by
    rw [o2]; unfold Dumas.om
    by_cases hj2 : j ≤ 2
    · have : (0 : ℤ) ≤ (k : ℤ) * (padicValInt 2 ((f4 k).coeff j) : ℤ) := by positivity
      push_cast; omega
    · have hjk : j < k + 3 := by by_contra h; exact hj (by rw [f4_coeff, ite_eq_right h])
      have hd : ((2 : ℕ) : ℤ) ^ 2 ∣ (f4 k).coeff j := by
        rw [f4_coeff, ite_eq_left hjk]
        split_ifs
        · have : j = 3 := by omega
          subst this; exact ⟨k, by push_cast; ring⟩
        · exact ⟨(k : ℤ) + 3 - j, by push_cast; ring⟩
      have h3 := ((padicValInt_dvd_iff _ _).mp hd).resolve_left hj
      have h4 : (k : ℤ) * 2 ≤ (k : ℤ) * (padicValInt 2 ((f4 k).coeff j) : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hk0.le
      push_cast; omega
  rw [hgh] at o2 ot hmin
  obtain ⟨a, b, a', b', ha, hb, ha', hb', h1, h2, h3, h4, h5, h6, h7, h8⟩ := Dumas.dumas (p := 2) (L := k) (δ := 2) hk0 hcop hg0 hh0
    (i₀ := 2) (i₁ := k + 2) (by rw [← hgh, c2]; positivity) (by rw [← hgh, ct]; norm_num) (by rw [o2, ot]) hmin
  by_cases hcase : (k : ℤ) ≤ (b' : ℤ) - a'
  · left; exact small_factor hk hodd hgh ha.1 hb'.1 h1 hcase h7 h8
  · right
    have h9 : (b' : ℤ) - a' = 0 := by
      by_contra hne
      exact hcase (Int.le_of_dvd (by omega) h4)
    have h10 : (k : ℤ) ≤ (b : ℤ) - a := Int.le_of_dvd (by omega) h3
    refine small_factor hk hodd (hgh.trans (mul_comm g h)) ha'.1 hb.1 (by omega) h10 ?_ ?_
    · rw [mul_comm h g, add_comm a' a, h7, add_comm]
    · rw [mul_comm h g, add_comm a' a, h8]

/-- **Paper B, Theorem 5.1(2), `h = 4`.** `(4 z^{k+4} - (k+4) z^4 + k)/(z - 1)^2` is irreducible over `ℚ` for odd `k ≥ 3`. -/
theorem f4_irreducible {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) : Irreducible ((f4 k).map (Int.castRingHom ℚ)) := by
  have h := f4_irreducible_int hk hodd
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (h.isPrimitive (by rw [f4_natDegree hk]; omega))).mp h

end PaperB

#print axioms PaperB.f4_irreducible
