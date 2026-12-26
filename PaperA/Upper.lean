import PaperA.Periodize
import PaperA.Lower
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Upper bounds (Theorem 3.2, parts (2) and (3))

Periodizing a function `g` of the limit class at the scale `M = n + 1` gives a trigonometric polynomial of degree at most `n`.
-/

open Complex Filter Topology MeasureTheory

namespace DiscreteSmoothing.Limit

/-! ## Sums -/

/-- `∑ c^p ≤ (∑ c)^p` for `p ≥ 1` and `c ≥ 0`, finite sums. -/
lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, c i ^ p ≤ (∑ i ∈ s, c i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (Real.add_rpow_le_rpow_add (hc a) (Finset.sum_nonneg fun i _ => hc i) hp)

lemma summable_tsum_rpow_le {ι : Type*} (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Summable c) {p : ℝ} (hp : 1 ≤ p) :
    Summable (fun i => c i ^ p) ∧ ∑' i, c i ^ p ≤ (∑' i, c i) ^ p := by
  have hb : ∀ s : Finset ι, ∑ i ∈ s, c i ^ p ≤ (∑' i, c i) ^ p := fun s =>
    (sum_rpow_le_rpow_sum s c hc hp).trans
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hc i) (hs.sum_le_tsum s fun i _ => hc i) (by linarith))
  have h0 : ∀ i, 0 ≤ c i ^ p := fun i => Real.rpow_nonneg (hc i) p
  exact ⟨summable_of_sum_le h0 hb, Real.tsum_le_of_sum_le h0 hb⟩

/-- `ζ(b) = ∑_{m ≥ 1} m^{-b}` as a real series. -/
noncomputable def zetaSum (b : ℝ) : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ (-b)

lemma zetaSum_summable {b : ℝ} (hb : 1 < b) : Summable fun m : ℕ => ((m : ℝ) + 1) ^ (-b) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -b < -1))
  simpa using this

lemma zetaSum_nonneg (b : ℝ) : 0 ≤ zetaSum b := tsum_nonneg fun m => by positivity

/-- The series is the value of the Riemann zeta function. -/
lemma zetaSum_eq {b : ℝ} (hb : 1 < b) : ((zetaSum b : ℝ) : ℂ) = riemannZeta b := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hb), zetaSum, Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [Complex.ofReal_cpow (by positivity)]
  push_cast
  rw [Complex.cpow_neg, one_div]

/-- A sum over `ℤ` whose terms off `0` are at most `B |l|^{-b}`. -/
lemma tail_bound {F : ℤ → ℂ} {B b : ℝ} (hb : 1 < b) (hF : ∀ l : ℤ, l ≠ 0 → ‖F l‖ ≤ B * |(l : ℝ)| ^ (-b)) :
    Summable F ∧ ‖(∑' l, F l) - F 0‖ ≤ 2 * B * zetaSum b := by
  have hs := (zetaSum_summable hb).mul_left B
  have h1 : ∀ m : ℕ, ‖F ((m : ℤ) + 1)‖ ≤ B * ((m : ℝ) + 1) ^ (-b) := by
    intro m
    have := hF ((m : ℤ) + 1) (by omega)
    push_cast at this
    rw [abs_of_pos (by positivity)] at this
    exact this
  have h2 : ∀ m : ℕ, ‖F (-((m : ℤ) + 1))‖ ≤ B * ((m : ℝ) + 1) ^ (-b) := by
    intro m
    have := hF (-((m : ℤ) + 1)) (by omega)
    push_cast at this
    have e : |(-((m : ℝ) + 1))| = (m : ℝ) + 1 := by rw [abs_neg, abs_of_pos (by positivity)]
    rw [e] at this
    exact this
  have s1 : Summable fun m : ℕ => F ((m : ℤ) + 1) := Summable.of_norm_bounded hs h1
  have s2 : Summable fun m : ℕ => F (-((m : ℤ) + 1)) := Summable.of_norm_bounded hs h2
  have hsum := HasSum.of_add_one_of_neg_add_one s1.hasSum s2.hasSum
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  have e1 : ‖∑' m : ℕ, F ((m : ℤ) + 1)‖ ≤ B * zetaSum b := by
    rw [zetaSum, ← tsum_mul_left]; exact tsum_of_norm_bounded hs.hasSum h1
  have e2 : ‖∑' m : ℕ, F (-((m : ℤ) + 1))‖ ≤ B * zetaSum b := by
    rw [zetaSum, ← tsum_mul_left]; exact tsum_of_norm_bounded hs.hasSum h2
  calc _ = ‖(∑' m : ℕ, F ((m : ℤ) + 1)) + ∑' m : ℕ, F (-((m : ℤ) + 1))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-! ## Periodization of a function of the limit class -/

/-- The kernel obtained from `g` by periodizing at the scale `M = n + 1`. -/
lemma periodic_kernel (n : ℕ) {cls : KernelClass} {g : ℂ → ℂ} (hg : InLimitClass cls g) {K : ℝ}
    (hK : ∀ x : ℝ, (1 + x ^ 2) * ‖g x‖ ≤ K) :
    ∃ u : ℤ → ℝ, (∀ r : ℤ, n < r.natAbs → u r = 0) ∧ (∀ r : ℤ, u (-r) = u r) ∧
      ∀ x : ℝ, fourierTransformR n u (2 * Real.pi * x) =
        (∑' l : ℤ, g ((2 * Real.pi * (n + 1) * (x + l) : ℝ) : ℂ)).re := by
  set c : ℝ := 2 * Real.pi * (n + 1) with hc
  have hc1 : 1 ≤ c := by
    have := Real.two_le_pi
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hc]; nlinarith
  have h1 := hg.class1
  have ht := h1.type.comp_mul (c := c) (by linarith)
  obtain ⟨u, hu1, hu2, hu3⟩ := periodize (f := fun z => g ((c : ℂ) * z)) (K := K) n ht (by linarith) (by rw [mul_one])
    (fun z => by simp only [mul_neg, h1.even]) (fun x => by
      have := hK (c * x)
      push_cast at this
      refine le_trans ?_ this
      have : x ^ 2 ≤ (c * x) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg x, mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg x)]
      gcongr)
  refine ⟨u, hu1, hu2, fun x => ?_⟩
  rw [hu3]
  congr 1
  refine tsum_congr fun l => ?_
  push_cast; rfl

/-- `∑_l 1/(2π(x + l))² = 1/(2 sin(πx))²`: the case `g = (sin z/z)²`, `n = 0` of the periodization. -/
lemma sum_inv_sq {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) :
    HasSum (fun l : ℤ => ((2 * Real.pi * (x + l)) ^ 2)⁻¹) (((2 * Real.sin (Real.pi * x)) ^ 2)⁻¹) := by
  have hg : InLimitClass .class1 (fun z => sincC ((2⁻¹ : ℝ) * z) ^ 2) := by
    refine ⟨?_, fun z => by simp only [mul_neg, sincC_neg], fun y => ?_, by simp [sincC_zero]⟩
    · exact ((sincC_type.comp_mul (c := 2⁻¹) (by norm_num)).pow 2).mono (by norm_num)
    · rw [← Complex.ofReal_mul, sincC_ofReal, ← Complex.ofReal_pow]; exact Complex.ofReal_im _
  have hval : ∀ y : ℝ, sincC ((2⁻¹ : ℝ) * (y : ℂ)) ^ 2 = ((Real.sinc (2⁻¹ * y) ^ 2 : ℝ) : ℂ) := fun y => by
    rw [← Complex.ofReal_mul, sincC_ofReal, ← Complex.ofReal_pow]
  have hdec : ∀ y : ℝ, y ^ 2 * Real.sinc (2⁻¹ * y) ^ 2 = 4 * Real.sin (2⁻¹ * y) ^ 2 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [Real.sinc_of_ne_zero (by positivity)]; field_simp; ring
  have hK : ∀ y : ℝ, (1 + y ^ 2) * ‖(fun z : ℂ => sincC ((2⁻¹ : ℝ) * z) ^ 2) y‖ ≤ 5 := by
    intro y
    simp only [hval, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := hdec y
    have h2 : Real.sinc (2⁻¹ * y) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    have h3 := Real.sin_sq_le_one (2⁻¹ * y)
    nlinarith
  obtain ⟨u, _, _, hu⟩ := periodic_kernel 0 hg hK
  have hconst : ∀ y : ℝ, fourierTransformR 0 u y = u 0 := fun y => by simp [fourierTransformR]
  have hterm : ∀ (y : ℝ) (l : ℤ), Real.sinc (2⁻¹ * (2 * Real.pi * (((0 : ℕ) : ℝ) + 1) * (y + l))) = Real.sinc (Real.pi * (y + l)) := by
    intro y l; congr 1; push_cast; ring
  have hcast : ∀ y : ℝ, (∑' l : ℤ, (fun z : ℂ => sincC ((2⁻¹ : ℝ) * z) ^ 2) ((2 * Real.pi * (((0 : ℕ) : ℝ) + 1) * (y + l) : ℝ) : ℂ)).re =
      ∑' l : ℤ, Real.sinc (Real.pi * (y + l)) ^ 2 := by
    intro y
    simp only [hval, hterm]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have h0 : ∑' l : ℤ, Real.sinc (Real.pi * ((0 : ℝ) + l)) ^ 2 = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro l hl
      rw [Real.sinc_of_ne_zero (by have : (l : ℝ) ≠ 0 := by exact_mod_cast hl
                                   simpa [Real.pi_ne_zero] using hl), zero_add, mul_comm, Real.sin_int_mul_pi]
      simp
  have hx1 : ∑' l : ℤ, Real.sinc (Real.pi * (x + l)) ^ 2 = 1 := by
    rw [← h0, ← hcast, ← hcast, ← hu, ← hu, hconst, hconst]
  have hne : ∀ l : ℤ, x + l ≠ 0 := by
    intro l hl
    apply hx
    rw [show x = ((-l : ℤ) : ℝ) by push_cast; linarith, mul_comm, Real.sin_int_mul_pi]
  have hs : ∀ l : ℤ, Real.sinc (Real.pi * (x + l)) ^ 2 = (2 * Real.sin (Real.pi * x)) ^ 2 * ((2 * Real.pi * (x + l)) ^ 2)⁻¹ := by
    intro l
    have h3 := hne l
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h3), mul_add, mul_comm Real.pi (l : ℝ), Real.sin_add_int_mul_pi,
      div_pow, mul_pow, ← zpow_natCast ((-1 : ℝ) ^ l), ← zpow_mul, mul_comm l, zpow_mul]
    simp only [Nat.cast_ofNat, even_two, Even.neg_pow, one_zpow, zpow_ofNat, one_pow, one_mul]
    have : Real.pi * x + l * Real.pi = Real.pi * (x + l) := by ring
    rw [this]
    field_simp
  have hsm : Summable fun l : ℤ => Real.sinc (Real.pi * (x + l)) ^ 2 := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at hx1
    exact zero_ne_one hx1
  have hA : ((2 * Real.sin (Real.pi * x)) ^ 2) ≠ 0 := by positivity
  have h4 := hsm.hasSum
  rw [hx1] at h4
  have h5 := h4.mul_left ((2 * Real.sin (Real.pi * x)) ^ 2)⁻¹
  rw [mul_one] at h5
  refine h5.congr_fun ?_ |> id
  intro l
  rw [hs, inv_mul_cancel_left₀ hA]

/-- Normalizing a kernel. -/
lemma finiteConst_le_div {n : ℕ} {cls : KernelClass} {a T p₀ : ℝ} {u : ℤ → ℝ} (h1 : ∀ r : ℤ, n < r.natAbs → u r = 0)
    (h2 : ∀ r : ℤ, u (-r) = u r) (h3 : cls = .class1 ∨ ∀ ξ : ℝ, 0 ≤ fourierTransformR n u ξ)
    (h4 : p₀ ≤ fourierTransformR n u 0) (hp : 0 < p₀) (hT : ∀ ξ : ℝ, trigValue a n u ξ ≤ T) :
    finiteConst a n cls ≤ T / p₀ := by
  set p := fourierTransformR n u 0 with hpdef
  have hp' : 0 < p := hp.trans_le h4
  have hT0 : 0 ≤ T := (trigValue_nonneg a n u 0).trans (hT 0)
  have hscale : ∀ ξ : ℝ, fourierTransformR n (fun r => p⁻¹ * u r) ξ = p⁻¹ * fourierTransformR n u ξ := by
    intro ξ
    unfold fourierTransformR
    simp only [mul_assoc, ← Finset.mul_sum]; ring
  have hsym : ∀ r : ℤ, (fun r => p⁻¹ * u r) (-r) = (fun r => p⁻¹ * u r) r := fun r => by simp only [h2]
  have hc1 : IsClass1Kernel n (fun r => p⁻¹ * u r) := by
    refine ⟨fun r hr => by simp only [h1 r hr, mul_zero], hsym, ?_⟩
    rw [sum_eq_transform_zero hsym, hscale, ← hpdef, inv_mul_cancel₀ hp'.ne']
  have hin : InKernelClass n cls (fun r => p⁻¹ * u r) := by
    cases cls with
    | class1 => exact hc1
    | class2 =>
      refine ⟨hc1, fun ξ => ?_⟩
      rw [transformC_re hsym, hscale]
      have : ∀ ξ : ℝ, 0 ≤ fourierTransformR n u ξ := by simpa using h3
      exact mul_nonneg (by positivity) (this ξ)
  refine (csInf_le (finiteSet_bddBelow a n cls) ⟨_, hin, fun ξ => ?_⟩).trans
    (show p⁻¹ * T ≤ T / p₀ by rw [inv_mul_eq_div]; gcongr)
  have := hT ξ
  unfold trigValue at this ⊢
  rw [hscale, abs_mul p⁻¹, abs_of_pos (inv_pos.mpr hp'), mul_left_comm]
  gcongr

/-- The first class loses `2 S ζ(a)/(2π(n+1))^a` at `0`, the second nothing. This is the estimate behind parts (2) and (3). -/
lemma upper_construction {n : ℕ} {cls : KernelClass} {g : ℂ → ℂ} (hg : InLimitClass cls g) {a S : ℝ} (ha : 2 ≤ a)
    (hS : ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ S) :
    ∃ u : ℤ → ℝ, (∀ r : ℤ, n < r.natAbs → u r = 0) ∧ (∀ r : ℤ, u (-r) = u r) ∧
      (cls = .class1 ∨ ∀ ξ : ℝ, 0 ≤ fourierTransformR n u ξ) ∧
      (∀ ξ : ℝ, trigValue a n u ξ ≤ S / ((n : ℝ) + 1) ^ a) ∧
      1 - 2 * zetaSum a * S / (2 * Real.pi * (n + 1)) ^ a ≤ fourierTransformR n u 0 ∧
      (cls = .class2 → 1 ≤ fourierTransformR n u 0) := by
  have ha0 : 0 < a := by linarith
  have h1 := hg.class1
  have hS0 : 0 ≤ S := (by positivity : (0 : ℝ) ≤ |(0 : ℝ)| ^ a * ‖g (0 : ℝ)‖).trans (hS 0)
  obtain ⟨M₀, hM₀⟩ := bounded_of_weighted h1 ha0 hS
  have hK : ∀ x : ℝ, (1 + x ^ 2) * ‖g x‖ ≤ 2 * M₀ + S := by
    intro x
    have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
    rcases le_total |x| 1 with h | h
    · have : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) h
      nlinarith [hM₀ x, norm_nonneg (g x)]
    · have h2 : x ^ 2 ≤ |x| ^ a := by
        rw [← sq_abs, ← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le h ha
      nlinarith [hM₀ x, hS x, norm_nonneg (g x)]
  obtain ⟨u, hu1, hu2, hu3⟩ := periodic_kernel n hg hK
  have hπ := Real.pi_pos
  have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set c : ℝ := 2 * Real.pi * (n + 1) with hc
  have hc0 : 0 < c := by positivity
  have hpt : ∀ y : ℝ, y ≠ 0 → ‖g ((c * y : ℝ) : ℂ)‖ ≤ S / c ^ a * |y| ^ (-a) := by
    intro y hy
    have h2 := hS (c * y)
    have hy' : 0 < |y| := abs_pos.mpr hy
    rw [abs_mul, abs_of_pos hc0, Real.mul_rpow hc0.le hy'.le] at h2
    rw [Real.rpow_neg hy'.le, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    linarith
  -- the value at `0`
  have hzero : ‖(∑' l : ℤ, g ((c * ((0 : ℝ) + l) : ℝ) : ℂ)) - 1‖ ≤ 2 * (S / c ^ a) * zetaSum a := by
    have := (tail_bound (F := fun l : ℤ => g ((c * ((0 : ℝ) + l) : ℝ) : ℂ)) (B := S / c ^ a) (b := a) (by linarith)
      (fun l hl => by
        have h := hpt (0 + l) (by simpa using hl)
        rw [zero_add] at h ⊢; exact h)).2
    simpa [h1.one] using this
  have hp0 : fourierTransformR n u 0 = (∑' l : ℤ, g ((c * ((0 : ℝ) + l) : ℝ) : ℂ)).re := by
    have := hu3 0
    rwa [mul_zero] at this
  have hnonneg : cls = .class2 → ∀ x : ℝ, ∀ l : ℤ, 0 ≤ (g ((c * (x + l) : ℝ) : ℂ)).re := by
    rintro rfl x l; exact hg.2 _
  have hreal : ∀ y : ℝ, g (y : ℂ) = (((g y).re : ℝ) : ℂ) := fun y => by
    apply Complex.ext <;> simp [h1.real y]
  have hre : ∀ x : ℝ, (∑' l : ℤ, g ((c * (x + l) : ℝ) : ℂ)).re = ∑' l : ℤ, (g ((c * (x + l) : ℝ) : ℂ)).re := by
    intro x
    rw [tsum_congr fun l => hreal _, ← Complex.ofReal_tsum, Complex.ofReal_re]
  refine ⟨u, hu1, hu2, ?_, ?_, ?_, ?_⟩
  · cases cls with
    | class1 => exact Or.inl rfl
    | class2 =>
      refine Or.inr fun ξ => ?_
      have := hu3 (ξ / (2 * Real.pi))
      rw [mul_div_cancel₀ _ (by positivity)] at this
      rw [this, hre]
      exact tsum_nonneg fun l => hnonneg rfl _ l
  · intro ξ
    set x := ξ / (2 * Real.pi) with hx
    have hξ : ξ = 2 * Real.pi * x := by rw [hx, mul_div_cancel₀ _ (by positivity)]
    have hhalf : ξ / 2 = Real.pi * x := by rw [hξ]; ring
    unfold trigValue
    rw [hhalf]
    rcases eq_or_ne (Real.sin (Real.pi * x)) 0 with h0 | h0
    · rw [h0, mul_zero, abs_zero, Real.zero_rpow ha0.ne', zero_mul]; positivity
    have hne : ∀ l : ℤ, x + l ≠ 0 := by
      intro l hl
      apply h0
      rw [show x = ((-l : ℤ) : ℝ) by push_cast; linarith, mul_comm, Real.sin_int_mul_pi]
    have hsq := sum_inv_sq h0
    obtain ⟨hs1, hs2⟩ := summable_tsum_rpow_le (fun l : ℤ => ((2 * Real.pi * (x + l)) ^ 2)⁻¹) (fun l => by positivity)
      hsq.summable (p := a / 2) (by linarith)
    rw [hsq.tsum_eq] at hs2
    have hpow : ∀ y : ℝ, ((y ^ 2)⁻¹) ^ (a / 2) = (|y| ^ a)⁻¹ := by
      intro y
      rw [Real.inv_rpow (sq_nonneg y), ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y)]
      congr 2; push_cast; ring
    simp only [hpow] at hs1 hs2
    have hterm : ∀ l : ℤ, ‖g ((c * (x + l) : ℝ) : ℂ)‖ ≤ S / ((n : ℝ) + 1) ^ a * (|2 * Real.pi * (x + l)| ^ a)⁻¹ := by
      intro l
      have h2 := hS (c * (x + l))
      have hy : 0 < |2 * Real.pi * (x + l)| := abs_pos.mpr (mul_ne_zero (by positivity) (hne l))
      rw [show c * (x + l) = ((n : ℝ) + 1) * (2 * Real.pi * (x + l)) by rw [hc]; ring] at h2 ⊢
      rw [abs_mul, abs_of_pos hM, Real.mul_rpow hM.le hy.le] at h2
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      linarith
    have hb : |fourierTransformR n u ξ| ≤ S / ((n : ℝ) + 1) ^ a * (|2 * Real.sin (Real.pi * x)| ^ a)⁻¹ := by
      rw [hξ, hu3]
      refine (Complex.abs_re_le_norm _).trans ?_
      refine (tsum_of_norm_bounded (hs1.mul_left _).hasSum hterm).trans ?_
      rw [tsum_mul_left]
      gcongr
    have hsin : 0 < |2 * Real.sin (Real.pi * x)| ^ a := by
      have : 0 < |2 * Real.sin (Real.pi * x)| := abs_pos.mpr (mul_ne_zero two_ne_zero h0)
      positivity
    calc _ ≤ |2 * Real.sin (Real.pi * x)| ^ a * (S / ((n : ℝ) + 1) ^ a * (|2 * Real.sin (Real.pi * x)| ^ a)⁻¹) := by gcongr
      _ = _ := by field_simp
  · rw [hp0]
    have h2 := (Complex.abs_re_le_norm _).trans hzero
    rw [Complex.sub_re, Complex.one_re] at h2
    have h3 := (abs_le.mp h2).1
    have h4 : 2 * (S / c ^ a) * zetaSum a = 2 * zetaSum a * S / c ^ a := by ring
    linarith
  · rintro rfl
    rw [hp0, hre]
    have hsum : Summable fun l : ℤ => (g ((c * ((0 : ℝ) + l) : ℝ) : ℂ)).re := by
      have := (tail_bound (F := fun l : ℤ => g ((c * ((0 : ℝ) + l) : ℝ) : ℂ)) (B := S / c ^ a) (b := a) (by linarith)
        (fun l hl => by
          have h := hpt (0 + l) (by simpa using hl)
          rw [zero_add] at h ⊢; exact h)).1
      exact (Complex.hasSum_re this.hasSum).summable
    have := hsum.sum_le_tsum {0} (fun l _ => hnonneg rfl 0 l)
    simpa [h1.one] using this

/-- **Theorem 3.2, part (2):** if `a ≥ 2` then `C₂(a, n) ≤ E₂(a)/(n + 1)^a` for every `n ≥ 0`. -/
theorem theoremA_part2 {a : ℝ} (ha : 2 ≤ a) (n : ℕ) :
    finiteConst a n .class2 ≤ limitConst a .class2 / ((n : ℝ) + 1) ^ a := by
  have hM : (0 : ℝ) < ((n : ℝ) + 1) ^ a := by positivity
  rw [le_div_iff₀ hM]
  refine le_csInf (limitSet_nonempty (by linarith) _) ?_
  rintro S ⟨g, hg, hS⟩
  obtain ⟨u, h1, h2, h3, h4, _, h6⟩ := upper_construction (n := n) hg ha hS
  have := finiteConst_le_div (cls := .class2) h1 h2 h3 (h6 rfl) one_pos h4
  rw [div_one, le_div_iff₀ hM] at this
  exact this

/-- **Theorem 3.2, part (3):** if `a ≥ 2` and `ε_n = 2ζ(a)E₁(a)/(2π(n+1))^a < 1`, then
`C₁(a, n) ≤ E₁(a)/((n+1)^a (1 - ε_n))`. -/
theorem theoremA_part3 {a : ℝ} (ha : 2 ≤ a) (n : ℕ)
    (hε : 2 * (riemannZeta a).re * limitConst a .class1 / (2 * Real.pi * (n + 1)) ^ a < 1) :
    finiteConst a n .class1 ≤ limitConst a .class1 /
      (((n : ℝ) + 1) ^ a * (1 - 2 * (riemannZeta a).re * limitConst a .class1 / (2 * Real.pi * (n + 1)) ^ a)) := by
  have hz : (riemannZeta a).re = zetaSum a := by rw [← zetaSum_eq (by linarith), Complex.ofReal_re]
  rw [hz] at hε ⊢
  have hπ := Real.pi_pos
  have hM : (0 : ℝ) < ((n : ℝ) + 1) ^ a := by positivity
  have hc : (0 : ℝ) < (2 * Real.pi * (n + 1)) ^ a := by positivity
  set C := finiteConst a n .class1 with hC
  have hC0 : 0 ≤ C := finiteConst_nonneg _ _ _
  set κ : ℝ := 2 * zetaSum a / (2 * Real.pi * (n + 1)) ^ a with hκ
  have hκ0 : 0 ≤ κ := by have := zetaSum_nonneg a; positivity
  -- the inequality `C M^a (1 - κ S) ≤ S` holds for every admissible `S`, and it is affine in `S`
  have key : ∀ S ∈ {S : ℝ | ∃ g : ℂ → ℂ, InLimitClass .class1 g ∧ ∀ x : ℝ, |x| ^ a * ‖g x‖ ≤ S},
      C * ((n : ℝ) + 1) ^ a / (1 + C * ((n : ℝ) + 1) ^ a * κ) ≤ S := by
    rintro S ⟨g, hg, hS⟩
    have hS0 : 0 ≤ S := (by positivity : (0 : ℝ) ≤ |(0 : ℝ)| ^ a * ‖g (0 : ℝ)‖).trans (hS 0)
    obtain ⟨u, h1, h2, h3, h4, h5, _⟩ := upper_construction (n := n) hg ha hS
    rw [div_le_iff₀ (by positivity)]
    have e : 1 - 2 * zetaSum a * S / (2 * Real.pi * (n + 1)) ^ a = 1 - κ * S := by rw [hκ]; ring
    rw [e] at h5
    rcases le_or_gt (1 - κ * S) 0 with h | h
    · have : 0 ≤ C * ((n : ℝ) + 1) ^ a := by positivity
      nlinarith
    · have := finiteConst_le_div (cls := .class1) h1 h2 h3 h5 h h4
      rw [div_div, le_div_iff₀ (by positivity), ← hC] at this
      nlinarith
  have h1 := le_csInf (limitSet_nonempty (by linarith) _) key
  rw [show sInf _ = limitConst a .class1 from rfl, div_le_iff₀ (by positivity)] at h1
  have e : 2 * zetaSum a * limitConst a .class1 / (2 * Real.pi * (n + 1)) ^ a = κ * limitConst a .class1 := by rw [hκ]; ring
  rw [e] at hε ⊢
  rw [le_div_iff₀ (mul_pos hM (by linarith))]
  nlinarith

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.theoremA_part2
#print axioms DiscreteSmoothing.Limit.theoremA_part3
