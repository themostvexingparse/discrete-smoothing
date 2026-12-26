import PaperA.Flow
import Mathlib.Analysis.Complex.Polynomial.Basic
import PaperA.PowerRecurrence
import PaperA.SeriesQuotient
import PaperA.SelectionMain

/-!
# Theorem 4.2, part (3), last statement: the selection rule for the recurrence

For a real monic `W` of degree `k - 1` with `W(0) > 0` the recurrence determines the numbers `d_j`. `W` is the polynomial of the extremal
function if and only if `D = ∑ d_j X^j` is entire and `g = ∑ d_j/(k+2j) x^{2j}` has only real zeros.
-/

open Filter Topology PowerSeries

namespace DiscreteSmoothing.Limit

/-- The recurrence of Theorem 4.2(3) for `d`, with `d 0 = k`. -/
def SeriesRec (k : ℕ) (w d : ℕ → ℝ) : Prop := d 0 = k ∧ ∀ s : ℕ, 1 ≤ s →
  ∑ i ∈ (Finset.range (s + 1)).filter (· < k), (2 * (s : ℝ) - i) * w i * d (s - i) + (if k ≤ s then d (s - k) / (2 * s - k) else 0) = 0

/-- One step of the recurrence, solved for `d s`. -/
lemma seriesRec_step {k : ℕ} (hk : 1 ≤ k) {w : ℕ → ℝ} (hw : w 0 ≠ 0) (d : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ i ∈ (Finset.range (s + 1)).filter (· < k), (2 * (s : ℝ) - i) * w i * d (s - i) + (if k ≤ s then d (s - k) / (2 * s - k) else 0) = 0 ↔
      d s = -(∑ i ∈ ((Finset.range (s + 1)).filter (· < k)).erase 0, (2 * (s : ℝ) - i) * w i * d (s - i) +
        (if k ≤ s then d (s - k) / (2 * s - k) else 0)) / (2 * s * w 0) := by
  have h0 : 0 ∈ (Finset.range (s + 1)).filter (· < k) := by simp; omega
  have hs0 : (2 * (s : ℝ) * w 0) ≠ 0 := mul_ne_zero (by positivity) hw
  rw [← Finset.add_sum_erase _ _ h0, eq_div_iff hs0]
  simp only [Nat.cast_zero, sub_zero, Nat.sub_zero]
  constructor <;> intro h <;> linear_combination h

lemma seriesRec_unique {k : ℕ} (hk : 1 ≤ k) {w : ℕ → ℝ} (hw : w 0 ≠ 0) {d d' : ℕ → ℝ} (h : SeriesRec k w d) (h' : SeriesRec k w d') :
    d = d' := by
  funext s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [h.1, h'.1]
    · rw [(seriesRec_step hk hw d hs).mp (h.2 s hs), (seriesRec_step hk hw d' hs).mp (h'.2 s hs)]
      congr 2
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have h1 := Finset.mem_erase.mp hi
        rw [ih (s - i) (by omega)]
      · split_ifs
        · rw [ih (s - k) (by omega)]
        · rfl

lemma seriesRec_exists {k : ℕ} (hk : 1 ≤ k) {w : ℕ → ℝ} (hw : w 0 ≠ 0) : ∃ d, SeriesRec k w d := by
  let Φ : ℕ → (ℕ → ℝ) → ℝ := fun r d =>
    -(∑ i ∈ ((Finset.range (r + 1 + 1)).filter (· < k)).erase 0, (2 * ((r + 1 : ℕ) : ℝ) - i) * w i * d (r + 1 - i) +
        (if k ≤ r + 1 then d (r + 1 - k) / (2 * ((r + 1 : ℕ) : ℝ) - k) else 0)) / (2 * ((r + 1 : ℕ) : ℝ) * w 0)
  obtain ⟨d, hd0, hd⟩ := Flow.exists_rec (k : ℝ) Φ (fun r f g h => by
    simp only [Φ]
    congr 2
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := Finset.mem_erase.mp hi
      rw [h (r + 1 - i) (by omega)]
    · split_ifs
      · rw [h (r + 1 - k) (by omega)]
      · rfl)
  refine ⟨d, hd0, fun s hs => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  exact (seriesRec_step hk hw d hs).mpr (hd r)

/-- A series that converges everywhere defines an entire function. -/
lemma entire_of_summable {a : ℕ → ℂ} (h : ∀ z : ℂ, Summable fun j => a j * z ^ j) : Differentiable ℂ fun x => ∑' j, a j * x ^ j := by
  intro x
  set r : ℝ := ‖x‖ + 1 with hr
  have hr0 : 0 < r := by positivity
  have h1 : Summable fun j => ‖a j‖ * (2 * (r + 1)) ^ j := by
    have h2 := (h ((2 * (r + 1) : ℝ) : ℂ)).norm
    refine h2.congr fun j => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (hasDerivAt_seq a hr0 (Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h1) (by rw [hr]; linarith)).differentiableAt
  have h3 : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have h4 : r ^ (j - 1) ≤ (r + 1) ^ j :=
    (pow_le_pow_left₀ hr0.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
  calc (j : ℝ) * ‖a j‖ * r ^ (j - 1) ≤ 2 ^ j * ‖a j‖ * (r + 1) ^ j := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The real series as a complex one. -/
noncomputable def cx (f : ℝ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.map (algebraMap ℝ ℂ) f

lemma cx_coeff (f : ℝ⟦X⟧) (j : ℕ) : coeff j (cx f) = ((coeff j f : ℝ) : ℂ) := by simp [cx]

lemma cx_injective {f g : ℝ⟦X⟧} (h : cx f = cx g) : f = g := by
  ext j
  have := congrArg (coeff j) h
  rw [cx_coeff, cx_coeff] at this
  exact_mod_cast this

/-- The formal equation. -/
def Formal (k : ℕ) (E : ℝ) (W : Polynomial ℝ) (G : ℝ⟦X⟧) : Prop :=
  C (E ^ 2) - X ^ k * G ^ 2 = psD k G ^ 2 * mk (fun i => if i < k then W.coeff i else 0)

lemma mk_W {k : ℕ} (hk : 1 ≤ k) {W : Polynomial ℝ} (hWd : W.natDegree = k - 1) : (mk fun i => if i < k then W.coeff i else 0) = (W : ℝ⟦X⟧) := by
  ext i
  rw [coeff_mk, Polynomial.coeff_coe]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The formal equation is the equation between the functions near `0`. -/
lemma formal_iff {k : ℕ} (hk : 1 ≤ k) {E : ℝ} {W : Polynomial ℝ} (hWd : W.natDegree = k - 1) {G : ℝ⟦X⟧} (hG : Conv (cx G)) :
    Formal k E W G ↔ ∀ x : ℂ, ‖x‖ < 1 →
      (E : ℂ) ^ 2 - x ^ k * val (cx G) x ^ 2 = (k * val (cx G) x + 2 * (x * val (d⁄dX (cx G)) x)) ^ 2 * evalC W x := by
  have hd : cx (psD k G) = C (k : ℂ) * cx G + C 2 * (X ^ 1 * d⁄dX (cx G)) := by
    ext j
    rw [cx_coeff, psD_coeff, map_add, coeff_C_mul, coeff_C_mul, pow_one, cx_coeff]
    cases j with
    | zero => simp
    | succ j => rw [coeff_succ_X_mul, coeff_derivative, cx_coeff]; push_cast; ring
  have hWc : cx (W : ℝ⟦X⟧) = ((W.map (algebraMap ℝ ℂ) : Polynomial ℂ) : ℂ⟦X⟧) := by ext j; rw [cx_coeff]; simp
  have hc1 : Conv (cx (psD k G)) := by rw [hd]; exact ((conv_C _).mul hG).add ((conv_C _).mul ((conv_X_pow 1).mul hG.deriv))
  have hv1 : ∀ x : ℂ, ‖x‖ < 1 → val (cx (psD k G)) x = k * val (cx G) x + 2 * (x * val (d⁄dX (cx G)) x) := fun x hx => by
    rw [hd, val_add ((conv_C _).mul hG) ((conv_C _).mul ((conv_X_pow 1).mul hG.deriv)) hx, val_mul (conv_C _) hG hx,
      val_mul (conv_C _) ((conv_X_pow 1).mul hG.deriv) hx, val_mul (conv_X_pow 1) hG.deriv hx, val_C, val_C, val_X_pow, pow_one]
  set WC := ((W.map (algebraMap ℝ ℂ) : Polynomial ℂ) : ℂ⟦X⟧) with hWCd
  have hWCc : Conv WC := conv_poly _
  have hWCv : ∀ x, val WC x = evalC W x := fun x => by rw [hWCd, val_poly, evalC, Polynomial.eval_map_algebraMap]
  -- the difference of the two sides
  set S : ℂ⟦X⟧ := C ((E : ℂ) ^ 2) + (C (-1) * (X ^ k * (cx G * cx G)) + C (-1) * (cx (psD k G) * cx (psD k G) * WC)) with hS
  have a1 := (conv_X_pow k).mul (hG.mul hG)
  have a2 := (hc1.mul hc1).mul hWCc
  have hSc : Conv S := (conv_C _).add (((conv_C _).mul a1).add ((conv_C _).mul a2))
  have hSv : ∀ x : ℂ, ‖x‖ < 1 → val S x = (E : ℂ) ^ 2 - x ^ k * val (cx G) x ^ 2 -
      (k * val (cx G) x + 2 * (x * val (d⁄dX (cx G)) x)) ^ 2 * evalC W x := fun x hx => by
    rw [hS, val_add (conv_C _) (((conv_C _).mul a1).add ((conv_C _).mul a2)) hx, val_add ((conv_C _).mul a1) ((conv_C _).mul a2) hx,
      val_mul (conv_C _) a1 hx, val_mul (conv_C _) a2 hx, val_mul (conv_X_pow k) (hG.mul hG) hx, val_mul hG hG hx,
      val_mul (hc1.mul hc1) hWCc hx, val_mul hc1 hc1 hx, val_C, val_C, val_X_pow, hv1 x hx, hWCv]
    ring
  have hform : Formal k E W G ↔ S = 0 := by
    unfold Formal
    rw [mk_W hk hWd]
    have h1 : cx (C (E ^ 2) - X ^ k * G ^ 2) - cx (psD k G ^ 2 * (W : ℝ⟦X⟧)) = S := by
      have e1 : cx (C (E ^ 2) - X ^ k * G ^ 2) = C ((E : ℂ) ^ 2) - X ^ k * cx G ^ 2 := by simp [cx]
      have e2 : cx (psD k G ^ 2 * (W : ℝ⟦X⟧)) = cx (psD k G) ^ 2 * WC := by rw [← hWc]; simp [cx]
      have e3 : (C (-1) : ℂ⟦X⟧) = -1 := by simp
      rw [e1, e2, hS, e3]; ring
    rw [← h1, sub_eq_zero]
    exact ⟨fun h => by rw [h], cx_injective⟩
  rw [hform]
  constructor
  · intro h x hx
    have h2 := hSv x hx
    rw [h] at h2
    have h3 : val (0 : ℂ⟦X⟧) x = 0 := by simp [val]
    rw [h3] at h2
    exact (sub_eq_zero.mp h2.symm)
  · intro h
    exact series_unique hSc fun x hx => by rw [hSv x hx, h x hx, sub_self]

lemma iter_real {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h : ∀ x : ℝ, (g x).im = 0) (n : ℕ) :
    Differentiable ℂ (iteratedDeriv n g) ∧ ∀ x : ℝ, (iteratedDeriv n g x).im = 0 := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; exact ⟨hg, h⟩
  | succ n ih => rw [iteratedDeriv_succ]; exact ⟨ih.1.deriv, deriv_im_zero ih.1 ih.2⟩

/-- An even entire function that is real on the real line is a real series in `z²`. -/
lemma even_series {g : ℂ → ℂ} (hg : Differentiable ℂ g) (he : ∀ z, g (-z) = g z) (hr : ∀ x : ℝ, (g x).im = 0) :
    ∃ a : ℕ → ℝ, ∀ z : ℂ, HasSum (fun j => (a j : ℂ) * (z ^ 2) ^ j) (g z) := by
  have hre : ∀ j, taylorC g j = (((taylorC g j).re : ℝ) : ℂ) := fun j => by
    apply Complex.ext
    · simp
    · have h1 := (iter_real hg hr j).2 0
      rw [Complex.ofReal_zero] at h1
      have h2 : ((j.factorial : ℂ)⁻¹) = (((j.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [taylorC, h2, Complex.im_ofReal_mul, h1]; simp
  have hodd : ∀ j, j % 2 = 1 → taylorC g j = 0 := fun j hj => by
    -- the odd part of the series vanishes
    let f : ℂ⟦X⟧ := mk fun j => taylorC g j * (1 - (-1) ^ j)
    have h1 : ∀ x : ℂ, HasSum (fun j => coeff j f * x ^ j) 0 := fun x => by
      have h2 := (taylorC_hasSum hg x).sub (taylorC_hasSum hg (-x))
      rw [he, sub_self] at h2
      refine h2.congr_fun fun j => ?_
      simp only [f, coeff_mk]; rw [neg_pow x]; ring
    have h3 : f = 0 := series_unique (fun x _ => (h1 x).summable.norm) fun x _ => (h1 x).tsum_eq
    have h4 := congrArg (coeff j) h3
    simp only [f, coeff_mk, map_zero] at h4
    have h5 : ((-1 : ℂ)) ^ j = -1 := (Nat.odd_iff.mpr hj).neg_one_pow
    rw [h5] at h4
    exact (mul_eq_zero.mp h4).resolve_right (by norm_num)
  refine ⟨fun j => (taylorC g (2 * j)).re, fun z => ?_⟩
  have h1 : HasSum ((fun j => taylorC g j * z ^ j) ∘ fun j : ℕ => 2 * j) (g z) :=
    (Function.Injective.hasSum_iff (fun a b h => by simpa using h) fun j hj => by
      rw [hodd j ?_, zero_mul]
      by_contra h
      exact hj ⟨j / 2, by simp only; omega⟩).mpr (taylorC_hasSum hg z)
  refine h1.congr_fun fun j => ?_
  simp only [Function.comp]
  rw [← hre, pow_mul]

/-- **Theorem 4.2(3), last statement.** Let `W` be real and monic of degree `k - 1` with `W(0) > 0`. The recurrence with `d_0 = k` has
exactly one solution `d`. `W` is the polynomial of the identity (4.2) of the extremal function if and only if `D(X) = ∑ d_j X^j` converges
for all `X` and `g(z) = ∑ d_j/(k + 2j) z^{2j}` has only real zeros; and then this `g` is the extremal function. -/
theorem series_selection {k : ℕ} (hk : 1 ≤ k) {W : Polynomial ℝ} (hW : W.Monic) (hWd : W.natDegree = k - 1) (hW0 : 0 < W.eval 0) :
    ∃! d : ℕ → ℝ, SeriesRec k W.coeff d ∧
      ((∃ g : ℂ → ℂ, IsExtremal k .class1 g ∧
        ∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2)) ↔
        (∀ z : ℂ, Summable fun j => (d j : ℂ) * z ^ j) ∧
          ∀ z : ℂ, ∑' j, ((d j / (k + 2 * j) : ℝ) : ℂ) * (z ^ 2) ^ j = 0 → z.im = 0) ∧
      ((∀ z : ℂ, Summable fun j => (d j : ℂ) * z ^ j) →
        (∀ z : ℂ, ∑' j, ((d j / (k + 2 * j) : ℝ) : ℂ) * (z ^ 2) ^ j = 0 → z.im = 0) →
        IsExtremal k .class1 (fun z => ∑' j, ((d j / (k + 2 * j) : ℝ) : ℂ) * (z ^ 2) ^ j)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hw0 : 0 < W.coeff 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hW0
  obtain ⟨d, hd⟩ := seriesRec_exists hk hw0.ne'
  have hden : ∀ j : ℕ, (0 : ℝ) < k + 2 * j := fun j => by positivity
  set E : ℝ := k * Real.sqrt (W.eval 0) with hE
  have hE0 : 0 < E := mul_pos hk0 (Real.sqrt_pos.mpr hW0)
  have hE2 : E ^ 2 = (k : ℝ) ^ 2 * W.coeff 0 := by
    rw [hE, mul_pow, Real.sq_sqrt hW0.le, Polynomial.coeff_zero_eq_eval_zero]
  -- from the recurrence to the extremal function
  have hback : (∀ z : ℂ, Summable fun j => (d j : ℂ) * z ^ j) →
      (∀ z : ℂ, ∑' j, ((d j / (k + 2 * j) : ℝ) : ℂ) * (z ^ 2) ^ j = 0 → z.im = 0) →
      IsExtremal k .class1 (fun z => ∑' j, ((d j / (k + 2 * j) : ℝ) : ℂ) * (z ^ 2) ^ j) ∧
      ∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * (∑' j, ((d j / (k + 2 * j) : ℝ) : ℂ) * (z ^ 2) ^ j) ^ 2 =
        (k * (∑' j, ((d j / (k + 2 * j) : ℝ) : ℂ) * (z ^ 2) ^ j) +
          z * deriv (fun z : ℂ => ∑' j, ((d j / (k + 2 * j) : ℝ) : ℂ) * (z ^ 2) ^ j) z) ^ 2 * evalC W (z ^ 2) := by
    intro hs hz
    let G : ℝ⟦X⟧ := mk fun j => d j / (k + 2 * j)
    have hGc : ∀ j, coeff j (cx G) = ((d j / (k + 2 * j) : ℝ) : ℂ) := fun j => by rw [cx_coeff]; simp only [G, coeff_mk]
    have hsG : ∀ z : ℂ, Summable fun j => ((d j / (k + 2 * j) : ℝ) : ℂ) * z ^ j := fun z => by
      refine Summable.of_norm_bounded (hs z).norm fun j => ?_
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (hden j)]
      refine div_le_self (abs_nonneg _) ?_
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hconv : Conv (cx G) := fun x _ => by
      refine (hsG x).norm.congr fun j => ?_
      rw [hGc]
    let G1 : ℂ → ℂ := fun x => ∑' j, ((d j / (k + 2 * j) : ℝ) : ℂ) * x ^ j
    have hG1 : Differentiable ℂ G1 := entire_of_summable hsG
    have hG1v : ∀ x, val (cx G) x = G1 x := fun x => by simp only [val, G1, hGc]
    let g : ℂ → ℂ := fun z => G1 (z ^ 2)
    have hgd : Differentiable ℂ g := hG1.comp (differentiable_pow 2)
    have hps : ∀ j, coeff j (psD k G) = d j := fun j => by
      rw [psD_coeff]; simp only [G, coeff_mk]; have := (hden j).ne'; field_simp
    have hformal : Formal k E W G := ((power_series_recurrence hk (G := G) (by
        simp only [G, coeff_mk]; rw [hd.1]; simp; omega) W.coeff E).2).mpr ⟨hE2, fun s hs => by simp only [hps]; exact hd.2 s hs⟩
    have hnear := (formal_iff hk hWd hconv).mp hformal
    have hdg : ∀ z : ℂ, ‖z‖ < 1 → deriv g z = val (d⁄dX (cx G)) (z ^ 2) * (2 * z) := fun z hz1 => by
      have h1 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz1 two_ne_zero
      have h2 : HasDerivAt G1 (val (d⁄dX (cx G)) (z ^ 2)) (z ^ 2) := by
        have : G1 = val (cx G) := funext fun x => (hG1v x).symm
        rw [this]; exact hconv.hasDerivAt h1
      have h3 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      exact (HasDerivAt.comp z h2 h3).deriv
    have hid : (fun z : ℂ => (E : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2) = fun z => (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2) := by
      refine eq_of_pos ((differentiable_const _).sub ((differentiable_pow _).mul (hgd.pow 2)))
        ((((hgd.const_mul _).add (differentiable_id.mul hgd.deriv)).pow 2).mul ((evalC_differentiable W).comp (differentiable_pow 2)))
        one_pos fun x hx hx1 => ?_
      have hn : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hx.le]
      have h1 := hnear ((x : ℂ) ^ 2) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hn two_ne_zero)
      rw [hG1v] at h1
      rw [hdg x hn, pow_mul]
      change (E : ℂ) ^ 2 - ((x : ℂ) ^ 2) ^ k * G1 ((x : ℂ) ^ 2) ^ 2 = _
      rw [h1]; ring
    have hsol : Sol k E W g := by
      refine ⟨hk, hW, hWd, hE0, hgd, fun z => by simp only [g]; rw [neg_sq], ?_, fun x => ?_, fun z => congrFun hid z⟩
      · simp only [g, G1]
        rw [tsum_eq_single 0 (fun j hj => by rw [zero_pow two_ne_zero, zero_pow hj, mul_zero]), hd.1]
        simp [hk0.ne']
      · have h1 : g x = ((∑' j, d j / (k + 2 * j) * (x ^ 2) ^ j : ℝ) : ℂ) := by
          simp only [g, G1]; rw [Complex.ofReal_tsum]
          exact tsum_congr fun j => by push_cast; rfl
        rw [h1]; exact Complex.ofReal_im _
    obtain ⟨h1, h2⟩ := hsol.selection_core hz
    exact ⟨h1, fun z => by rw [← h2]; exact congrFun hid z⟩
  refine ⟨d, ⟨hd, ⟨?_, fun h => ⟨_, hback h.1 h.2⟩⟩, fun h1 h2 => (hback h1 h2).1⟩, fun d' h' => seriesRec_unique hk hw0.ne' h'.1 hd⟩
  -- from the extremal function to the recurrence
  rintro ⟨g, hg, hid⟩
  have hgd := hg.1.type.diff
  obtain ⟨a, ha⟩ := even_series hgd hg.1.even hg.1.real
  have hall : ∀ x : ℂ, HasSum (fun j => (a j : ℂ) * x ^ j) (∑' j, (a j : ℂ) * x ^ j) := fun x => by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
    exact (ha z).summable.hasSum
  let G : ℝ⟦X⟧ := mk a
  have hGc : ∀ j, coeff j (cx G) = (a j : ℂ) := fun j => by rw [cx_coeff]; simp only [G, coeff_mk]
  have hconv : Conv (cx G) := fun x _ => by
    refine (hall x).summable.norm.congr fun j => ?_
    rw [hGc]
  have hgv : ∀ z : ℂ, val (cx G) (z ^ 2) = g z := fun z => by simp only [val, hGc]; exact (ha z).tsum_eq
  have hcst : (limitConst k .class1 : ℝ) ^ 2 = (k : ℝ) ^ 2 * W.coeff 0 := by
    have h1 := hid 0
    rw [hg.1.one, zero_pow (by omega : 2 * k ≠ 0), zero_pow two_ne_zero] at h1
    have h2 := evalC_ofReal W 0
    rw [Complex.ofReal_zero] at h2
    rw [h2] at h1
    simp only [zero_mul, sub_zero, mul_one, add_zero] at h1
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact_mod_cast h1
  have hformal : Formal k (limitConst k .class1) W G := (formal_iff hk hWd hconv).mpr fun x hx => by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
    have hdg : deriv g z = val (d⁄dX (cx G)) (z ^ 2) * (2 * z) := by
      have h2 := hconv.hasDerivAt hx
      have h3 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      have h4 : g = val (cx G) ∘ fun z : ℂ => z ^ 2 := funext fun z => (hgv z).symm
      rw [h4]; exact (HasDerivAt.comp z h2 h3).deriv
    have h1 := hid z
    rw [hdg] at h1
    rw [hgv, ← pow_mul, h1]; ring
  have hG0 : coeff 0 G = 1 := by
    have h1 := ha 0
    rw [hg.1.one] at h1
    have h2 := h1.unique (hasSum_single 0 fun j hj => by rw [zero_pow two_ne_zero, zero_pow hj, mul_zero])
    rw [pow_zero, mul_one] at h2
    simp only [G, coeff_mk]; exact_mod_cast h2.symm
  obtain ⟨⟨r0, _⟩, r2⟩ := power_series_recurrence hk hG0 W.coeff (limitConst k .class1)
  have hdG : d = fun j => coeff j (psD k G) := seriesRec_unique hk hw0.ne' hd ⟨r0, (r2.mp hformal).2⟩
  have hda : ∀ j, d j = (k + 2 * j) * a j := fun j => by rw [hdG]; beta_reduce; rw [psD_coeff]; simp only [G, coeff_mk]
  have hdiv : ∀ j, d j / (k + 2 * j) = a j := fun j => by rw [hda]; have := (hden j).ne'; field_simp
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · refine Summable.of_norm_bounded ((hall ((2 * ‖z‖ : ℝ) : ℂ)).summable.norm.mul_left ((k : ℝ) + 2)) fun j => ?_
    rw [hda, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real, norm_mul,
      Real.norm_of_nonneg (hden j).le, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖z‖), mul_pow]
    have h3 : (j : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j))
    have h4 : (k : ℝ) + 2 * j ≤ (k + 2) * 2 ^ j := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    calc (k + 2 * j : ℝ) * ‖a j‖ * ‖z‖ ^ j ≤ ((k + 2) * 2 ^ j) * ‖a j‖ * ‖z‖ ^ j := by gcongr
      _ = _ := by ring
  · simp only [hdiv] at hz
    rw [(ha z).tsum_eq] at hz
    obtain ⟨_, x, _, _, _, hx, _⟩ := extremal_structure hk0 hg
    obtain ⟨i, h | h⟩ := (hx z).mp hz
    · rw [h]; exact Complex.ofReal_im _
    · rw [h, Complex.neg_im, Complex.ofReal_im, neg_zero]

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.series_selection
