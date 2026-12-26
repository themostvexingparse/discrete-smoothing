import PaperA.FiniteReal
import PaperA.LimitTheorem
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Lemma 3.4 (structure of the minimizer) and Theorem 3.3 (one function for both classes)
-/

open Polynomial Filter Topology

namespace DiscreteSmoothing.Limit

/-- A nonzero polynomial of degree at most `n` with `n` distinct zeros has no other zero, degree `n`, and simple zeros. -/
lemma zeros_exact {n : ℕ} {P : ℝ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ n) {y : Fin n → ℝ} (hy : Function.Injective y)
    (h0 : ∀ i, P.eval (y i) = 0) :
    P.natDegree = n ∧ (∀ x, P.eval x = 0 ↔ ∃ i, x = y i) ∧ ∀ i, (derivative P).eval (y i) ≠ 0 := by
  classical
  let Z : Finset ℝ := Finset.univ.image y
  have hZ : Z.card = n := by rw [Finset.card_image_of_injective _ hy]; simp
  have hsub : Z.val ⊆ P.roots := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Z from hx)
    exact (mem_roots hP).mpr (h0 i)
  have hle : Z.val ≤ P.roots := (Multiset.le_iff_subset Z.nodup).mpr hsub
  have hcard : P.roots.card ≤ Z.val.card := by
    have h1 := P.card_roots'
    have h2 : Z.val.card = n := hZ
    omega
  have heq : Z.val = P.roots := Multiset.eq_of_le_of_card_le hle hcard
  refine ⟨?_, fun x => ⟨fun hx => ?_, ?_⟩, fun i hi => ?_⟩
  · have h1 := P.card_roots'
    rw [← heq, show Z.val.card = n from hZ] at h1
    omega
  · have h1 : x ∈ P.roots := (mem_roots hP).mpr hx
    rw [← heq] at h1
    obtain ⟨i, _, h2⟩ := Finset.mem_image.mp (show x ∈ Z from h1)
    exact ⟨i, h2.symm⟩
  · rintro ⟨i, rfl⟩; exact h0 i
  · have h1 := (one_lt_rootMultiplicity_iff_isRoot hP).mpr ⟨h0 i, hi⟩
    rw [← count_roots, ← heq] at h1
    have := Multiset.nodup_iff_count_le_one.mp Z.nodup (y i)
    omega

/-- **Lemma 3.4 (finite problem, real exponent), with `b = a/2`.** Every minimizer `P` of `max_{[0,1]} t^b |P(t)|` has degree
`n` and exactly the `n` simple zeros `y_1 < ... < y_n`, all in `(0, 1)`; the zeros of `b P + t P'` (for `t > 0` these are the
critical points of `t^b P`, see `weight_hasDeriv`) are exactly `t_0 < ... < t_{n-1}`, one in each of
`(0, y_1), ..., (y_{n-1}, y_n)`; `t^b |P|` increases on `[y_n, 1]`; with `t_n = 1` all `n + 1` heights are equal to the minimum
and `(-1)^i P(t_i) > 0`. (The statement also holds for `n = 0`.) -/
theorem lemma_finite_real {b : ℝ} (hb : 0 < b) {n : ℕ} {P : ℝ[X]} (h : IsPolyMin b n P) :
    ∃ (y : Fin n → ℝ) (t : Fin (n + 1) → ℝ), StrictMono y ∧ StrictMono t ∧ P.natDegree = n ∧
      (∀ i, 0 < y i ∧ y i < 1) ∧ 0 < t 0 ∧ t (Fin.last n) = 1 ∧
      (∀ i : Fin n, t i.castSucc < y i ∧ y i < t i.succ) ∧
      (∀ x, P.eval x = 0 ↔ ∃ i, x = y i) ∧ (∀ i, (derivative P).eval (y i) ≠ 0) ∧
      (∀ x, (critPoly b P).eval x = 0 ↔ ∃ i : Fin n, x = t i.castSucc) ∧
      (∀ i, t i ^ b * |P.eval (t i)| = polyConst b n) ∧
      (∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * P.eval (t i)) ∧
      (∀ i : Fin n, (i : ℕ) + 1 = n → StrictMonoOn (fun x : ℝ => x ^ b * |P.eval x|) (Set.Icc (y i) 1)) := by
  obtain ⟨hL, t, ht, ht01, hth, halt⟩ := polyMin_contacts hb h
  have hPc : Continuous fun x : ℝ => P.eval x := SmoothProof.poly_continuous P
  have hP0 : P ≠ 0 := by intro h0; have := h.one; rw [h0] at this; simp at this
  have hDc := critPoly_ne hb h.one
  -- the last contact is `1`
  have hlast : t (Fin.last n) = 1 := by
    by_contra h1
    have hlt : t (Fin.last n) < 1 := lt_of_le_of_ne (ht01 _).2 h1
    refine hDc (SmoothProof.poly_eq_zero_of_roots (critPoly_deg h.deg) ht.injective fun i => ?_)
    exact contact_crit h.le (ht01 i).1 ((ht.monotone (Fin.le_last i)).trans_lt hlt) (hth i)
  -- zeros between the contacts
  have hex : ∀ i : Fin n, ∃ y, t i.castSucc < y ∧ y < t i.succ ∧ P.eval y = 0 := by
    intro i
    have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
    rcases mul_neg_iff.mp (halt i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo' hlt.le hPc.continuousOn ⟨h2, h1⟩
      exact ⟨y, hy.1, hy.2, hy0⟩
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo hlt.le hPc.continuousOn ⟨h1, h2⟩
      exact ⟨y, hy.1, hy.2, hy0⟩
  choose y hy1 hy2 hy0 using hex
  have hy : StrictMono y := by
    intro i j hij
    have : t i.succ ≤ t j.castSucc := ht.monotone (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
    exact (hy2 i).trans_le (this.trans (hy1 j).le)
  have hy01 : ∀ i, 0 < y i ∧ y i < 1 := fun i => ⟨(ht01 _).1.trans (hy1 i), (hy2 i).trans_le (ht01 _).2⟩
  obtain ⟨hdeg, hz, hsimple⟩ := zeros_exact hP0 h.deg hy.injective hy0
  have hcrit0 : ∀ i : Fin n, (critPoly b P).eval (t i.castSucc) = 0 := fun i =>
    contact_crit h.le (ht01 _).1 ((ht Fin.castSucc_lt_succ).trans_le (ht01 i.succ).2) (hth _)
  obtain ⟨_, hcz, _⟩ := zeros_exact hDc (critPoly_deg h.deg)
    (y := fun i : Fin n => t i.castSucc) (fun i j hij => Fin.castSucc_injective n (ht.injective hij)) hcrit0
  -- signs
  have hsign0 : 0 < P.eval (t 0) := by
    by_contra hneg
    push Not at hneg
    have h01 : P.eval 0 = 1 := h.one
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (ht01 0).1.le hPc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (P.eval (t 0)) (P.eval 0) from ⟨hneg, by rw [h01]; exact zero_le_one⟩)
    obtain ⟨i, rfl⟩ := (hz x).mp hx0
    have h2 : t 0 ≤ t i.castSucc := ht.monotone (Fin.zero_le _)
    linarith [hx.2, hy1 i]
  have hsign : ∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * P.eval (t i) := by
    intro i
    induction i using Fin.induction with
    | zero => simpa using hsign0
    | succ i ih =>
      have h1 := halt i
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ, pow_succ]
      rcases neg_one_pow_eq_or ℝ (i : ℕ) with h2 | h2 <;> rw [h2] at ih ⊢ <;> nlinarith
  refine ⟨y, t, hy, ht, hdeg, hy01, (ht01 0).1, hlast, fun i => ⟨hy1 i, hy2 i⟩, hz, hsimple, hcz, hth, hsign, ?_⟩
  -- monotone after the last zero
  intro i hi
  have hsucc : i.succ = Fin.last n := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; exact hi)
  set σ : ℝ := (-1 : ℝ) ^ n with hσ
  have hσ2 : |σ| = 1 := by rw [hσ, abs_pow]; simp
  have hσ0 : σ ≠ 0 := by intro h0; rw [h0] at hσ2; simp at hσ2
  let g : ℝ → ℝ := fun x => σ * (x ^ b * P.eval x)
  have hgc : Continuous g := continuous_const.mul (weight_continuous hb P)
  have hg1 : 0 < g 1 := by
    have h1 := hsign (Fin.last n)
    rw [hlast, Fin.val_last] at h1
    simpa [g] using h1
  have hgy : g (y i) = 0 := by simp [g, hy0 i]
  have hinj : Set.InjOn g (Set.Icc (y i) 1) := by
    have key : ∀ x z : ℝ, y i ≤ x → z ≤ 1 → x < z → g x ≠ g z := by
      intro x z hx hz1 hxz hxe
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (f := g)
        (f' := fun s => σ * (s ^ (b - 1) * (critPoly b P).eval s)) hxz hgc.continuousOn hxe
        (fun s hs => (weight_hasDeriv b P ((hy01 i).1.trans_le (hx.trans hs.1.le))).const_mul σ)
      have hc1 : 0 < c := (hy01 i).1.trans_le (hx.trans hc.1.le)
      have h2 := (mul_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left hσ0)).resolve_left (Real.rpow_pos_of_pos hc1 _).ne'
      obtain ⟨j, rfl⟩ := (hcz c).mp h2
      have h3 : t j.castSucc ≤ t i.castSucc :=
        ht.monotone (by simp only [Fin.le_def, Fin.val_castSucc]; have := j.2; omega)
      linarith [hy1 i, hc.1]
    intro x hx z hz1 hxz
    rcases lt_trichotomy x z with h1 | h1 | h1
    · exact absurd hxz (key x z hx.1 hz1.2 h1)
    · exact h1
    · exact absurd hxz.symm (key z x hz1.1 hx.2 h1)
  have hmono : StrictMonoOn g (Set.Icc (y i) 1) := by
    rcases hgc.continuousOn.strictMonoOn_of_injOn_Icc' (hy01 i).2.le hinj with h1 | h1
    · exact h1
    · have := h1 ⟨le_rfl, (hy01 i).2.le⟩ ⟨(hy01 i).2.le, le_rfl⟩ (hy01 i).2
      rw [hgy] at this; linarith
  refine hmono.congr fun x hx => ?_
  have h1 : 0 ≤ g x := by
    rw [← hgy]; exact hmono.monotoneOn ⟨le_rfl, (hy01 i).2.le⟩ hx hx.1
  have h2 : |g x| = x ^ b * |P.eval x| := by
    simp only [g]
    rw [abs_mul, hσ2, one_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ((hy01 i).1.le.trans hx.1) b)]
  rw [← h2, abs_of_nonneg h1]

/-! ## Kernels and polynomials, real exponent -/

lemma trigValue_eq {a : ℝ} (n : ℕ) (u : ℤ → ℝ) (ξ : ℝ) :
    trigValue a n u ξ = 2 ^ a * (((1 - Real.cos ξ) / 2) ^ (a / 2) *
      |(SmoothProof.polyOfKernel n u).eval ((1 - Real.cos ξ) / 2)|) := by
  rw [SmoothProof.polyOfKernel_eval_half_sub_cos]
  unfold trigValue fourierTransformR
  have h2 : (1 - Real.cos ξ) / 2 = Real.sin (ξ / 2) ^ 2 := by
    have h3 : Real.cos ξ = 2 * Real.cos (ξ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
    rw [h3, Real.cos_sq']; ring
  have h4 : (Real.sin (ξ / 2) ^ 2) ^ (a / 2) = |Real.sin (ξ / 2)| ^ a := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  rw [h2, h4, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

lemma trigValue_le_iff {a S : ℝ} (n : ℕ) (u : ℤ → ℝ) :
    (∀ ξ : ℝ, trigValue a n u ξ ≤ S) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ^ (a / 2) * |(SmoothProof.polyOfKernel n u).eval t| ≤ S / 2 ^ a := by
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  constructor
  · intro h t ht
    have h1 : Real.cos (Real.arccos (1 - 2 * t)) = 1 - 2 * t :=
      Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])
    have h3 := h (Real.arccos (1 - 2 * t))
    rw [trigValue_eq, h1, show (1 - (1 - 2 * t)) / 2 = t by ring] at h3
    rw [le_div_iff₀' h2]; exact h3
  · intro h ξ
    have h3 := h ((1 - Real.cos ξ) / 2) ⟨by linarith [Real.cos_le_one ξ], by linarith [Real.neg_one_le_cos ξ]⟩
    rw [le_div_iff₀' h2] at h3
    rw [trigValue_eq]; exact h3

lemma polyOfKernel_zero {n : ℕ} {u : ℤ → ℝ} (h : IsClass1Kernel n u) : (SmoothProof.polyOfKernel n u).eval 0 = 1 := by
  rw [← SmoothProof.sum_symm_eq_polyOfKernel_eval_zero n u h.symm, h.sum_one]

lemma polyOfKernel_nonneg {n : ℕ} {u : ℤ → ℝ} (h : InKernelClass n .class2 u) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (SmoothProof.polyOfKernel n u).eval t := by
  have h1 : Real.cos (Real.arccos (1 - 2 * t)) = 1 - 2 * t :=
    Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])
  have h2 := transform_nonneg h (Real.arccos (1 - 2 * t))
  have h3 := SmoothProof.polyOfKernel_eval_half_sub_cos n u (Real.arccos (1 - 2 * t))
  rw [h1, show (1 - (1 - 2 * t)) / 2 = t by ring] at h3
  rw [h3]; exact h2

/-- Every polynomial of degree at most `n` with value `1` at `0` comes from a kernel. -/
lemma exists_kernel {n : ℕ} {P : ℝ[X]} (hd : P.natDegree ≤ n) (h1 : P.eval 0 = 1) (cls : KernelClass)
    (hpos : cls = .class2 → ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval t) :
    ∃ u, InKernelClass n cls u ∧ SmoothProof.polyOfKernel n u = P := by
  have hp := SmoothProof.polyOfKernel_kernelFromPolyAux n P hd
  have hsym : ∀ r : ℤ, SmoothProof.kernelFromPolyAux n P (-r) = SmoothProof.kernelFromPolyAux n P r :=
    SmoothProof.kernelFromPolyAux_symm n P
  have hc : IsClass1Kernel n (SmoothProof.kernelFromPolyAux n P) :=
    ⟨SmoothProof.kernelFromPolyAux_supp n P, hsym, by
      rw [SmoothProof.sum_symm_eq_polyOfKernel_eval_zero n _ hsym, hp, h1]⟩
  refine ⟨_, ?_, hp⟩
  cases cls with
  | class1 => exact hc
  | class2 =>
    refine ⟨hc, fun ξ => ?_⟩
    rw [transformC_re hsym]
    have h3 := SmoothProof.polyOfKernel_eval_half_sub_cos n (SmoothProof.kernelFromPolyAux n P) ξ
    rw [hp] at h3
    unfold fourierTransformR
    rw [← h3]
    exact hpos rfl _ ⟨by linarith [Real.cos_le_one ξ], by linarith [Real.neg_one_le_cos ξ]⟩

/-- `C₁(a, n) = 2^a min max t^{a/2} |P(t)|`. -/
lemma finiteConst_class1 {a : ℝ} (ha : 0 < a) (n : ℕ) : finiteConst a n .class1 = 2 ^ a * polyConst (a / 2) n := by
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  apply le_antisymm
  · obtain ⟨P, hP⟩ := exists_polyMin (half_pos ha) n
    obtain ⟨u, hu, hup⟩ := exists_kernel hP.deg hP.one .class1 (by simp)
    refine csInf_le (finiteSet_bddBelow a n _) ⟨u, hu, (trigValue_le_iff n u).mpr fun t ht => ?_⟩
    rw [hup, mul_div_cancel_left₀ _ h2.ne']
    exact hP.le t ht
  · refine le_csInf (finiteSet_nonempty ha.le n _) ?_
    rintro S ⟨u, hu, hS⟩
    rw [← le_div_iff₀' h2]
    exact csInf_le (polySet_bddBelow _ n)
      ⟨_, SmoothProof.polyOfKernel_natDegree_le n u, polyOfKernel_zero hu, (trigValue_le_iff n u).mp hS⟩

/-- **Theorem 3.3, the finite identity:** `C₂(a, 2m) = C₁(a/2, m)²` for every real `a > 0` and `m ≥ 0`. -/
theorem theoremB_finite {a : ℝ} (ha : 0 < a) (m : ℕ) :
    finiteConst a (2 * m) .class2 = finiteConst (a / 2) m .class1 ^ 2 := by
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  have hb : 0 < a / 2 / 2 := by positivity
  rw [finiteConst_class1 (half_pos ha)]
  set b : ℝ := a / 2 / 2 with hbdef
  set L := polyConst b m with hL
  have hpow : ((2 : ℝ) ^ (a / 2) * L) ^ 2 = 2 ^ a * L ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (a / 2)), ← Real.rpow_mul (by norm_num)]
    congr 2; push_cast; ring
  rw [hpow]
  obtain ⟨P, hP⟩ := exists_polyMin hb m
  have hsq : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ^ (a / 2) = (t ^ b) ^ 2 := by
    intro t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1]; congr 1; rw [hbdef]; push_cast; ring
  have hPd : (P ^ 2).natDegree ≤ 2 * m := by
    rw [natDegree_pow]; have := hP.deg; omega
  have hP1 : (P ^ 2).eval 0 = 1 := by rw [eval_pow, hP.one, one_pow]
  apply le_antisymm
  · obtain ⟨u, hu, hup⟩ := exists_kernel hPd hP1 .class2 (fun _ t _ => by rw [eval_pow]; positivity)
    refine csInf_le (finiteSet_bddBelow a _ _) ⟨u, hu, (trigValue_le_iff _ u).mpr fun t ht => ?_⟩
    rw [hup, mul_div_cancel_left₀ _ h2.ne', hsq t ht, eval_pow, abs_pow, ← mul_pow]
    have := hP.le t ht
    have h0 : 0 ≤ t ^ b * |P.eval t| := mul_nonneg (Real.rpow_nonneg ht.1 b) (abs_nonneg _)
    exact pow_le_pow_left₀ h0 this 2
  · refine le_csInf (finiteSet_nonempty ha.le _ _) ?_
    rintro S ⟨u, hu, hS⟩
    by_contra hlt
    push Not at hlt
    rw [← div_lt_iff₀' h2] at hlt
    have hR := (trigValue_le_iff _ u).mp hS
    set R := SmoothProof.polyOfKernel (2 * m) u with hRdef
    obtain ⟨y, t, _, ht, _, hy01, ht0, ht1, hty, hz, _, _, hth, _, _⟩ := lemma_finite_real hb hP
    have htpos : ∀ i, 0 < t i := fun i => ht0.trans_le (ht.monotone (Fin.zero_le i))
    have htle : ∀ i, t i ≤ 1 := fun i => (ht.monotone (Fin.le_last i)).trans ht1.le
    -- the `2m + 1` nodes, peaks and zeros in turn
    let x : Fin (2 * m + 1) → ℝ := fun i =>
      if hi : (i : ℕ) % 2 = 0 then t ⟨(i : ℕ) / 2, by omega⟩ else y ⟨(i : ℕ) / 2, by omega⟩
    have hxe : ∀ i : Fin (2 * m + 1), (hi : (i : ℕ) % 2 = 0) → x i = t ⟨(i : ℕ) / 2, by omega⟩ := fun i hi => dite_eq_left hi
    have hxo : ∀ i : Fin (2 * m + 1), (hi : ¬ (i : ℕ) % 2 = 0) → x i = y ⟨(i : ℕ) / 2, by omega⟩ := fun i hi => dite_eq_right hi
    have hxpos : ∀ i, 0 < x i := by
      intro i
      by_cases hi : (i : ℕ) % 2 = 0
      · rw [hxe i hi]; exact htpos _
      · rw [hxo i hi]; exact (hy01 _).1
    have hxle : ∀ i, x i ≤ 1 := by
      intro i
      by_cases hi : (i : ℕ) % 2 = 0
      · rw [hxe i hi]; exact htle _
      · rw [hxo i hi]; exact (hy01 _).2.le
    have hxmono : StrictMono x := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      by_cases hi : (i : ℕ) % 2 = 0
      · rw [hxe _ (by simpa using hi), hxo _ (by rw [Fin.val_succ]; omega)]
        have h1 := (hty ⟨(i : ℕ) / 2, by omega⟩).1
        have e1 : (⟨((i.castSucc : Fin (2 * m + 1)) : ℕ) / 2, by omega⟩ : Fin (m + 1)) =
            Fin.castSucc ⟨(i : ℕ) / 2, by omega⟩ := Fin.ext (by simp)
        have e2 : (⟨((i.succ : Fin (2 * m + 1)) : ℕ) / 2, by rw [Fin.val_succ]; omega⟩ : Fin m) = ⟨(i : ℕ) / 2, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [e1, e2]; exact h1
      · rw [hxo _ (by simpa using hi), hxe _ (by rw [Fin.val_succ]; omega)]
        have h1 := (hty ⟨(i : ℕ) / 2, by omega⟩).2
        have e1 : (⟨((i.castSucc : Fin (2 * m + 1)) : ℕ) / 2, by rw [Fin.val_castSucc]; omega⟩ : Fin m) = ⟨(i : ℕ) / 2, by omega⟩ :=
          Fin.ext (by simp)
        have e2 : (⟨((i.succ : Fin (2 * m + 1)) : ℕ) / 2, by omega⟩ : Fin (m + 1)) =
            Fin.succ ⟨(i : ℕ) / 2, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [e1, e2]; exact h1
    have heq : R = P ^ 2 := by
      refine SmoothProof.class2_sharp_bound_and_uniqueness (M := L ^ 2) (wt := fun i => x i ^ (a / 2))
        (SmoothProof.polyOfKernel_natDegree_le _ u) hPd (polyOfKernel_zero hu.class1) hP1 hxpos hxmono
        (fun i => Real.rpow_pos_of_pos (hxpos i) _) (fun i hi => ?_) (fun i hi => ?_) (fun i _ => ?_) (fun i _ => ?_)
      · rw [hsq _ ⟨(hxpos i).le, hxle i⟩, eval_pow, ← sq_abs (P.eval (x i)), ← mul_pow, hxe i hi, hth]
      · rw [eval_pow, hxo i hi, (hz _).mpr ⟨_, rfl⟩]; simp
      · exact polyOfKernel_nonneg hu ⟨(hxpos i).le, hxle i⟩
      · have h1 := hR (x i) ⟨(hxpos i).le, hxle i⟩
        rw [abs_of_nonneg (polyOfKernel_nonneg hu ⟨(hxpos i).le, hxle i⟩)] at h1
        exact h1.trans hlt.le
    have h1 := hR 1 ⟨zero_le_one, le_rfl⟩
    have h3 := hth (Fin.last m)
    rw [ht1, Real.one_rpow, one_mul] at h3
    rw [heq, Real.one_rpow, one_mul, eval_pow, abs_pow, h3] at h1
    linarith

/-- **Theorem 3.3 (one function for both classes):** `E₂(a) = 2^a E₁(a/2)²` for every real `a > 0`. -/
theorem theoremB_limit {a : ℝ} (ha : 0 < a) : limitConst a .class2 = 2 ^ a * limitConst (a / 2) .class1 ^ 2 := by
  have hdouble : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have h1 := (theoremA_limit ha .class2).comp hdouble
  have h2 := ((theoremA_limit (half_pos ha) .class1).pow 2).const_mul ((2 : ℝ) ^ a)
  refine tendsto_nhds_unique h1 (h2.congr fun m => ?_)
  simp only [Function.comp]
  rw [theoremB_finite ha m]
  push_cast
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m), mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (a / 2)),
    ← Real.rpow_mul (Nat.cast_nonneg m)]
  have : a / 2 * ((2 : ℕ) : ℝ) = a := by push_cast; ring
  rw [this]; ring

/-- Equation (3.2) of the paper, second half: `n^k C_{k,n,2} → 2^k E₁(k/2)²`. -/
theorem smoothing_limit_class2 (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * sInf {r : ℝ | ∃ u : ℤ → ℝ, InKernelClass n .class2 u ∧ r = smoothingRatio k n u})
      atTop (𝓝 (2 ^ k * limitConst ((k : ℝ) / 2) .class1 ^ 2)) := by
  have h1 := smoothing_limit k hk .class2
  rwa [theoremB_limit (by exact_mod_cast hk), Real.rpow_natCast] at h1

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.lemma_finite_real
#print axioms DiscreteSmoothing.Limit.theoremB_finite
#print axioms DiscreteSmoothing.Limit.theoremB_limit
#print axioms DiscreteSmoothing.Limit.smoothing_limit_class2
