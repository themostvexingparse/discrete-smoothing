import PaperB.Setup
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Paper A, Proposition 2.7, Steps 1 and 2: the solutions are non-degenerate

Paper A, Proposition 2.7 (complex solution count): *Every complex solution has `L = R_Q(0) ≠ 0`, `m` distinct roots in
`ℂ ∖ {0, 1}`, `d` simple roots of `D_Q`, square-free quotient `H_Q` with `H_Q(0) ≠ 0` (and `H_Q(1) ≠ 0` when `e = 1`)*.

This file: Step 2 (`a2_step2`), over any field of characteristic zero: if `F_Q = D_Q² H + L` with `L ≠ 0` (and
`H(1) = 0` when `e = 0`), then `Q(0) ≠ 0`, `Q(1) ≠ 0`, `Q` is separable, `D_Q` is separable, `H` is square-free,
`H(0) ≠ 0`, and `H(1) ≠ 0` when `e = 1`. Here `k ≥ 1`, `h ≥ 1`, `e ∈ {0, 1}`, and nothing is assumed on `Q` (not even
monic). The proof is the one of the paper, with valuations replaced by divisibility by powers of a polynomial `p`:

* `F - L = D² H` and `F' = W D` with `W = t^{k-1} (t - 1)^e Q^{h-1}`, `W ∣ F`, and `F`, `D` are coprime because
  `F - D² H = L` is a unit;
* if `p² ∣ D` for a non-unit `p`, then `p^{2n} ∣ F - L` gives `p^{2n-1} ∣ W D`, hence `p^{2n-1} ∣ D`, and by induction
  every power of `p` divides `D ≠ 0`, which is absurd (`no_sq_dvd_D`).

Step 1 (`L ≠ 0`) is in `PaperB/A2Level.lean`.

The count `B` of Proposition 2.7 is in `PaperA/SolutionCount.lean` (`DiscreteSmoothing.Count.solution_count`).
-/

open Polynomial

namespace PaperB

variable {K : Type*} [Field K] [CharZero K]

/-- `W_Q = t^{k-1} (t - 1)^e Q^{h-1}`, with `F_Q' = W_Q D_Q`. -/
noncomputable def Wpoly (k h e : ℕ) (Q : K[X]) : K[X] := X ^ (k - 1) * (X - 1) ^ e * Q ^ (h - 1)

lemma derivative_Fpoly {k h e : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (Q : K[X]) :
    derivative (Fpoly k h e Q) = Wpoly k h e Q * Dpoly k h e Q := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  interval_cases e
  · simp only [Fpoly, Wpoly, Dpoly, ↓reduceIte, derivative_mul, derivative_X_pow, derivative_pow, derivative_sub,
      derivative_X, derivative_one, derivative_C, sub_zero, mul_one, Nat.add_sub_cancel, mul_zero, pow_zero,
      zero_mul, zero_add, one_mul]
    simp only [map_natCast]
    push_cast
    ring
  · simp only [Fpoly, Wpoly, Dpoly, one_ne_zero, ↓reduceIte, derivative_mul, derivative_X_pow, derivative_pow,
      derivative_sub, derivative_X, derivative_one, derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
    simp only [map_natCast, map_sub]
    push_cast
    ring

lemma Fpoly_eq_W_mul {k h e : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (Q : K[X]) :
    Fpoly k h e Q = Wpoly k h e Q * (X * (X - 1) ^ e * Q) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  interval_cases e <;> simp only [Fpoly, Wpoly, Nat.add_sub_cancel] <;> ring

lemma eval_zero_Fpoly {k h e : ℕ} (hk : 1 ≤ k) (Q : K[X]) : (Fpoly k h e Q).eval 0 = 0 := by
  simp [Fpoly, zero_pow (show k ≠ 0 by omega)]

/-- If `p` is irreducible and divides `D` and `D'`, then `p² ∣ D` (characteristic zero). -/
lemma sq_dvd_of_dvd_derivative {p D : K[X]} (hp : Irreducible p) (h1 : p ∣ D) (h2 : p ∣ derivative D) :
    p ^ 2 ∣ D := by
  obtain ⟨E, rfl⟩ := h1
  rw [derivative_mul] at h2
  have h3 : p ∣ derivative p * E := by
    have : p ∣ p * derivative E := dvd_mul_right p _
    have := dvd_sub h2 this
    simpa using this
  rcases hp.prime.dvd_or_dvd h3 with h4 | h4
  · exfalso
    have hdeg : p.natDegree ≠ 0 := by
      intro h0
      exact hp.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
        rw [degree_eq_natDegree hp.ne_zero, h0]; rfl))
    have hd0 : derivative p ≠ 0 := by rw [Ne, derivative_eq_zero]; exact hdeg
    have := natDegree_le_of_dvd h4 hd0
    have := natDegree_derivative_lt hdeg
    omega
  · rw [pow_two]
    exact mul_dvd_mul_left p h4

section Step2

variable {k h e : ℕ} {Q H : K[X]} {L : K}

/-- `F` and `D` are coprime when `L ≠ 0`. -/
lemma isCoprime_F_D (hs : SolvesWith k h e Q H L) (hL : L ≠ 0) : IsCoprime (Fpoly k h e Q) (Dpoly k h e Q) := by
  refine ⟨C L⁻¹, -(C L⁻¹ * Dpoly k h e Q * H), ?_⟩
  have e1 := hs.1
  have e2 : C L⁻¹ * C L = (1 : K[X]) := by rw [← C_mul, inv_mul_cancel₀ hL, C_1]
  rw [e1]
  linear_combination e2

lemma D_ne_zero (hk : 1 ≤ k) (hs : SolvesWith k h e Q H L) (hL : L ≠ 0) : Dpoly k h e Q ≠ 0 := by
  intro h0
  have hc := isCoprime_F_D hs hL
  rw [h0, isCoprime_zero_right, Polynomial.isUnit_iff] at hc
  obtain ⟨r, hr, hrF⟩ := hc
  have := eval_zero_Fpoly (h := h) (e := e) hk Q
  rw [← hrF, eval_C] at this
  exact hr.ne_zero this

/-- **No square factor of `D`.** -/
lemma no_sq_dvd_D (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hs : SolvesWith k h e Q H L) (hL : L ≠ 0) {p : K[X]}
    (hp : ¬ IsUnit p) (hp2 : p ^ 2 ∣ Dpoly k h e Q) : False := by
  set D := Dpoly k h e Q with hDdef
  set W := Wpoly k h e Q with hWdef
  have hD0 : D ≠ 0 := D_ne_zero hk hs hL
  have hFL : Fpoly k h e Q - C L = D ^ 2 * H := by rw [hs.1]; ring
  have hder : derivative (Fpoly k h e Q - C L) = W * D := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_Fpoly hk hh he]
  have hWD : IsCoprime W D :=
    (isCoprime_F_D hs hL).of_isCoprime_of_dvd_left ⟨_, Fpoly_eq_W_mul hk hh he Q⟩
  have hWp : IsCoprime W p := hWD.of_isCoprime_of_dvd_right ((dvd_pow_self p two_ne_zero).trans hp2)
  have hall : ∀ n : ℕ, p ^ (n + 2) ∣ D := by
    intro n
    induction n with
    | zero => simpa using hp2
    | succ n ih =>
      have h1 : p ^ (2 * (n + 2)) ∣ Fpoly k h e Q - C L := by
        rw [hFL, pow_mul', ]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ih 2) H
      have h2 := pow_sub_one_dvd_derivative_of_pow_dvd h1
      rw [hder] at h2
      have h3 : p ^ (2 * (n + 2) - 1) ∣ D := (hWp.pow_right.symm).dvd_of_dvd_mul_left h2
      exact (pow_dvd_pow p (by omega)).trans h3
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hD0 (zero_dvd_iff.mp (by simpa using hall 0))
  have hpdeg : 1 ≤ p.natDegree := by
    refine Nat.one_le_iff_ne_zero.mpr (fun h0 => hp (isUnit_iff_degree_eq_zero.mpr ?_))
    rw [degree_eq_natDegree hp0, h0]; rfl
  have := natDegree_le_of_dvd (hall D.natDegree) hD0
  rw [natDegree_pow] at this
  nlinarith

/-- **Paper A, Proposition 2.7, Step 2.** Over a field of characteristic zero, with `k ≥ 1`, `h ≥ 1`, `e ∈ {0, 1}`:
if `F_Q = D_Q² H + L` (and `H(1) = 0` when `e = 0`) with `L ≠ 0`, then `Q(0) ≠ 0`, `Q(1) ≠ 0`, `Q` and `D_Q` are
separable, `H` is square-free, `H(0) ≠ 0`, and `H(1) ≠ 0` when `e = 1`. -/
theorem a2_step2 (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hs : SolvesWith k h e Q H L) (hL : L ≠ 0) :
    Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0 ∧ Q.Separable ∧ (Dpoly k h e Q).Separable ∧ Squarefree H ∧ H.eval 0 ≠ 0 ∧
      (e = 1 → H.eval 1 ≠ 0) := by
  set D := Dpoly k h e Q with hDdef
  set F := Fpoly k h e Q with hFdef
  have heq : F = D ^ 2 * H + C L := hs.1
  have hev : ∀ ρ : K, F.eval ρ = D.eval ρ ^ 2 * H.eval ρ + L := by
    intro ρ; rw [heq]; simp
  have hF0 : F.eval 0 = 0 := eval_zero_Fpoly hk Q
  have hcop := isCoprime_F_D hs hL
  have hD0 : D ≠ 0 := D_ne_zero hk hs hL
  have hFL : F - C L = D ^ 2 * H := by rw [heq]; ring
  have hder : derivative (F - C L) = Wpoly k h e Q * D := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_Fpoly hk hh he]
  have hWD : IsCoprime (Wpoly k h e Q) D :=
    hcop.of_isCoprime_of_dvd_left ⟨_, Fpoly_eq_W_mul hk hh he Q⟩
  -- `D = B Q' + Q A`
  obtain ⟨A, B, hAB, hB⟩ : ∃ A B : K[X], D = B * derivative Q + Q * A ∧ B.eval 0 = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · exact ⟨C (k : K), C (h : K) * X, by simp only [hDdef, Dpoly, ↓reduceIte]; ring, by simp⟩
    · exact ⟨C ((k + 2 : ℕ) : K) * X - C (k : K), C (h : K) * X * (X - 1),
        by simp only [hDdef, Dpoly, one_ne_zero, ↓reduceIte]; ring, by simp⟩
  have hDQ0 : Q.eval 0 = 0 → D.eval 0 = 0 := by
    intro hq; rw [hAB]; simp [hq, hB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Q(0) ≠ 0`
    intro hq
    have := hev 0
    rw [hF0, hDQ0 hq] at this
    exact hL (by linear_combination -this)
  · -- `Q(1) ≠ 0`
    intro hq
    have := hev 1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · rw [hs.2 rfl] at this
      have hF1 : F.eval 1 = 0 := by
        simp [hFdef, Fpoly, hq, zero_pow (show h ≠ 0 by omega)]
      rw [hF1] at this
      exact hL (by linear_combination -this)
    · have hF1 : F.eval 1 = 0 := by simp [hFdef, Fpoly]
      have hD1 : D.eval 1 = 0 := by
        simp [hDdef, Dpoly, hq]
      rw [hF1, hD1] at this
      exact hL (by linear_combination -this)
  · -- `Q` separable
    rw [separable_def]
    have hQD : IsCoprime Q D :=
      hcop.of_isCoprime_of_dvd_left (by
        show Q ∣ Fpoly k h e Q
        unfold Fpoly
        exact dvd_mul_of_dvd_right (dvd_pow_self Q (by omega)) _)
    rw [hAB] at hQD
    exact (hQD.of_add_mul_left_right).of_mul_right_right
  · -- `D` separable
    rw [separable_def]
    apply isCoprime_of_irreducible_dvd (fun h0 => hD0 h0.1)
    intro p hp h1 h2
    exact no_sq_dvd_D hk hh he hs hL hp.not_isUnit (sq_dvd_of_dvd_derivative hp h1 h2)
  · -- `H` square-free
    intro x hx
    by_contra hxu
    have hH0 : H ≠ 0 := by
      rintro rfl
      have := hev 0
      rw [hF0, eval_zero, mul_zero, zero_add] at this
      exact hL this.symm
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_dvd_iff] at hx
      exact hH0 hx
    obtain ⟨p, hp, hpx⟩ := WfDvdMonoid.exists_irreducible_factor hxu hx0
    have hp2 : p ^ 2 ∣ H := (pow_two p ▸ mul_dvd_mul hpx hpx).trans hx
    have hpH : p ∣ H := (dvd_pow_self p two_ne_zero).trans hp2
    have hpH' : p ∣ derivative H := by
      have := pow_sub_one_dvd_derivative_of_pow_dvd hp2
      simpa using this
    have hpWD : p ∣ Wpoly k h e Q * D := by
      rw [← hder, hFL, derivative_mul]
      exact dvd_add (dvd_mul_of_dvd_right hpH _) (dvd_mul_of_dvd_right hpH' _)
    rcases hp.prime.dvd_or_dvd hpWD with hW | hD
    · -- `p ∣ W ∣ F` and `p ∣ D² H = F - L`, so `p ∣ L`
      have hpF : p ∣ F := hW.trans ⟨_, Fpoly_eq_W_mul hk hh he Q⟩
      have hpFL : p ∣ F - C L := by rw [hFL]; exact dvd_mul_of_dvd_right hpH _
      have hpL : p ∣ C L := by simpa using dvd_sub hpF hpFL
      exact hp.not_isUnit (isUnit_of_dvd_unit hpL (isUnit_C.mpr (IsUnit.mk0 L hL)))
    · -- `p ∣ D` and `p ∣ H`: `p³ ∣ F - L`, so `p² ∣ W D`, so `p² ∣ D`
      have h3 : p ^ 3 ∣ F - C L := by
        rw [hFL, show p ^ 3 = p ^ 2 * p by ring]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd hD 2) hpH
      have h4 := pow_sub_one_dvd_derivative_of_pow_dvd h3
      rw [hder] at h4
      have hWp : IsCoprime (Wpoly k h e Q) p := hWD.of_isCoprime_of_dvd_right hD
      have h5 : p ^ 2 ∣ D := (hWp.pow_right.symm).dvd_of_dvd_mul_left h4
      exact no_sq_dvd_D hk hh he hs hL hp.not_isUnit h5
  · -- `H(0) ≠ 0`
    intro hH
    have := hev 0
    rw [hF0, hH, mul_zero, zero_add] at this
    exact hL this.symm
  · -- `H(1) ≠ 0` for `e = 1`
    rintro rfl hH
    have := hev 1
    have hF1 : F.eval 1 = 0 := by simp [hFdef, Fpoly]
    rw [hF1, hH, mul_zero, zero_add] at this
    exact hL this.symm

end Step2

end PaperB

#print axioms PaperB.a2_step2
