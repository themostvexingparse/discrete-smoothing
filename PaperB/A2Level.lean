import PaperB.A2
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Paper A, Proposition 2.7, Step 1: no zero level

Paper A, Proposition 2.7, Step 1: *Suppose `L = 0`, so every root of `D_Q` is a root of `F_Q`. ... `ord_0(D_Q) = a`,
`ord_ζ(D_Q) = r_i - 1` at each other root `ζ` of `Q` (and `ord_1(D_Q) = b_1` if `e = 1`), so `deg D_Q ≤ m - s`*; this
contradicts `deg D_Q = m + e` when `e = 1`, and for `e = 0` forces every root of `Q` to be `0`.

`a2_step1`: over an algebraically closed field of characteristic zero, with `k ≥ 1`, `h ≥ 1`, `e ∈ {0, 1}`, `m ≥ 1`,
every monic `Q` of degree `m` with `F_Q = D_Q² H + L` (and `H(1) = 0` if `e = 0`) has `L ≠ 0`. The proof is the one of
the paper: the roots of `D_Q`, with multiplicity, form a sub-multiset of the roots of `Q` from which one copy of each
root outside `{0}` (outside `{0, 1}` if `e = 1`) is removed. For `e = 0` we end with `Q(1) ≠ 0` and `F(1) = L = 0`
instead of computing `H` for `Q = t^m`.

`a2`: Steps 1 and 2 together (Paper A, Proposition 2.7, without the count `B`, which is in `PaperA/SolutionCount.lean`).
-/

open Polynomial

namespace PaperB

variable {K : Type*} [Field K] [CharZero K]

lemma X_sub_C_mul_derivative_pow (ρ : K) (a : ℕ) :
    (X - C ρ) * derivative ((X - C ρ) ^ a) = C (a : K) * (X - C ρ) ^ a := by
  cases a with
  | zero => simp
  | succ n =>
    rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
    ring

/-- At a point `ρ` where `D = Q A + (t - ρ) B₀ Q'` and `A(ρ) + a B₀(ρ) ≠ 0` (`a` the multiplicity of `ρ` in `Q`):
`ord_ρ D ≤ ord_ρ Q`. -/
lemma rootMultiplicity_le_of_special {D Q A B₀ : K[X]} {ρ : K} (hQ : Q ≠ 0)
    (hD : D = Q * A + (X - C ρ) * B₀ * derivative Q)
    (hne : A.eval ρ + (rootMultiplicity ρ Q : K) * B₀.eval ρ ≠ 0) :
    rootMultiplicity ρ D ≤ rootMultiplicity ρ Q := by
  set a := rootMultiplicity ρ Q with ha
  set Q₀ := Q /ₘ (X - C ρ) ^ a with hQ₀def
  have hQQ : (X - C ρ) ^ a * Q₀ = Q := pow_mul_divByMonic_rootMultiplicity_eq Q ρ
  have hQ₀ : Q₀.eval ρ ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero ρ hQ
  set E := Q₀ * (A + C (a : K) * B₀) + B₀ * (X - C ρ) * derivative Q₀ with hEdef
  have hDE : D = (X - C ρ) ^ a * E := by
    rw [hD, hEdef]
    conv_lhs => rw [← hQQ]
    rw [derivative_mul]
    have h1 := X_sub_C_mul_derivative_pow ρ a
    linear_combination (B₀ * Q₀) * h1
  have hE : E.eval ρ ≠ 0 := by
    simp only [hEdef, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_mul, add_zero]
    exact mul_ne_zero hQ₀ hne
  have hE0 : E ≠ 0 := fun h => hE (by rw [h, eval_zero])
  rw [hDE, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ρ)) hE0),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero (fun h => hE h), add_zero]

/-- At a root `ρ` of `Q` where `D = Q A + B Q'` and `B(ρ) ≠ 0`: `ord_ρ D ≤ ord_ρ Q - 1`. -/
lemma rootMultiplicity_le_of_root {D Q A B : K[X]} {ρ : K} (hQ : Q ≠ 0) (hroot : Q.IsRoot ρ)
    (hD : D = Q * A + B * derivative Q) (hB : B.eval ρ ≠ 0) (hD0 : D ≠ 0) :
    rootMultiplicity ρ D ≤ rootMultiplicity ρ Q - 1 := by
  set q := rootMultiplicity ρ Q with hqdef
  have hq : 0 < q := (rootMultiplicity_pos hQ).mpr hroot
  by_contra hlt
  have h1 : (X - C ρ) ^ q ∣ D := (le_rootMultiplicity_iff hD0).mp (by omega)
  have h2 : (X - C ρ) ^ q ∣ Q := (le_rootMultiplicity_iff hQ).mp le_rfl
  have h3 : (X - C ρ) ^ q ∣ B * derivative Q := by
    have := dvd_sub h1 (dvd_mul_of_dvd_left h2 A)
    rw [hD] at this
    simpa using this
  have hB0 : B ≠ 0 := fun h => hB (by rw [h, eval_zero])
  have hQ' : derivative Q ≠ 0 := by
    rw [Ne, derivative_eq_zero]
    intro h0
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h0
    rw [← hc, IsRoot, eval_C] at hroot
    exact hQ (by rw [← hc, hroot, C_0])
  have h4 : q ≤ rootMultiplicity ρ (B * derivative Q) := (le_rootMultiplicity_iff (mul_ne_zero hB0 hQ')).mpr h3
  rw [rootMultiplicity_mul (mul_ne_zero hB0 hQ'), rootMultiplicity_eq_zero (fun h => hB h),
    derivative_rootMultiplicity_of_root hroot] at h4
  omega

/-- **Paper A, Proposition 2.7, Step 1.** Over an algebraically closed field of characteristic zero, every solution with
`m ≥ 1` has `L ≠ 0`. -/
theorem a2_step1 [IsAlgClosed K] {k h e m : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) {Q H : K[X]}
    {L : K} (hmon : Q.Monic) (hdeg : Q.natDegree = m) (hs : SolvesWith k h e Q H L) : L ≠ 0 := by
  classical
  intro hL
  set D := Dpoly k h e Q with hDdef
  have hQ0 : Q ≠ 0 := hmon.ne_zero
  have heq : Fpoly k h e Q = D ^ 2 * H := by rw [hs.1, hL, C_0, add_zero]
  have hk0 : ∀ a : ℕ, (k : K) + a * h ≠ 0 := fun a => by exact_mod_cast (show k + a * h ≠ 0 by omega)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hc1 : Q.coeff (m' + 1) = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
  have hc2 : Q.coeff (m' + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  -- the shape of `D` near `0` and `1`, and its degree
  obtain ⟨A, B, B₀, hAB, hB, hBP, hne0, hne1, hcoef⟩ : ∃ A B B₀ : K[X],
      D = Q * A + B * derivative Q ∧ B = (X - C 0) * B₀ ∧
      (∀ ρ : K, ρ ≠ 0 → (e = 0 ∨ ρ ≠ 1) → B.eval ρ ≠ 0) ∧
      (∀ a : ℕ, A.eval 0 + (a : K) * B₀.eval 0 ≠ 0) ∧
      (e = 1 → ∃ B₁ : K[X], B = (X - C 1) * B₁ ∧ ∀ a : ℕ, A.eval 1 + (a : K) * B₁.eval 1 ≠ 0) ∧
      D.coeff (m' + 1 + e) ≠ 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · refine ⟨C (k : K), C (h : K) * X, C (h : K), by simp only [hDdef, Dpoly, ↓reduceIte]; ring,
        by rw [C_0, sub_zero]; ring,
        ?_, ?_, by simp, ?_⟩
      · intro ρ hρ _
        simp only [eval_mul, eval_C, eval_X]
        exact mul_ne_zero (by exact_mod_cast (show h ≠ 0 by omega)) hρ
      · intro a
        simp only [eval_C]
        exact hk0 a
      · have : D = C (k : K) * Q + C (h : K) * (X * derivative Q) := by
          simp only [hDdef, Dpoly, ↓reduceIte]; ring
        rw [this, add_zero, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_derivative, hc1]
        have : (k : K) * 1 + h * (1 * ((m' : K) + 1)) = ((k + h * (m' + 1) : ℕ) : K) := by push_cast; ring
        rw [this]
        exact_mod_cast (show k + h * (m' + 1) ≠ 0 by omega)
    · refine ⟨C ((k + 2 : ℕ) : K) * X - C (k : K), C (h : K) * X * (X - 1), C (h : K) * (X - 1),
        by simp only [hDdef, Dpoly, one_ne_zero, ↓reduceIte]; ring, by rw [C_0, sub_zero]; ring, ?_, ?_, ?_, ?_⟩
      · intro ρ hρ hρ1
        have hρ1' : ρ ≠ 1 := hρ1.resolve_left one_ne_zero
        simp only [eval_mul, eval_C, eval_X, eval_sub, eval_one]
        exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (show h ≠ 0 by omega)) hρ) (sub_ne_zero.mpr hρ1')
      · intro a
        simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one, mul_zero, zero_sub]
        have := hk0 a
        intro h0
        exact this (by linear_combination -h0)
      · intro _
        refine ⟨C (h : K) * X, by rw [C_1]; ring, fun a => ?_⟩
        simp only [eval_sub, eval_mul, eval_C, eval_X, mul_one]
        push_cast
        have : ((k : K) + 2 - k + a * h) = ((2 + a * h : ℕ) : K) := by push_cast; ring
        rw [this]
        exact_mod_cast (show 2 + a * h ≠ 0 by omega)
      · have : D = C ((k + 2 : ℕ) : K) * (X * Q) - C (k : K) * Q + C (h : K) * (X * (X * derivative Q)) -
            C (h : K) * (X * derivative Q) := by
          simp only [hDdef, Dpoly, one_ne_zero, ↓reduceIte]; ring
        have hc2' : Q.coeff (m' + 1 + 1) = 0 := hc2
        rw [this]
        simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative, hc1, hc2']
        intro h0
        have : ((k + 2 + h * (m' + 1) : ℕ) : K) = 0 := by push_cast at h0 ⊢; linear_combination h0
        exact (show k + 2 + h * (m' + 1) ≠ 0 by omega) (by exact_mod_cast this)
  have hD0 : D ≠ 0 := fun h0 => hcoef (by rw [h0, coeff_zero])
  have hdegD : m' + 1 + e ≤ D.natDegree := le_natDegree_of_ne_zero hcoef
  -- `F(ρ) ≠ 0` off `{0, 1}` and off the roots of `Q`
  have hF : ∀ ρ : K, ρ ≠ 0 → (e = 0 ∨ ρ ≠ 1) → Q.eval ρ ≠ 0 → (Fpoly k h e Q).eval ρ ≠ 0 := by
    intro ρ hρ hρ1 hQρ
    simp only [Fpoly, eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hρ) ?_) (pow_ne_zero _ hQρ)
    rcases hρ1 with h0 | h1
    · rw [h0, mul_zero, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (sub_ne_zero.mpr h1)
  -- the multiset bound
  let P : K → Prop := fun ρ => ρ ≠ 0 ∧ (e = 0 ∨ ρ ≠ 1)
  set M := Q.roots - Q.roots.dedup.filter P with hM
  have hle : D.roots ≤ M := by
    rw [Multiset.le_iff_count]
    intro ρ
    rw [count_roots, hM, Multiset.count_sub, count_roots, Multiset.count_filter]
    by_cases hP : P ρ
    · rw [if_pos hP, Multiset.count_dedup]
      by_cases hr : Q.IsRoot ρ
      · rw [if_pos ((mem_roots hQ0).mpr hr)]
        exact rootMultiplicity_le_of_root hQ0 hr hAB (hBP ρ hP.1 hP.2) hD0
      · rw [if_neg (fun h' => hr ((mem_roots hQ0).mp h')), Nat.sub_zero]
        have hDρ : ¬ D.IsRoot ρ := by
          intro hDρ
          apply hF ρ hP.1 hP.2 hr
          rw [heq, eval_mul, eval_pow, hDρ.eq_zero, zero_pow two_ne_zero, zero_mul]
        rw [rootMultiplicity_eq_zero hDρ]
        exact Nat.zero_le _
    · rw [if_neg hP, Nat.sub_zero]
      have hP' : ρ = 0 ∨ (e = 1 ∧ ρ = 1) := by
        by_cases h0 : ρ = 0
        · exact Or.inl h0
        · right
          have : ¬ (e = 0 ∨ ρ ≠ 1) := fun h' => hP ⟨h0, h'⟩
          push Not at this
          exact ⟨by omega, this.2⟩
      rcases hP' with rfl | ⟨he1, rfl⟩
      · exact rootMultiplicity_le_of_special hQ0 (by rw [hAB, hB]) (hne0 _)
      · obtain ⟨B₁, hB₁, hne⟩ := hne1 he1
        exact rootMultiplicity_le_of_special hQ0 (by rw [hAB, hB₁]) (hne _)
  have hcard := Multiset.card_le_card hle
  rw [IsAlgClosed.card_roots_eq_natDegree, hM,
    Multiset.card_sub ((Multiset.filter_le _ _).trans (Multiset.dedup_le _)),
    IsAlgClosed.card_roots_eq_natDegree, hdeg] at hcard
  have hfilt : Multiset.card (Q.roots.dedup.filter P) = 0 ∧ e = 0 := by omega
  obtain ⟨hf0, he0⟩ := hfilt
  -- `e = 0`: `1` is not a root of `Q`, so `F(1) ≠ 0`; but `F(1) = D(1)² H(1) = 0`
  have hQ1 : Q.eval 1 ≠ 0 := by
    intro hq
    have hmem : (1 : K) ∈ Q.roots.dedup.filter P :=
      Multiset.mem_filter.mpr ⟨Multiset.mem_dedup.mpr ((mem_roots hQ0).mpr hq), one_ne_zero, Or.inl he0⟩
    rw [Multiset.card_eq_zero] at hf0
    rw [hf0] at hmem
    exact Multiset.notMem_zero _ hmem
  apply hF 1 one_ne_zero (Or.inl he0) hQ1
  rw [heq, eval_mul, hs.2 he0, mul_zero]

/-- **Paper A, Proposition 2.7, without the count.** Over an algebraically closed field of characteristic zero (for
instance `ℂ`), with `k ≥ 1`, `h ≥ 1`, `e ∈ {0, 1}`, `m ≥ 1`: every solution `Q` (monic of degree `m`, with its `H`, `L`)
has `L ≠ 0`, `Q(0) ≠ 0`, `Q(1) ≠ 0`, `Q` separable, `D_Q` separable, `H` square-free, `H(0) ≠ 0`, and `H(1) ≠ 0` if
`e = 1`. -/
theorem a2 [IsAlgClosed K] {k h e m : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1) (hm : 1 ≤ m) {Q H : K[X]} {L : K}
    (hmon : Q.Monic) (hdeg : Q.natDegree = m) (hs : SolvesWith k h e Q H L) :
    L ≠ 0 ∧ Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0 ∧ Q.Separable ∧ (Dpoly k h e Q).Separable ∧ Squarefree H ∧
      H.eval 0 ≠ 0 ∧ (e = 1 → H.eval 1 ≠ 0) := by
  have hL := a2_step1 hk hh he hm hmon hdeg hs
  exact ⟨hL, a2_step2 hk hh he hs hL⟩

end PaperB

#print axioms PaperB.a2_step1
#print axioms PaperB.a2
