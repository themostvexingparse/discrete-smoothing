import PaperA.LatticeCount
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The number of solutions of a weighted system without solutions at infinity (for Proposition 2.7)

`f_1, ..., f_m` are polynomials in `m` variables with weights `a_i ≥ 1`; `f_i` has weight at most `d_i ≥ 1` and leading form `g_i`; the
`g_i` have only the common zero `0`; at every common zero of the `f_i` the Jacobian is invertible, and there is a common zero. Then
the number `s` of common zeros is finite and `s ∏ a_i = ∏ d_i`.
-/

open MvPolynomial Finset

namespace DiscreteSmoothing.Count

variable {K : Type*} [Field K] {m : ℕ}

/-- The weight. -/
def wt (a : Fin m → ℕ) (β : Fin m →₀ ℕ) : ℕ := ∑ i, β i * a i

lemma wt_eq (a : Fin m → ℕ) (β : Fin m →₀ ℕ) : Finsupp.weight a β = wt a β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; rfl

lemma wt_add (a : Fin m → ℕ) (β γ : Fin m →₀ ℕ) : wt a (β + γ) = wt a β + wt a γ := by
  unfold wt; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [Finsupp.add_apply, add_mul]

lemma wt_single (a : Fin m → ℕ) (i : Fin m) : wt a (Finsupp.single i 1) = a i := by
  unfold wt
  rw [sum_eq_single i (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, zero_mul]) (fun h => absurd (mem_univ i) h),
    Finsupp.single_eq_same, one_mul]

/-- The monomial. -/
noncomputable def mo (K : Type*) [Field K] {m : ℕ} (β : Fin m →₀ ℕ) : MvPolynomial (Fin m) K := monomial β 1

lemma mo_smul (β : Fin m →₀ ℕ) (c : K) : monomial β c = c • mo K β := by unfold mo; rw [smul_monomial, smul_eq_mul, mul_one]

lemma mo_add (β γ : Fin m →₀ ℕ) : mo K (β + γ) = mo K β * mo K γ := by unfold mo; rw [monomial_mul, one_mul]

/-- All monomials have weight at most `N`. -/
def Le (a : Fin m → ℕ) (N : ℕ) (u : MvPolynomial (Fin m) K) : Prop := ∀ β, u.coeff β ≠ 0 → wt a β ≤ N

lemma Le.mul {a : Fin m → ℕ} {N N' : ℕ} {u v : MvPolynomial (Fin m) K} (hu : Le a N u) (hv : Le a N' v) : Le a (N + N') (u * v) := by
  intro β hβ
  rw [coeff_mul] at hβ
  obtain ⟨x, hx, h⟩ := exists_ne_zero_of_sum_ne_zero hβ
  rw [← mem_antidiagonal.mp hx, wt_add]
  exact Nat.add_le_add (hu _ (left_ne_zero_of_mul h)) (hv _ (right_ne_zero_of_mul h))

lemma Le.one (a : Fin m → ℕ) : Le a 0 (1 : MvPolynomial (Fin m) K) := by
  intro β hβ
  rw [coeff_one] at hβ
  have : β = 0 := by by_contra h; exact hβ (ite_eq_right (Ne.symm h))
  rw [this]; simp [wt]

lemma Le.pow {a : Fin m → ℕ} {N : ℕ} {u : MvPolynomial (Fin m) K} (hu : Le a N u) (j : ℕ) : Le a (j * N) (u ^ j) := by
  induction j with
  | zero => rw [pow_zero, zero_mul]; exact Le.one a
  | succ j ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hu

lemma Le.prod {a : Fin m → ℕ} {ι : Type*} (s : Finset ι) {N : ι → ℕ} {u : ι → MvPolynomial (Fin m) K} (hu : ∀ i, Le a (N i) (u i)) :
    Le a (∑ i ∈ s, N i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Le.one a
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi]; exact (hu i).mul ih

lemma exists_Le (a : Fin m → ℕ) (u : MvPolynomial (Fin m) K) : ∃ N, Le a N u :=
  ⟨u.support.sup (wt a), fun β hβ => le_sup (f := wt a) (mem_support_iff.mpr hβ)⟩

/-- A polynomial lies in a subspace that contains its monomials. -/
lemma mem_of_mono {P : Submodule K (MvPolynomial (Fin m) K)} {u : MvPolynomial (Fin m) K} (h : ∀ β, u.coeff β ≠ 0 → mo K β ∈ P) : u ∈ P := by
  rw [u.as_sum]
  exact P.sum_mem fun β hβ => by rw [mo_smul]; exact P.smul_mem _ (h β (mem_support_iff.mp hβ))

section
variable {a d : Fin m → ℕ} {f g : Fin m → MvPolynomial (Fin m) K}

lemma aeval_mo (f : Fin m → MvPolynomial (Fin m) K) (α : Fin m →₀ ℕ) : aeval f (mo K α) = ∏ i, f i ^ α i := by
  unfold mo; rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]

/-- The span of `f^α x^β` with `∑ α_i d_i ≤ N` and `β` of weight less than `M`. -/
noncomputable def Sp (a d : Fin m → ℕ) (f : Fin m → MvPolynomial (Fin m) K) (M N : ℕ) : Submodule K (MvPolynomial (Fin m) K) :=
  Submodule.span K {u | ∃ α β, wt d α ≤ N ∧ wt a β < M ∧ u = aeval f (mo K α) * mo K β}

lemma Sp_mono {M N N' : ℕ} (h : N ≤ N') : Sp a d f M N ≤ Sp a d f M N' :=
  Submodule.span_mono fun _ ⟨α, β, h1, h2, h3⟩ => ⟨α, β, h1.trans h, h2, h3⟩

lemma Sp_mul {M N : ℕ} (i : Fin m) {u : MvPolynomial (Fin m) K} (hu : u ∈ Sp a d f M N) : f i * u ∈ Sp a d f M (N + d i) := by
  have h : Sp a d f M N ≤ (Sp a d f M (N + d i)).comap (LinearMap.mulLeft K (f i)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, β, h1, h2, rfl⟩
    refine Submodule.subset_span ⟨α + Finsupp.single i 1, β, ?_, h2, ?_⟩
    · rw [wt_add, wt_single]; exact Nat.add_le_add_right h1 _
    · rw [LinearMap.mulLeft_apply, mo_add, map_mul]
      have : aeval f (mo K (Finsupp.single i 1)) = f i := by
        have : mo K (Finsupp.single i 1) = X i := rfl
        rw [this, aeval_X]
      rw [this]; ring
  exact h hu

/-- Generation with control of the weights. -/
lemma generate (hd : ∀ i, 0 < d i) (hg : ∀ i, IsWeightedHomogeneous a (g i) (d i)) (hf : ∀ i β, (f i - g i).coeff β ≠ 0 → wt a β < d i)
    {M : ℕ} (hM : ∀ β, M ≤ wt a β → mo K β ∈ Ideal.span (Set.range g)) : ∀ n β, wt a β = n → mo K β ∈ Sp a d f M n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β hβ
    rcases Nat.lt_or_ge n M with hn | hn
    · refine Submodule.subset_span ⟨0, β, by simp [wt], by rw [hβ]; exact hn, ?_⟩
      have : mo K (0 : Fin m →₀ ℕ) = 1 := rfl
      rw [this, map_one, one_mul]
    · obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hM β (by rw [hβ]; exact hn))
      have hT : weightedHomogeneousComponent a n (mo K β) = mo K β := by
        have h1 : mo K β ∈ weightedHomogeneousSubmodule K a n := isWeightedHomogeneous_monomial a β 1 (by rw [wt_eq, hβ])
        rw [weightedHomogeneousComponent_of_mem h1, ite_eq_left rfl]
      rw [← hT, ← hh, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have h2 : h i * g i = ∑ γ ∈ (h i).support, (h i).coeff γ • (mo K γ * g i) := by
        conv_lhs => rw [(h i).as_sum]
        rw [sum_mul]; exact sum_congr rfl fun γ _ => by rw [mo_smul, smul_mul_assoc]
      rw [h2, map_sum]
      refine Submodule.sum_mem _ fun γ _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have h3 : mo K γ * g i ∈ weightedHomogeneousSubmodule K a (wt a γ + d i) :=
        IsWeightedHomogeneous.mul (isWeightedHomogeneous_monomial a γ 1 (wt_eq a γ)) (hg i)
      rw [weightedHomogeneousComponent_of_mem h3]
      split_ifs with hγ
      · have e : mo K γ * g i = f i * mo K γ - mo K γ * (f i - g i) := by ring
        rw [e]
        refine Submodule.sub_mem _ ?_ (mem_of_mono fun β' hβ' => ?_)
        · rw [hγ]; exact Sp_mul i (ih _ (by have := hd i; omega) γ rfl)
        · unfold mo at hβ'
          rw [coeff_monomial_mul'] at hβ'
          split_ifs at hβ' with hle
          · rw [one_mul] at hβ'
            have h4 := hf i _ hβ'
            have h5 : wt a β' = wt a γ + wt a (β' - γ) := by rw [← wt_add, add_tsub_cancel_of_le hle]
            exact Sp_mono (by omega) (ih (wt a β') (by omega) β' rfl)
          · exact absurd rfl hβ'
      · exact Submodule.zero_mem _

/-- Without solutions at infinity all monomials of large weight are in the ideal of the leading forms. -/
lemma large_weight [IsAlgClosed K] (h0 : ∀ x : Fin m → K, (∀ i, eval x (g i) = 0) → x = 0) :
    ∃ M, ∀ β, M ≤ wt a β → mo K β ∈ Ideal.span (Set.range g) := by
  set I := Ideal.span (Set.range g) with hI
  have h1 : ∀ l : Fin m, ∃ n : ℕ, (X l : MvPolynomial (Fin m) K) ^ n ∈ I := fun l => by
    have h2 : (X l : MvPolynomial (Fin m) K) ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I]
      refine mem_vanishingIdeal_iff.mpr fun x hx => ?_
      have h3 : x = 0 := h0 x fun i => by
        have := mem_zeroLocus_iff.mp hx (g i) (Ideal.subset_span ⟨i, rfl⟩)
        simpa [aeval_eq_eval] using this
      rw [h3]; simp
    exact h2
  choose n hn using h1
  refine ⟨∑ l, n l * a l + 1, fun β hβ => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, n l ≤ β l := by
    by_contra hcon
    push Not at hcon
    have : wt a β ≤ ∑ l, n l * a l := sum_le_sum fun l _ => Nat.mul_le_mul_right _ (hcon l).le
    omega
  have e : β = Finsupp.single l (n l) + (β - Finsupp.single l (n l)) :=
    (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hl)).symm
  rw [e, mo_add]
  refine I.mul_mem_right _ ?_
  have : mo K (Finsupp.single l (n l)) = X l ^ n l := by unfold mo; rw [X_pow_eq_monomial]
  rw [this]; exact hn l

end

end DiscreteSmoothing.Count

#print axioms DiscreteSmoothing.Count.generate
#print axioms DiscreteSmoothing.Count.large_weight
