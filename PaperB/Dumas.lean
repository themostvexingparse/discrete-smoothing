import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Newton polygons and factorizations over `ℤ` (Dumas)

For a prime `p` and `L ≥ 1`, `δ ∈ ℤ` give the term `c X^j` the weight `L v_p(c) - δ j`. The weights of the first and the last term of
least weight are additive under multiplication. If the least weight of `f = g h` is attained at `i₀` and `i₀ + L`, and `gcd(L, δ) = 1`,
then one factor has terms of least weight at two places whose distance is at least `L`: the edge lies in one factor.
-/

open Polynomial Finset

namespace PaperB.Dumas

variable (p : ℕ) (L δ : ℤ)

/-- The weight of the term number `j`. -/
noncomputable def om (u : ℤ[X]) (j : ℕ) : ℤ := L * (padicValInt p (u.coeff j) : ℤ) - δ * j

/-- `a` is the first place of least weight. -/
def First (u : ℤ[X]) (a : ℕ) : Prop := u.coeff a ≠ 0 ∧ ∀ j, u.coeff j ≠ 0 → om p L δ u a ≤ om p L δ u j ∧ (j < a → om p L δ u a < om p L δ u j)

/-- `b` is the last place of least weight. -/
def Last (u : ℤ[X]) (b : ℕ) : Prop := u.coeff b ≠ 0 ∧ ∀ j, u.coeff j ≠ 0 → om p L δ u b ≤ om p L δ u j ∧ (b < j → om p L δ u b < om p L δ u j)

variable {p L δ}

lemma exists_first {u : ℤ[X]} (hu : u ≠ 0) : ∃ a, First p L δ u a := by
  obtain ⟨m, hm, hmin⟩ := u.support.exists_min_image (om p L δ u) (nonempty_support_iff.mpr hu)
  let S := u.support.filter fun j => om p L δ u j = om p L δ u m
  have hS : S.Nonempty := ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.mp (S.min'_mem hS)
  refine ⟨S.min' hS, mem_support_iff.mp h1, fun j hj => ?_⟩
  have h3 := hmin j (mem_support_iff.mpr hj)
  refine ⟨by rw [h2]; exact h3, fun hlt => ?_⟩
  rw [h2]
  refine lt_of_le_of_ne h3 fun h4 => ?_
  have := S.min'_le j (mem_filter.mpr ⟨mem_support_iff.mpr hj, h4.symm⟩)
  omega

lemma exists_last {u : ℤ[X]} (hu : u ≠ 0) : ∃ b, Last p L δ u b := by
  obtain ⟨m, hm, hmin⟩ := u.support.exists_min_image (om p L δ u) (nonempty_support_iff.mpr hu)
  let S := u.support.filter fun j => om p L δ u j = om p L δ u m
  have hS : S.Nonempty := ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.mp (S.max'_mem hS)
  refine ⟨S.max' hS, mem_support_iff.mp h1, fun j hj => ?_⟩
  have h3 := hmin j (mem_support_iff.mpr hj)
  refine ⟨by rw [h2]; exact h3, fun hlt => ?_⟩
  rw [h2]
  refine lt_of_le_of_ne h3 fun h4 => ?_
  have := S.le_max' j (mem_filter.mpr ⟨mem_support_iff.mpr hj, h4.symm⟩)
  omega

/-- A sum with one term of smallest valuation. -/
lemma val_sum [hp : Fact p.Prime] {ι : Type*} [DecidableEq ι] {s : Finset ι} {t : ι → ℤ} {i : ι} (hi : i ∈ s) (h0 : t i ≠ 0)
    (h : ∀ j ∈ s, j ≠ i → t j ≠ 0 → padicValInt p (t i) < padicValInt p (t j)) :
    ∑ j ∈ s, t j ≠ 0 ∧ padicValInt p (∑ j ∈ s, t j) = padicValInt p (t i) := by
  set v := padicValInt p (t i) with hv
  have h1 : (p : ℤ) ^ (v + 1) ∣ ∑ j ∈ s.erase i, t j := dvd_sum fun j hj => by
    by_cases hj0 : t j = 0
    · rw [hj0]; exact dvd_zero _
    · exact (padicValInt_dvd_iff _ _).mpr (Or.inr (h j (mem_of_mem_erase hj) (ne_of_mem_erase hj) hj0))
  have h2 : ¬ (p : ℤ) ^ (v + 1) ∣ t i := fun hd => by
    have := ((padicValInt_dvd_iff _ _).mp hd).resolve_left h0; omega
  have h3 : ∑ j ∈ s, t j = t i + ∑ j ∈ s.erase i, t j := (add_sum_erase _ _ hi).symm
  have h4 : ¬ (p : ℤ) ^ (v + 1) ∣ ∑ j ∈ s, t j := fun hd => by rw [h3] at hd; exact h2 ((Int.dvd_add_left h1).mp hd)
  have h5 : (p : ℤ) ^ v ∣ ∑ j ∈ s, t j := by
    rw [h3]
    exact dvd_add ((padicValInt_dvd_iff _ _).mpr (Or.inr le_rfl)) ((pow_dvd_pow _ (Nat.le_succ v)).trans h1)
  have h6 : ∑ j ∈ s, t j ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  refine ⟨h6, le_antisymm ?_ (((padicValInt_dvd_iff _ _).mp h5).resolve_left h6)⟩
  by_contra hcon
  exact h4 ((padicValInt_dvd_iff _ _).mpr (Or.inr (by omega)))

section
variable [hp : Fact p.Prime] {g h : ℤ[X]}

lemma om_mul {i j : ℕ} (hi : g.coeff i ≠ 0) (hj : h.coeff j ≠ 0) :
    L * (padicValInt p (g.coeff i * h.coeff j) : ℤ) - δ * ((i + j : ℕ) : ℤ) = om p L δ g i + om p L δ h j := by
  unfold om; rw [padicValInt.mul hi hj]; push_cast; ring

variable (hL : 0 < L)
include hL

/-- The product at the sum of the two places. -/
lemma at_sum {a a' : ℕ} (ha : g.coeff a ≠ 0) (ha' : h.coeff a' ≠ 0)
    (hlt : ∀ i j, i + j = a + a' → (i, j) ≠ (a, a') → g.coeff i ≠ 0 → h.coeff j ≠ 0 → om p L δ g a + om p L δ h a' < om p L δ g i + om p L δ h j) :
    (g * h).coeff (a + a') ≠ 0 ∧ padicValInt p ((g * h).coeff (a + a')) = padicValInt p (g.coeff a) + padicValInt p (h.coeff a') ∧
      om p L δ (g * h) (a + a') = om p L δ g a + om p L δ h a' := by
  have h1 := val_sum (p := p) (s := antidiagonal (a + a')) (t := fun x => g.coeff x.1 * h.coeff x.2) (i := (a, a')) (mem_antidiagonal.mpr rfl)
    (mul_ne_zero ha ha') fun x hx hne hx0 => by
      have hx' := mem_antidiagonal.mp hx
      have h2 := left_ne_zero_of_mul hx0
      have h3 := right_ne_zero_of_mul hx0
      have h4 := hlt x.1 x.2 hx' (fun h => hne h) h2 h3
      rw [← om_mul ha ha', ← om_mul h2 h3, hx'] at h4
      have h5 : L * (padicValInt p (g.coeff a * h.coeff a') : ℤ) < L * (padicValInt p (g.coeff x.1 * h.coeff x.2) : ℤ) := by linarith
      exact_mod_cast lt_of_mul_lt_mul_left h5 hL.le
  rw [← coeff_mul] at h1
  refine ⟨h1.1, by rw [h1.2]; exact padicValInt.mul ha ha', ?_⟩
  rw [← om_mul ha ha']; unfold om; rw [h1.2]

/-- Every weight in the product is at least the sum of two weights in the factors. -/
lemma om_ge {n : ℕ} (hn : (g * h).coeff n ≠ 0) : ∃ i j, i + j = n ∧ g.coeff i ≠ 0 ∧ h.coeff j ≠ 0 ∧
      om p L δ g i + om p L δ h j ≤ om p L δ (g * h) n := by
  by_contra hcon
  push Not at hcon
  -- all products are divisible by a higher power of `p`
  set v := padicValInt p ((g * h).coeff n) with hv
  have h1 : (p : ℤ) ^ (v + 1) ∣ (g * h).coeff n := by
    rw [coeff_mul]
    refine dvd_sum fun x hx => ?_
    by_cases hx0 : g.coeff x.1 * h.coeff x.2 = 0
    · rw [hx0]; exact dvd_zero _
    have h2 := left_ne_zero_of_mul hx0
    have h3 := right_ne_zero_of_mul hx0
    have hx' := mem_antidiagonal.mp hx
    have h4 := hcon x.1 x.2 hx' h2 h3
    rw [← om_mul h2 h3, hx'] at h4
    unfold om at h4
    have h5 : L * (v : ℤ) < L * (padicValInt p (g.coeff x.1 * h.coeff x.2) : ℤ) := by linarith
    have h6 : v < padicValInt p (g.coeff x.1 * h.coeff x.2) := by exact_mod_cast lt_of_mul_lt_mul_left h5 hL.le
    exact (padicValInt_dvd_iff _ _).mpr (Or.inr h6)
  have := ((padicValInt_dvd_iff _ _).mp h1).resolve_left hn
  omega

/-- **Dumas' lemma.** Let `f = g h`, and let the least weight of `f` be attained at `i₀` and at `i₁`, with `gcd(L, δ) = 1`. Then the first and
last places `a, b` of `g` and `a', b'` of `h` satisfy `a + a' ≤ i₀`, `i₁ ≤ b + b'`, and `L` divides `b - a` and `b' - a'`. So for
`i₀ < i₁` one of `b - a`, `b' - a'` is at least `L`. -/
theorem dumas (hcop : IsCoprime L δ) (hg : g ≠ 0) (hh : h ≠ 0) {i₀ i₁ : ℕ} (h0 : (g * h).coeff i₀ ≠ 0) (h1 : (g * h).coeff i₁ ≠ 0)
    (heq : om p L δ (g * h) i₀ = om p L δ (g * h) i₁) (hmin : ∀ j, (g * h).coeff j ≠ 0 → om p L δ (g * h) i₀ ≤ om p L δ (g * h) j) :
    ∃ a b a' b' : ℕ, First p L δ g a ∧ Last p L δ g b ∧ First p L δ h a' ∧ Last p L δ h b' ∧ a + a' ≤ i₀ ∧ i₁ ≤ b + b' ∧
      L ∣ (b : ℤ) - a ∧ L ∣ (b' : ℤ) - a' ∧ a ≤ b ∧ a' ≤ b' ∧
      padicValInt p ((g * h).coeff (a + a')) = padicValInt p (g.coeff a) + padicValInt p (h.coeff a') ∧
      om p L δ (g * h) (a + a') = om p L δ (g * h) i₀ := by
  obtain ⟨a, ha⟩ := exists_first (p := p) (L := L) (δ := δ) hg
  obtain ⟨b, hb⟩ := exists_last (p := p) (L := L) (δ := δ) hg
  obtain ⟨a', ha'⟩ := exists_first (p := p) (L := L) (δ := δ) hh
  obtain ⟨b', hb'⟩ := exists_last (p := p) (L := L) (δ := δ) hh
  have e1 : om p L δ g a = om p L δ g b := le_antisymm (ha.2 b hb.1).1 (hb.2 a ha.1).1
  have e2 : om p L δ h a' = om p L δ h b' := le_antisymm (ha'.2 b' hb'.1).1 (hb'.2 a' ha'.1).1
  have hdiv : ∀ {u : ℤ[X]} {c d : ℕ}, om p L δ u c = om p L δ u d → L ∣ (d : ℤ) - c := fun {u c d} h => by
    unfold om at h
    have h2 : L ∣ δ * ((d : ℤ) - c) := ⟨(padicValInt p (u.coeff d) : ℤ) - padicValInt p (u.coeff c), by linear_combination h⟩
    exact hcop.dvd_of_dvd_mul_left h2
  have hab : ∀ {u : ℤ[X]} {c d : ℕ}, First p L δ u c → Last p L δ u d → c ≤ d := fun {u c d} hc hd => by
    by_contra hlt
    push Not at hlt
    have := (hc.2 d hd.1).2 hlt
    have := (hd.2 c hc.1).1
    omega
  obtain ⟨s1, s2, s3⟩ := at_sum (p := p) (δ := δ) hL ha.1 ha'.1 fun i j hij hne hgi hhj => by
    have h3 := ha.2 i hgi
    have h4 := ha'.2 j hhj
    rcases lt_trichotomy i a with h5 | h5 | h5
    · have := h3.2 h5; have := h4.1; omega
    · exact absurd (Prod.ext h5 (by simp only; omega)) hne
    · have := h4.2 (by omega); have := h3.1; omega
  have hW : om p L δ (g * h) i₀ = om p L δ g a + om p L δ h a' := by
    refine le_antisymm (by rw [← s3]; exact hmin _ s1) ?_
    obtain ⟨i, j, _, hgi, hhj, hle⟩ := om_ge (p := p) (δ := δ) hL h0
    have := (ha.2 i hgi).1; have := (ha'.2 j hhj).1; omega
  refine ⟨a, b, a', b', ha, hb, ha', hb', ?_, ?_, hdiv e1, hdiv e2, hab ha hb, hab ha' hb', s2, by rw [s3, hW]⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, j, hij, hgi, hhj, hle⟩ := om_ge (p := p) (δ := δ) hL h0
    rw [hW] at hle
    have h3 := ha.2 i hgi
    have h4 := ha'.2 j hhj
    rcases Nat.lt_or_ge i a with h5 | h5
    · have := h3.2 h5; omega
    · have := h4.2 (by omega); omega
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, j, hij, hgi, hhj, hle⟩ := om_ge (p := p) (δ := δ) hL h1
    rw [← heq, hW, e1, e2] at hle
    have h3 := hb.2 i hgi
    have h4 := hb'.2 j hhj
    rcases Nat.lt_or_ge b i with h5 | h5
    · have := h3.2 h5; omega
    · have := h4.2 (by omega); omega

end

end PaperB.Dumas

#print axioms PaperB.Dumas.dumas
