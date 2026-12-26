import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting monomials (for Proposition 2.7)

`Wf a N` is the set of exponents `β ∈ ℕ^m` with `∑ β_i a_i ≤ N`. Up to a shift of `N` its size is `1/∏ a_i` times the size of
`Wf 1 N`.
-/

open Finset Filter Topology

namespace DiscreteSmoothing.Count

variable {m : ℕ}

/-- The exponents of weight at most `N`. -/
def Wf (a : Fin m → ℕ) (N : ℕ) : Finset (Fin m → ℕ) := (Fintype.piFinset fun _ => range (N + 1)).filter fun β => ∑ i, β i * a i ≤ N

lemma mem_Wf {a : Fin m → ℕ} (ha : ∀ i, 0 < a i) {N : ℕ} {β : Fin m → ℕ} : β ∈ Wf a N ↔ ∑ i, β i * a i ≤ N := by
  unfold Wf
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  rw [mem_range]
  have h1 : β i * a i ≤ ∑ i, β i * a i := single_le_sum (f := fun i => β i * a i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h2 : β i ≤ β i * a i := Nat.le_mul_of_pos_right _ (ha i)
  omega

/-- The unweighted count. -/
def Uf (m N : ℕ) : ℕ := (Wf (fun _ : Fin m => 1) N).card

lemma Uf_pos (m N : ℕ) : 1 ≤ Uf m N :=
  card_pos.mpr ⟨0, (mem_Wf fun _ => one_pos).mpr (by simp)⟩

lemma Uf_le (m N : ℕ) : Uf m N ≤ (N + 1) ^ m := by
  refine (card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset]; simp

lemma box_lower {a : Fin m → ℕ} (ha : ∀ i, 0 < a i) (N : ℕ) : Uf m N ≤ (∏ i, a i) * (Wf a N).card := by
  have h : (Wf a N ×ˢ Fintype.piFinset fun i => range (a i)).card = (∏ i, a i) * (Wf a N).card := by
    rw [card_product, Fintype.card_piFinset, mul_comm]; simp
  rw [← h]
  refine card_le_card_of_injOn (fun β => (fun i => β i / a i, fun i => β i % a i)) (fun β hβ => ?_) fun β _ γ _ hbg => ?_
  · have h1 := (mem_Wf fun _ => one_pos).mp (mem_coe.mp hβ)
    refine mem_coe.mpr (mem_product.mpr ⟨(mem_Wf ha).mpr ?_, Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.mod_lt _ (ha i))⟩)
    refine le_trans (sum_le_sum fun i _ => ?_) h1
    rw [mul_one]; exact Nat.div_mul_le_self _ _
  · funext i
    have h1 := congrFun (Prod.ext_iff.mp hbg).1 i
    have h2 := congrFun (Prod.ext_iff.mp hbg).2 i
    simp only at h1 h2
    rw [← Nat.div_add_mod (β i) (a i), h1, h2, Nat.div_add_mod]

lemma box_upper {a : Fin m → ℕ} (ha : ∀ i, 0 < a i) (N : ℕ) : (∏ i, a i) * (Wf a N).card ≤ Uf m (N + ∑ i, a i) := by
  have h : (Wf a N ×ˢ Fintype.piFinset fun i => range (a i)).card = (∏ i, a i) * (Wf a N).card := by
    rw [card_product, Fintype.card_piFinset, mul_comm]; simp
  rw [← h]
  refine card_le_card_of_injOn (fun p i => p.1 i * a i + p.2 i) (fun p hp => ?_) fun p hp q hq hpq => ?_
  · obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
    refine mem_coe.mpr ((mem_Wf fun _ => one_pos).mpr ?_)
    simp only [mul_one]
    rw [sum_add_distrib]
    exact Nat.add_le_add ((mem_Wf ha).mp h1) (sum_le_sum fun i _ => (mem_range.mp (Fintype.mem_piFinset.mp h2 i)).le)
  · have h1 := Fintype.mem_piFinset.mp (mem_product.mp (mem_coe.mp hp)).2
    have h2 := Fintype.mem_piFinset.mp (mem_product.mp (mem_coe.mp hq)).2
    have key : ∀ i, p.1 i = q.1 i ∧ p.2 i = q.2 i := fun i => by
      have h3 := congrFun hpq i
      simp only at h3
      have h4 := mem_range.mp (h1 i)
      have h5 := mem_range.mp (h2 i)
      have e1 : (p.1 i * a i + p.2 i) / a i = p.1 i := by rw [Nat.mul_comm, Nat.mul_add_div (ha i), Nat.div_eq_of_lt h4, add_zero]
      have e2 : (q.1 i * a i + q.2 i) / a i = q.1 i := by rw [Nat.mul_comm, Nat.mul_add_div (ha i), Nat.div_eq_of_lt h5, add_zero]
      have h6 : p.1 i = q.1 i := by rw [← e1, h3, e2]
      rw [h6] at h3
      exact ⟨h6, by omega⟩
    exact Prod.ext (funext fun i => (key i).1) (funext fun i => (key i).2)

/-- Polynomial growth: `P U(N) ≤ Q U(N + c)` for all `N` implies `P ≤ Q`. -/
lemma growth {m P Q c : ℕ} (h : ∀ N, P * Uf m N ≤ Q * Uf m (N + c)) : P ≤ Q := by
  by_contra hPQ
  push Not at hPQ
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have := h 0; have := Uf_pos m 0; nlinarith
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set q : ℝ := (P : ℝ) / Q with hq
  have hq1 : 1 < q := by rw [hq, one_lt_div hQ']; exact_mod_cast hPQ
  have hgeo : ∀ j : ℕ, q ^ j ≤ Uf m (j * c) := by
    intro j
    induction j with
    | zero => rw [pow_zero]; exact_mod_cast Uf_pos m _
    | succ j ih =>
      have h1 : (P : ℝ) * Uf m (j * c) ≤ Q * Uf m (j * c + c) := by exact_mod_cast h (j * c)
      have e : (j + 1) * c = j * c + c := by ring
      rw [pow_succ, e]
      calc q ^ j * q ≤ Uf m (j * c) * q := by gcongr
        _ = (P : ℝ) * Uf m (j * c) / Q := by rw [hq]; ring
        _ ≤ _ := by rw [div_le_iff₀ hQ']; linarith
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt m hq1).const_mul (((c : ℝ) + 1) ^ m)
  rw [mul_zero] at hlim
  obtain ⟨j, hj, hj1⟩ := ((hlim.eventually_lt_const one_pos).and (eventually_ge_atTop 1)).exists
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h2 : (Uf m (j * c) : ℝ) ≤ ((c : ℝ) + 1) ^ m * (j : ℝ) ^ m := by
    have h3 : (Uf m (j * c) : ℝ) ≤ ((j * c : ℕ) + 1 : ℝ) ^ m := by exact_mod_cast Uf_le m (j * c)
    refine h3.trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) c]
  have h4 := (hgeo j).trans h2
  have h5 : 0 < q ^ j := pow_pos (one_pos.trans hq1) j
  rw [mul_div_assoc', div_lt_one h5] at hj
  linarith

/-- The comparison of two weights. -/
lemma compare {a b : Fin m → ℕ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {s t c : ℕ} (h : ∀ N, s * (Wf a N).card ≤ t * (Wf b (N + c)).card) :
    s * ∏ i, b i ≤ t * ∏ i, a i := by
  refine growth (m := m) (c := c + ∑ i, b i) fun N => ?_
  calc s * (∏ i, b i) * Uf m N ≤ s * (∏ i, b i) * ((∏ i, a i) * (Wf a N).card) := Nat.mul_le_mul_left _ (box_lower ha N)
    _ = (∏ i, b i) * (∏ i, a i) * (s * (Wf a N).card) := by ring
    _ ≤ (∏ i, b i) * (∏ i, a i) * (t * (Wf b (N + c)).card) := Nat.mul_le_mul_left _ (h N)
    _ = t * (∏ i, a i) * ((∏ i, b i) * (Wf b (N + c)).card) := by ring
    _ ≤ t * (∏ i, a i) * Uf m (N + (c + ∑ i, b i)) := by rw [← add_assoc]; exact Nat.mul_le_mul_left _ (box_upper hb _)

end DiscreteSmoothing.Count

#print axioms DiscreteSmoothing.Count.compare
