import PaperA.WeightedBezout2
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The number of solutions of a weighted system, conclusion
-/

open MvPolynomial Finset

namespace DiscreteSmoothing.Count

variable {K : Type*} [Field K] {m : ℕ}

/-- A vector of exponents as a finitely supported function. -/
noncomputable def fs (β : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm β

lemma fs_wt (a : Fin m → ℕ) (β : Fin m → ℕ) : wt a (fs β) = ∑ i, β i * a i := rfl

lemma fs_injective : Function.Injective (fs : (Fin m → ℕ) → _) := Finsupp.equivFunOnFinite.symm.injective

lemma exists_fs (β : Fin m →₀ ℕ) : ∃ β', fs β' = β := ⟨Finsupp.equivFunOnFinite β, Finsupp.equivFunOnFinite.symm_apply_apply β⟩

lemma mem_Wf' {a : Fin m → ℕ} (ha : ∀ i, 0 < a i) {N : ℕ} {β : Fin m → ℕ} : β ∈ Wf a N ↔ wt a (fs β) ≤ N := mem_Wf ha

lemma eval_aeval (f : Fin m → MvPolynomial (Fin m) K) (x : Fin m → K) (r : MvPolynomial (Fin m) K) :
    eval x (aeval f r) = eval (fun i => eval x (f i)) r := by
  induction r using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq, eval_C, eval_C]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | mul_X u i hu => rw [map_mul, map_mul, map_mul, hu, aeval_X, eval_X]

lemma sum_mo_zero {T : Finset (Fin m → ℕ)} {g : T → K} (h : ∑ β : T, g β • mo K (fs β.1) = 0) (β : T) : g β = 0 := by
  classical
  have h1 := congrArg (fun u : MvPolynomial (Fin m) K => u.coeff (fs β.1)) h
  beta_reduce at h1
  have h0 : (0 : MvPolynomial (Fin m) K).coeff (fs β.1) = 0 := by simp
  rw [coeff_sum, h0, sum_eq_single β (fun γ _ hγ => ?_) (fun h => absurd (mem_univ β) h)] at h1
  · unfold mo at h1; rwa [coeff_smul, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one] at h1
  · unfold mo; rw [coeff_smul, coeff_monomial, ite_eq_right (fun h => hγ (Subtype.ext (fs_injective h))), smul_zero]

section
variable {a d : Fin m → ℕ} {f g : Fin m → MvPolynomial (Fin m) K} {s : ℕ} {p : Fin s → Fin m → K}

lemma Le_aeval (hf : ∀ i, Le a (d i) (f i)) (α : Fin m →₀ ℕ) : Le a (wt d α) (aeval f (mo K α)) := by
  rw [aeval_mo]; exact Le.prod univ fun i => (hf i).pow (α i)

/-- At most `∏ d_i/∏ a_i` solutions. -/
lemma upper (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) (hf : ∀ i, Le a (d i) (f i)) (hinj : Function.Injective p)
    (hp : ∀ j i, eval (p j) (f i) = 0) (hJ : ∀ j, IsUnit (jac f (p j))) : s * ∏ i, a i ≤ ∏ i, d i := by
  classical
  obtain ⟨b, hb⟩ := interp hinj
  choose c hc using fun j => exists_Le a (b j)
  have h := compare hd ha (s := s) (t := 1) (c := ∑ j, c j) fun N => ?_
  · rwa [one_mul] at h
  let v : (Wf d N) × Fin s → MvPolynomial (Fin m) K := fun x => aeval f (mo K (fs x.1.1)) * b x.2
  let w : Finset (MvPolynomial (Fin m) K) := (Wf a (N + ∑ j, c j)).image fun β => mo K (fs β)
  have hv : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have h1 : ∑ j, aeval f (∑ α : Wf d N, g (α, j) • mo K (fs α.1)) * b j = 0 := by
      rw [← hg, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun j _ => ?_
      rw [map_sum, sum_mul]
      exact sum_congr rfl fun α _ => by rw [map_smul, smul_mul_assoc]
    exact sum_mo_zero (independent hp hJ hb h1 x.2) x.1
  have hw : Set.range v ≤ Submodule.span K (w : Set (MvPolynomial (Fin m) K)) := by
    rintro _ ⟨x, rfl⟩
    refine mem_of_mono fun β hβ => ?_
    obtain ⟨β', rfl⟩ := exists_fs β
    refine Submodule.subset_span (mem_coe.mpr (mem_image.mpr ⟨β', (mem_Wf' ha).mpr ?_, rfl⟩))
    refine (((Le_aeval hf _).mul (hc x.2)) _ hβ).trans ?_
    exact Nat.add_le_add ((mem_Wf' hd).mp x.1.2) (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ x.2))
  have h1 := linearIndependent_le_span' v hv (w : Set (MvPolynomial (Fin m) K)) hw
  simp only [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe, Nat.cast_le] at h1
  rw [one_mul, mul_comm]
  exact h1.trans card_image_le

/-- Every polynomial is a combination of the monomials of bounded weight over the polynomials in the `f_i`. -/
lemma expand (ha : ∀ i, 0 < a i) {M : ℕ} (hgen : ∀ β, mo K β ∈ Sp a d f (M + 1) (wt a β)) (u : MvPolynomial (Fin m) K) :
    ∃ r : Wf a M → MvPolynomial (Fin m) K, u = ∑ x, aeval f (r x) * mo K (fs x.1) := by
  classical
  let P : Submodule K (MvPolynomial (Fin m) K) :=
    { carrier := {u | ∃ r : Wf a M → MvPolynomial (Fin m) K, u = ∑ x, aeval f (r x) * mo K (fs x.1)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨r, rfl⟩ ⟨r', rfl⟩
        exact ⟨r + r', by rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [Pi.add_apply, map_add, add_mul]⟩
      smul_mem' := by
        rintro c _ ⟨r, rfl⟩
        exact ⟨c • r, by rw [smul_sum]; exact sum_congr rfl fun x _ => by rw [Pi.smul_apply, map_smul, smul_mul_assoc]⟩ }
  have h : ∀ N, Sp a d f (M + 1) N ≤ P := fun N => by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, β, _, h2, rfl⟩
    obtain ⟨β', rfl⟩ := exists_fs β
    let x : Wf a M := ⟨β', (mem_Wf' ha).mpr (by omega)⟩
    refine ⟨Pi.single x (mo K α), ?_⟩
    rw [sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, map_zero, zero_mul]) (fun h => absurd (mem_univ x) h), Pi.single_eq_same]
  exact mem_of_mono (P := P) fun β _ => h _ (hgen β)

/-- The determinant trick: a polynomial `r` in the `f_i` with `r(0) = 1` that maps everything into the span of the `b_j`. -/
lemma annihilator [IsAlgClosed K] (ha : ∀ i, 0 < a i) {M : ℕ} (hgen : ∀ β, mo K β ∈ Sp a d f (M + 1) (wt a β))
    (hinj : Function.Injective p) (hp : ∀ j i, eval (p j) (f i) = 0) (hall : ∀ x, (∀ i, eval x (f i) = 0) → ∃ j, x = p j)
    (hJ : ∀ j, IsUnit (jac f (p j))) {b : Fin s → MvPolynomial (Fin m) K} (hb : ∀ i j, eval (p i) (b j) = if i = j then 1 else 0) :
    ∃ (r : MvPolynomial (Fin m) K) (t : Wf a M → Fin s → MvPolynomial (Fin m) K), eval (0 : Fin m → K) r = 1 ∧
      ∀ x, aeval f r * mo K (fs x.1) = ∑ j, aeval f (t x j) * b j := by
  classical
  let e : Wf a M → MvPolynomial (Fin m) K := fun x => mo K (fs x.1)
  let β : Wf a M → MvPolynomial (Fin m) K := fun x => ∑ j, C (eval (p j) (e x)) * b j
  have h1 : ∀ x, ∃ h : Fin m → MvPolynomial (Fin m) K, ∑ l, h l * f l = e x - β x := fun x => by
    refine Ideal.mem_span_range_iff_exists_fun.mp (reduced hinj hp hall hJ fun i => ?_)
    simp only [β, map_sub, map_sum, map_mul, eval_C, hb, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq univ i, ite_eq_left (mem_univ i), sub_self]
  choose h hh using h1
  choose r hr using fun x l => expand ha hgen (h x l)
  let A : Matrix (Wf a M) (Wf a M) (MvPolynomial (Fin m) K) := Matrix.of fun x y => ∑ l, r x l y * X l
  let φ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K := aeval f
  have hA : ∀ x, ∑ y, φ ((1 - A) x y) * e y = β x := fun x => by
    have e1 : ∑ y, φ (A x y) * e y = e x - β x := by
      rw [← hh x]
      have e2 : ∀ y, φ (A x y) * e y = ∑ l, (φ (r x l y) * e y) * f l := fun y => by
        simp only [A, Matrix.of_apply, map_sum, map_mul, sum_mul]
        exact sum_congr rfl fun l _ => by
          have : φ (X l) = f l := aeval_X f l
          rw [this]; ring
      rw [sum_congr rfl fun y _ => e2 y, sum_comm]
      exact sum_congr rfl fun l _ => by rw [← sum_mul, ← hr x l]
    have e3 : ∀ y, φ ((1 - A) x y) * e y = (if x = y then e y else 0) - φ (A x y) * e y := fun y => by
      rw [Matrix.sub_apply, map_sub, sub_mul, Matrix.one_apply]; split_ifs <;> simp
    rw [sum_congr rfl fun y _ => e3 y, sum_sub_distrib, e1, sum_ite_eq univ x, ite_eq_left (mem_univ x)]; ring
  refine ⟨(1 - A).det, fun x j => ∑ y, (1 - A).adjugate x y * C (eval (p j) (e y)), ?_, fun x => ?_⟩
  · have h2 : (eval (0 : Fin m → K)).mapMatrix (1 - A) = 1 := by
      ext x y
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.one_apply, Matrix.one_apply]
      have : eval (0 : Fin m → K) (A x y) = 0 := by simp [A]
      rw [this, sub_zero]; split_ifs <;> simp
    rw [RingHom.map_det, h2, Matrix.det_one]
  · change φ (1 - A).det * e x = ∑ j, φ (∑ y, (1 - A).adjugate x y * C (eval (p j) (e y))) * b j
    have h3 : ∀ z, ∑ y, φ ((1 - A).adjugate x y) * φ ((1 - A) y z) = if x = z then φ (1 - A).det else 0 := fun z => by
      have h4 := congrFun (congrFun (Matrix.adjugate_mul (1 - A)) x) z
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h4
      have h5 := congrArg φ h4
      rw [map_sum] at h5
      rw [sum_congr rfl fun y _ => (map_mul φ _ _).symm, h5]
      split_ifs <;> simp
    calc φ (1 - A).det * e x = ∑ z, (if x = z then φ (1 - A).det else 0) * e z := by
          simp only [ite_mul, zero_mul]; rw [sum_ite_eq univ x, ite_eq_left (mem_univ x)]
      _ = ∑ z, (∑ y, φ ((1 - A).adjugate x y) * φ ((1 - A) y z)) * e z := sum_congr rfl fun z _ => by rw [h3 z]
      _ = ∑ y, φ ((1 - A).adjugate x y) * ∑ z, φ ((1 - A) y z) * e z := by
          simp only [sum_mul, mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
      _ = ∑ y, φ ((1 - A).adjugate x y) * β y := sum_congr rfl fun y _ => by rw [hA y]
      _ = _ := by
          simp only [β, map_sum, map_mul, sum_mul, mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
          have : φ (C (eval (p j) (e y))) = C (eval (p j) (e y)) := by rw [← algebraMap_eq, AlgHom.commutes]
          rw [this]; ring

/-- At least `∏ d_i/∏ a_i` solutions. -/
lemma lower [IsAlgClosed K] (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) {M : ℕ} (hgen : ∀ β, mo K β ∈ Sp a d f (M + 1) (wt a β)) (hs : 0 < s)
    (hinj : Function.Injective p) (hp : ∀ j i, eval (p j) (f i) = 0) (hall : ∀ x, (∀ i, eval x (f i) = 0) → ∃ j, x = p j)
    (hJ : ∀ j, IsUnit (jac f (p j))) : ∏ i, d i ≤ s * ∏ i, a i := by
  classical
  obtain ⟨b, hb⟩ := interp hinj
  obtain ⟨r, t, hr, ht⟩ := annihilator ha hgen hinj hp hall hJ hb
  have hr0 : aeval f r ≠ 0 := fun h => by
    have h1 : eval (p ⟨0, hs⟩) (aeval f r) = eval (0 : Fin m → K) r := by
      have : (fun i => eval (p ⟨0, hs⟩) (f i)) = 0 := funext fun i => hp _ i
      rw [← this]
      exact eval_aeval _ _ _
    rw [h, map_zero, hr] at h1; exact zero_ne_one h1
  choose c hc using fun x : Wf a M × Fin s => exists_Le d (t x.1 x.2)
  have h := compare ha hd (s := 1) (t := s) (c := ∑ x, c x) fun N => ?_
  · rwa [one_mul] at h
  let v : Wf a N → MvPolynomial (Fin m) K := fun β => aeval f r * mo K (fs β.1)
  let w : Finset (MvPolynomial (Fin m) K) := (Wf d (N + ∑ x, c x) ×ˢ (univ : Finset (Fin s))).image fun x => aeval f (mo K (fs x.1)) * b x.2
  have hv : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine sum_mo_zero (mul_left_cancel₀ hr0 ?_)
    rw [mul_zero, ← hg, mul_sum]
    exact sum_congr rfl fun β _ => by rw [mul_smul_comm]
  have hW : ∀ (j : Fin s) (u : MvPolynomial (Fin m) K), Le d (N + ∑ x, c x) u → aeval f u * b j ∈ Submodule.span K (w : Set (MvPolynomial (Fin m) K)) := by
    intro j u hu
    rw [u.as_sum, map_sum, sum_mul]
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [mo_smul, map_smul, smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨α', rfl⟩ := exists_fs α
    exact mem_coe.mpr (mem_image.mpr ⟨(α', j), mem_product.mpr ⟨(mem_Wf' hd).mpr (hu _ (mem_support_iff.mp hα)), mem_univ j⟩, rfl⟩)
  have hSp : Sp a d f (M + 1) N ≤ (Submodule.span K (w : Set (MvPolynomial (Fin m) K))).comap (LinearMap.mulLeft K (aeval f r)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, β, h1, h2, rfl⟩
    obtain ⟨β', rfl⟩ := exists_fs β
    let x : Wf a M := ⟨β', (mem_Wf' ha).mpr (by omega)⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    have e : aeval f r * (aeval f (mo K α) * mo K (fs β')) = ∑ j, aeval f (mo K α * t x j) * b j := by
      rw [mul_left_comm, ht x, mul_sum]; exact sum_congr rfl fun j _ => by rw [map_mul]; ring
    rw [e]
    refine Submodule.sum_mem _ fun j _ => hW j _ ?_
    have h3 : Le d (wt d α) (mo K α) := fun γ hγ => by
      unfold mo at hγ; rw [coeff_monomial] at hγ
      have : α = γ := by by_contra hne; exact hγ (ite_eq_right hne)
      rw [this]
    intro γ hγ
    refine ((h3.mul (hc (x, j))) γ hγ).trans ?_
    exact Nat.add_le_add h1 (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ (x, j)))
  have hw : Set.range v ≤ Submodule.span K (w : Set (MvPolynomial (Fin m) K)) := by
    rintro _ ⟨β, rfl⟩
    exact hSp (Sp_mono ((mem_Wf' ha).mp β.2) (hgen (fs β.1)))
  have h1 := linearIndependent_le_span' v hv (w : Set (MvPolynomial (Fin m) K)) hw
  simp only [Cardinal.mk_fintype, Finset.coe_sort_coe, Fintype.card_coe, Nat.cast_le] at h1
  rw [one_mul]
  refine h1.trans (card_image_le.trans (le_of_eq ?_))
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]

/-- **The number of solutions.** Let `a_i, d_i ≥ 1` be weights and degrees. If the polynomials `f_i` have weight at most `d_i`, their
leading forms `g_i` (weighted homogeneous of weight `d_i`, `f_i - g_i` of smaller weight) have only the common zero `0`, the Jacobian is
invertible at every common zero of the `f_i`, and there is a common zero, then the set of common zeros is finite and its number is
`∏ d_i/∏ a_i`. -/
theorem weighted_count [IsAlgClosed K] (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) (hg : ∀ i, IsWeightedHomogeneous a (g i) (d i))
    (hf : ∀ i β, (f i - g i).coeff β ≠ 0 → wt a β < d i) (h0 : ∀ x : Fin m → K, (∀ i, eval x (g i) = 0) → x = 0)
    (hJ : ∀ x, (∀ i, eval x (f i) = 0) → IsUnit (jac f x)) (hne : ∃ x, ∀ i, eval x (f i) = 0) :
    {x : Fin m → K | ∀ i, eval x (f i) = 0}.Finite ∧ {x : Fin m → K | ∀ i, eval x (f i) = 0}.ncard * ∏ i, a i = ∏ i, d i := by
  classical
  set Z := {x : Fin m → K | ∀ i, eval x (f i) = 0} with hZ
  have hfL : ∀ i, Le a (d i) (f i) := fun i β hβ => by
    by_cases h : (g i).coeff β = 0
    · exact (hf i β (by rwa [coeff_sub, h, sub_zero])).le
    · exact (by rw [← wt_eq]; exact hg i h : wt a β = d i).le
  have hup : ∀ T : Finset (Fin m → K), (T : Set (Fin m → K)) ⊆ Z → T.card * ∏ i, a i ≤ ∏ i, d i := fun T hT => by
    let q : Fin T.card → Fin m → K := fun j => (T.equivFin.symm j).1
    have hq : ∀ j, q j ∈ Z := fun j => hT (T.equivFin.symm j).2
    exact upper ha hd hfL (p := q) (fun i j h => T.equivFin.symm.injective (Subtype.ext h)) (fun j => hq j) fun j => hJ _ (hq j)
  have ha1 : 1 ≤ ∏ i, a i := Nat.succ_le_of_lt (prod_pos fun i _ => ha i)
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf (∏ i, d i + 1)
    have h1 := hup T hT
    rw [hTc] at h1; nlinarith
  refine ⟨hfin, le_antisymm ?_ ?_⟩
  · rw [Set.ncard_eq_toFinset_card Z hfin]; exact hup _ (by simp)
  · obtain ⟨M, hM⟩ := large_weight (a := a) (g := g) h0
    let T := hfin.toFinset
    let q : Fin T.card → Fin m → K := fun j => (T.equivFin.symm j).1
    have hq : ∀ j, q j ∈ Z := fun j => hfin.mem_toFinset.mp (T.equivFin.symm j).2
    rw [Set.ncard_eq_toFinset_card Z hfin]
    refine lower ha hd (M := M) (p := q) (fun β => generate hd hg hf (fun β hβ => hM β (by omega)) _ β rfl) ?_
      (fun i j h => T.equivFin.symm.injective (Subtype.ext h)) (fun j => hq j) (fun x hx => ?_) fun j => hJ _ (hq j)
    · obtain ⟨x, hx⟩ := hne
      exact card_pos.mpr ⟨x, hfin.mem_toFinset.mpr hx⟩
    · exact ⟨T.equivFin ⟨x, hfin.mem_toFinset.mpr hx⟩, by simp [q]⟩

end

end DiscreteSmoothing.Count

#print axioms DiscreteSmoothing.Count.weighted_count
