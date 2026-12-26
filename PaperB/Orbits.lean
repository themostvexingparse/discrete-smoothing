import Mathlib

/-!
# Orbits and eliminants (Paper B, Lemma 2.1)

`Qb` is an algebraic closure of `ℚ`, `G = Gal(Qb/ℚ)`, and `G` acts on a type `P` of points.

* `ncard_orbit`: the orbit of `x ∈ Qb` has `[ℚ(x):ℚ]` elements.
* `degree_dvd_orbit` (Lemma 2.1(2)): if `f : P → Qb` is equivariant at `p`, then `[ℚ(f p):ℚ]` divides the size of the
  orbit of `p`, with equality if and only if `f` is injective on that orbit.
* `exists_separating_form` (Lemma 2.1(1), first sentence): a linear form with rational coefficients separates any
  finite set of points of `Qb^m`; `form_equivariant`: it commutes with `G`.
* `eliminant` (Lemma 2.1(1)): for a finite `G`-stable set `S` and an equivariant `f`, `∏_{p ∈ S} (X - f p)` has rational
  coefficients. If `f` is injective on `S`, it is separable. Its monic irreducible factors are exactly the minimal
  polynomials of the `f p`, and the degree of that of `f p` is the size of the orbit of `p`.
-/

open Polynomial

namespace PaperB.Orbits

variable {Qb : Type*} [Field Qb] [Algebra ℚ Qb] [IsAlgClosure ℚ Qb]

lemma isIntegral' (x : Qb) : IsIntegral ℚ x :=
  haveI := IsAlgClosure.isAlgebraic (R := ℚ) (K := Qb)
  (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

lemma mem_orbit_iff (x y : Qb) : y ∈ MulAction.orbit Gal(Qb/ℚ) x ↔ aeval y (minpoly ℚ x) = 0 := by
  rw [← Normal.minpoly_eq_iff_mem_orbit]
  constructor
  · intro h
    rw [← h]
    exact minpoly.aeval ℚ y
  · intro h
    exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (isIntegral' x)) h
      (minpoly.monic (isIntegral' x))).symm

lemma orbit_eq_rootSet (x : Qb) : MulAction.orbit Gal(Qb/ℚ) x = (minpoly ℚ x).rootSet Qb := by
  ext y
  rw [mem_orbit_iff, mem_rootSet, and_iff_right (minpoly.ne_zero (isIntegral' x))]

/-- The orbit of `x` has `[ℚ(x):ℚ]` elements. -/
theorem ncard_orbit (x : Qb) : (MulAction.orbit Gal(Qb/ℚ) x).ncard = (minpoly ℚ x).natDegree := by
  have : IsAlgClosed Qb := IsAlgClosure.isAlgClosed ℚ
  classical
  have hsep : ((minpoly ℚ x).map (algebraMap ℚ Qb)).Separable :=
    (PerfectField.separable_of_irreducible (minpoly.irreducible (isIntegral' x))).map
  rw [orbit_eq_rootSet, rootSet, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_map]

variable {P : Type*} [MulAction Gal(Qb/ℚ) P]

/-- **Lemma 2.1(2).** -/
theorem degree_dvd_orbit (f : P → Qb) (p : P) (hf : ∀ σ : Gal(Qb/ℚ), f (σ • p) = σ (f p))
    (hp : (MulAction.orbit Gal(Qb/ℚ) p).Finite) :
    (minpoly ℚ (f p)).natDegree ∣ (MulAction.orbit Gal(Qb/ℚ) p).ncard ∧
      ((minpoly ℚ (f p)).natDegree = (MulAction.orbit Gal(Qb/ℚ) p).ncard ↔ Set.InjOn f (MulAction.orbit Gal(Qb/ℚ) p)) := by
  have himg : MulAction.orbit Gal(Qb/ℚ) (f p) = f '' MulAction.orbit Gal(Qb/ℚ) p := by
    ext y
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ • p, ⟨σ, rfl⟩, hf σ⟩
    · rintro ⟨q, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, (hf σ).symm⟩
  refine ⟨?_, ?_⟩
  · rw [← ncard_orbit, ← MulAction.index_stabilizer, ← MulAction.index_stabilizer]
    refine Subgroup.index_dvd_of_le fun σ hσ => ?_
    rw [MulAction.mem_stabilizer_iff] at hσ ⊢
    rw [AlgEquiv.smul_def, ← hf, hσ]
  · rw [← ncard_orbit, himg]
    exact Set.ncard_image_iff hp

/-- The polynomial `∑ (v_i - w_i) t^i`. -/
noncomputable def diffPoly {m : ℕ} (v w : Fin m → Qb) : Qb[X] := ∑ i : Fin m, C (v i - w i) * X ^ (i : ℕ)

omit [IsAlgClosure ℚ Qb] in
lemma coeff_diffPoly {m : ℕ} (v w : Fin m → Qb) (i : Fin m) : (diffPoly v w).coeff i = v i - w i := by
  rw [diffPoly, finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hj (Fin.ext h.symm)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [IsAlgClosure ℚ Qb] in
lemma eval_diffPoly {m : ℕ} (v w : Fin m → Qb) (t : Qb) :
    (diffPoly v w).eval t = ∑ i : Fin m, t ^ (i : ℕ) * v i - ∑ i : Fin m, t ^ (i : ℕ) * w i := by
  simp only [diffPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [IsAlgClosure ℚ Qb] in
/-- **Lemma 2.1(1), first sentence**: a linear form with rational coefficients separates finitely many points. -/
theorem exists_separating_form [CharZero Qb] {m : ℕ} (S : Finset (Fin m → Qb)) :
    ∃ c : Fin m → ℚ, Set.InjOn (fun v : Fin m → Qb => ∑ i, algebraMap ℚ Qb (c i) * v i) S := by
  classical
  set R : Finset Qb := ((S ×ˢ S).filter fun x => x.1 ≠ x.2).biUnion fun x => (diffPoly x.1 x.2).roots.toFinset
  have hinf : (Set.range (Nat.cast : ℕ → Qb)).Infinite := Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hinf.exists_notMem_finset R
  refine ⟨fun i => (n : ℚ) ^ (i : ℕ), fun v hv w hw h => ?_⟩
  by_contra hne
  apply hn
  simp only [map_pow, map_natCast] at h
  have hd : diffPoly v w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    intro h0
    have := coeff_diffPoly v w i
    rw [h0, coeff_zero] at this
    exact hi (sub_eq_zero.mp this.symm)
  rw [Finset.mem_biUnion]
  refine ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hw⟩, hne⟩, ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hd, IsRoot, eval_diffPoly, h, sub_self]

omit [IsAlgClosure ℚ Qb] in
/-- A linear form with rational coefficients commutes with the Galois action. -/
theorem form_equivariant {m : ℕ} (c : Fin m → ℚ) (σ : Gal(Qb/ℚ)) (v : Fin m → Qb) :
    ∑ i, algebraMap ℚ Qb (c i) * (σ • v) i = σ (∑ i, algebraMap ℚ Qb (c i) * v i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, AlgEquiv.commutes, Pi.smul_apply, AlgEquiv.smul_def]

/-- **Lemma 2.1(1)**, the eliminant of a finite `G`-stable set. -/
theorem eliminant (S : Finset P) (hS : ∀ σ : Gal(Qb/ℚ), ∀ p ∈ S, σ • p ∈ S) (f : P → Qb)
    (hf : ∀ σ : Gal(Qb/ℚ), ∀ p ∈ S, f (σ • p) = σ (f p)) :
    ∃ E : ℚ[X], E.map (algebraMap ℚ Qb) = ∏ p ∈ S, (X - C (f p)) ∧ (Set.InjOn f S → E.Separable) ∧
      (∀ p ∈ S, minpoly ℚ (f p) ∣ E) ∧
      (∀ q : ℚ[X], q.Monic → Irreducible q → q ∣ E → ∃ p ∈ S, q = minpoly ℚ (f p)) ∧
      (Set.InjOn f S → ∀ p ∈ S, (minpoly ℚ (f p)).natDegree = (MulAction.orbit Gal(Qb/ℚ) p).ncard) := by
  have : IsAlgClosed Qb := IsAlgClosure.isAlgClosed ℚ
  classical
  set E' : Qb[X] := ∏ p ∈ S, (X - C (f p)) with hE'
  have hfix : ∀ σ : Gal(Qb/ℚ), E'.map (σ : Qb →+* Qb) = E' := by
    intro σ
    rw [hE', Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_bij (fun p _ => σ • p) (fun p hp => hS σ p hp) (fun a _ b _ h => smul_left_cancel σ h)
      (fun b hb => ⟨σ⁻¹ • b, hS σ⁻¹ b hb, smul_inv_smul σ b⟩) (fun p hp => ?_)
    rw [hf σ p hp]
    rfl
  have hlift : E' ∈ lifts (algebraMap ℚ Qb) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have := congrArg (fun r => r.coeff n) (hfix σ)
    simpa [coeff_map] using this
  obtain ⟨E, hE⟩ := mem_lifts _ |>.mp hlift
  have hroot : ∀ y : Qb, aeval y E = 0 ↔ ∃ p ∈ S, y = f p := by
    intro y
    rw [aeval_def, eval₂_eq_eval_map, hE, hE', eval_prod, Finset.prod_eq_zero_iff]
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero]
  have hdeg : Set.InjOn f S → ∀ p ∈ S, (minpoly ℚ (f p)).natDegree = (MulAction.orbit Gal(Qb/ℚ) p).ncard := by
    intro hinj p hp
    have hsub : MulAction.orbit Gal(Qb/ℚ) p ⊆ S := by
      rintro _ ⟨σ, rfl⟩
      exact hS σ p hp
    exact ((degree_dvd_orbit f p (fun σ => hf σ p hp) ((S.finite_toSet).subset hsub)).2).mpr (hinj.mono hsub)
  refine ⟨E, hE, fun hinj => ?_, fun p hp => minpoly.dvd ℚ (f p) ((hroot (f p)).mpr ⟨p, hp, rfl⟩), ?_, hdeg⟩
  · rw [← Polynomial.separable_map (algebraMap ℚ Qb), hE]
    exact separable_prod_X_sub_C_iff'.mpr hinj
  · intro q hq hirr hdvd
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero Qb q (degree_pos_of_irreducible hirr).ne'
    obtain ⟨p, hp, rfl⟩ := (hroot y).mp (by
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, map_mul, hy, zero_mul])
    exact ⟨p, hp, minpoly.eq_of_irreducible_of_monic hirr hy hq⟩

end PaperB.Orbits

#print axioms PaperB.Orbits.ncard_orbit
#print axioms PaperB.Orbits.degree_dvd_orbit
#print axioms PaperB.Orbits.exists_separating_form
#print axioms PaperB.Orbits.form_equivariant
#print axioms PaperB.Orbits.eliminant
