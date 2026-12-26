import PaperB.OneZeroTwoOrbits

/-!
# Paper B, Theorem 5.1(4): the invariant parts, and prime `a + 1`

Order `k = ha`, one free zero, `x = a c/(a + 1)`. For `h = 2` the solutions split into `x^{a+1} = (a+1) x - a` (`a - 1` solutions) and
`x^{a+1} = a - (a+1) x` (`a + 1` solutions); for `h = 4` there are in addition `2(a + 1)` solutions with `x^{2(a+1)} = -((a+1)x - a)²`.
If `a + 1` is an odd prime, the first two parts are single orbits.
-/

open Polynomial IntermediateField

namespace PaperB

/-- `x^{a+1} + (a+1) x - a`. -/
noncomputable def Rp (a : ℕ) : ℤ[X] := X ^ (a + 1) + C ((a : ℤ) + 1) * X - C (a : ℤ)

/-- `(x^{a+1} - (a+1) x + a)/(x - 1)² = ∑ (a - i) x^i`. -/
noncomputable def Sp (a : ℕ) : ℤ[X] := ∑ i ∈ Finset.range a, C ((a : ℤ) - i) * X ^ i

lemma Sp_identity (a : ℕ) : (X - 1) ^ 2 * Sp a = X ^ (a + 1) - C ((a : ℤ) + 1) * X + C (a : ℤ) := by
  induction a with
  | zero => simp [Sp]
  | succ a ih =>
    have h1 : Sp (a + 1) = Sp a + ∑ i ∈ Finset.range (a + 1), X ^ i := by
      unfold Sp
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => (X : ℤ[X]) ^ i), ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have : ((a + 1 : ℕ) : ℤ) - i = ((a : ℤ) - i) + 1 := by push_cast; ring
        rw [this, C_add, C_1]; ring
      · push_cast; simp
    have h2 := geom_sum_mul (X : ℤ[X]) (a + 1)
    rw [h1]
    push_cast at ih ⊢
    simp only [C_add, C_1] at ih ⊢
    linear_combination ih + (X - 1) * h2

lemma Rp_monic {a : ℕ} (ha : 1 ≤ a) : (Rp a).Monic ∧ (Rp a).natDegree = a + 1 := by
  have h1 : Rp a = X ^ (a + 1) + (C ((a : ℤ) + 1) * X + C (-(a : ℤ))) := by unfold Rp; rw [C_neg]; ring
  have h2 : (C ((a : ℤ) + 1) * X + C (-(a : ℤ))).degree < ((a + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt degree_linear_le (by exact_mod_cast (show 1 < a + 1 by omega))
  rw [h1]
  refine ⟨monic_X_pow_add h2, ?_⟩
  exact natDegree_eq_of_degree_eq_some (by rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow])

lemma Sp_monic {a : ℕ} (ha : 1 ≤ a) : (Sp a).Monic ∧ (Sp a).natDegree = a - 1 := by
  have h3 : ((X - 1 : ℤ[X]) ^ 2).Monic := by have := (monic_X_sub_C (1 : ℤ)).pow 2; rwa [C_1] at this
  have h4 : ((X - 1 : ℤ[X]) ^ 2).natDegree = 2 := by
    have := (monic_X_sub_C (1 : ℤ)).natDegree_pow 2; rw [natDegree_X_sub_C, C_1] at this; exact this
  have h1 : (X - 1) ^ 2 * Sp a = X ^ (a + 1) + (C (-((a : ℤ) + 1)) * X + C (a : ℤ)) := by rw [Sp_identity, C_neg]; ring
  have h2 : (C (-((a : ℤ) + 1)) * X + C (a : ℤ)).degree < ((a + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt degree_linear_le (by exact_mod_cast (show 1 < a + 1 by omega))
  have h5 : ((X - 1) ^ 2 * Sp a).Monic := by rw [h1]; exact monic_X_pow_add h2
  have h6 : (Sp a).Monic := h3.of_mul_monic_left h5
  refine ⟨h6, ?_⟩
  have h7 : ((X - 1) ^ 2 * Sp a).natDegree = a + 1 := by
    rw [h1]; exact natDegree_eq_of_degree_eq_some (by rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow])
  rw [h3.natDegree_mul h6, h4] at h7; omega

/-- Eisenstein's criterion after a translation. -/
lemma eisenstein_taylor {p : ℕ} [hp : Fact p.Prime] {f : ℤ[X]} (hf : f.Monic) (hd : 1 ≤ f.natDegree) (r : ℤ)
    (hmod : ((taylor r f).map (Int.castRingHom (ZMod p))) = X ^ f.natDegree) (h0 : ¬ (p : ℤ) ^ 2 ∣ f.eval r) : Irreducible f := by
  have hm : (taylor r f).Monic := by unfold Monic; rw [leadingCoeff_taylor]; exact hf
  have hnd : (taylor r f).natDegree = f.natDegree := natDegree_taylor f r
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h1 : Irreducible (taylor r f) := by
    refine irreducible_of_eisenstein_criterion (P := Ideal.span {(p : ℤ)}) ((Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ) ?_ ?_ ?_ ?_ hm.isPrimitive
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; exact hpZ.not_dvd_one
    · intro n hn
      rw [Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h2 := congrArg (fun P => P.coeff n) hmod
      simp only [coeff_map, coeff_X_pow, eq_intCast] at h2
      rw [h2, ite_eq_right]
      rw [degree_eq_natDegree hm.ne_zero, hnd] at hn
      have : n < f.natDegree := by exact_mod_cast hn
      omega
    · rw [← natDegree_pos_iff_degree_pos, hnd]; omega
    · rw [taylor_coeff_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h0
  exact (MulEquiv.irreducible_iff (taylorEquiv r)).mp h1

lemma mod_consts {a : ℕ} : Int.castRingHom (ZMod (a + 1)) ((a : ℤ) + 1) = 0 ∧ Int.castRingHom (ZMod (a + 1)) (a : ℤ) = -1 := by
  have hz : ((a + 1 : ℕ) : ZMod (a + 1)) = 0 := ZMod.natCast_self (a + 1)
  push_cast at hz
  constructor
  · simp [hz]
  · simp only [eq_intCast, Int.cast_natCast]; linear_combination hz

lemma Rp_mod (a : ℕ) : (Rp a).map (Int.castRingHom (ZMod (a + 1))) = X ^ (a + 1) + 1 := by
  unfold Rp
  rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, map_C, mod_consts.1, mod_consts.2]
  simp

lemma Sp_mod (a : ℕ) : (X - 1) ^ 2 * (Sp a).map (Int.castRingHom (ZMod (a + 1))) = X ^ (a + 1) - 1 := by
  have h := congrArg (Polynomial.map (Int.castRingHom (ZMod (a + 1)))) (Sp_identity a)
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub,
    map_X, map_C, map_C, mod_consts.1, mod_consts.2, Polynomial.map_one] at h
  rw [h]; simp; ring

lemma shift_mod {p : ℕ} (r : ℤ) (f : ℤ[X]) : (taylor r f).map (Int.castRingHom (ZMod p)) =
    (f.map (Int.castRingHom (ZMod p))).comp (X + C (r : ZMod p)) := by
  rw [taylor_apply, Polynomial.map_comp, Polynomial.map_add, map_X, map_C]; rfl

lemma Rp_irreducible {a : ℕ} (hp : (a + 1).Prime) (h2 : a + 1 ≠ 2) : Irreducible ((Rp a).map (Int.castRingHom ℚ)) := by
  haveI : Fact (a + 1).Prime := ⟨hp⟩
  have ha : 1 ≤ a := by have := hp.two_le; omega
  obtain ⟨hm, hd⟩ := Rp_monic ha
  have hodd : Odd (a + 1) := hp.odd_of_ne_two h2
  refine (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp (eisenstein_taylor (p := a + 1) hm (by omega) (-1) ?_ ?_)
  · rw [hd, shift_mod, Rp_mod, add_comp, pow_comp, X_comp, one_comp, add_pow_char, ← C_pow]
    push_cast
    rw [hodd.neg_one_pow]; simp
  · unfold Rp
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [hodd.neg_one_pow]
    intro hdvd
    have h3 : ((a + 1 : ℕ) : ℤ) ^ 2 ∣ 2 * ((a + 1 : ℕ) : ℤ) := by
      have e : 2 * ((a + 1 : ℕ) : ℤ) = -(-1 + ((a : ℤ) + 1) * -1 - a) := by push_cast; ring
      rw [e]; exact (dvd_neg).mpr hdvd
    have h4 : (a + 1) ^ 2 ∣ 2 * (a + 1) := by exact_mod_cast h3
    have h5 := Nat.le_of_dvd (by omega) h4
    have := hp.two_le
    nlinarith [show 3 ≤ a + 1 by omega]

lemma Sp_irreducible {a : ℕ} (hp : (a + 1).Prime) (h2 : a + 1 ≠ 2) : Irreducible ((Sp a).map (Int.castRingHom ℚ)) := by
  haveI : Fact (a + 1).Prime := ⟨hp⟩
  have ha : 2 ≤ a := by have := hp.two_le; omega
  obtain ⟨hm, hd⟩ := Sp_monic (a := a) (by omega)
  refine (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp (eisenstein_taylor (p := a + 1) hm (by omega) 1 ?_ ?_)
  · have h3 := congrArg (fun P => P.comp (X + C ((1 : ℤ) : ZMod (a + 1)))) (Sp_mod a)
    simp only [mul_comp, pow_comp, sub_comp, X_comp, one_comp] at h3
    rw [add_pow_char, ← C_pow] at h3
    rw [hd, shift_mod]
    refine mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ZMod (a + 1)))) ?_
    rw [← pow_add, show 2 + (a - 1) = a + 1 by omega]
    simp only [Int.cast_one, C_1, one_pow, add_sub_cancel_right] at h3 ⊢
    exact h3
  · have h3 : (Sp a).eval 1 = ∑ i ∈ Finset.range a, ((a : ℤ) - i) := by unfold Sp; rw [eval_finsetSum]; simp
    have h4 : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, ((n : ℤ) - i) = n * (n + 1) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have : ∑ i ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℤ) - i) = ∑ i ∈ Finset.range n, ((n : ℤ) - i) + (n + 1) := by
          rw [Finset.sum_range_succ]
          have : ∀ i ∈ Finset.range n, (((n + 1 : ℕ) : ℤ) - i) = ((n : ℤ) - i) + 1 := fun i _ => by push_cast; ring
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; simp; ring
        rw [this, mul_add, ih]; push_cast; ring
    intro hdvd
    have h5 : ((a + 1 : ℕ) : ℤ) ^ 2 ∣ a * ((a + 1 : ℕ) : ℤ) := by
      have : (a : ℤ) * ((a + 1 : ℕ) : ℤ) = 2 * (Sp a).eval 1 := by rw [h3, h4]; push_cast; ring
      rw [this]; exact hdvd.mul_left 2
    have h6 : (a + 1) ^ 2 ∣ a * (a + 1) := by exact_mod_cast h5
    have := Nat.le_of_dvd (by positivity) h6
    nlinarith

/-! ## The parts -/

/-- `x = a c/(a+1)` for order `2a`, `h = 2`. -/
lemma even_cases {a : ℕ} (ha : 1 ≤ a) (c : ℂ) :
    IsSolution (2 * a) 2 0 1 (X - C c) ↔ (a : ℂ) * c / ((a + 1 : ℕ) : ℂ) ≠ 1 ∧
      (((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) ^ (a + 1) = ((a + 1 : ℕ) : ℂ) * ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) - a ∨
        ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) ^ (a + 1) = -(((a + 1 : ℕ) : ℂ) * ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) - a)) := by
  have hM : ((a + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show a + 1 ≠ 0 by omega)
  have hx : ((2 * a : ℕ) : ℂ) * c / ((2 * a + 2 : ℕ) : ℂ) = (a : ℂ) * c / ((a + 1 : ℕ) : ℂ) := by
    have h1 : ((2 * a + 2 : ℕ) : ℂ) = 2 * ((a + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h1]; push_cast at hM ⊢; field_simp
  rw [isSolution_linear, one_zero_iff (2 * a) 2 (by omega) even_two le_rfl c, hx]
  refine and_congr_right fun _ => ?_
  generalize (a : ℂ) * c / ((a + 1 : ℕ) : ℂ) = x
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  have e : x ^ (2 * a + 2) = (x ^ (a + 1)) ^ 2 := by rw [← pow_mul]; congr 1; ring
  rw [e]
  constructor
  · intro h; push_cast at h ⊢; linear_combination (1 / 4 : ℂ) * h
  · intro h; push_cast at h ⊢; linear_combination (4 : ℂ) * h

/-- The part `R` is given by the roots of `Rp a`, the part `S` by those of `Sp a`. -/
lemma parts_iff {a : ℕ} (ha : 1 ≤ a) (c : ℂ) :
    IsSolution (2 * a) 2 0 1 (X - C c) ↔
      (aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Sp a) = 0 ∨ aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0) := by
  rw [even_cases ha]
  generalize (a : ℂ) * c / ((a + 1 : ℕ) : ℂ) = x
  have hS : (x - 1) ^ 2 * aeval x (Sp a) = x ^ (a + 1) - (a + 1) * x + a := by
    have := congrArg (aeval x) (Sp_identity a)
    simpa using this
  have hR : aeval x (Rp a) = x ^ (a + 1) + (a + 1) * x - a := by unfold Rp; simp
  constructor
  · rintro ⟨h1, h | h⟩
    · left
      refine (mul_eq_zero.mp (show (x - 1) ^ 2 * aeval x (Sp a) = 0 by rw [hS, h]; push_cast; ring)).resolve_left
        (pow_ne_zero 2 (sub_ne_zero.mpr h1))
    · right; rw [hR, h]; push_cast; ring
  · rintro (h | h)
    · refine ⟨?_, Or.inl ?_⟩
      · rintro rfl
        have h1 : aeval (1 : ℂ) (Sp a) = ((∑ i ∈ Finset.range a, (a - i) : ℕ) : ℂ) := by
          unfold Sp; rw [map_sum]; push_cast
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Nat.cast_sub (Finset.mem_range.mp hi).le]; simp
        rw [h1] at h
        have h2 : ∑ i ∈ Finset.range a, (a - i) = 0 := by exact_mod_cast h
        have := (Finset.sum_eq_zero_iff.mp h2) 0 (Finset.mem_range.mpr ha)
        omega
      · rw [h, mul_zero] at hS; push_cast; linear_combination -hS
    · rw [hR] at h
      refine ⟨?_, Or.inr (by push_cast; linear_combination h)⟩
      rintro rfl
      have h2 : (2 : ℂ) = 0 := by rw [one_pow] at h; linear_combination h
      exact two_ne_zero h2

/-- The two parts are disjoint. -/
lemma parts_disjoint {a : ℕ} (ha : 1 ≤ a) {x : ℂ} (h1 : aeval x (Sp a) = 0) (h2 : aeval x (Rp a) = 0) : False := by
  have hS : (x - 1) ^ 2 * aeval x (Sp a) = x ^ (a + 1) - (a + 1) * x + a := by
    have := congrArg (aeval x) (Sp_identity a)
    simpa using this
  have hR : aeval x (Rp a) = x ^ (a + 1) + (a + 1) * x - a := by unfold Rp; simp
  rw [h1, mul_zero] at hS
  rw [h2] at hR
  have h3 : x ^ (a + 1) = 0 := by linear_combination -(1 / 2 : ℂ) * hS - (1 / 2 : ℂ) * hR
  have h4 : x = 0 := pow_eq_zero_iff (by omega) |>.mp h3
  rw [h4] at hR
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [zero_pow (by omega)] at hR
  exact ha0 (by linear_combination hR)

lemma Rp_card {a : ℕ} (ha : 1 ≤ a) : {x : ℂ | aeval x (Rp a) = 0}.ncard = a + 1 := by
  classical
  obtain ⟨hm, hd⟩ := Rp_monic ha
  set P := (Rp a).map (Int.castRingHom ℂ) with hP
  have hPm : P.Monic := hm.map _
  have hPd : P.natDegree = a + 1 := by rw [hP, hm.natDegree_map, hd]
  have hev : ∀ x, aeval x (Rp a) = P.eval x := fun x => by rw [hP, eval_map]; rfl
  have hnd : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_contra hcon
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hPm.ne_zero).mp (not_le.mp hcon)
    have hPe : P = X ^ (a + 1) + C ((a : ℂ) + 1) * X - C (a : ℂ) := by rw [hP]; unfold Rp; simp
    have e1 : x ^ (a + 1) + (a + 1) * x - a = 0 := by
      have := h1.eq_zero; rw [hPe] at this; simpa using this
    have e2 : ((a : ℂ) + 1) * (x ^ a + 1) = 0 := by
      have := h2.eq_zero; rw [hPe] at this
      simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, derivative_C, eval_sub, eval_add, eval_mul,
        eval_C, eval_pow, eval_X, eval_one, eval_zero, Nat.add_sub_cancel] at this
      push_cast at this; linear_combination this
    have ha1 : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast (show a + 1 ≠ 0 by omega)
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    have e3 := (mul_eq_zero.mp e2).resolve_left ha1
    have e4 : (a : ℂ) * (x - 1) = 0 := by rw [pow_succ] at e1; linear_combination e1 - x * e3
    have e5 : x = 1 := sub_eq_zero.mp ((mul_eq_zero.mp e4).resolve_left ha0)
    rw [e5, one_pow] at e3; norm_num at e3
  have hset : {x : ℂ | aeval x (Rp a) = 0} = (P.roots.toFinset : Set ℂ) := by
    ext x; simp [hev, hPm.ne_zero]
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hPd]

/-- **Paper B, Theorem 5.1(4) for `h = 2`, the invariant sets.** At order `2a` and width one in Class 1 the solutions `t - c` are those with
`S(x) = 0` or `R(x) = 0`, `x = a c/(a + 1)`; there are `a - 1` of the first and `a + 1` of the second kind, and no solution is of both kinds.
If `a + 1` is an odd prime, `c` has degree `a - 1`, respectively `a + 1`, over `ℚ`, and both sets are single orbits. -/
theorem one_zero_even {a : ℕ} (ha : 1 ≤ a) :
    (∀ c : ℂ, IsSolution (2 * a) 2 0 1 (X - C c) ↔
      (aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Sp a) = 0 ∨ aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0)) ∧
    (∀ x : ℂ, aeval x (Sp a) = 0 → aeval x (Rp a) ≠ 0) ∧
    {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Sp a) = 0}.ncard = a - 1 ∧
    {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0}.ncard = a + 1 ∧
    ((a + 1).Prime → a + 1 ≠ 2 →
      (∀ c : ℂ, aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Sp a) = 0 → (minpoly ℚ c).natDegree = a - 1) ∧
      (∀ c : ℂ, aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0 → (minpoly ℚ c).natDegree = a + 1) ∧
      (∀ c₁ c₂ : ℂ, aeval ((a : ℂ) * c₁ / ((a + 1 : ℕ) : ℂ)) (Sp a) = 0 → aeval ((a : ℂ) * c₂ / ((a + 1 : ℕ) : ℂ)) (Sp a) = 0 →
        minpoly ℚ c₁ = minpoly ℚ c₂) ∧
      (∀ c₁ c₂ : ℂ, aeval ((a : ℂ) * c₁ / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0 → aeval ((a : ℂ) * c₂ / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0 →
        minpoly ℚ c₁ = minpoly ℚ c₂)) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hM : ((a + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show a + 1 ≠ 0 by omega)
  let ψ : ℂ ≃ ℂ := ⟨fun x => ((a + 1 : ℕ) : ℂ) / a * x, fun c => (a : ℂ) * c / ((a + 1 : ℕ) : ℂ), fun x => by simp only; field_simp,
    fun c => by simp only; field_simp⟩
  have himg : ∀ P : ℤ[X], {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) P = 0} = ψ '' {x | aeval x P = 0} := fun P => by
    rw [ψ.image_eq_preimage_symm]; rfl
  have hcard : ∀ P : ℤ[X], {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) P = 0}.ncard = {x : ℂ | aeval x P = 0}.ncard := fun P => by
    rw [himg]; exact Set.ncard_image_of_injective _ ψ.injective
  have hdis : ∀ x : ℂ, aeval x (Sp a) = 0 → aeval x (Rp a) ≠ 0 := fun x h1 h2 => parts_disjoint ha h1 h2
  have hRc := (hcard (Rp a)).trans (Rp_card ha)
  -- the total number
  have htot : {c : ℂ | IsSolution (2 * a) 2 0 1 (X - C c)}.Finite ∧ {c : ℂ | IsSolution (2 * a) 2 0 1 (X - C c)}.ncard = 2 * a := by
    obtain ⟨f1, n1⟩ := DiscreteSmoothing.Count.solution_count (k := 2 * a) (h := 2) (e := 0) (m := 1) (by omega) le_rfl (Or.inl ⟨rfl, rfl⟩)
    have hinj : Function.Injective fun c : ℂ => X - C c := fun c d h => C_injective (by simpa using h)
    have himg2 : {Q : ℂ[X] | IsSolution (2 * a) 2 0 1 Q} = (fun c : ℂ => X - C c) '' {c : ℂ | IsSolution (2 * a) 2 0 1 (X - C c)} := by
      ext Q
      constructor
      · intro hQ
        have hQ' : X - C (-Q.coeff 0) = Q := by
          conv_rhs => rw [hQ.1.eq_X_add_C hQ.2.1]
          simp
        refine ⟨-Q.coeff 0, ?_, hQ'⟩
        change IsSolution _ _ _ _ _; rw [hQ']; exact hQ
      · rintro ⟨c, hc, rfl⟩; exact hc
    rw [himg2] at f1 n1
    rw [Set.ncard_image_of_injective _ hinj, Nat.choose_one_right] at n1
    exact ⟨f1.of_finite_image hinj.injOn, by omega⟩
  have hsplit : {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Sp a) = 0} =
      {c : ℂ | IsSolution (2 * a) 2 0 1 (X - C c)} \ {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0} := by
    ext c
    simp only [Set.mem_diff, Set.mem_setOf_eq, parts_iff ha c]
    exact ⟨fun h => ⟨Or.inl h, hdis _ h⟩, fun h => h.1.resolve_right h.2⟩
  have hsubR : {c : ℂ | aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (Rp a) = 0} ⊆ {c : ℂ | IsSolution (2 * a) 2 0 1 (X - C c)} :=
    fun c hc => (parts_iff ha c).mpr (Or.inr hc)
  refine ⟨parts_iff ha, hdis, ?_, hRc, fun hp h2 => ?_⟩
  · rw [hsplit, Set.ncard_sdiff hsubR (htot.1.subset hsubR), htot.2, hRc]; omega
  -- prime `a + 1`
  have hQ : ∀ (P : ℤ[X]) (x : ℂ), aeval x (P.map (Int.castRingHom ℚ)) = aeval x P := fun P x => by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  have hdeg : ∀ P : ℤ[X], Irreducible (P.map (Int.castRingHom ℚ)) → ∀ c : ℂ, aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) P = 0 →
      (minpoly ℚ c).natDegree = P.natDegree := fun P hP c hc => by
    rw [degree_of_param hP (u := (a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (c := c) (by rw [hQ]; exact hc) ?_ ?_,
      natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
    · have hx := IntermediateField.mem_adjoin_simple_self ℚ ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ))
      have e : c = ((a + 1 : ℕ) : ℂ) / a * ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) := by field_simp
      have h3 := mul_mem (div_mem (IntermediateField.natCast_mem ℚ⟮(a : ℂ) * c / ((a + 1 : ℕ) : ℂ)⟯ (a + 1))
        (IntermediateField.natCast_mem ℚ⟮(a : ℂ) * c / ((a + 1 : ℕ) : ℂ)⟯ a)) hx
      rwa [← e] at h3
    · exact div_mem (mul_mem (IntermediateField.natCast_mem _ a) (IntermediateField.mem_adjoin_simple_self ℚ c)) (IntermediateField.natCast_mem _ (a + 1))
  have hconj : ∀ P : ℤ[X], Irreducible (P.map (Int.castRingHom ℚ)) → ∀ c₁ c₂ : ℂ, aeval ((a : ℂ) * c₁ / ((a + 1 : ℕ) : ℂ)) P = 0 →
      aeval ((a : ℂ) * c₂ / ((a + 1 : ℕ) : ℂ)) P = 0 → minpoly ℚ c₁ = minpoly ℚ c₂ := fun P hP c₁ c₂ h₁ h₂ => by
    have h3 := conj_of_param hP (C (((a + 1 : ℕ) : ℚ) / a) * X) (u₁ := (a : ℂ) * c₁ / ((a + 1 : ℕ) : ℂ)) (u₂ := (a : ℂ) * c₂ / ((a + 1 : ℕ) : ℂ))
      (by rw [hQ]; exact h₁) (by rw [hQ]; exact h₂)
    have e : ∀ c : ℂ, aeval ((a : ℂ) * c / ((a + 1 : ℕ) : ℂ)) (C (((a + 1 : ℕ) : ℚ) / a) * X) = c := fun c => by
      rw [map_mul, aeval_X, aeval_C, map_div₀, map_natCast, map_natCast]; field_simp
    rwa [e, e] at h3
  exact ⟨fun c hc => (hdeg _ (Sp_irreducible hp h2) c hc).trans (Sp_monic ha).2, fun c hc => (hdeg _ (Rp_irreducible hp h2) c hc).trans (Rp_monic ha).2,
    hconj _ (Sp_irreducible hp h2), hconj _ (Rp_irreducible hp h2)⟩

end PaperB

#print axioms PaperB.one_zero_even
