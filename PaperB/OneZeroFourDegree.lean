import PaperB.OneZeroY4
import PaperB.OneZeroH4
import PaperB.Order4Degree

/-!
# Paper B, Theorem 5.1(1), (2) for `h = 4` and odd `k ≥ 3`: one orbit, and the degree of `C²_{k,2,2}`

Paper B, Theorem 5.1(2) for `h = 4`: *if `k` is odd, the solutions form one orbit*, and with part (1),
`[ℚ(C²_{k,2,2}) : ℚ] = k + 2`. Proof: for a solution `t - c`, `x = kc/N` (`N = k + 4`) satisfies
`4^4 x^N = (N x - k)^4` (equation (5.1), `PaperB.one_zero_iff`). A suitable fourth root `z` of `x` has
`4 z^N = N z^4 - k`, so `z ≠ 1` is a root of `(4 z^N - N z^4 + k)/(z - 1)^2 = f4 k`, which is irreducible over `ℚ`
(`PaperB.f4_irreducible`, in `OneZeroH4.lean`). Since `ℚ(c) = ℚ(x) = ℚ(z)` (as `gcd(4, N) = 1`), `[ℚ(c) : ℚ] = k + 2`.
Every conjugate of `c` is again a solution, and `Y` separates the solutions (`PaperB.one_zero_four_Y_injective`), so
`[ℚ(Y) : ℚ] = k + 2`.

* `minpoly_c_degree4`: `[ℚ(c) : ℚ] = k + 2` for every solution `t - c` (`h = 4`, `e = 0`, `m = 1`, odd `k ≥ 3`);
  since the solutions are `k + 2` in number (Paper A, Proposition 2.7, `PaperA/SolutionCount.lean`, not imported
  here), they are the roots of one irreducible polynomial over `ℚ`: one Galois orbit;
* `one_zero_four_Y_degree`: `[ℚ(Y) : ℚ] = k + 2` for every solution;
* `degree_C_one_four_odd`: `[ℚ(C²_{k,2,2}) : ℚ] = k + 2`, for the sharp constant itself (joined to Paper A's
  `DiscreteSmoothing.ruleset_class2_even`, as in `OneZeroFour.lean` for `k = 1`).

Not in this file: even `k`, and the Galois group of part (5).
-/

open Polynomial
open scoped IntermediateField

namespace PaperB

/-- Equation (5.1) for `h = 4`, multiplied by `N^N` and written in `c`. -/
noncomputable def Epoly4 (k : ℕ) : ℚ[X] :=
  C 256 * (C (k : ℚ) * X) ^ (k + 4) - C (((k + 4 : ℕ) : ℚ) ^ (k + 4)) * (C (k : ℚ) * X - C (k : ℚ)) ^ 4

lemma eqn_iff_aeval4 (k : ℕ) (c : ℂ) :
    ((4 : ℕ) : ℂ) ^ 4 * ((k : ℂ) * c / ((k + 4 : ℕ) : ℂ)) ^ (k + 4) =
      (((k + 4 : ℕ) : ℂ) * ((k : ℂ) * c / ((k + 4 : ℕ) : ℂ)) - k) ^ 4 ↔ aeval c (Epoly4 k) = 0 := by
  set N : ℂ := ((k + 4 : ℕ) : ℂ) with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; exact_mod_cast (show k + 4 ≠ 0 by omega)
  have e1 : N * ((k : ℂ) * c / N) = k * c := by field_simp
  have hE : aeval c (Epoly4 k) = 256 * ((k : ℂ) * c) ^ (k + 4) - N ^ (k + 4) * ((k : ℂ) * c - k) ^ 4 := by
    simp [Epoly4, hNdef]
  rw [e1, hE, div_pow, sub_eq_zero]
  have hNp : N ^ (k + 4) ≠ 0 := pow_ne_zero _ hN
  constructor
  · intro h
    rw [mul_div_assoc', div_eq_iff hNp] at h
    push_cast at h
    linear_combination h
  · intro h
    rw [mul_div_assoc', div_eq_iff hNp]
    push_cast
    linear_combination h

/-- From a solution `t - c`: a root `z` of `f4 k` with `z^4 = x = kc/N` and `4 z^N = N x - k`. -/
lemma exists_f4_root {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) {c : ℂ} {H : ℂ[X]} {L : ℂ}
    (hs : SolvesWith k 4 0 (X - C c) H L) :
    ∃ z : ℂ, aeval z (f4 k) = 0 ∧ z ^ 4 = (k : ℂ) * c / ((k + 4 : ℕ) : ℂ) ∧
      4 * z ^ (k + 4) = ((k + 4 : ℕ) : ℂ) * ((k : ℂ) * c / ((k + 4 : ℕ) : ℂ)) - k := by
  obtain ⟨hx1, heqn⟩ := (one_zero_iff k 4 (by omega) (by decide) (by norm_num) c).mp ⟨H, L, hs⟩
  set N : ℂ := ((k + 4 : ℕ) : ℂ) with hN
  set x := (k : ℂ) * c / N with hx
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hb : N * x - k ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at heqn
    have hx0 : x = 0 := by
      have := (mul_eq_zero.mp heqn).resolve_left (by norm_num)
      exact (pow_eq_zero_iff (by omega)).mp this
    rw [hx0, mul_zero, zero_sub, neg_eq_zero] at h0
    exact hk0 h0
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 4)
  set ε := 4 * y ^ (k + 4) / (N * x - k) with hε
  have hε4 : ε ^ 4 = 1 := by
    rw [hε, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb), ← heqn, ← hy]
    push_cast
    ring
  have hεb : ε * (N * x - k) = 4 * y ^ (k + 4) := by rw [hε]; field_simp
  obtain ⟨q, hq⟩ := hk
  set z := ε ^ (3 * (k + 4)) * y with hz
  have hz4 : z ^ 4 = x := by
    rw [hz, mul_pow, ← pow_mul, show 3 * (k + 4) * 4 = 4 * (3 * (k + 4)) by ring, pow_mul, hε4, one_pow, one_mul,
      hy]
  have hzN : 4 * z ^ (k + 4) = N * x - k := by
    have ht : 3 * (k + 4) * (k + 4) + 1 = 4 * (3 * q ^ 2 + 15 * q + 19) := by subst hq; ring
    have h1 : ε ^ (3 * (k + 4) * (k + 4)) * ε = 1 := by
      rw [← pow_succ, ht, pow_mul, hε4, one_pow]
    calc 4 * z ^ (k + 4) = ε ^ (3 * (k + 4) * (k + 4)) * (4 * y ^ (k + 4)) := by
          rw [hz, mul_pow, ← pow_mul]; ring
      _ = ε ^ (3 * (k + 4) * (k + 4)) * ε * (N * x - k) := by rw [← hεb]; ring
      _ = N * x - k := by rw [h1, one_mul]
  refine ⟨z, ?_, hz4, hzN⟩
  clear_value z ε
  have hid := congrArg (aeval z) (f4_identity (k := k) hk3)
  simp only [map_mul, map_pow, map_sub, map_add, aeval_X, map_one, aeval_C, eq_intCast, map_ofNat, map_natCast, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat] at hid
  have hz1 : z - 1 ≠ 0 := by
    intro h0
    apply hx1
    rw [← hz4, show z = 1 by linear_combination h0, one_pow]
  have hNk : N = (k : ℂ) + 4 := by rw [hN]; push_cast; ring
  have h0 : (z - 1) ^ 2 * aeval z (f4 k) = 0 := by
    rw [← hz4, hNk] at hzN
    rw [hid]
    linear_combination hzN
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hz1)

/-- **`[ℚ(c) : ℚ] = k + 2`** for every solution `t - c` with `h = 4` and odd `k ≥ 3`. -/
theorem minpoly_c_degree4 {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) {c : ℂ} {H : ℂ[X]} {L : ℂ}
    (hs : SolvesWith k 4 0 (X - C c) H L) : (minpoly ℚ c).natDegree = k + 2 := by
  obtain ⟨z, hz, hz4, hzN⟩ := exists_f4_root hk hk3 hs
  set N : ℂ := ((k + 4 : ℕ) : ℂ) with hN
  set x := (k : ℂ) * c / N with hx
  have hNne : N ≠ 0 := by rw [hN]; exact_mod_cast (show k + 4 ≠ 0 by omega)
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  -- the minimal polynomial of `z`
  have hzr : aeval z ((f4 k).map (Int.castRingHom ℚ)) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hz
  have hirr := f4_irreducible hk3 hk
  have hmz : (minpoly ℚ z).natDegree = k + 2 := by
    rw [← minpoly.eq_of_irreducible hirr hzr, natDegree_mul_C, natDegree_map_eq_of_injective
      (RingHom.injective_int _), f4_natDegree hk3]
    exact inv_ne_zero (leadingCoeff_ne_zero.mpr hirr.ne_zero)
  have hzint : IsIntegral ℚ z := by
    by_contra h
    rw [minpoly.eq_zero h, natDegree_zero] at hmz
    omega
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_sub] at hzN
    rw [h0] at hz4
    have : z = 0 := (pow_eq_zero_iff (by norm_num)).mp hz4
    rw [this, zero_pow (by omega), mul_zero] at hzN
    exact hk0 (by linear_combination hzN)
  rw [natDegree_minpoly_eq_of_mem hzint ?_ ?_, hmz]
  · -- `c = (N/k) z^4`
    have : c = algebraMap ℚ ℂ (((k + 4 : ℕ) : ℚ) / k) * z ^ 4 := by
      rw [hz4, hx, hN]
      simp only [map_div₀, map_natCast]
      field_simp
      exact (mul_div_cancel_right₀ c (by exact_mod_cast (show k + 4 ≠ 0 by omega))).symm
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ z) _)
  · -- `z = ((N x - k)/4)^N / x^s` with `N² = 4 s + 1`
    obtain ⟨q, hq⟩ := hk
    have hs' : (k + 4) * (k + 4) = 4 * (q ^ 2 + 5 * q + 6) + 1 := by subst hq; ring
    have hze : z = ((N * x - k) / 4) ^ (k + 4) / x ^ (q ^ 2 + 5 * q + 6) := by
      have hzN' : z ^ (k + 4) = (N * x - k) / 4 := by rw [← hzN]; ring
      rw [eq_div_iff (pow_ne_zero _ hx0), ← hzN', ← hz4, ← pow_mul, ← pow_mul, hs']
      ring
    have hxm : x ∈ ℚ⟮c⟯ := by
      rw [hx]
      exact div_mem (mul_mem (natCast_mem _ k) (IntermediateField.mem_adjoin_simple_self ℚ c)) (natCast_mem _ _)
    rw [hze]
    refine div_mem (pow_mem (div_mem (sub_mem (mul_mem (natCast_mem _ _) hxm) (natCast_mem _ k)) ?_) _)
      (pow_mem hxm _)
    rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num]
    exact natCast_mem _ 4

/-- **`[ℚ(Y) : ℚ] = k + 2`** for every solution `t - c`, `h = 4`, odd `k ≥ 3` (Paper B, Theorem 5.1(1) and (2)
together, for `h = 4` and odd `k`). -/
theorem one_zero_four_Y_degree {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) {c : ℂ} {H : ℂ[X]} {L : ℂ}
    (hs : SolvesWith k 4 0 (X - C c) H L) : (minpoly ℚ (Yval k 4 (X - C c) L)).natDegree = k + 2 := by
  have hk1 : 1 ≤ k := by omega
  have hc0 := ne_zero_of_solution4 hk1 hs
  obtain ⟨hY, -⟩ := (one_zero_level k 4 hk1 (by decide) (by norm_num) c H L hs).2 hc0
  rw [hY]
  set f : ℂ → ℂ := fun t => 4 ^ k * (1 - 1 / t) ^ 4 with hf
  change (minpoly ℚ (f c)).natDegree = k + 2
  have hdegc := minpoly_c_degree4 hk hk3 hs
  have hci : IsIntegral ℚ c := by
    by_contra hni
    rw [minpoly.eq_zero hni, natDegree_zero] at hdegc
    omega
  -- every root of the minimal polynomial of `c` is a solution
  have hroots : ∀ c' ∈ (minpoly ℚ c).aroots ℂ, ∃ (H' : ℂ[X]) (L' : ℂ), SolvesWith k 4 0 (X - C c') H' L' := by
    intro c' hc'
    rw [mem_aroots] at hc'
    obtain ⟨-, heqn⟩ := (one_zero_iff k 4 hk1 (by decide) (by norm_num) c).mp ⟨H, L, hs⟩
    have hEc : aeval c (Epoly4 k) = 0 := (eqn_iff_aeval4 k c).mp heqn
    obtain ⟨q, hq⟩ := minpoly.dvd ℚ c hEc
    have hEc' : aeval c' (Epoly4 k) = 0 := by rw [hq, map_mul, hc'.2, zero_mul]
    apply (one_zero_iff k 4 hk1 (by decide) (by norm_num) c').mpr
    refine ⟨?_, (eqn_iff_aeval4 k c').mpr hEc'⟩
    -- `k c'/N = 1` would make `c'` rational, so `[ℚ(c) : ℚ] = 1`
    intro hx1'
    have hN : ((k + 4 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k + 4 ≠ 0 by omega)
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hc'q : c' = algebraMap ℚ ℂ (((k + 4 : ℕ) : ℚ) / k) := by
      rw [div_eq_one_iff_eq hN] at hx1'
      simp only [map_div₀, map_natCast]
      field_simp
      linear_combination hx1'
    have hmin : minpoly ℚ c = X - C (((k + 4 : ℕ) : ℚ) / k) := by
      rw [← minpoly.eq_X_sub_C (B := ℂ)]
      exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hci) (hc'q ▸ hc'.2) (minpoly.monic hci)
    rw [hmin, natDegree_X_sub_C] at hdegc
    omega
  -- `Y` as an element of `ℚ(c)`
  set g := IntermediateField.AdjoinSimple.gen ℚ c with hg
  set y : ℚ⟮c⟯ := 4 ^ k * (1 - 1 / g) ^ 4 with hydef
  have hy : (y : ℂ) = f c := by
    change (IntermediateField.val ℚ⟮c⟯) y = f c
    rw [hydef, map_mul, map_pow, map_pow, map_sub, map_one, map_div₀, map_one, map_ofNat, hg]
    rfl
  have hYmin : minpoly ℚ (f c) = minpoly ℚ y := by rw [← hy, IntermediateField.minpoly_eq]
  have : FiniteDimensional ℚ ℚ⟮c⟯ := IntermediateField.adjoin.finiteDimensional hci
  have hup : (minpoly ℚ (f c)).natDegree ≤ k + 2 := by
    rw [hYmin]
    calc (minpoly ℚ y).natDegree ≤ Module.finrank ℚ ℚ⟮c⟯ := minpoly.natDegree_le y
      _ = k + 2 := by rw [IntermediateField.adjoin.finrank hci, hdegc]
  have hmaps : ∀ c' ∈ (minpoly ℚ c).aroots ℂ, f c' ∈ (minpoly ℚ (f c)).aroots ℂ := by
    intro c' hc'
    set σ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hci).symm ⟨c', hc'⟩
    have hσ : σ g = c' := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hci ⟨c', hc'⟩
    have hσy : σ y = f c' := by
      rw [hydef, map_mul, map_pow, map_pow, map_sub, map_one, map_div₀, map_one, map_ofNat, hσ]
    rw [mem_aroots]
    refine ⟨by rw [hYmin]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), ?_⟩
    rw [← hσy, hYmin, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hinj : ∀ c₁ ∈ (minpoly ℚ c).aroots ℂ, ∀ c₂ ∈ (minpoly ℚ c).aroots ℂ, f c₁ = f c₂ → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ heq
    obtain ⟨H₁, L₁, hs₁⟩ := hroots c₁ h₁
    obtain ⟨H₂, L₂, hs₂⟩ := hroots c₂ h₂
    apply one_zero_four_Y_injective hk hs₁ hs₂
    rw [((one_zero_level k 4 hk1 (by decide) (by norm_num) c₁ H₁ L₁ hs₁).2 (ne_zero_of_solution4 hk1 hs₁)).1,
      ((one_zero_level k 4 hk1 (by decide) (by norm_num) c₂ H₂ L₂ hs₂).2 (ne_zero_of_solution4 hk1 hs₂)).1]
    exact heq
  have hnodup : ((minpoly ℚ c).aroots ℂ).Nodup :=
    nodup_roots ((PerfectField.separable_of_irreducible (minpoly.irreducible hci)).map)
  have hcard : ((minpoly ℚ c).aroots ℂ).toFinset.card = k + 2 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_aroots_eq_natDegree, hdegc]
  have hle : ((minpoly ℚ c).aroots ℂ).toFinset.card ≤ ((minpoly ℚ (f c)).aroots ℂ).toFinset.card := by
    rw [← Finset.card_image_of_injOn (f := f) (fun a ha b hb hab => hinj a (Multiset.mem_toFinset.mp ha) b
      (Multiset.mem_toFinset.mp hb) hab)]
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact Multiset.mem_toFinset.mpr (hmaps a (Multiset.mem_toFinset.mp ha))
  have hle2 : ((minpoly ℚ (f c)).aroots ℂ).toFinset.card ≤ (minpoly ℚ (f c)).natDegree :=
    (Multiset.toFinset_card_le _).trans IsAlgClosed.card_aroots_eq_natDegree.le
  omega

lemma solvesWith_map4 {k : ℕ} {Q H : ℝ[X]} {L : ℝ}
    (heq : X ^ k * Q ^ 4 = (C (k : ℝ) * Q + C 4 * X * derivative Q) ^ 2 * H + C L) (h1 : H.eval 1 = 0) :
    SolvesWith k 4 0 (Q.map (algebraMap ℝ ℂ)) (H.map (algebraMap ℝ ℂ)) (L : ℂ) := by
  refine ⟨?_, fun _ => ?_⟩
  · have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) heq
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_X, map_C, derivative_map,
      map_natCast, map_ofNat] at h
    rw [congrFun Complex.coe_algebraMap L] at h
    rw [Fpoly, Dpoly, if_pos rfl, mul_zero, pow_zero, mul_one, h, Nat.cast_ofNat, map_ofNat C 4]
    simp [derivative_map]
  · rw [eval_map, eval₂_at_one, h1, map_zero]

/-- **Paper B, Theorem 5.1(1), (2), for `h = 4` and odd `k ≥ 3`**: `[ℚ(C²_{k,2,2}) : ℚ] = k + 2`, for the sharp
constant itself. -/
theorem degree_C_one_four_odd (k : ℕ) (hk : Odd k) (hk3 : 3 ≤ k) :
    (minpoly ℚ (C2 k 2 ^ 2)).natDegree = k + 2 := by
  obtain ⟨⟨Q, ⟨hmon, hdeg, hroots, H, L, heq, h1⟩, -⟩, hall⟩ :=
    DiscreteSmoothing.ruleset_class2_even k (by omega) 1 le_rfl
  obtain ⟨hpos, hin, hlb, hiff⟩ := hall Q H L hmon hdeg hroots heq h1
  have hval : C2 k 2 = (2 : ℝ) ^ k * Real.sqrt L / |Q.eval 0| ^ 2 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨_, hin, ((hiff _ hin).mpr rfl).symm⟩, ?_⟩
    rintro c ⟨u, hu, rfl⟩
    exact hlb u hu
  have hs := solvesWith_map4 heq h1
  obtain ⟨r, -, -, hQ⟩ := hroots
  rw [Fin.prod_univ_one] at hQ
  have hQc : Q.map (algebraMap ℝ ℂ) = X - C ((r 0 : ℝ) : ℂ) := by
    rw [hQ, Polynomial.map_sub, map_X, map_C]
    rfl
  rw [hQc] at hs
  have h := one_zero_four_Y_degree hk hk3 hs
  have hYv : Yval k 4 (X - C ((r 0 : ℝ) : ℂ)) (L : ℂ) = ((C2 k 2 ^ 2 : ℝ) : ℂ) := by
    rw [hval, Yval, div_pow, mul_pow, Real.sq_sqrt hpos.le, ← pow_mul, sq_abs, ← hQc, eval_map, eval₂_at_zero,
      coeff_zero_eq_eval_zero, congrFun Complex.coe_algebraMap]
    push_cast
    rw [pow_mul' (2 : ℂ) k 2]
    norm_num
    try ring
  rw [hYv, minpoly_real] at h
  exact h

end PaperB

#print axioms PaperB.minpoly_c_degree4
#print axioms PaperB.one_zero_four_Y_degree
#print axioms PaperB.degree_C_one_four_odd
