import PaperA.Higher2

/-!
# The recursion for all coefficients (Proposition 5.8)

`flow_recursion`: there is exactly one family `a r j` (`j ≤ r + 1`), the coefficients of `ε^r X^j` in `P`, such that the solution `V` of
`V̇ = 2 X V' P - 2 k V P - 4 X V P'`, `V|_{ε=0} = W`, is `(1 - ε X)` times a monic polynomial of degree `k - 1` in `X`.
-/

open PowerSeries

namespace DiscreteSmoothing.Limit

section
variable {q : ℕ}

/-- The coefficient of `X^m` in `2 X V' p - 2 k V p - 4 X V p'` for a polynomial `p` of degree less than `L`, `k = q + 1`. -/
noncomputable def lv (q : ℕ) (V : ℝ⟦X⟧) (L : ℕ) (p : ℕ → ℝ) (m : ℤ) : ℝ :=
  ∑ j ∈ Finset.range L, (2 * ((m : ℝ) - ((q : ℝ) + 1)) - 6 * j) * cz V (m - j) * p j

lemma cz_neg (f : ℝ⟦X⟧) {m : ℤ} (h : m < 0) : cz f m = 0 := by unfold cz; rw [ite_eq_right (by omega)]

lemma cz_above {f : ℝ⟦X⟧} {d : ℕ} (h : ∀ n, d ≤ n → coeff n f = 0) {m : ℤ} (hm : (d : ℤ) ≤ m) : cz f m = 0 := by
  unfold cz; rw [ite_eq_left (by omega)]; exact h _ (by omega)

/-- The leading coefficients determine `p`, and can be prescribed. -/
lemma lv_solve {W : ℝ⟦X⟧} (h1 : coeff q W = 1) (h2 : ∀ n, q + 1 ≤ n → coeff n W = 0) :
    ∀ (N : ℕ) (T : ℕ → ℝ), (∀ n, q + N ≤ n → T n = 0) → ∃ p : ℕ → ℝ, (∀ j, N ≤ j → p j = 0) ∧ ∀ n : ℕ, q ≤ n → lv q W N p n = T n := by
  intro N
  induction N with
  | zero => intro T hT; exact ⟨0, fun _ _ => rfl, fun n hn => by rw [hT n (by omega)]; simp [lv]⟩
  | succ N ih =>
    intro T hT
    set c : ℝ := -T (q + N) / (2 + 4 * N) with hc
    have hpos : (2 + 4 * (N : ℝ)) ≠ 0 := by positivity
    obtain ⟨p, hp, hpT⟩ := ih (fun n => T n - (2 * (((n : ℤ) : ℝ) - ((q : ℝ) + 1)) - 6 * N) * cz W ((n : ℤ) - N) * c) fun n hn => by
      rcases Nat.lt_or_ge (q + N) n with h | h
      · rw [hT n (by omega), cz_above h2 (by push_cast; omega)]; ring
      · have : n = q + N := by omega
        subst this
        have e : (((q + N : ℕ) : ℤ) - N) = ((q : ℕ) : ℤ) := by push_cast; ring
        rw [e, cz_nat, h1, hc]; push_cast; field_simp; ring
    refine ⟨Function.update p N c, fun j hj => by rw [Function.update_of_ne (by omega), hp j (by omega)], fun n hn => ?_⟩
    have h3 : lv q W (N + 1) (Function.update p N c) n = lv q W N p n +
        (2 * (((n : ℤ) : ℝ) - ((q : ℝ) + 1)) - 6 * N) * cz W ((n : ℤ) - N) * c := by
      unfold lv
      rw [Finset.sum_range_succ, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_range.mp hj).ne]
    rw [h3, hpT n hn]; ring

lemma lv_unique {W : ℝ⟦X⟧} (h1 : coeff q W = 1) (h2 : ∀ n, q + 1 ≤ n → coeff n W = 0) :
    ∀ (N : ℕ) (p : ℕ → ℝ), (∀ n : ℕ, q ≤ n → lv q W N p n = 0) → ∀ j < N, p j = 0 := by
  intro N
  induction N with
  | zero => intro p _ j hj; omega
  | succ N ih =>
    intro p hp
    have hN : p N = 0 := by
      have h3 := hp (q + N) (by omega)
      unfold lv at h3
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => ?_, zero_add] at h3
      · have e : (((q + N : ℕ) : ℤ) - N) = ((q : ℕ) : ℤ) := by push_cast; ring
        rw [e, cz_nat, h1] at h3
        have h4 : (2 + 4 * (N : ℝ)) * p N = 0 := by push_cast at h3; linear_combination -h3
        exact (mul_eq_zero.mp h4).resolve_left (by positivity)
      · have := Finset.mem_range.mp hj
        rw [cz_above h2 (by push_cast; omega)]; ring
    intro j hj
    rcases Nat.lt_or_ge j N with h | h
    · refine ih p (fun n hn => ?_) j h
      have h3 := hp n hn
      unfold lv at h3 ⊢
      rw [Finset.sum_range_succ, hN, mul_zero, add_zero] at h3
      exact h3
    · rw [show j = N by omega]; exact hN

/-- The degrees of the coefficients of `V` if the shape is right. -/
lemma shape_degree {V : ℕ → ℝ⟦X⟧} (h2 : ∀ n, q + 1 ≤ n → coeff n (V 0) = 0) {μ : ℕ} (hs : Shapes q μ V) (i : ℕ) (hi : i ≤ μ) (n : ℕ)
    (hn : q + 2 ≤ n) : coeff n (V i) = 0 := by
  have hw : ∀ i ≤ μ, ∀ n, q + 1 ≤ n → coeff n (wr V i) = 0 := fun i hi n hn => by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [wr_zero]; exact h2 n hn
    · exact hs i h hi n (by omega)
  rcases i with _ | i
  · exact h2 n (by omega)
  · have h3 := hw (i + 1) hi n (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [wr_succ, map_add, mul_comm, coeff_succ_mul_X, hw i (by omega) m (by omega), zero_add] at h3
    exact h3

/-- The part of the flow equation without the unknown `a r`. -/
noncomputable def rest (q : ℕ) (V : ℕ → ℝ⟦X⟧) (a : ℕ → ℕ → ℝ) (r : ℕ) (m : ℤ) : ℝ :=
  ∑ i ∈ Finset.range r, lv q (V (i + 1)) (r - (i + 1) + 2) (a (r - (i + 1))) m

lemma flows_iff (q : ℕ) (a : ℕ → ℕ → ℝ) (V : ℕ → ℝ⟦X⟧) : Flows q a V ↔
    ∀ (r : ℕ) (m : ℤ), ((r : ℝ) + 1) * cz (V (r + 1)) m = lv q (V 0) (r + 2) (a r) m + rest q V a r m := by
  refine forall_congr' fun r => forall_congr' fun m => ?_
  have h : ∑ p ∈ Finset.antidiagonal r, ∑ j ∈ Finset.range (p.2 + 2), (2 * ((m : ℝ) - ((q : ℝ) + 1)) - 6 * j) * cz (V p.1) (m - j) * a p.2 j =
      lv q (V 0) (r + 2) (a r) m + rest q V a r m := by
    refine (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l => lv q (V i) (l + 2) (a l) m) r).trans ?_
    rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
    rfl
  rw [h]

lemma rest_congr {V V' : ℕ → ℝ⟦X⟧} {a a' : ℕ → ℕ → ℝ} {r : ℕ} (hV : ∀ i ≤ r, V i = V' i) (ha : ∀ i < r, a i = a' i) (m : ℤ) :
    rest q V a r m = rest q V' a' r m := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [hV (i + 1) (by omega), ha _ (by omega)]

lemma rest_above {V : ℕ → ℝ⟦X⟧} {a : ℕ → ℕ → ℝ} (h2 : ∀ n, q + 1 ≤ n → coeff n (V 0) = 0) {r : ℕ} (hs : Shapes q r V) (n : ℕ)
    (hn : q + (r + 2) ≤ n) : rest q V a r n = 0 := by
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  have h3 := Finset.mem_range.mp hi
  have h4 := Finset.mem_range.mp hj
  have h5 : cz (V (i + 1)) ((n : ℤ) - j) = 0 := cz_above (d := q + 2) (fun n hn => shape_degree h2 hs (i + 1) (by omega) n hn)
    (by push_cast; omega)
  rw [h5]; ring

/-- One step: the next coefficients exist. -/
lemma step_exists {V : ℕ → ℝ⟦X⟧} {a : ℕ → ℕ → ℝ} (h1 : coeff q (V 0) = 1) (h2 : ∀ n, q + 1 ≤ n → coeff n (V 0) = 0) {r : ℕ}
    (hs : Shapes q r V) : ∃ p : ℕ → ℝ, (∀ j, r + 2 ≤ j → p j = 0) ∧
      ∀ n : ℕ, q ≤ n → lv q (V 0) (r + 2) p n + rest q V a r n = -((r : ℝ) + 1) * coeff n (X * wr V r) := by
  obtain ⟨p, hp, hpT⟩ := lv_solve h1 h2 (r + 2) (fun n => -((r : ℝ) + 1) * coeff n (X * wr V r) - rest q V a r n) fun n hn => by
    have h3 : coeff n (X * wr V r) = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [mul_comm, coeff_succ_mul_X]
      rcases Nat.eq_zero_or_pos r with rfl | h
      · rw [wr_zero]; exact h2 m (by omega)
      · exact hs r h le_rfl m (by omega)
    rw [h3, rest_above h2 hs n hn]; ring
  exact ⟨p, hp, fun n hn => by rw [hpT n hn]; ring⟩

/-- The equation that expresses the shape at the order `r + 1`. -/
lemma shape_step {V : ℕ → ℝ⟦X⟧} {a : ℕ → ℕ → ℝ} (hV : Flows q a V) (r n : ℕ) : coeff n (wr V (r + 1)) = 0 ↔
    lv q (V 0) (r + 2) (a r) n + rest q V a r n = -((r : ℝ) + 1) * coeff n (X * wr V r) := by
  have h1 := (flows_iff q a V).mp hV r n
  rw [cz_nat] at h1
  rw [← h1, wr_succ, map_add]
  have h2 : ((r : ℝ) + 1) ≠ 0 := by positivity
  constructor
  · intro h; linear_combination ((r : ℝ) + 1) * h
  · intro h
    refine (mul_eq_zero.mp (?_ : ((r : ℝ) + 1) * _ = 0)).resolve_left h2
    linear_combination h

theorem flow_exists {W : ℝ⟦X⟧} (h1 : coeff q W = 1) (h2 : ∀ n, q + 1 ≤ n → coeff n W = 0) :
    ∃ (a : ℕ → ℕ → ℝ) (V : ℕ → ℝ⟦X⟧), (∀ r j, r + 1 < j → a r j = 0) ∧ V 0 = W ∧ Flows q a V ∧ ∀ μ, Shapes q μ V := by
  classical
  -- the recursion for the pairs `(V r, a (r - 1))`
  let good : ℕ → (ℕ → ℝ⟦X⟧) → (ℕ → ℕ → ℝ) → (ℕ → ℝ) → Prop := fun r V a p => (∀ j, r + 2 ≤ j → p j = 0) ∧
    ∀ n : ℕ, q ≤ n → lv q (V 0) (r + 2) p n + rest q V a r n = -((r : ℝ) + 1) * coeff n (X * wr V r)
  let pick : ℕ → (ℕ → ℝ⟦X⟧ × (ℕ → ℝ)) → ℕ → ℝ := fun r f =>
    if h : ∃ p, good r (fun i => (f i).1) (fun i => (f (i + 1)).2) p then h.choose else 0
  let Φ : ℕ → (ℕ → ℝ⟦X⟧ × (ℕ → ℝ)) → ℝ⟦X⟧ × (ℕ → ℝ) := fun r f =>
    (mk fun n => ((r : ℝ) + 1)⁻¹ * (lv q (f 0).1 (r + 2) (pick r f) n + rest q (fun i => (f i).1) (fun i => (f (i + 1)).2) r n), pick r f)
  have hΦ : ∀ r f g, (∀ i ≤ r, f i = g i) → Φ r f = Φ r g := by
    intro r f g h
    have hr : ∀ m, rest q (fun i => (f i).1) (fun i => (f (i + 1)).2) r m = rest q (fun i => (g i).1) (fun i => (g (i + 1)).2) r m :=
      rest_congr (fun i hi => by beta_reduce; rw [h i hi]) fun i hi => by beta_reduce; rw [h (i + 1) (by omega)]
    have hw : wr (fun i => (f i).1) r = wr (fun i => (g i).1) r :=
      Finset.sum_congr rfl fun i hi => by beta_reduce; rw [h i (by have := Finset.mem_range.mp hi; omega)]
    have hg : good r (fun i => (f i).1) (fun i => (f (i + 1)).2) = good r (fun i => (g i).1) (fun i => (g (i + 1)).2) := by
      funext p; simp only [good]; rw [hw, h 0 (Nat.zero_le r)]; simp only [hr]
    have hp : pick r f = pick r g := by simp only [pick]; rw [hg]
    simp only [Φ]; rw [hp, h 0 (Nat.zero_le r)]; simp only [hr]
  obtain ⟨f, hf0, hf⟩ := Flow.exists_rec ((W, 0) : ℝ⟦X⟧ × (ℕ → ℝ)) Φ hΦ
  let V : ℕ → ℝ⟦X⟧ := fun i => (f i).1
  let a : ℕ → ℕ → ℝ := fun i => (f (i + 1)).2
  have hV0 : V 0 = W := by simp only [V, hf0]
  have ha : ∀ r, a r = pick r f := fun r => by simp only [a, hf]; rfl
  have hflow : Flows q a V := (flows_iff q a V).mpr fun r m => by
    have h3 : V (r + 1) = mk fun n => ((r : ℝ) + 1)⁻¹ * (lv q (V 0) (r + 2) (a r) n + rest q V a r n) := by
      rw [ha]; simp only [V, hf]; rfl
    have h4 : ((r : ℝ) + 1) ≠ 0 := by positivity
    rcases lt_or_ge m 0 with hm | hm
    · have h5 : ∀ (U : ℝ⟦X⟧) (L : ℕ) (p : ℕ → ℝ), lv q U L p m = 0 := fun U L p => Finset.sum_eq_zero fun j _ => by
        rw [cz_neg U (by omega : m - (j : ℤ) < 0)]; ring
      rw [cz_neg _ hm, h5, rest, Finset.sum_eq_zero fun i _ => h5 _ _ _]; ring
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [cz_nat, h3, coeff_mk]; field_simp
  have hV1 : coeff q (V 0) = 1 := by rw [hV0]; exact h1
  have hV2 : ∀ n, q + 1 ≤ n → coeff n (V 0) = 0 := by rw [hV0]; exact h2
  have hgood : ∀ r, Shapes q r V → good r V a (a r) := fun r hs => by
    have hex : ∃ p, good r V a p := step_exists hV1 hV2 hs
    have h3 : a r = hex.choose := by rw [ha]; exact dite_eq_left hex
    rw [h3]; exact hex.choose_spec
  have hshape : ∀ r, Shapes q r V := by
    intro r
    induction r with
    | zero => intro i h3 h4; omega
    | succ r ih =>
      intro i h3 h4 n hn
      rcases Nat.lt_or_ge i (r + 1) with h | h
      · exact ih i h3 (by omega) n hn
      · rw [show i = r + 1 by omega]
        exact (shape_step hflow r n).mpr ((hgood r ih).2 n hn)
  exact ⟨a, V, fun r j hj => (hgood r (hshape r)).1 j (by omega), hV0, hflow, hshape⟩

/-- The solution of the flow equation is determined by its initial value. -/
lemma flow_unique {a : ℕ → ℕ → ℝ} {V V' : ℕ → ℝ⟦X⟧} (h0 : V 0 = V' 0) (hV : Flows q a V) (hV' : Flows q a V') : V = V' := by
  funext r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases r with _ | r
    · exact h0
    · ext n
      have h1 := (flows_iff q a V).mp hV r n
      have h2 := (flows_iff q a V').mp hV' r n
      rw [cz_nat] at h1 h2
      rw [rest_congr (V' := V') (a' := a) (fun i hi => ih i (by omega)) (fun _ _ => rfl), h0, ← h2] at h1
      exact mul_left_cancel₀ (by positivity : ((r : ℝ) + 1) ≠ 0) h1

theorem flow_coeff_unique {W : ℝ⟦X⟧} (h1 : coeff q W = 1) (h2 : ∀ n, q + 1 ≤ n → coeff n W = 0) {a a' : ℕ → ℕ → ℝ} {V V' : ℕ → ℝ⟦X⟧}
    (ha : ∀ r j, r + 1 < j → a r j = 0) (ha' : ∀ r j, r + 1 < j → a' r j = 0) (h0 : V 0 = W) (h0' : V' 0 = W)
    (hV : Flows q a V) (hV' : Flows q a' V') (hs : ∀ μ, Shapes q μ V) (hs' : ∀ μ, Shapes q μ V') : a = a' := by
  have key : ∀ r, a r = a' r ∧ V r = V' r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      have hVr : V r = V' r := by
        rcases r with _ | r
        · rw [h0, h0']
        · ext n
          have e1 := (flows_iff q a V).mp hV r n
          have e2 := (flows_iff q a' V').mp hV' r n
          rw [cz_nat] at e1 e2
          rw [rest_congr (V' := V') (a' := a') (fun i hi => (ih i (by omega)).2) (fun i hi => (ih i (by omega)).1), h0, ← h0',
            (ih r (by omega)).1, ← e2] at e1
          exact mul_left_cancel₀ (by positivity : ((r : ℝ) + 1) ≠ 0) e1
      refine ⟨?_, hVr⟩
      have hall : ∀ i ≤ r, V i = V' i := fun i hi => by
        rcases Nat.lt_or_ge i r with h | h
        · exact (ih i h).2
        · rw [show i = r by omega]; exact hVr
      have hwr : wr V r = wr V' r := Finset.sum_congr rfl fun i hi => by rw [hall i (by have := Finset.mem_range.mp hi; omega)]
      have hd : ∀ n : ℕ, q ≤ n → lv q W (r + 2) (fun j => a r j - a' r j) n = 0 := fun n hn => by
        have e1 := (shape_step hV r n).mp (hs (r + 1) (r + 1) (by omega) le_rfl n hn)
        have e2 := (shape_step hV' r n).mp (hs' (r + 1) (r + 1) (by omega) le_rfl n hn)
        rw [rest_congr (V' := V') (a' := a') hall (fun i hi => (ih i hi).1), hwr, ← e2, h0, h0'] at e1
        have e3 : lv q W (r + 2) (fun j => a r j - a' r j) n = lv q W (r + 2) (a r) n - lv q W (r + 2) (a' r) n := by
          unfold lv; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [e3]; linear_combination e1
      funext j
      rcases Nat.lt_or_ge j (r + 2) with h | h
      · exact sub_eq_zero.mp (lv_unique h1 h2 (r + 2) _ hd j h)
      · rw [ha r j (by omega), ha' r j (by omega)]
  exact funext fun r => (key r).1

/-- Rescaling `X = R Y`, `ε = ε'/R`. -/
lemma flows_scale {R : ℝ} (hR : 0 < R) {a : ℕ → ℕ → ℝ} {V V' : ℕ → ℝ⟦X⟧} (h0 : ∀ n, coeff n (V' 0) = coeff n (V 0) * R ^ n / R ^ q)
    (hV : Flows q a V) (hV' : Flows q (fun r j => a r j * R ^ j / R ^ (r + 1)) V') :
    ∀ r n, coeff n (wr V r) = coeff n (wr V' r) * (R ^ q * R ^ r / R ^ n) := by
  have hR0 : R ≠ 0 := hR.ne'
  let U : ℕ → ℝ⟦X⟧ := fun r => mk fun n => coeff n (V' r) * (R ^ q * R ^ r / R ^ n)
  have hU : ∀ (r : ℕ) (m : ℤ), cz (U r) m = cz (V' r) m * R ^ ((q : ℤ) + r - m) := fun r m => by
    rcases lt_or_ge m 0 with hm | hm
    · rw [cz_neg _ hm, cz_neg _ hm, zero_mul]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [cz_nat, cz_nat, zpow_sub₀ hR0, zpow_add₀ hR0, zpow_natCast, zpow_natCast, zpow_natCast]
      simp only [U, coeff_mk]
  have hUV : U = V := by
    refine flow_unique (a := a) ?_ (fun r m => ?_) hV
    · ext n
      simp only [U, coeff_mk]
      rw [h0]; field_simp
    · have h1 := hV' r m
      rw [hU]
      have e : ((r : ℝ) + 1) * (cz (V' (r + 1)) m * R ^ ((q : ℤ) + ((r + 1 : ℕ) : ℤ) - m)) =
          (((r : ℝ) + 1) * cz (V' (r + 1)) m) * R ^ ((q : ℤ) + ((r + 1 : ℕ) : ℤ) - m) := by ring
      rw [e, h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      have e2 : R ^ ((q : ℤ) + p.1 - (m - j)) * (R ^ (p.2 + 1)) = R ^ ((q : ℤ) + ((r + 1 : ℕ) : ℤ) - m) * R ^ j := by
        rw [← zpow_natCast R (p.2 + 1), ← zpow_natCast R j, ← zpow_add₀ hR0, ← zpow_add₀ hR0]
        congr 1; push_cast; omega
      have hpw : R ^ (p.2 + 1) ≠ 0 := pow_ne_zero _ hR0
      rw [hU]
      have e3 : R ^ ((q : ℤ) + p.1 - (m - j)) = R ^ ((q : ℤ) + ((r + 1 : ℕ) : ℤ) - m) * R ^ j / R ^ (p.2 + 1) := by
        rw [eq_div_iff hpw]; exact e2
      rw [e3]; ring
  intro r n
  rw [← hUV, ← cz_nat, ← cz_nat, wr, wr, cz_sum, cz_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ r := by have := Finset.mem_range.mp hi; omega
  rw [cz_X_pow_mul, cz_X_pow_mul, hU]
  congr 1
  have e4 : ((q : ℤ) + i - ((n : ℤ) - ((r - i : ℕ) : ℤ))) = (q : ℤ) + r - n := by omega
  rw [e4, zpow_sub₀ hR0, zpow_add₀ hR0, zpow_natCast, zpow_natCast, zpow_natCast]

/-- **Proposition 5.8, the recursion.** -/
theorem flow_recursion {W : ℝ⟦X⟧} (h1 : coeff q W = 1) (h2 : ∀ n, q + 1 ≤ n → coeff n W = 0) :
    ∃! a : ℕ → ℕ → ℝ, (∀ r j, r + 1 < j → a r j = 0) ∧ ∃ V : ℕ → ℝ⟦X⟧, V 0 = W ∧ Flows q a V ∧ ∀ μ, Shapes q μ V := by
  obtain ⟨a, V, ha, h0, hV, hs⟩ := flow_exists h1 h2
  exact ⟨a, ⟨ha, V, h0, hV, hs⟩, fun a' ⟨ha', V', h0', hV', hs'⟩ => flow_coeff_unique h1 h2 ha' ha h0' h0 hV' hV hs' hs⟩

end

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.flow_recursion
