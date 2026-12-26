import SmoothingCore.OrderedField

/-!
# Lagrange Interpolation, Sign Alternation, Sharp Bound, and Uniqueness

Lemmas L2.1, L2.2, L2.3, over ANY linearly ordered field `K` and ANY degree `n : Nat`,
with zero `sorry`, zero `axiom`, and standard Lean axioms only.

Proved here:
1. `lagrange_interp_zero` (L2.1): exact Lagrange interpolation identity at `0`.
2. `lagrangeWeight_sign` (L2.2): for `0 < x_0 < ... < x_n`, `(-1)^i * w_i > 0`.
3. `equioscillation_uniqueness` (L2.3): alternating sign inequalities at `n + 1`
   positive nodes force `P = P_star`.
4. `class1_sharp_bound_and_uniqueness`: sharp minimax bound and strict uniqueness
   for Class 1 (unrestricted symmetric kernels).
5. `class2_sharp_bound_and_uniqueness`: sharp minimax bound and strict uniqueness
   for Class 2 (nonnegative Fourier transform), even against competitors that are not squares.
-/

namespace SmoothingCore

open scoped SmoothingCore

section Lagrange

variable {K : Type} [F : OrderedField K]

/-- Finite sum of polynomials `∑_{i=0}^{n-1} f i`. -/
def polySum : Nat → (Nat → Poly K) → Poly K
  | 0, _ => Poly.zero
  | n + 1, f => Poly.add (polySum n f) (f n)

/-- Finite product of polynomials `∏_{i=0}^{n-1} f i`. -/
def polyProd : Nat → (Nat → Poly K) → Poly K
  | 0, _ => Poly.one
  | n + 1, f => Poly.mul (polyProd n f) (f n)

theorem eval_polySum (n : Nat) (f : Nat → Poly K) (x : K) :
    Poly.eval (polySum n f) x = sumRange n (fun i => Poly.eval (f i) x) := by
  induction n with
  | zero => exact Poly.eval_zero x
  | succ k ih =>
    simp only [polySum, sumRange, Poly.eval_add, ih]

theorem eval_polyProd (n : Nat) (f : Nat → Poly K) (x : K) :
    Poly.eval (polyProd n f) x = prodRange n (fun i => Poly.eval (f i) x) := by
  induction n with
  | zero => exact Poly.eval_one x
  | succ k ih =>
    simp only [polyProd, prodRange, Poly.eval_mul, ih]

theorem degLe_polySum {n d : Nat} {f : Nat → Poly K}
    (hf : ∀ i, i < n → Poly.DegLe (f i) d) : Poly.DegLe (polySum n f) d := by
  induction n with
  | zero => intro i _; rfl
  | succ k ih =>
    exact Poly.degLe_add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf k (Nat.lt_succ_self k))

/-- Degree of a product of `m` factors where each factor has degree `≤ 1` and the
    factor at index `i` (when `i < m`) has degree `≤ 0`. -/
theorem degLe_polyProd_skip (m i : Nat) (f : Nat → Poly K)
    (h1 : ∀ j, j < m → Poly.DegLe (f j) 1)
    (h0 : Poly.DegLe (f i) 0) :
    Poly.DegLe (polyProd m f) (if i < m then m - 1 else m) := by
  induction m with
  | zero =>
    simp only [Nat.not_lt_zero, ite_false, polyProd]
    exact Poly.degLe_const fone
  | succ k ih =>
    simp only [polyProd]
    by_cases hik : i = k
    · subst hik
      have hlt : i < i + 1 := Nat.lt_succ_self i
      have hnlt : ¬ (i < i) := Nat.lt_irrefl i
      simp only [hlt, ite_true, Nat.add_sub_cancel]
      have hprev := ih (fun j hj => h1 j (Nat.lt_succ_of_lt hj))
      simp only [hnlt, ite_false] at hprev
      have := Poly.degLe_mul hprev h0
      simpa [Nat.add_zero] using this
    · by_cases hlt : i < k
      · have hlt1 : i < k + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt1, ite_true]
        have hprev := ih (fun j hj => h1 j (Nat.lt_succ_of_lt hj))
        simp only [hlt, ite_true] at hprev
        have hmul := Poly.degLe_mul hprev (h1 k (Nat.lt_succ_self k))
        have hdeg : k - 1 + 1 = k + 1 - 1 := by omega
        rwa [hdeg] at hmul
      · have hnlt1 : ¬ (i < k + 1) := by omega
        simp only [hnlt1, ite_false]
        have hprev := ih (fun j hj => h1 j (Nat.lt_succ_of_lt hj))
        simp only [hlt, ite_false] at hprev
        exact Poly.degLe_mul hprev (h1 k (Nat.lt_succ_self k))

/-- The `i`-th Lagrange basis polynomial for `n + 1` nodes `x 0, ..., x n`. -/
def lagrangeBasis (n : Nat) (x : Nat → K) (i : Nat) : Poly K :=
  polyProd (n + 1) (fun j =>
    if j = i then Poly.one
    else Poly.smul (finv (x i -ᶠ x j)) (Poly.sub Poly.X (Poly.const (x j))))

/-- The `i`-th Lagrange interpolation weight at `0`:
    `w_i = ∏_{j ≠ i} (-x_j) / (x_i - x_j)`. -/
def lagrangeWeight (n : Nat) (x : Nat → K) (i : Nat) : K :=
  prodRange (n + 1) (fun j =>
    if j = i then fone
    else (-ᶠ(x j)) /ᶠ (x i -ᶠ x j))

theorem degLe_lagrangeBasis (n : Nat) (x : Nat → K) {i : Nat} (hi : i < n + 1) :
    Poly.DegLe (lagrangeBasis n x i) n := by
  have h := degLe_polyProd_skip (n + 1) i
    (fun j => if j = i then Poly.one
              else Poly.smul (finv (x i -ᶠ x j)) (Poly.sub Poly.X (Poly.const (x j))))
    (fun j _ => by
      split
      · exact Poly.degLe_of_le (Poly.degLe_const fone) (Nat.zero_le 1)
      · exact Poly.degLe_smul _ (Poly.degLe_sub Poly.degLe_X
          (Poly.degLe_of_le (Poly.degLe_const _) (Nat.zero_le 1))))
    (by simp only [ite_true]; exact Poly.degLe_const fone)
  simp only [hi, ite_true, Nat.add_sub_cancel] at h
  exact h

theorem eval_lagrangeBasis_self {n : Nat} {x : Nat → K}
    (hdist : ∀ a b, a < n + 1 → b < n + 1 → a ≠ b → x a ≠ x b)
    {i : Nat} (hi : i < n + 1) :
    Poly.eval (lagrangeBasis n x i) (x i) = fone := by
  unfold lagrangeBasis
  rw [eval_polyProd, ← prodRange_one (n + 1)]
  apply prodRange_congr; intro j hj
  by_cases hji : j = i
  · simp [hji, Poly.eval_one]
  · simp only [hji, ite_false, Poly.eval_smul, Poly.eval_sub, Poly.eval_X, Poly.eval_const]
    have hne : x i -ᶠ x j ≠ fzero := by
      intro h0; exact hdist i j hi hj (Ne.symm hji) (sub_eq_zero.mp h0)
    exact inv_mul_cancel hne

theorem eval_lagrangeBasis_other {n : Nat} {x : Nat → K}
    {i k : Nat} (hk : k < n + 1) (hne : k ≠ i) :
    Poly.eval (lagrangeBasis n x i) (x k) = fzero := by
  unfold lagrangeBasis
  rw [eval_polyProd]
  apply prodRange_eq_zero_of_exists hk
  simp only [hne, ite_false, Poly.eval_smul, Poly.eval_sub, Poly.eval_X, Poly.eval_const,
             sub_self, mul_zero]

theorem eval_lagrangeBasis_zero (n : Nat) (x : Nat → K) (i : Nat) :
    Poly.eval (lagrangeBasis n x i) fzero = lagrangeWeight n x i := by
  unfold lagrangeBasis lagrangeWeight
  rw [eval_polyProd]
  apply prodRange_congr; intro j _
  by_cases hji : j = i
  · simp [hji, Poly.eval_one]
  · simp only [hji, ite_false, Poly.eval_smul, Poly.eval_sub, Poly.eval_X, Poly.eval_const]
    show finv (x i -ᶠ x j) *ᶠ (fzero -ᶠ x j) = (-ᶠ(x j)) *ᶠ finv (x i -ᶠ x j)
    rw [show fzero -ᶠ x j = -ᶠ(x j) from F.zero_add (-ᶠ(x j))]
    exact F.mul_comm _ _

/-- **Lemma L2.1 (Lagrange interpolation identity at 0).**
    For any polynomial `U` of degree `≤ n` and any `n + 1` pairwise distinct nodes `x_0, ..., x_n`,
    `U(0) = ∑_{i=0}^n U(x_i) * w_i`. -/
theorem lagrange_interp_zero (n : Nat) (x : Nat → K) (U : Poly K)
    (hU : Poly.DegLe U n)
    (hdist : ∀ a b, a < n + 1 → b < n + 1 → a ≠ b → x a ≠ x b) :
    Poly.eval U fzero = sumRange (n + 1) (fun i => Poly.eval U (x i) *ᶠ lagrangeWeight n x i) := by
  let L := polySum (n + 1) (fun i => Poly.smul (Poly.eval U (x i)) (lagrangeBasis n x i))
  have hLdeg : Poly.DegLe L n :=
    degLe_polySum (fun i hi => Poly.degLe_smul _ (degLe_lagrangeBasis n x hi))
  have hdiff : Poly.sub U L = Poly.zero := by
    apply Poly.eq_zero_of_roots n (Poly.sub U L) x (Poly.degLe_sub hU hLdeg) hdist
    intro k hk
    rw [Poly.eval_sub, eval_polySum]
    have hLk : sumRange (n + 1) (fun i =>
        Poly.eval (Poly.smul (Poly.eval U (x i)) (lagrangeBasis n x i)) (x k)) =
        Poly.eval U (x k) := by
      rw [sumRange_single hk]
      · rw [Poly.eval_smul, eval_lagrangeBasis_self hdist hk, mul_one]
      · intro i _ hne
        rw [Poly.eval_smul, eval_lagrangeBasis_other hk (Ne.symm hne), mul_zero]
    rw [hLk, sub_self]
  have hUL : U = L := by
    ext i
    exact sub_eq_zero.mp (congrArg (fun p => p.coeff i) hdiff)
  rw [show Poly.eval U fzero = Poly.eval L fzero from congrArg (fun p => Poly.eval p fzero) hUL,
      eval_polySum]
  apply sumRange_congr; intro i _
  rw [Poly.eval_smul, eval_lagrangeBasis_zero]

/-- **Lemma L2.2 (Sign alternation of Lagrange weights at 0).**
    If `0 < x_0 < x_1 < ... < x_n`, then `(-1)^i * w_i > 0` for all `0 ≤ i ≤ n`. -/
theorem lagrangeWeight_sign (n : Nat) (x : Nat → K)
    (hpos : ∀ j, j < n + 1 → fzero <ᶠ x j)
    (hmono : ∀ a b, a < b → b < n + 1 → x a <ᶠ x b)
    {i : Nat} (hi : i < n + 1) :
    fzero <ᶠ fsign i *ᶠ lagrangeWeight n x i := by
  -- Prove by induction on m ≤ n + 1 that fsign (min m i) * prod_{j < m} factor_j > 0
  have haux : ∀ m : Nat, m ≤ n + 1 →
      fzero <ᶠ fsign (min m i) *ᶠ
        prodRange m (fun j => if j = i then fone else (-ᶠ(x j)) /ᶠ (x i -ᶠ x j)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.zero_min, prodRange, fsign, Nat.zero_mod, ite_true, mul_one]
      exact zero_lt_one
    | succ k ih =>
      intro hk
      rw [prodRange]
      have hprev := ih (by omega)
      by_cases hki : k < i
      · -- k < i: min (k+1) i = k + 1, min k i = k, and factor_k = (-x_k)/(x_i - x_k) < 0
        have hm1 : min (k + 1) i = k + 1 := by omega
        have hm0 : min k i = k := by omega
        have hne : k ≠ i := Nat.ne_of_lt hki
        rw [hm0] at hprev
        rw [hm1, fsign_succ]
        simp only [hne, ite_false]
        have hnum : -ᶠ(x k) <ᶠ fzero := neg_neg_of_pos (hpos k (by omega))
        have hden : fzero <ᶠ x i -ᶠ x k := sub_pos.mpr (hmono k i hki hi)
        have hfac : (-ᶠ(x k)) /ᶠ (x i -ᶠ x k) <ᶠ fzero := div_neg_of_neg_of_pos hnum hden
        have hrew : (-ᶠ(fsign k)) *ᶠ (prodRange k (fun j => if j = i then fone else (-ᶠ(x j)) /ᶠ (x i -ᶠ x j)) *ᶠ ((-ᶠ(x k)) /ᶠ (x i -ᶠ x k))) =
            (fsign k *ᶠ prodRange k (fun j => if j = i then fone else (-ᶠ(x j)) /ᶠ (x i -ᶠ x j))) *ᶠ (-ᶠ((-ᶠ(x k)) /ᶠ (x i -ᶠ x k))) := by
          rw [neg_mul, mul_neg, F.mul_assoc]
        rw [hrew]
        exact F.mul_pos _ _ hprev (neg_pos.mpr hfac)
      · by_cases heq : k = i
        · subst heq
          have hm1 : min (k + 1) k = k := by omega
          have hm0 : min k k = k := Nat.min_self k
          rw [hm0] at hprev
          rw [hm1]
          simp only [ite_true, mul_one]
          exact hprev
        · -- i < k: min (k+1) i = i, min k i = i, and factor_k = (-x_k)/(x_i - x_k) > 0
          have hik : i < k := by omega
          have hm1 : min (k + 1) i = i := by omega
          have hm0 : min k i = i := by omega
          have hne : k ≠ i := heq
          rw [hm0] at hprev
          rw [hm1]
          simp only [hne, ite_false]
          have hnum : -ᶠ(x k) <ᶠ fzero := neg_neg_of_pos (hpos k (by omega))
          have hden : x i -ᶠ x k <ᶠ fzero := sub_neg.mpr (hmono i k hik (by omega))
          have hfac : fzero <ᶠ (-ᶠ(x k)) /ᶠ (x i -ᶠ x k) := div_pos_of_neg_of_neg hnum hden
          have hrew : fsign i *ᶠ (prodRange k (fun j => if j = i then fone else (-ᶠ(x j)) /ᶠ (x i -ᶠ x j)) *ᶠ ((-ᶠ(x k)) /ᶠ (x i -ᶠ x k))) =
              (fsign i *ᶠ prodRange k (fun j => if j = i then fone else (-ᶠ(x j)) /ᶠ (x i -ᶠ x j))) *ᶠ ((-ᶠ(x k)) /ᶠ (x i -ᶠ x k)) := by
            exact (F.mul_assoc _ _ _).symm
          rw [hrew]
          exact F.mul_pos _ _ hprev hfac
  have hfinal := haux (n + 1) (Nat.le_refl (n + 1))
  have hmin : min (n + 1) i = i := by omega
  rw [hmin] at hfinal
  exact hfinal

/-- **Lemma L2.3 (Equioscillation uniqueness over any ordered field).**
    If `P, P_star` have degree `≤ n`, agree at `0`, and `(-1)^i (P(x_i) - P_star(x_i)) ≤ 0`
    at `n + 1` positive ordered nodes `0 < x_0 < ... < x_n`, then `P = P_star`. -/
theorem equioscillation_uniqueness (n : Nat) (x : Nat → K) (P P_star : Poly K)
    (hP : Poly.DegLe P n) (hPstar : Poly.DegLe P_star n)
    (h0 : Poly.eval P fzero = Poly.eval P_star fzero)
    (hpos : ∀ j, j < n + 1 → fzero <ᶠ x j)
    (hmono : ∀ a b, a < b → b < n + 1 → x a <ᶠ x b)
    (hsign : ∀ i, i < n + 1 → fsign i *ᶠ (Poly.eval P (x i) -ᶠ Poly.eval P_star (x i)) ≤ᶠ fzero) :
    P = P_star := by
  let U := Poly.sub P P_star
  have hUdeg : Poly.DegLe U n := Poly.degLe_sub hP hPstar
  have hdist : ∀ a b, a < n + 1 → b < n + 1 → a ≠ b → x a ≠ x b := by
    intro a b ha hb hne
    by_cases hab : a < b
    · exact ne_of_lt (hmono a b hab hb)
    · exact ne_of_gt (hmono b a (by omega) ha)
  have hU0 : Poly.eval U fzero = fzero := by
    rw [Poly.eval_sub, h0, sub_self]
  have hinterp := lagrange_interp_zero n x U hUdeg hdist
  rw [hU0] at hinterp
  have hterm_le : ∀ i, i < n + 1 → Poly.eval U (x i) *ᶠ lagrangeWeight n x i ≤ᶠ fzero := by
    intro i hi
    have hsi : fsign i *ᶠ Poly.eval U (x i) ≤ᶠ fzero := by
      rw [Poly.eval_sub]; exact hsign i hi
    have hwi : fzero <ᶠ fsign i *ᶠ lagrangeWeight n x i := lagrangeWeight_sign n x hpos hmono hi
    have hprod : (fsign i *ᶠ Poly.eval U (x i)) *ᶠ (fsign i *ᶠ lagrangeWeight n x i) ≤ᶠ fzero :=
      mul_nonpos_of_nonpos_of_nonneg hsi (le_of_lt hwi)
    have hrew : (fsign i *ᶠ Poly.eval U (x i)) *ᶠ (fsign i *ᶠ lagrangeWeight n x i) =
        Poly.eval U (x i) *ᶠ lagrangeWeight n x i := by
      calc (fsign i *ᶠ Poly.eval U (x i)) *ᶠ (fsign i *ᶠ lagrangeWeight n x i)
          = (fsign i *ᶠ fsign i) *ᶠ (Poly.eval U (x i) *ᶠ lagrangeWeight n x i) := by
              rw [F.mul_assoc (fsign i), ← F.mul_assoc (Poly.eval U (x i)) (fsign i),
                  F.mul_comm (Poly.eval U (x i)) (fsign i), F.mul_assoc (fsign i),
                  ← F.mul_assoc (fsign i) (fsign i)]
        _ = Poly.eval U (x i) *ᶠ lagrangeWeight n x i := by rw [fsign_mul_self, F.one_mul]
    rwa [hrew] at hprod
  have hall0 := sumRange_eq_zero_of_nonpos hterm_le hinterp.symm
  have hUroots : ∀ i, i < n + 1 → Poly.eval U (x i) = fzero := by
    intro i hi
    have hwi_ne : lagrangeWeight n x i ≠ fzero := by
      intro h0w
      have hposw := lagrangeWeight_sign n x hpos hmono hi
      rw [h0w, mul_zero] at hposw
      exact lt_irrefl fzero hposw
    rcases mul_eq_zero.mp (hall0 i hi) with h | h
    · exact h
    · exact absurd h hwi_ne
  have hUzero : U = Poly.zero := Poly.eq_zero_of_roots n U x hUdeg hdist hUroots
  ext i
  exact sub_eq_zero.mp (congrArg (fun p => p.coeff i) hUzero)

/-- **Class 1 Sharp Bound and Strict Uniqueness.**
    If `P_star` (`deg ≤ n`, `P_star(0) = 1`) alternates `wt i * P_star(x_i) = (-1)^i * M`
    at `n + 1` positive ordered nodes `0 < x_0 < ... < x_n` with `wt i > 0`, then:
    - Any competitor `P` (`deg ≤ n`, `P(0) = 1`) with `|wt i * P(x_i)| ≤ M` at all `x_i`
      must equal `P_star`.
    - Equivalently, if `P ≠ P_star`, then at some node `x_i` we have `wt i * P(x_i) > M`
      or `wt i * P(x_i) < -M`. -/
theorem class1_sharp_bound_and_uniqueness (n : Nat) (x wt : Nat → K) (M : K) (P P_star : Poly K)
    (hP : Poly.DegLe P n) (hPstar : Poly.DegLe P_star n)
    (hP0 : Poly.eval P fzero = fone) (hPstar0 : Poly.eval P_star fzero = fone)
    (hpos : ∀ j, j < n + 1 → fzero <ᶠ x j)
    (hmono : ∀ a b, a < b → b < n + 1 → x a <ᶠ x b)
    (hwt : ∀ i, i < n + 1 → fzero <ᶠ wt i)
    (hequi : ∀ i, i < n + 1 → wt i *ᶠ Poly.eval P_star (x i) = fsign i *ᶠ M)
    (hle : ∀ i, i < n + 1 → -ᶠM ≤ᶠ wt i *ᶠ Poly.eval P (x i) ∧ wt i *ᶠ Poly.eval P (x i) ≤ᶠ M) :
    P = P_star := by
  apply equioscillation_uniqueness n x P P_star hP hPstar (hP0.trans hPstar0.symm) hpos hmono
  intro i hi
  -- Show fsign i * (P(x_i) - P_star(x_i)) ≤ 0 by multiplying by wt i > 0
  have hwt_pos : fzero <ᶠ wt i := hwt i hi
  have hmul_le : wt i *ᶠ (fsign i *ᶠ (Poly.eval P (x i) -ᶠ Poly.eval P_star (x i))) ≤ᶠ fzero := by
    have hrew : wt i *ᶠ (fsign i *ᶠ (Poly.eval P (x i) -ᶠ Poly.eval P_star (x i))) =
        fsign i *ᶠ (wt i *ᶠ Poly.eval P (x i)) -ᶠ M := by
      calc wt i *ᶠ (fsign i *ᶠ (Poly.eval P (x i) -ᶠ Poly.eval P_star (x i)))
          = fsign i *ᶠ (wt i *ᶠ (Poly.eval P (x i) -ᶠ Poly.eval P_star (x i))) := by
              rw [← F.mul_assoc, F.mul_comm (wt i) (fsign i), F.mul_assoc]
        _ = fsign i *ᶠ (wt i *ᶠ Poly.eval P (x i) -ᶠ wt i *ᶠ Poly.eval P_star (x i)) := by
              rw [mul_sub]
        _ = fsign i *ᶠ (wt i *ᶠ Poly.eval P (x i)) -ᶠ fsign i *ᶠ (fsign i *ᶠ M) := by
              rw [hequi i hi, mul_sub]
        _ = fsign i *ᶠ (wt i *ᶠ Poly.eval P (x i)) -ᶠ M := by
              congr 1; rw [← F.mul_assoc, fsign_mul_self, F.one_mul]
    rw [hrew]
    unfold fsign
    split
    · rw [F.one_mul]
      have h1 := add_le_add_right (hle i hi).2 (-ᶠM)
      rwa [add_right_neg] at h1
    · rw [neg_mul, F.one_mul]
      have h1 := add_le_add_right (hle i hi).1 (-ᶠ(wt i *ᶠ Poly.eval P (x i)))
      rw [add_right_neg] at h1
      have hcomm : (-ᶠM) +ᶠ (-ᶠ(wt i *ᶠ Poly.eval P (x i))) =
                   (-ᶠ(wt i *ᶠ Poly.eval P (x i))) -ᶠ M := F.add_comm _ _
      rwa [hcomm] at h1
  have hinv := inv_pos hwt_pos
  have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hinv) hmul_le
  have hcancel : finv (wt i) *ᶠ (wt i *ᶠ (fsign i *ᶠ (Poly.eval P (x i) -ᶠ Poly.eval P_star (x i)))) =
      fsign i *ᶠ (Poly.eval P (x i) -ᶠ Poly.eval P_star (x i)) := by
    rw [← F.mul_assoc, inv_mul_cancel (ne_of_gt hwt_pos), F.one_mul]
  rwa [hcancel] at h2

/-- **Class 2 Sharp Bound and Strict Uniqueness.**
    If `P_star` (`deg ≤ n`, `P_star(0) = 1`) has `n + 1` interlaced positive nodes
    `0 < x_0 < ... < x_n` where even indices are peaks (`wt i * P_star(x_i) = M`) and
    odd indices are zeros (`P_star(x_i) = 0`), then ANY competitor `P` (`deg ≤ n`, `P(0) = 1`,
    not required to be a square!) with `P(x_i) ≥ 0` at odd indices and `wt i * P(x_i) ≤ M`
    at even indices must equal `P_star`. -/
theorem class2_sharp_bound_and_uniqueness (n : Nat) (x wt : Nat → K) (M : K) (P P_star : Poly K)
    (hP : Poly.DegLe P n) (hPstar : Poly.DegLe P_star n)
    (hP0 : Poly.eval P fzero = fone) (hPstar0 : Poly.eval P_star fzero = fone)
    (hpos : ∀ j, j < n + 1 → fzero <ᶠ x j)
    (hmono : ∀ a b, a < b → b < n + 1 → x a <ᶠ x b)
    (hwt : ∀ i, i < n + 1 → fzero <ᶠ wt i)
    (hpeaks : ∀ i, i < n + 1 → i % 2 = 0 → wt i *ᶠ Poly.eval P_star (x i) = M)
    (hzeros : ∀ i, i < n + 1 → i % 2 ≠ 0 → Poly.eval P_star (x i) = fzero)
    (hnonneg : ∀ i, i < n + 1 → i % 2 ≠ 0 → fzero ≤ᶠ Poly.eval P (x i))
    (hle : ∀ i, i < n + 1 → i % 2 = 0 → wt i *ᶠ Poly.eval P (x i) ≤ᶠ M) :
    P = P_star := by
  apply equioscillation_uniqueness n x P P_star hP hPstar (hP0.trans hPstar0.symm) hpos hmono
  intro i hi
  unfold fsign
  by_cases hev : i % 2 = 0
  · simp only [hev, ite_true, F.one_mul]
    have hwt_pos : fzero <ᶠ wt i := hwt i hi
    have hsub_le : wt i *ᶠ (Poly.eval P (x i) -ᶠ Poly.eval P_star (x i)) ≤ᶠ fzero := by
      rw [mul_sub, hpeaks i hi hev]
      have h1 := add_le_add_right (hle i hi hev) (-ᶠM)
      rwa [add_right_neg] at h1
    have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (inv_pos hwt_pos)) hsub_le
    have hcancel : finv (wt i) *ᶠ (wt i *ᶠ (Poly.eval P (x i) -ᶠ Poly.eval P_star (x i))) =
        Poly.eval P (x i) -ᶠ Poly.eval P_star (x i) := by
      rw [← F.mul_assoc, inv_mul_cancel (ne_of_gt hwt_pos), F.one_mul]
    rwa [hcancel] at h2
  · simp only [hev, ite_false]
    rw [hzeros i hi hev, sub_zero, neg_mul, F.one_mul]
    exact neg_le_zero (hnonneg i hi hev)

end Lagrange
end SmoothingCore
