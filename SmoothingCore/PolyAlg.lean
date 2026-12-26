import SmoothingCore.OrderedField
import SmoothingCore.Lagrange

/-!
# Polynomial Algebra, Chebyshev Bijection, Derivative Factorization, and Division

Lemmas L1.2a, L1.5, L2.4, L3.1, L3.2, and L3.3 over ANY
linearly ordered field `K`, for ALL orders `k ≥ 1`, degrees `m`, and both classes `e ∈ {0, 1}`,
with zero `sorry`, zero `axiom`, and standard Lean axioms only.

Proved here:
1. `chebT_eval_zero`, `chebT_hasDeg`, `chebT_repr_exists_unique`, `chebT_sum_eq_eval_zero` (L1.2a):
   Chebyshev polynomials in `t = (1 - cos θ)/2` form a basis of polynomials of degree `≤ n`,
   establishing the exact bijection between symmetric normalized kernels and `{P | deg P ≤ n, P(0) = 1}`.
2. `deriv_F_e0`, `deriv_F_e1`, `D_e0_hasDeg`, `D_e1_hasDeg` (L1.5):
   Exact derivative factorization `F' = W * D` and degree/leading coefficient `N = k + hm + 2e`
   of `D` for BOTH `e = 0` and `e = 1`.
3. `deriv_remainder_factor`, `S_eq_zero_iff_R_const`, `degLe_S` (L3.1 & L3.2):
   From `F = D² H + R` and `F' = W D`, exact divisibility `R' = D * S` with `S = W - (2 D' H + D H')`,
   `deg S ≤ d - 2` (and `S = 0` when `d = 1`), and `S = 0 ↔ R` is constant!
4. `double_roots_prod_divides` (L3.3):
   If `F(r_i) = L` and `F'(r_i) = 0` at `d` distinct roots `r_0, ..., r_{d-1}`, then
   `(∏ (X - r_i))² ∣ (F - const L)`.
5. `root_recovery_class1`, `root_recovery_class2` (L2.4):
   Uniqueness of the monic polynomial `Q` recovered from `P_*`.
-/

namespace SmoothingCore

open scoped SmoothingCore

section PolyAlg

variable {K : Type} [F : OrderedField K]

/-! ## 1. Chebyshev Basis in `t = (1 - cos θ)/2` (Lemma L1.2a) -/

/-- The `r`-th Chebyshev polynomial in `t = (1 - x)/2`:
    `T_0(t) = 1`, `T_1(t) = 1 - 2t`, `T_{r+2}(t) = 2(1 - 2t) T_{r+1}(t) - T_r(t)`. -/
def chebT : Nat → Poly K
  | 0 => Poly.one
  | 1 => Poly.sub Poly.one (Poly.smul (fofNat 2) Poly.X)
  | r + 2 =>
      Poly.sub
        (Poly.mul (Poly.smul (fofNat 2) (Poly.sub Poly.one (Poly.smul (fofNat 2) Poly.X)))
          (chebT (r + 1)))
        (chebT r)

theorem chebT_eval_zero : ∀ r : Nat, Poly.eval (chebT (K := K) r) fzero = fone
  | 0 => Poly.eval_one fzero
  | 1 => by
      rw [chebT, Poly.eval_sub, Poly.eval_one, Poly.eval_smul, Poly.eval_X, mul_zero, sub_zero]
  | r + 2 => by
      rw [chebT, Poly.eval_sub, Poly.eval_mul, Poly.eval_smul, Poly.eval_sub, Poly.eval_one,
          Poly.eval_smul, Poly.eval_X, mul_zero, sub_zero, mul_one,
          chebT_eval_zero (r + 1), chebT_eval_zero r, mul_one]
      have h2 : (fofNat 2 : K) = fone +ᶠ fone := by simp [fofNat, F.zero_add]
      rw [h2, add_sub_cancel]

private theorem chebT_lin_hasDeg :
    Poly.HasDeg (Poly.sub (Poly.one : Poly K) (Poly.smul (fofNat 2) Poly.X)) 1 := by
  refine ⟨Poly.degLe_sub (Poly.degLe_of_le (Poly.degLe_const fone) (Nat.zero_le 1))
          (Poly.degLe_smul _ Poly.degLe_X), ?_⟩
  show (Poly.one : Poly K).coeff 1 +ᶠ (-ᶠ(fofNat 2 *ᶠ (Poly.X : Poly K).coeff 1)) ≠ fzero
  simp only [Poly.one, Poly.const, Poly.X, ite_true, show (1 : Nat) ≠ 0 by omega, ite_false,
             F.zero_add, mul_one]
  intro h
  have h0 : (fofNat 2 : K) = fzero := by
    have := congrArg F.neg h
    rw [neg_neg, neg_zero] at this; exact this
  exact fofNat_ne_zero (by omega) h0

/-- Every `chebT r` has exact degree `r` over any ordered field `K`. -/
theorem chebT_hasDeg : ∀ r : Nat, Poly.HasDeg (chebT (K := K) r) r
  | 0 => ⟨Poly.degLe_const fone, F.zero_ne_one.symm⟩
  | 1 => chebT_lin_hasDeg
  | r + 2 => by
      have h1 := chebT_hasDeg (r + 1)
      have h0 := chebT_hasDeg r
      let L := Poly.smul (fofNat 2) (Poly.sub (Poly.one : Poly K) (Poly.smul (fofNat 2) Poly.X))
      have hL : Poly.HasDeg L 1 := by
        refine ⟨Poly.degLe_smul _ chebT_lin_hasDeg.1, ?_⟩
        exact mul_ne_zero (fofNat_ne_zero (by omega)) chebT_lin_hasDeg.2
      have hmul : Poly.HasDeg (Poly.mul L (chebT (r + 1))) (r + 2) := by
        have hm := Poly.hasDeg_mul hL h1
        have heq : 1 + (r + 1) = r + 2 := by omega
        rwa [heq] at hm
      rw [chebT]
      refine ⟨Poly.degLe_sub hmul.1 (Poly.degLe_of_le h0.1 (by omega)), ?_⟩
      show (Poly.mul L (chebT (r + 1))).coeff (r + 2) +ᶠ (-ᶠ(chebT r).coeff (r + 2)) ≠ fzero
      rw [h0.1 (r + 2) (by omega), neg_zero, add_zero]
      exact hmul.2

/-- **Lemma L1.2a (Chebyshev basis representation — existence and uniqueness).**
    Every polynomial `P` of degree `≤ n` has a unique expansion `P = ∑_{r=0}^n a_r T_r(t)`,
    and `P(0) = ∑_{r=0}^n a_r` (so `P(0) = 1 ↔ ∑_{r=0}^n a_r = 1`). -/
theorem chebT_repr_exists : ∀ (n : Nat) (P : Poly K), Poly.DegLe P n →
    ∃ a : Nat → K, P = polySum (n + 1) (fun r => Poly.smul (a r) (chebT r)) := by
  intro n
  induction n with
  | zero =>
    intro P hP
    refine ⟨fun _ => P.coeff 0, ?_⟩
    simp only [polySum, Poly.zero_add, chebT]
    ext i
    cases i with
    | zero => show P.coeff 0 = P.coeff 0 *ᶠ fone; rw [mul_one]
    | succ m =>
      rw [hP (m + 1) (Nat.succ_pos m)]
      show fzero = P.coeff 0 *ᶠ (Poly.one : Poly K).coeff (m + 1)
      simp [Poly.one, Poly.const, mul_zero]
  | succ k ih =>
    intro P hP
    have hdegT := chebT_hasDeg (K := K) (k + 1)
    let c := P.coeff (k + 1) /ᶠ (chebT (k + 1)).coeff (k + 1)
    let P' := Poly.sub P (Poly.smul c (chebT (k + 1)))
    have hP' : Poly.DegLe P' k := by
      intro i hi
      show P.coeff i +ᶠ (-ᶠ(c *ᶠ (chebT (k + 1)).coeff i)) = fzero
      by_cases hik : i = k + 1
      · subst hik
        rw [div_mul_cancel hdegT.2, add_right_neg]
      · rw [hP i (by omega), hdegT.1 i (by omega), mul_zero, neg_zero, add_zero]
    rcases ih P' hP' with ⟨a', ha'⟩
    refine ⟨fun r => if r = k + 1 then c else a' r, ?_⟩
    rw [polySum]
    simp only [ite_true]
    have hsum_eq : polySum (k + 1) (fun r => Poly.smul (if r = k + 1 then c else a' r) (chebT r)) = P' := by
      rw [ha']
      have hcongr : ∀ m : Nat, m ≤ k + 1 →
          polySum m (fun r => Poly.smul (if r = k + 1 then c else a' r) (chebT r)) =
          polySum m (fun r => Poly.smul (a' r) (chebT r)) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [polySum, ihj (by omega)]
          have hne : j ≠ k + 1 := by omega
          simp [hne]
      exact hcongr (k + 1) (Nat.le_refl _)
    rw [hsum_eq]
    ext i
    show P.coeff i = (P.coeff i +ᶠ (-ᶠ(c *ᶠ (chebT (k + 1)).coeff i))) +ᶠ (c *ᶠ (chebT (k + 1)).coeff i)
    rw [sub_add_cancel]

theorem chebT_repr_unique : ∀ (n : Nat) (a b : Nat → K),
    polySum (n + 1) (fun r => Poly.smul (a r) (chebT r)) =
    polySum (n + 1) (fun r => Poly.smul (b r) (chebT r)) →
    ∀ r, r < n + 1 → a r = b r := by
  intro n
  induction n with
  | zero =>
    intro a b heq r hr
    have hr0 : r = 0 := by omega
    subst hr0
    have h0 := congrArg (fun p => p.coeff 0) heq
    simp only [polySum, Poly.zero_add, chebT] at h0
    change a 0 *ᶠ fone = b 0 *ᶠ fone at h0
    simpa [mul_one] using h0
  | succ k ih =>
    intro a b heq
    -- Compare coefficient of degree k + 1
    have htop := congrArg (fun p => p.coeff (k + 1)) heq
    simp only [polySum] at htop
    have hdeg_low : ∀ f : Nat → K,
        (polySum (k + 1) (fun r => Poly.smul (f r) (chebT r))).coeff (k + 1) = fzero := by
      intro f
      have hd : Poly.DegLe (polySum (k + 1) (fun r => Poly.smul (f r) (chebT r))) k :=
        degLe_polySum (fun r hr => Poly.degLe_smul _ (Poly.degLe_of_le (chebT_hasDeg r).1 (by omega)))
      exact hd (k + 1) (Nat.lt_succ_self k)
    change (polySum (k + 1) (fun r => Poly.smul (a r) (chebT r))).coeff (k + 1) +ᶠ
           (a (k + 1) *ᶠ (chebT (k + 1)).coeff (k + 1)) =
           (polySum (k + 1) (fun r => Poly.smul (b r) (chebT r))).coeff (k + 1) +ᶠ
           (b (k + 1) *ᶠ (chebT (k + 1)).coeff (k + 1)) at htop
    rw [hdeg_low a, hdeg_low b, F.zero_add, F.zero_add] at htop
    have hab_top : a (k + 1) = b (k + 1) := mul_right_cancel (chebT_hasDeg (k + 1)).2 htop
    have hlow : polySum (k + 1) (fun r => Poly.smul (a r) (chebT r)) =
                polySum (k + 1) (fun r => Poly.smul (b r) (chebT r)) := by
      ext i
      have hi := congrArg (fun p => p.coeff i) heq
      simp only [polySum] at hi
      rw [hab_top] at hi
      exact add_right_cancel hi
    intro r hr
    by_cases hrk : r = k + 1
    · subst hrk; exact hab_top
    · exact ih a b hlow r (by omega)

theorem chebT_eval_zero_sum (n : Nat) (a : Nat → K) :
    Poly.eval (polySum (n + 1) (fun r => Poly.smul (a r) (chebT r))) fzero = sumRange (n + 1) a := by
  rw [eval_polySum]
  apply sumRange_congr; intro r _
  rw [Poly.eval_smul, chebT_eval_zero, mul_one]

/-! ## 2. Derivative Factorization `F' = W * D` (Lemma L1.5) -/

/-- `e = 0`: `F = X^{k+1} Q^{h+1}`, `W = X^k Q^h`, `D = (k+1) Q + (h+1) X Q'`. -/
def F_e0 (k h : Nat) (Q : Poly K) : Poly K :=
  Poly.mul (Poly.pow Poly.X (k + 1)) (Poly.pow Q (h + 1))

def W_e0 (k h : Nat) (Q : Poly K) : Poly K :=
  Poly.mul (Poly.pow Poly.X k) (Poly.pow Q h)

def D_e0 (k h : Nat) (Q : Poly K) : Poly K :=
  Poly.add (Poly.smul (fofNat (k + 1)) Q)
           (Poly.smul (fofNat (h + 1)) (Poly.mul Poly.X (Poly.deriv Q)))

/-- **Lemma L1.5 (`e = 0`):** `(X^{k+1} Q^{h+1})' = (X^k Q^h) * ((k+1) Q + (h+1) X Q')`. -/
theorem deriv_F_e0 (k h : Nat) (Q : Poly K) :
    Poly.deriv (F_e0 k h Q) = Poly.mul (W_e0 k h Q) (D_e0 k h Q) := by
  unfold F_e0 W_e0 D_e0
  rw [Poly.deriv_mul, Poly.deriv_pow Poly.X k, Poly.deriv_X, Poly.mul_one_p,
      Poly.deriv_pow Q h, Poly.mul_add]
  congr 1
  · -- (k+1) X^k * Q^{h+1} = (X^k * Q^h) * ((k+1) Q)
    have hQp : Poly.pow Q (h + 1) = Poly.mul (Poly.pow Q h) Q := rfl
    rw [hQp, Poly.smul_mul_left, Poly.smul_mul_right, Poly.mul_assoc]
  · -- X^{k+1} * ((h+1) Q^h Q') = (X^k * Q^h) * ((h+1) X Q')
    have hXp : Poly.pow (Poly.X : Poly K) (k + 1) = Poly.mul (Poly.pow Poly.X k) Poly.X := rfl
    rw [hXp, Poly.smul_mul_right, Poly.smul_mul_right]
    congr 1
    rw [Poly.mul_assoc (Poly.pow Poly.X k) Poly.X, Poly.mul_assoc (Poly.pow Poly.X k),
        ← Poly.mul_assoc Poly.X (Poly.pow Q h), Poly.mul_comm Poly.X (Poly.pow Q h),
        Poly.mul_assoc (Poly.pow Q h)]

/-- `e = 1`: `F = X^{k+1} (X - 1)^2 Q^{h+1}`, `W = X^k (X - 1) Q^h`,
    `D = ((k+3) X - (k+1)) Q + (h+1) X (X - 1) Q'`. -/
def F_e1 (k h : Nat) (Q : Poly K) : Poly K :=
  Poly.mul (Poly.mul (Poly.pow Poly.X (k + 1)) (Poly.pow (Poly.sub Poly.X Poly.one) 2))
           (Poly.pow Q (h + 1))

def W_e1 (k h : Nat) (Q : Poly K) : Poly K :=
  Poly.mul (Poly.mul (Poly.pow Poly.X k) (Poly.sub Poly.X Poly.one)) (Poly.pow Q h)

def D_e1 (k h : Nat) (Q : Poly K) : Poly K :=
  Poly.add
    (Poly.mul (Poly.sub (Poly.smul (fofNat (k + 3)) Poly.X) (Poly.const (fofNat (k + 1)))) Q)
    (Poly.smul (fofNat (h + 1)) (Poly.mul (Poly.mul Poly.X (Poly.sub Poly.X Poly.one)) (Poly.deriv Q)))

private theorem deriv_X_sub_one : Poly.deriv (Poly.sub (Poly.X : Poly K) Poly.one) = Poly.one := by
  rw [Poly.deriv_sub, Poly.deriv_X, Poly.deriv_one]
  ext i
  show (Poly.one : Poly K).coeff i +ᶠ (-ᶠfzero) = (Poly.one : Poly K).coeff i
  rw [neg_zero, add_zero]

/-- **Lemma L1.5 (`e = 1`):**
    `(X^{k+1} (X - 1)² Q^{h+1})' = (X^k (X - 1) Q^h) * (((k+3) X - (k+1)) Q + (h+1) X (X - 1) Q')`. -/
theorem deriv_F_e1 (k h : Nat) (Q : Poly K) :
    Poly.deriv (F_e1 k h Q) = Poly.mul (W_e1 k h Q) (D_e1 k h Q) := by
  unfold F_e1 W_e1 D_e1
  let Xm1 := Poly.sub (Poly.X : Poly K) Poly.one
  -- First differentiate A = X^{k+1} * (X - 1)^2
  have hA : Poly.deriv (Poly.mul (Poly.pow Poly.X (k + 1)) (Poly.pow Xm1 2)) =
      Poly.mul (Poly.mul (Poly.pow Poly.X k) Xm1)
               (Poly.sub (Poly.smul (fofNat (k + 3)) Poly.X) (Poly.const (fofNat (k + 1)))) := by
    rw [Poly.deriv_mul, Poly.deriv_pow Poly.X k, Poly.deriv_X, Poly.mul_one_p,
        Poly.deriv_pow Xm1 1, deriv_X_sub_one, Poly.mul_one_p]
    have hXm1_1 : Poly.pow Xm1 1 = Xm1 := by simp [Poly.pow, Poly.one_mul_p]
    have hXm1_2 : Poly.pow Xm1 2 = Poly.mul Xm1 Xm1 := by simp [Poly.pow, Poly.one_mul_p]
    have hXp : Poly.pow (Poly.X : Poly K) (k + 1) = Poly.mul (Poly.pow Poly.X k) Poly.X := rfl
    rw [hXm1_1, hXm1_2, hXp]
    -- Factor out X^k * Xm1 from both terms:
    -- Term 1: ((k+1) X^k) * (Xm1 * Xm1) = (X^k * Xm1) * ((k+1) * Xm1)
    have ht1 : Poly.mul (Poly.smul (fofNat (k + 1)) (Poly.pow Poly.X k)) (Poly.mul Xm1 Xm1) =
        Poly.mul (Poly.mul (Poly.pow Poly.X k) Xm1) (Poly.smul (fofNat (k + 1)) Xm1) := by
      rw [Poly.smul_mul_left, Poly.smul_mul_right, Poly.mul_assoc]
    -- Term 2: (X^k * X) * (2 * Xm1) = (X^k * Xm1) * (2 * X)
    have ht2 : Poly.mul (Poly.mul (Poly.pow Poly.X k) Poly.X) (Poly.smul (fofNat 2) Xm1) =
        Poly.mul (Poly.mul (Poly.pow Poly.X k) Xm1) (Poly.smul (fofNat 2) Poly.X) := by
      rw [Poly.smul_mul_right, Poly.smul_mul_right]
      congr 1
      rw [Poly.mul_assoc, Poly.mul_comm Poly.X Xm1, ← Poly.mul_assoc]
    rw [ht1, ht2, ← Poly.mul_add]
    congr 1
    -- Show (k+1)*(X - 1) + 2*X = (k+3)*X - (k+1)
    ext i
    show (fofNat (k + 1) *ᶠ ((Poly.X : Poly K).coeff i +ᶠ (-ᶠ(Poly.one : Poly K).coeff i))) +ᶠ
         (fofNat 2 *ᶠ (Poly.X : Poly K).coeff i) =
         (fofNat (k + 3) *ᶠ (Poly.X : Poly K).coeff i) +ᶠ (-ᶠ(Poly.const (fofNat (k + 1))).coeff i)
    rw [F.mul_add, mul_neg, F.add_assoc, F.add_comm (-ᶠ(fofNat (k + 1) *ᶠ (Poly.one : Poly K).coeff i)),
        ← F.add_assoc, ← add_mul]
    have hk3 : (fofNat (k + 1) : K) +ᶠ fofNat 2 = fofNat (k + 3) := (fofNat_add (k + 1) 2).symm
    rw [hk3]
    congr 2
    cases i with
    | zero => simp [Poly.one, Poly.const, mul_one]
    | succ m => simp [Poly.one, Poly.const, mul_zero]
  rw [Poly.deriv_mul, hA, Poly.deriv_pow Q h, Poly.mul_add]
  congr 1
  · -- (X^k Xm1 * lin) * Q^{h+1} = (X^k Xm1 * Q^h) * (lin * Q)
    have hQp : Poly.pow Q (h + 1) = Poly.mul (Poly.pow Q h) Q := rfl
    rw [hQp]
    rw [Poly.mul_assoc (Poly.mul (Poly.pow Poly.X k) Xm1),
        Poly.mul_assoc (Poly.mul (Poly.pow Poly.X k) Xm1)]
    congr 1
    rw [← Poly.mul_assoc, Poly.mul_comm _ (Poly.pow Q h), Poly.mul_assoc]
  · -- (X^{k+1} * Xm1^2) * ((h+1) Q^h Q') = (X^k Xm1 * Q^h) * ((h+1) (X * Xm1) * Q')
    rw [Poly.smul_mul_right, Poly.smul_mul_right]
    congr 1
    have hXm1_2 : Poly.pow Xm1 2 = Poly.mul Xm1 Xm1 := by simp [Poly.pow, Poly.one_mul_p]
    have hXp : Poly.pow (Poly.X : Poly K) (k + 1) = Poly.mul (Poly.pow Poly.X k) Poly.X := rfl
    rw [hXp, hXm1_2]
    -- Rearrange: ((X^k * X) * (Xm1 * Xm1)) * (Q^h * Q') = ((X^k * Xm1) * Q^h) * ((X * Xm1) * Q')
    have hbase : Poly.mul (Poly.mul (Poly.pow Poly.X k) Poly.X) (Poly.mul Xm1 Xm1) =
        Poly.mul (Poly.mul (Poly.pow Poly.X k) Xm1) (Poly.mul Poly.X Xm1) := by
      rw [Poly.mul_assoc (Poly.pow Poly.X k) Poly.X,
          ← Poly.mul_assoc Poly.X Xm1 Xm1, Poly.mul_comm Poly.X Xm1,
          Poly.mul_assoc Xm1 Poly.X Xm1, ← Poly.mul_assoc (Poly.pow Poly.X k) Xm1,
          Poly.mul_comm Xm1 Poly.X]
    rw [hbase, Poly.mul_assoc (Poly.mul (Poly.pow Poly.X k) Xm1),
        Poly.mul_assoc (Poly.mul (Poly.pow Poly.X k) Xm1)]
    congr 1
    rw [← Poly.mul_assoc, Poly.mul_comm (Poly.mul Poly.X Xm1) (Poly.pow Q h), Poly.mul_assoc]

/-- Exact degree and leading coefficient `N = (k+1) + (h+1)*m` of `D_e0` when `Q` is monic of deg `m`. -/
theorem D_e0_hasDeg (k h m : Nat) (Q : Poly K) (hQ : Poly.IsMonic Q m) :
    Poly.DegLe (D_e0 k h Q) m ∧
    (D_e0 k h Q).coeff m = fofNat (k + 1 + (h + 1) * m) := by
  unfold D_e0
  have hXQ' : ∀ i : Nat, (Poly.mul Poly.X (Poly.deriv Q)).coeff i = fofNat i *ᶠ Q.coeff i := by
    intro i
    rw [Poly.mul_X_coeff]
    cases i with
    | zero => simp [fofNat, zero_mul]
    | succ r =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rfl
  constructor
  · intro i hi
    show fofNat (k + 1) *ᶠ Q.coeff i +ᶠ fofNat (h + 1) *ᶠ (Poly.mul Poly.X (Poly.deriv Q)).coeff i = fzero
    rw [hXQ' i, hQ.1 i hi, mul_zero, mul_zero, mul_zero, add_zero]
  · show fofNat (k + 1) *ᶠ Q.coeff m +ᶠ fofNat (h + 1) *ᶠ (Poly.mul Poly.X (Poly.deriv Q)).coeff m = _
    rw [hXQ' m, hQ.2, mul_one, mul_one, ← fofNat_mul, ← fofNat_add]

/-- Exact degree `m + 1` and leading coefficient `N = (k+3) + (h+1)*m` of `D_e1` when `Q` is monic of deg `m`. -/
theorem D_e1_hasDeg (k h m : Nat) (Q : Poly K) (hQ : Poly.IsMonic Q m) :
    Poly.DegLe (D_e1 k h Q) (m + 1) ∧
    (D_e1 k h Q).coeff (m + 1) = fofNat (k + 3 + (h + 1) * m) := by
  unfold D_e1
  have hlin : Poly.DegLe (Poly.sub (Poly.smul (fofNat (k + 3)) (Poly.X : Poly K))
      (Poly.const (fofNat (k + 1)))) 1 :=
    Poly.degLe_sub (Poly.degLe_smul _ Poly.degLe_X) (Poly.degLe_of_le (Poly.degLe_const _) (Nat.zero_le 1))
  have hlin_top : (Poly.sub (Poly.smul (fofNat (k + 3)) (Poly.X : Poly K))
      (Poly.const (fofNat (k + 1)))).coeff 1 = fofNat (k + 3) := by
    show fofNat (k + 3) *ᶠ (Poly.X : Poly K).coeff 1 +ᶠ (-ᶠ(Poly.const (fofNat (k + 1))).coeff 1) = _
    simp [Poly.X, Poly.const, mul_one, neg_zero, add_zero]
  have ht1_deg : Poly.DegLe (Poly.mul (Poly.sub (Poly.smul (fofNat (k + 3)) Poly.X)
      (Poly.const (fofNat (k + 1)))) Q) (m + 1) := by
    have := Poly.degLe_mul hlin hQ.1
    have heq : 1 + m = m + 1 := Nat.add_comm 1 m
    rwa [heq] at this
  have ht1_top : (Poly.mul (Poly.sub (Poly.smul (fofNat (k + 3)) Poly.X)
      (Poly.const (fofNat (k + 1)))) Q).coeff (m + 1) = fofNat (k + 3) := by
    have heq : m + 1 = 1 + m := Nat.add_comm m 1
    rw [heq, Poly.mul_coeff_top hlin hQ.1, hlin_top, hQ.2, mul_one]
  -- Second term: (h+1) * (X*(X-1)) * Q'
  have hXX : Poly.DegLe (Poly.mul (Poly.X : Poly K) (Poly.sub Poly.X Poly.one)) 2 :=
    Poly.degLe_mul Poly.degLe_X (Poly.degLe_sub Poly.degLe_X (Poly.degLe_of_le (Poly.degLe_const _) (Nat.zero_le 1)))
  have hXX_top : (Poly.mul (Poly.X : Poly K) (Poly.sub Poly.X Poly.one)).coeff 2 = fone := by
    have hsub : Poly.DegLe (Poly.sub (Poly.X : Poly K) Poly.one) 1 :=
      Poly.degLe_sub Poly.degLe_X (Poly.degLe_of_le (Poly.degLe_const _) (Nat.zero_le 1))
    rw [show (2 : Nat) = 1 + 1 from rfl, Poly.mul_coeff_top Poly.degLe_X hsub]
    show (Poly.X : Poly K).coeff 1 *ᶠ ((Poly.X : Poly K).coeff 1 +ᶠ (-ᶠ(Poly.one : Poly K).coeff 1)) = fone
    simp [Poly.X, Poly.one, Poly.const, neg_zero, add_zero, mul_one]
  cases m with
  | zero =>
    have hQ'_zero : Poly.deriv Q = Poly.zero := by
      rw [Poly.deriv_eq_zero_iff]
      ext i; cases i with
      | zero => rfl
      | succ r => simp only [Poly.const, Nat.succ_ne_zero, ite_false]; exact hQ.1 (r + 1) (Nat.succ_pos r)
    rw [hQ'_zero, Poly.mul_zero_p, show Poly.smul (fofNat (h + 1)) (Poly.zero : Poly K) = Poly.zero from by
      ext i; exact mul_zero _, Poly.add_zero_p]
    exact ⟨ht1_deg, by simpa using ht1_top⟩
  | succ m' =>
    have hQ'_deg : Poly.DegLe (Poly.deriv Q) m' := Poly.degLe_deriv hQ.1
    have hQ'_top : (Poly.deriv Q).coeff m' = fofNat (m' + 1) := by
      show fofNat (m' + 1) *ᶠ Q.coeff (m' + 1) = fofNat (m' + 1)
      rw [hQ.2, mul_one]
    have ht2_deg : Poly.DegLe (Poly.smul (fofNat (h + 1))
        (Poly.mul (Poly.mul Poly.X (Poly.sub Poly.X Poly.one)) (Poly.deriv Q))) (m' + 2) := by
      have hm := Poly.degLe_smul (fofNat (h + 1)) (Poly.degLe_mul hXX hQ'_deg)
      have heq : 2 + m' = m' + 2 := Nat.add_comm 2 m'
      rwa [heq] at hm
    have ht2_top : (Poly.smul (fofNat (h + 1))
        (Poly.mul (Poly.mul Poly.X (Poly.sub Poly.X Poly.one)) (Poly.deriv Q))).coeff (m' + 2) =
        fofNat ((h + 1) * (m' + 1)) := by
      show fofNat (h + 1) *ᶠ (Poly.mul (Poly.mul Poly.X (Poly.sub Poly.X Poly.one)) (Poly.deriv Q)).coeff (m' + 2) = _
      rw [show m' + 2 = 2 + m' from Nat.add_comm m' 2, Poly.mul_coeff_top hXX hQ'_deg,
          hXX_top, hQ'_top, F.one_mul, ← fofNat_mul]
    refine ⟨Poly.degLe_add ht1_deg ht2_deg, ?_⟩
    show _ +ᶠ _ = _
    rw [ht1_top, ht2_top, ← fofNat_add]

/-! ## 3. Exact Division `F = D² H + R`, `R' = D * S`, and `S = 0 ↔ R` Constant (Lemmas L3.1, L3.2) -/

/-- **Lemma L3.1 (Exact divisibility `D ∣ R'`).**
    Whenever `F' = W * D` and `F = D² * H + R`, differentiating gives
    `R' = D * (W - (2 * D' * H + D * H'))` identically, before imposing any equations! -/
theorem deriv_remainder_factor (F_p W D H R : Poly K)
    (hF' : Poly.deriv F_p = Poly.mul W D)
    (hDiv : F_p = Poly.add (Poly.mul (Poly.pow D 2) H) R) :
    Poly.deriv R =
      Poly.mul D (Poly.sub W (Poly.add (Poly.smul (fofNat 2) (Poly.mul (Poly.deriv D) H))
                                       (Poly.mul D (Poly.deriv H)))) := by
  have h1 := congrArg Poly.deriv hDiv
  rw [hF', Poly.deriv_add, Poly.deriv_mul, Poly.deriv_pow D 1] at h1
  have hD1 : Poly.pow D 1 = D := by simp [Poly.pow, Poly.one_mul_p]
  have hD2 : Poly.pow D 2 = Poly.mul D D := by simp [Poly.pow, Poly.one_mul_p]
  rw [hD1, hD2] at h1
  -- Rewrite LHS = D * W and first term of RHS = D * (2 * D' * H + D * H')
  have hfact : Poly.add (Poly.mul (Poly.smul (fofNat 2) (Poly.mul D (Poly.deriv D))) H)
                        (Poly.mul (Poly.mul D D) (Poly.deriv H)) =
               Poly.mul D (Poly.add (Poly.smul (fofNat 2) (Poly.mul (Poly.deriv D) H))
                                    (Poly.mul D (Poly.deriv H))) := by
    rw [Poly.smul_mul_left, Poly.mul_assoc D (Poly.deriv D) H,
        ← Poly.smul_mul_right (fofNat 2) D (Poly.mul (Poly.deriv D) H),
        Poly.mul_assoc D D (Poly.deriv H), ← Poly.mul_add]
  rw [hfact, Poly.mul_comm W D] at h1
  rw [Poly.mul_sub_p]
  ext i
  have hi := congrArg (fun p => p.coeff i) h1
  change (Poly.mul D W).coeff i =
      (Poly.mul D (Poly.add (Poly.smul (fofNat 2) (Poly.mul (Poly.deriv D) H))
                            (Poly.mul D (Poly.deriv H)))).coeff i +ᶠ (Poly.deriv R).coeff i at hi
  show (Poly.deriv R).coeff i =
      (Poly.mul D W).coeff i -ᶠ
      (Poly.mul D (Poly.add (Poly.smul (fofNat 2) (Poly.mul (Poly.deriv D) H))
                            (Poly.mul D (Poly.deriv H)))).coeff i
  rw [hi, F.add_comm ((Poly.mul D _).coeff i), add_sub_cancel]

/-- **Lemma L3.2 (`S = 0 ↔ R` is constant in characteristic 0).**
    If `D ≠ 0` and `R' = D * S`, then `S = 0` iff `R = const (R.coeff 0)`. -/
theorem S_eq_zero_iff_R_const {D R S : Poly K} (hD : D ≠ Poly.zero)
    (hRS : Poly.deriv R = Poly.mul D S) :
    S = Poly.zero ↔ R = Poly.const (R.coeff 0) := by
  rw [← Poly.deriv_eq_zero_iff, hRS]
  constructor
  · intro hS; rw [hS, Poly.mul_zero_p]
  · intro hDS
    rcases Poly.mul_eq_zero_p hDS with h0 | hS
    · exact absurd h0 hD
    · exact hS

/-- Degree bound on `S`: if `HasDeg D d` (`d ≥ 1`), `R = 0 ∨ deg R < 2d`, and `R' = D * S`:
    - if `d = 1`, then `S = 0` automatically;
    - if `d ≥ 2`, then `DegLe S (d - 2)`. -/
theorem degLe_S {D R S : Poly K} {d : Nat} (hd : 1 ≤ d) (hD : Poly.HasDeg D d)
    (hR : R = Poly.zero ∨ ∃ dr, dr < 2 * d ∧ Poly.DegLe R dr)
    (hRS : Poly.deriv R = Poly.mul D S) :
    (d = 1 → S = Poly.zero) ∧ (2 ≤ d → Poly.DegLe S (d - 2)) := by
  have hR'_deg : ∀ i, 2 * d - 1 ≤ i → (Poly.deriv R).coeff i = fzero := by
    intro i hi
    rcases hR with rfl | ⟨dr, hdr, hle⟩
    · show fofNat (i + 1) *ᶠ fzero = fzero; exact mul_zero _
    · show fofNat (i + 1) *ᶠ R.coeff (i + 1) = fzero
      rw [hle (i + 1) (by omega), mul_zero]
  constructor
  · intro hd1
    subst hd1
    apply Classical.byContradiction; intro hSne
    rcases Poly.exists_hasDeg hSne with ⟨ds, hds⟩
    have htop := (Poly.hasDeg_mul hD hds).2
    have h0 := hR'_deg (1 + ds) (by omega)
    rw [hRS] at h0
    exact htop h0
  · intro hd2
    apply Classical.byContradiction; intro hnot
    have hSne : S ≠ Poly.zero := by
      intro h0; subst h0; apply hnot; intro i _; rfl
    rcases Poly.exists_hasDeg hSne with ⟨ds, hds⟩
    have hgt : d - 2 < ds := by
      apply Classical.byContradiction; intro hle
      apply hnot; exact Poly.degLe_of_le hds.1 (by omega)
    have htop := (Poly.hasDeg_mul hD hds).2
    have h0 := hR'_deg (d + ds) (by omega)
    rw [hRS] at h0
    exact htop h0

/-! ## 4. Double-Root Divisibility `D² ∣ F - L` (Lemma L3.3) -/

/-- If `a` is a root of `p` with `a ≠ b`, and `(X - a)² ∣ (X - b)² * q`, then `(X - a)² ∣ q`. -/
private theorem double_root_cancel_coprime {q : Poly K} {a b : K} (hab : a ≠ b)
    (h0 : Poly.eval (Poly.mul (Poly.pow (Poly.sub Poly.X (Poly.const b)) 2) q) a = fzero)
    (h1 : Poly.eval (Poly.deriv (Poly.mul (Poly.pow (Poly.sub Poly.X (Poly.const b)) 2) q)) a = fzero) :
    Poly.eval q a = fzero ∧ Poly.eval (Poly.deriv q) a = fzero := by
  have hba : a -ᶠ b ≠ fzero := fun hz => hab (sub_eq_zero.mp hz)
  have hba2 : (a -ᶠ b) *ᶠ (a -ᶠ b) ≠ fzero := mul_ne_zero hba hba
  have hqa : Poly.eval q a = fzero := by
    rw [Poly.eval_mul, Poly.eval_pow, Poly.eval_sub, Poly.eval_X, Poly.eval_const] at h0
    simp only [fpow, F.one_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hba2
    · exact h
  refine ⟨hqa, ?_⟩
  rw [Poly.deriv_mul, Poly.eval_add, Poly.eval_mul, hqa, mul_zero, F.zero_add,
      Poly.eval_mul, Poly.eval_pow, Poly.eval_sub, Poly.eval_X, Poly.eval_const] at h1
  simp only [fpow, F.one_mul] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h hba2
  · exact h

/-- **Lemma L3.3 (Multiple double-root divisibility).**
    If `r 0, ..., r (d - 1)` are pairwise distinct, and `p(r i) = 0` and `p'(r i) = 0` for all `i < d`,
    then `(∏_{i < d} (X - r i))²` divides `p`. -/
theorem double_roots_prod_divides : ∀ (d : Nat) (p : Poly K) (r : Nat → K),
    (∀ i j, i < d → j < d → i ≠ j → r i ≠ r j) →
    (∀ i, i < d → Poly.eval p (r i) = fzero) →
    (∀ i, i < d → Poly.eval (Poly.deriv p) (r i) = fzero) →
    ∃ q : Poly K, p = Poly.mul (Poly.pow (polyProd d (fun i => Poly.sub Poly.X (Poly.const (r i)))) 2) q := by
  intro d
  induction d with
  | zero =>
    intro p r _ _ _
    refine ⟨p, ?_⟩
    simp [polyProd, Poly.pow, Poly.one_mul_p]
  | succ k ih =>
    intro p r hdist h0 h1
    rcases Poly.double_root_divides (h0 k (Nat.lt_succ_self k)) (h1 k (Nat.lt_succ_self k)) with ⟨p1, hp1⟩
    have h01 : ∀ i, i < k → Poly.eval p1 (r i) = fzero := by
      intro i hi
      have hne : r i ≠ r k := hdist i k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k) (Nat.ne_of_lt hi)
      exact (double_root_cancel_coprime hne (hp1 ▸ h0 i (Nat.lt_succ_of_lt hi))
                                            (hp1 ▸ h1 i (Nat.lt_succ_of_lt hi))).1
    have h11 : ∀ i, i < k → Poly.eval (Poly.deriv p1) (r i) = fzero := by
      intro i hi
      have hne : r i ≠ r k := hdist i k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k) (Nat.ne_of_lt hi)
      exact (double_root_cancel_coprime hne (hp1 ▸ h0 i (Nat.lt_succ_of_lt hi))
                                            (hp1 ▸ h1 i (Nat.lt_succ_of_lt hi))).2
    rcases ih p1 r
      (fun i j hi hj => hdist i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)) h01 h11 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hp1, hq, ← Poly.mul_assoc]
    congr 1
    -- Show (X - r_k)^2 * (prod_k)^2 = (prod_k * (X - r_k))^2
    let A := polyProd k (fun i => Poly.sub Poly.X (Poly.const (r i)))
    let B := Poly.sub (Poly.X : Poly K) (Poly.const (r k))
    show Poly.mul (Poly.pow B 2) (Poly.pow A 2) = Poly.pow (Poly.mul A B) 2
    simp only [Poly.pow, Poly.one_mul_p]
    rw [Poly.mul_comm (Poly.mul B B), Poly.mul_assoc A A,
        ← Poly.mul_assoc A B B, Poly.mul_comm A B, Poly.mul_assoc B A B,
        ← Poly.mul_assoc A B (Poly.mul A B), Poly.mul_comm B A]

/-! ## 5. Root Recovery of Monic `Q` from `P_*` (Lemma L2.4) -/

/-- **Lemma L2.4 (Class 1):** Monic `Q` of degree `m` is uniquely determined by `Q / Q(0)`. -/
theorem root_recovery_class1 {m : Nat} {Q1 Q2 : Poly K}
    (h1 : Poly.IsMonic Q1 m) (h2 : Poly.IsMonic Q2 m)
    (h01 : Poly.eval Q1 fzero ≠ fzero) (_h02 : Poly.eval Q2 fzero ≠ fzero)
    (heq : Poly.smul (finv (Poly.eval Q1 fzero)) Q1 = Poly.smul (finv (Poly.eval Q2 fzero)) Q2) :
    Q1 = Q2 := by
  have htop := congrArg (fun p => p.coeff m) heq
  change finv (Poly.eval Q1 fzero) *ᶠ Q1.coeff m = finv (Poly.eval Q2 fzero) *ᶠ Q2.coeff m at htop
  rw [h1.2, h2.2, mul_one, mul_one] at htop
  have hinv_ne : finv (Poly.eval Q1 fzero) ≠ fzero := inv_ne_zero h01
  ext i
  have hi := congrArg (fun p => p.coeff i) heq
  change finv (Poly.eval Q1 fzero) *ᶠ Q1.coeff i = finv (Poly.eval Q2 fzero) *ᶠ Q2.coeff i at hi
  rw [← htop] at hi
  exact mul_left_cancel hinv_ne hi

/-- **Lemma L2.4 (Class 2):** Monic `Q` of degree `m` is uniquely determined by
    `(1 - X)^e * (Q / Q(0))²` (up to sign of `Q`, which is fixed by monicity!). -/
theorem root_recovery_class2 {m e : Nat} {Q1 Q2 : Poly K}
    (h1 : Poly.IsMonic Q1 m) (h2 : Poly.IsMonic Q2 m)
    (h01 : Poly.eval Q1 fzero ≠ fzero) (h02 : Poly.eval Q2 fzero ≠ fzero)
    (heq : Poly.mul (Poly.pow (Poly.sub Poly.one Poly.X) e)
             (Poly.pow (Poly.smul (finv (Poly.eval Q1 fzero)) Q1) 2) =
           Poly.mul (Poly.pow (Poly.sub Poly.one Poly.X) e)
             (Poly.pow (Poly.smul (finv (Poly.eval Q2 fzero)) Q2) 2)) :
    Q1 = Q2 := by
  -- Cancel (1 - X)^e ≠ 0
  have h1mX_ne : Poly.pow (Poly.sub (Poly.one : Poly K) Poly.X) e ≠ Poly.zero := by
    intro h0
    have hev := congrArg (fun p => Poly.eval p fzero) h0
    rw [Poly.eval_pow, Poly.eval_sub, Poly.eval_one, Poly.eval_X, sub_zero, fpow_one,
        Poly.eval_zero] at hev
    exact F.zero_ne_one hev.symm
  have hsq : Poly.pow (Poly.smul (finv (Poly.eval Q1 fzero)) Q1) 2 =
             Poly.pow (Poly.smul (finv (Poly.eval Q2 fzero)) Q2) 2 := by
    have hsub : Poly.mul (Poly.pow (Poly.sub Poly.one Poly.X) e)
        (Poly.sub (Poly.pow (Poly.smul (finv (Poly.eval Q1 fzero)) Q1) 2)
                  (Poly.pow (Poly.smul (finv (Poly.eval Q2 fzero)) Q2) 2)) = Poly.zero := by
      rw [Poly.mul_sub_p, heq, Poly.sub_self_p]
    rcases Poly.mul_eq_zero_p hsub with hz | hdiff
    · exact absurd hz h1mX_ne
    · ext i; exact sub_eq_zero.mp (congrArg (fun p => p.coeff i) hdiff)
  -- Factor A^2 - B^2 = (A - B)*(A + B) = 0
  let A := Poly.smul (finv (Poly.eval Q1 fzero)) Q1
  let B := Poly.smul (finv (Poly.eval Q2 fzero)) Q2
  have hAB : Poly.mul (Poly.sub A B) (Poly.add A B) = Poly.zero := by
    rw [Poly.sub_mul_p, Poly.mul_add, Poly.mul_add, Poly.mul_comm B A]
    have hpow2 : ∀ p : Poly K, Poly.pow p 2 = Poly.mul p p := fun p => by simp [Poly.pow, Poly.one_mul_p]
    have hABsq : Poly.mul A A = Poly.mul B B := by rw [← hpow2 A, ← hpow2 B]; exact hsq
    rw [hABsq]
    ext i
    change ((Poly.mul B B).coeff i +ᶠ (Poly.mul A B).coeff i) +ᶠ
           (-ᶠ((Poly.mul A B).coeff i +ᶠ (Poly.mul B B).coeff i)) = fzero
    rw [F.add_comm ((Poly.mul A B).coeff i) ((Poly.mul B B).coeff i), add_right_neg]
  rcases Poly.mul_eq_zero_p hAB with hminus | hplus
  · -- A = B -> root_recovery_class1
    have hEqAB : A = B := by ext i; exact sub_eq_zero.mp (congrArg (fun p => p.coeff i) hminus)
    exact root_recovery_class1 h1 h2 h01 h02 hEqAB
  · -- A + B = 0 impossible because A(0) = 1 and B(0) = 1 => (A + B)(0) = 2 ≠ 0!
    exfalso
    have hev := congrArg (fun p => Poly.eval p fzero) hplus
    rw [Poly.eval_add, Poly.eval_smul, Poly.eval_smul, inv_mul_cancel h01, inv_mul_cancel h02,
        Poly.eval_zero] at hev
    have h2 : (fofNat 2 : K) = fone +ᶠ fone := by simp [fofNat, F.zero_add]
    rw [← h2] at hev
    exact fofNat_ne_zero (by omega) hev

end PolyAlg
end SmoothingCore
