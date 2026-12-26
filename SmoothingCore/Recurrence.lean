import SmoothingCore.OrderedField
import SmoothingCore.Lagrange
import SmoothingCore.PolyAlg

/-!
# Width-Independent `(k - 1)`-Unknown Recurrence for Class 1

Lemmas L5.1, L5.2, L5.3, over ANY linearly ordered field `K`, for ALL orders `k ≥ 1` and ALL widths `n ≥ 1`,
with zero `sorry`, zero `axiom`, and standard Lean axioms only.

Proved here:
1. `ode_iff_const_remainder` (L5.1):
   For monic `Q` of deg `n`, monic `V` of deg `k`, `N = 2n + k`, `D = k Q + 2 X Q'`, `F = X^k Q²`:
   `2 D' V + D V' = N² X^{k-1} Q  ↔  ∃ L : K, N² F - const L = D² V`.
2. `ode_coeff_formula` & `ode_iff_recurrence` (L5.2):
   Exact coefficient-by-coefficient equivalence between `2 D' V + D V' = N² X^{k-1} Q` and
   the linear recurrence
     `q_r = T_r / (4 r (N - r))` (`1 ≤ r ≤ n`)
   plus the `k - 1` polynomial equations
     `T_{n+1} = ... = T_{n+k-1} = 0`!
3. `level_from_vk`, `vk_neg_of_level_pos`, `V_eval_one_iff` (L5.3):
   `N² * L = k² * Q(0)² * (-v_k)`, so `L > 0 ∧ Q(0) ≠ 0 → v_k < 0`,
   and `V(1) = 0 ↔ ∑_{j=0}^k v_j = 0`.
-/

namespace SmoothingCore

open scoped SmoothingCore

section Recurrence

variable {K : Type} [F : OrderedField K]

/-! ## 1. Differential Identity Equivalence (Lemma L5.1) -/

/-- **Lemma L5.1:** For `k ≥ 1`, `n ≥ 1`, `N = 2n + k`, monic `Q` of deg `n`, monic `V` of deg `k`:
    `2 D' V + D V' = N² X^{k-1} Q` if and only if `∃ L : K, N² F - const L = D² V`. -/
theorem ode_iff_const_remainder (k n : Nat) (hk : 1 ≤ k) (Q V : Poly K)
    (hQ : Poly.IsMonic Q n) :
    let N := 2 * n + k
    let D := D_e0 (k - 1) 1 Q
    let F_p := F_e0 (k - 1) 1 Q
    let LHS := Poly.add (Poly.smul (fofNat 2) (Poly.mul (Poly.deriv D) V)) (Poly.mul D (Poly.deriv V))
    let RHS := Poly.smul (fofNat N *ᶠ fofNat N) (Poly.mul (Poly.pow Poly.X (k - 1)) Q)
    LHS = RHS ↔ ∃ L : K, Poly.sub (Poly.smul (fofNat N *ᶠ fofNat N) F_p) (Poly.const L) =
                         Poly.mul (Poly.pow D 2) V := by
  intro N D F_p LHS RHS
  have hk1 : k - 1 + 1 = k := by omega
  have hD_deg := D_e0_hasDeg (k - 1) 1 n Q hQ
  have hN_eq : k - 1 + 1 + (1 + 1) * n = N := by omega
  have hD_ne : D ≠ Poly.zero := by
    intro h0
    have hc : D.coeff n = fofNat N := by rw [← hN_eq]; exact hD_deg.2
    rw [h0] at hc
    exact fofNat_ne_zero (by omega) hc.symm
  -- Key derivative identity: (D^2 * V)' = D * LHS
  have hD2V' : Poly.deriv (Poly.mul (Poly.pow D 2) V) = Poly.mul D LHS := by
    rw [Poly.deriv_mul, Poly.deriv_pow D 1]
    have hD1 : Poly.pow D 1 = D := by simp [Poly.pow, Poly.one_mul_p]
    have hD2 : Poly.pow D 2 = Poly.mul D D := by simp [Poly.pow, Poly.one_mul_p]
    rw [hD1, hD2]
    show Poly.add (Poly.mul (Poly.smul (fofNat 2) (Poly.mul D (Poly.deriv D))) V)
                  (Poly.mul (Poly.mul D D) (Poly.deriv V)) =
         Poly.mul D (Poly.add (Poly.smul (fofNat 2) (Poly.mul (Poly.deriv D) V))
                              (Poly.mul D (Poly.deriv V)))
    rw [Poly.smul_mul_left, Poly.mul_assoc D (Poly.deriv D) V,
        ← Poly.smul_mul_right (fofNat 2) D (Poly.mul (Poly.deriv D) V),
        Poly.mul_assoc D D (Poly.deriv V), ← Poly.mul_add]
  -- Key derivative identity: (N^2 * F_p)' = D * RHS
  have hF' : Poly.deriv (Poly.smul (fofNat N *ᶠ fofNat N) F_p) = Poly.mul D RHS := by
    rw [Poly.deriv_smul, deriv_F_e0]
    show Poly.smul (fofNat N *ᶠ fofNat N) (Poly.mul (W_e0 (k - 1) 1 Q) D) =
         Poly.mul D (Poly.smul (fofNat N *ᶠ fofNat N) (Poly.mul (Poly.pow Poly.X (k - 1)) Q))
    have hW : W_e0 (k - 1) 1 Q = Poly.mul (Poly.pow Poly.X (k - 1)) Q := by
      unfold W_e0; simp [Poly.pow, Poly.one_mul_p]
    rw [hW, Poly.mul_comm _ D, Poly.smul_mul_right]
  constructor
  · intro hODE
    have hdiff0 : Poly.deriv (Poly.sub (Poly.smul (fofNat N *ᶠ fofNat N) F_p)
                                       (Poly.mul (Poly.pow D 2) V)) = Poly.zero := by
      rw [Poly.deriv_sub, hF', hD2V', hODE, Poly.sub_self_p]
    have hconst := (Poly.deriv_eq_zero_iff _).mp hdiff0
    let L := (Poly.sub (Poly.smul (fofNat N *ᶠ fofNat N) F_p) (Poly.mul (Poly.pow D 2) V)).coeff 0
    refine ⟨L, ?_⟩
    ext i
    have hi := congrArg (fun p => p.coeff i) hconst
    change (Poly.smul (fofNat N *ᶠ fofNat N) F_p).coeff i -ᶠ (Poly.mul (Poly.pow D 2) V).coeff i =
           (Poly.const L).coeff i at hi
    show (Poly.smul (fofNat N *ᶠ fofNat N) F_p).coeff i -ᶠ (Poly.const L).coeff i =
         (Poly.mul (Poly.pow D 2) V).coeff i
    rw [← hi, neg_sub, F.add_comm ((Poly.mul (Poly.pow D 2) V).coeff i),
        ← F.add_assoc, add_right_neg, F.zero_add]
  · rintro ⟨L, hEq⟩
    have hd := congrArg Poly.deriv hEq
    rw [Poly.deriv_sub, Poly.deriv_const, hF', hD2V'] at hd
    have hsub0 : Poly.sub (Poly.mul D RHS) Poly.zero = Poly.mul D RHS := by
      ext i; show (Poly.mul D RHS).coeff i +ᶠ (-ᶠfzero) = _; rw [neg_zero, add_zero]
    rw [hsub0] at hd
    have hmul0 : Poly.mul D (Poly.sub LHS RHS) = Poly.zero := by
      rw [Poly.mul_sub_p, ← hd, Poly.sub_self_p]
    rcases Poly.mul_eq_zero_p hmul0 with h0 | hdiff
    · exact absurd h0 hD_ne
    · ext i; exact sub_eq_zero.mp (congrArg (fun p => p.coeff i) hdiff)

/-! ## 2. Exact Coefficient Formula for `2 D' V + D V'` and Recurrence Equivalence (Lemma L5.2) -/

/-- Universal Cauchy-derivative coefficient identity:
    `(2 D' V + D V').coeff m = ∑_{p=0}^{m+1} (m + 1 + p) * D.coeff p * V.coeff (m + 1 - p)`. -/
theorem deriv_prod_coeff (D V : Poly K) (m : Nat) :
    (Poly.add (Poly.smul (fofNat 2) (Poly.mul (Poly.deriv D) V)) (Poly.mul D (Poly.deriv V))).coeff m =
    sumRange (m + 2) (fun p => fofNat (m + 1 + p) *ᶠ (D.coeff p *ᶠ V.coeff (m + 1 - p))) := by
  show fofNat 2 *ᶠ sumRange (m + 1) (fun a => (fofNat (a + 1) *ᶠ D.coeff (a + 1)) *ᶠ V.coeff (m - a)) +ᶠ
       sumRange (m + 1) (fun p => D.coeff p *ᶠ (fofNat (m - p + 1) *ᶠ V.coeff (m - p + 1))) = _
  have h1 : fofNat 2 *ᶠ sumRange (m + 1) (fun a => (fofNat (a + 1) *ᶠ D.coeff (a + 1)) *ᶠ V.coeff (m - a)) =
      sumRange (m + 2) (fun p => fofNat (2 * p) *ᶠ (D.coeff p *ᶠ V.coeff (m + 1 - p))) := by
    symm
    rw [sumRange_succ_zero]
    have hz : (fofNat (2 * 0) : K) = fzero := rfl
    rw [hz, zero_mul, F.zero_add, ← sumRange_mul_left]
    apply sumRange_congr; intro a ha
    have hsub : m + 1 - (a + 1) = m - a := by omega
    rw [hsub, fofNat_mul, F.mul_assoc (fofNat 2) (fofNat (a + 1)), F.mul_assoc (fofNat (a + 1))]
  have h2 : sumRange (m + 1) (fun p => D.coeff p *ᶠ (fofNat (m - p + 1) *ᶠ V.coeff (m - p + 1))) =
      sumRange (m + 2) (fun p => fofNat (m + 1 - p) *ᶠ (D.coeff p *ᶠ V.coeff (m + 1 - p))) := by
    symm
    rw [sumRange]
    have h0 : m + 1 - (m + 1) = 0 := by omega
    rw [h0, fofNat, zero_mul, add_zero]
    apply sumRange_congr; intro p hp
    have hsub : m + 1 - p = m - p + 1 := by omega
    rw [hsub, ← F.mul_assoc, F.mul_comm (fofNat (m - p + 1)) (D.coeff p), F.mul_assoc]
  rw [h1, h2, ← sumRange_add]
  apply sumRange_congr; intro p hp
  rw [← add_mul, ← fofNat_add]
  congr 1; congr 1; omega

/-- Coefficient formula for `D = k Q + 2 X Q'`: `D.coeff p = (k + 2p) * Q.coeff p`. -/
theorem D_e0_coeff (k : Nat) (hk : 1 ≤ k) (Q : Poly K) (p : Nat) :
    (D_e0 (k - 1) 1 Q).coeff p = fofNat (k + 2 * p) *ᶠ Q.coeff p := by
  unfold D_e0
  show fofNat (k - 1 + 1) *ᶠ Q.coeff p +ᶠ
       fofNat (1 + 1) *ᶠ (Poly.mul Poly.X (Poly.deriv Q)).coeff p = _
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1, Poly.mul_X_coeff]
  cases p with
  | zero =>
    simp only [ite_true, mul_zero, add_zero, Nat.mul_zero, Nat.add_zero]
  | succ r =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    show fofNat k *ᶠ Q.coeff (r + 1) +ᶠ fofNat 2 *ᶠ (fofNat (r + 1) *ᶠ Q.coeff (r + 1)) = _
    rw [← F.mul_assoc, ← fofNat_mul, ← add_mul, ← fofNat_add]

/-- The recurrence sum `T_r` for descending coefficients `q i = Q.coeff (n - i)` and `v j = V.coeff (k - j)`:
    `T_r = ∑_{j=1}^k [j ≤ r ∧ r - j ≤ n] (N - 2(r - j) - j)(N - 2(r - j)) q_{r - j} v_j`. -/
def recT_poly (k n : Nat) (Q V : Poly K) (r : Nat) : K :=
  let N := 2 * n + k
  sumRange k (fun j' =>
    let j := j' + 1
    if j ≤ r ∧ r - j ≤ n then
      let i := r - j
      (fofNat (N - 2 * i - j) *ᶠ fofNat (N - 2 * i)) *ᶠ (Q.coeff (n - i) *ᶠ V.coeff (k - j))
    else fzero)

/-- Exact coefficient of `X^{n + k - 1 - r}` in `2 D' V + D V'` for `0 ≤ r ≤ n + k - 1`:
    equals `(N - 2r)² q_r v_0 + T_r` if `r ≤ n`, and `T_r` if `r > n`! -/
theorem ode_lhs_coeff_desc (k n : Nat) (hk : 1 ≤ k) (Q V : Poly K)
    (hQ : Poly.IsMonic Q n) (hV : Poly.IsMonic V k) (r : Nat) (hr : r < n + k) :
    let N := 2 * n + k
    let D := D_e0 (k - 1) 1 Q
    let LHS := Poly.add (Poly.smul (fofNat 2) (Poly.mul (Poly.deriv D) V)) (Poly.mul D (Poly.deriv V))
    LHS.coeff (n + k - 1 - r) =
      (if r ≤ n then (fofNat (N - 2 * r) *ᶠ fofNat (N - 2 * r)) *ᶠ Q.coeff (n - r) else fzero) +ᶠ
      recT_poly k n Q V r := by
  intro N D LHS
  rw [deriv_prod_coeff]
  let m := n + k - 1 - r
  have hm1 : m + 1 = n + k - r := by omega
  -- Rewrite sumRange (m + 2) over p as sumRange (k + 1) over j = k - (m + 1 - p) (since V has deg k and Q has deg n)
  -- Specifically, set g(p) := fofNat (m + 1 + p) * (D.coeff p * V.coeff (m + 1 - p)).
  -- Nonzero only when p ≤ n AND m + 1 - p ≤ k (i.e. j := k - (m + 1 - p) satisfies 0 ≤ j ≤ k, j ≤ r, i := r - j = n - p ≤ n)!
  let g : Nat → K := fun p => fofNat (m + 1 + p) *ᶠ (D.coeff p *ᶠ V.coeff (m + 1 - p))
  let h_j : Nat → K := fun j =>
    if j ≤ r ∧ r - j ≤ n then
      let i := r - j
      (fofNat (N - 2 * i - j) *ᶠ fofNat (N - 2 * i)) *ᶠ (Q.coeff (n - i) *ᶠ V.coeff (k - j))
    else fzero
  -- First show RHS = sumRange (k + 1) h_j
  have hRHS : (if r ≤ n then (fofNat (N - 2 * r) *ᶠ fofNat (N - 2 * r)) *ᶠ Q.coeff (n - r) else fzero) +ᶠ
              recT_poly k n Q V r = sumRange (k + 1) h_j := by
    rw [sumRange_succ_zero]
    congr 1
    · show _ = h_j 0
      unfold h_j
      by_cases hrn : r ≤ n
      · have hcond : 0 ≤ r ∧ r - 0 ≤ n := ⟨Nat.zero_le r, by omega⟩
        simp only [hrn, ite_true, hcond, and_self, Nat.sub_zero]
        rw [hV.2, mul_one]
      · simp [hrn]
  rw [hRHS]
  -- Now prove sumRange (m + 2) g = sumRange (k + 1) h_j by matching indices p ↔ j where p + (k - j) = m + 1, i.e., p = n - r + j!
  -- Wait: p = m + 1 - (k - j) = (n + k - r) - (k - j) = n + j - r!
  -- In both sums, restrict to the intersection {j ≤ k | j ≤ r ∧ r - j ≤ n} (equivalently p = n - (r - j) ∈ [0, m+1]):
  -- We can embed BOTH into a sum over s ∈ 0 .. n + k, or directly reverse the p-sum!
  -- Reversing p-sum: q = m + 1 - p runs from 0 to m + 1 (since sumRange_rev!), so j = k - q!
  rw [← sumRange_rev (m + 2) g]
  -- Now index is q = 0 .. m + 1, with p = m + 1 - q, and V.coeff q vanishes for q > k!
  have htrim : sumRange (m + 2) (fun q => g (m + 2 - 1 - q)) =
      sumRange (k + 1) (fun q => if q ≤ m + 1 then g (m + 1 - q) else fzero) := by
    by_cases hle : m + 2 ≤ k + 1
    · symm
      apply Eq.trans (b := sumRange (m + 2) (fun q => if q ≤ m + 1 then g (m + 1 - q) else fzero))
      · exact sumRange_extend hle (fun q hq _ => by
          have hnot : ¬ (q ≤ m + 1) := by omega
          simp [hnot])
      · apply sumRange_congr; intro q hq
        have h1 : q ≤ m + 1 := by omega
        simp [h1]
    · apply Eq.trans (b := sumRange (k + 1) (fun q => g (m + 2 - 1 - q)))
      · exact sumRange_extend (by omega) (fun q hq _ => by
          unfold g
          have hsub : m + 1 - (m + 2 - 1 - q) = q := by omega
          rw [hsub, hV.1 q (by omega), mul_zero, mul_zero])
      · apply sumRange_congr; intro q hq
        have h1 : q ≤ m + 1 := by omega
        simp [h1]
  rw [htrim, ← sumRange_rev (k + 1) (fun q => if q ≤ m + 1 then g (m + 1 - q) else fzero)]
  apply sumRange_congr; intro j hj
  have hqj : k + 1 - 1 - j = k - j := by omega
  rw [hqj]
  unfold h_j g
  by_cases hcond : j ≤ r ∧ r - j ≤ n
  · simp only [hcond, and_self, ite_true]
    have hqle : k - j ≤ m + 1 := by omega
    simp only [hqle, ite_true]
    have hp : m + 1 - (k - j) = n - (r - j) := by omega
    have hqback : m + 1 - (n - (r - j)) = k - j := by omega
    have hcoeff1 : m + 1 + (n - (r - j)) = N - 2 * (r - j) - j := by omega
    have hcoeff2 : k + 2 * (n - (r - j)) = N - 2 * (r - j) := by omega
    rw [hp, hqback, D_e0_coeff k hk Q, hcoeff1, hcoeff2]
    -- Associate: A * ((B * C) * E) = (A * B) * (C * E)
    rw [F.mul_assoc (fofNat (N - 2 * (r - j))) (Q.coeff (n - (r - j))),
        ← F.mul_assoc (fofNat (N - 2 * (r - j) - j))]
  · simp only [hcond, ite_false]
    by_cases hqle : k - j ≤ m + 1
    · simp only [hqle, ite_true]
      -- Here r - j > n or j > r; since k - j ≤ n + k - r => r - j ≤ n, we must have j > r,
      -- which forces p = m + 1 - (k - j) = n + j - r > n, so Q.coeff p = 0!
      have hpgt : n < m + 1 - (k - j) := by omega
      rw [D_e0_coeff k hk Q, hQ.1 _ hpgt, mul_zero, zero_mul, mul_zero]
    · simp only [hqle, ite_false]

/-- **Lemma L5.2 (Full equivalence of differential ODE and Section 5 recurrence for ALL `k ≥ 1, n ≥ 1`).**
    For monic `Q` of deg `n` and monic `V` of deg `k` (`N = 2n + k`),
    `2 D' V + D V' = N² X^{k-1} Q` holds if and only if:
    1. `∀ r, 1 ≤ r → r ≤ n → Q.coeff (n - r) = recT_poly k n Q V r /ᶠ fofNat (4 * r * (N - r))`, and
    2. `∀ r, n + 1 ≤ r → r < n + k → recT_poly k n Q V r = fzero`. -/
theorem ode_iff_recurrence (k n : Nat) (hk : 1 ≤ k) (Q V : Poly K)
    (hQ : Poly.IsMonic Q n) (hV : Poly.IsMonic V k) :
    let N := 2 * n + k
    let D := D_e0 (k - 1) 1 Q
    let LHS := Poly.add (Poly.smul (fofNat 2) (Poly.mul (Poly.deriv D) V)) (Poly.mul D (Poly.deriv V))
    let RHS := Poly.smul (fofNat N *ᶠ fofNat N) (Poly.mul (Poly.pow Poly.X (k - 1)) Q)
    LHS = RHS ↔
      (∀ r, 1 ≤ r → r ≤ n →
        Q.coeff (n - r) = recT_poly k n Q V r /ᶠ fofNat (4 * r * (N - r))) ∧
      (∀ r, n + 1 ≤ r → r < n + k → recT_poly k n Q V r = fzero) := by
  intro N D LHS RHS
  -- Helper: compute RHS.coeff m
  have hRHS_coeff : ∀ m : Nat,
      RHS.coeff m = if k - 1 ≤ m then (fofNat N *ᶠ fofNat N) *ᶠ Q.coeff (m - (k - 1)) else fzero := by
    intro m
    show (fofNat N *ᶠ fofNat N) *ᶠ
      sumRange (m + 1) (fun i => (Poly.pow (Poly.X : Poly K) (k - 1)).coeff i *ᶠ Q.coeff (m - i)) = _
    by_cases hkm : k - 1 ≤ m
    · simp only [hkm, ite_true]
      congr 1
      rw [sumRange_single (k := k - 1) (by omega)]
      · rw [Poly.pow_X_coeff]; simp [F.one_mul]
      · intro i _ hi; rw [Poly.pow_X_coeff]; simp [hi, zero_mul]
    · simp only [hkm, ite_false]
      have h0 : sumRange (m + 1) (fun i => (Poly.pow (Poly.X : Poly K) (k - 1)).coeff i *ᶠ Q.coeff (m - i)) = fzero := by
        apply Eq.trans (b := sumRange (m + 1) (fun _ => fzero))
        · apply sumRange_congr; intro i hi
          rw [Poly.pow_X_coeff]
          have hne : i ≠ k - 1 := by omega
          simp [hne, zero_mul]
        · exact sumRange_zero (m + 1)
      rw [h0, mul_zero]
  -- Helper: for m ≥ n + k, LHS.coeff m = 0 and RHS.coeff m = 0
  have hhigh : ∀ m : Nat, n + k ≤ m → LHS.coeff m = fzero ∧ RHS.coeff m = fzero := by
    intro m hm
    constructor
    · rw [deriv_prod_coeff]
      apply Eq.trans (b := sumRange (m + 2) (fun _ => fzero))
      · apply sumRange_congr; intro p hp
        by_cases hpn : n < p
        · rw [D_e0_coeff k hk Q, hQ.1 p hpn, mul_zero, zero_mul, mul_zero]
        · have hqk : k < m + 1 - p := by omega
          rw [hV.1 (m + 1 - p) hqk, mul_zero, mul_zero]
      · exact sumRange_zero (m + 2)
    · rw [hRHS_coeff]
      by_cases hkm : k - 1 ≤ m
      · simp only [hkm, ite_true]
        rw [hQ.1 (m - (k - 1)) (by omega), mul_zero]
      · simp [hkm]
  -- Key arithmetic identity: N^2 = (N - 2r)^2 + 4r(N - r) for r ≤ n
  have hdiag : ∀ r : Nat, r ≤ n →
      (fofNat N : K) *ᶠ fofNat N =
      fofNat (N - 2 * r) *ᶠ fofNat (N - 2 * r) +ᶠ fofNat (4 * r * (N - r)) := by
    intro r hr
    rw [← fofNat_mul, ← fofNat_mul, ← fofNat_add]
    congr 1
    -- Nat identity: (2n+k)^2 = (2n+k - 2r)^2 + 4r(2n+k - r) when 2r ≤ 2n+k
    have hle : 2 * r ≤ N := by omega
    have hN : N = (N - 2 * r) + 2 * r := by omega
    have hNr : N - r = (N - 2 * r) + r := by omega
    -- Expand (A + 2r)^2 = A^2 + 4r(A + r) where A = N - 2r
    let A := N - 2 * r
    have hnat : (A + 2 * r) * (A + 2 * r) = A * A + 4 * r * (A + r) := by
      have hA : A * (2 * r) = 2 * r * A := Nat.mul_comm A (2 * r)
      have h4A : 4 * r * A = 2 * r * A + 2 * r * A := by
        rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul, Nat.add_mul]
      have h4r : 4 * r * r = (2 * r) * (2 * r) := by
        calc 4 * r * r = (2 * 2) * r * r := rfl
          _ = 2 * (2 * r) * r := by rw [Nat.mul_assoc 2 2 r]
          _ = 2 * ((2 * r) * r) := by rw [Nat.mul_assoc 2 (2 * r) r]
          _ = 2 * (r * (2 * r)) := by rw [Nat.mul_comm (2 * r) r]
          _ = (2 * r) * (2 * r) := by rw [← Nat.mul_assoc 2 r (2 * r)]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add (4 * r), hA, h4A, h4r]
      omega
    rw [hNr]; calc N * N = (A + 2 * r) * (A + 2 * r) := by rw [← hN]
      _ = A * A + 4 * r * (A + r) := hnat
  constructor
  · intro hEq
    constructor
    · intro r hr1 hrn
      have hcoeff := congrArg (fun p => p.coeff (n + k - 1 - r)) hEq
      have hrlt : r < n + k := by omega
      rw [ode_lhs_coeff_desc k n hk Q V hQ hV r hrlt, hRHS_coeff] at hcoeff
      have hkm : k - 1 ≤ n + k - 1 - r := by omega
      have hsub : n + k - 1 - r - (k - 1) = n - r := by omega
      simp only [hrn, ite_true, hkm, hsub] at hcoeff
      rw [hdiag r hrn, add_mul] at hcoeff
      have hT : recT_poly k n Q V r = fofNat (4 * r * (N - r)) *ᶠ Q.coeff (n - r) :=
        add_left_cancel hcoeff
      have hden_ne : (fofNat (4 * r * (N - r)) : K) ≠ fzero := fofNat_ne_zero (by
        have hpos1 : 0 < 4 * r := by omega
        have hpos2 : 0 < N - r := by omega
        exact Nat.ne_of_gt (Nat.mul_pos hpos1 hpos2))
      rw [hT, F.mul_comm (fofNat (4 * r * (N - r))), mul_div_cancel hden_ne]
    · intro r hr1 hr2
      have hcoeff := congrArg (fun p => p.coeff (n + k - 1 - r)) hEq
      rw [ode_lhs_coeff_desc k n hk Q V hQ hV r hr2, hRHS_coeff] at hcoeff
      have hnr : ¬ (r ≤ n) := by omega
      have hnkm : ¬ (k - 1 ≤ n + k - 1 - r) := by omega
      simp only [hnr, hnkm, ite_false, F.zero_add] at hcoeff
      exact hcoeff
  · rintro ⟨hrec, hzero⟩
    ext m
    by_cases hmlt : m < n + k
    · let r := n + k - 1 - m
      have hm_eq : m = n + k - 1 - r := by omega
      have hrlt : r < n + k := by omega
      rw [hm_eq, ode_lhs_coeff_desc k n hk Q V hQ hV r hrlt, hRHS_coeff]
      by_cases hr0 : r = 0
      · rw [hr0]
        have h0n : 0 ≤ n := Nat.zero_le n
        have hkm : k - 1 ≤ n + k - 1 := by omega
        have hsub : n + k - 1 - (k - 1) = n := by omega
        simp only [Nat.mul_zero, Nat.sub_zero, h0n, hkm, hsub, ite_true, hQ.2, mul_one]
        have hT0 : recT_poly k n Q V 0 = fzero := by
          unfold recT_poly
          apply Eq.trans (b := sumRange k (fun _ => fzero))
          · apply sumRange_congr; intro j' _
            simp
          · exact sumRange_zero k
        rw [hT0, add_zero]
      · by_cases hrn : r ≤ n
        · have hr1 : 1 ≤ r := by omega
          have hkm : k - 1 ≤ n + k - 1 - r := by omega
          have hsub : n + k - 1 - r - (k - 1) = n - r := by omega
          simp only [hrn, hkm, hsub, ite_true]
          have hden_ne : (fofNat (4 * r * (N - r)) : K) ≠ fzero := fofNat_ne_zero (by
            have hpos1 : 0 < 4 * r := by omega
            have hpos2 : 0 < N - r := by omega
            exact Nat.ne_of_gt (Nat.mul_pos hpos1 hpos2))
          have hT : recT_poly k n Q V r = fofNat (4 * r * (N - r)) *ᶠ Q.coeff (n - r) := by
            rw [hrec r hr1 hrn, F.mul_comm, div_mul_cancel hden_ne]
          rw [hT, hdiag r hrn, add_mul]
        · have hnkm : ¬ (k - 1 ≤ n + k - 1 - r) := by omega
          simp only [hrn, hnkm, ite_false, F.zero_add]
          exact hzero r (by omega) hrlt
    · have h := hhigh m (by omega)
      rw [h.1, h.2]

/-! ## 3. Constant Formula `N² L = k² Q(0)² (-v_k)` and Boundary Condition `V(1) = 0` (Lemma L5.3) -/

/-- **Lemma L5.3a (Constant formula at `t = 0`).**
    From `N² F - const (N² L) = D² V` with `k ≥ 1`, evaluating at `t = 0` yields
    `N² * L = (k * Q(0))² * (-v_k)` (where `v_k = V.coeff 0`). -/
theorem level_from_vk (k n : Nat) (hk : 1 ≤ k) (Q V : Poly K) (L : K)
    (hEq : Poly.sub (Poly.smul (fofNat (2 * n + k) *ᶠ fofNat (2 * n + k)) (F_e0 (k - 1) 1 Q))
                    (Poly.const ((fofNat (2 * n + k) *ᶠ fofNat (2 * n + k)) *ᶠ L)) =
           Poly.mul (Poly.pow (D_e0 (k - 1) 1 Q) 2) V) :
    (fofNat (2 * n + k) *ᶠ fofNat (2 * n + k)) *ᶠ L =
      (fofNat k *ᶠ Poly.eval Q fzero) *ᶠ (fofNat k *ᶠ Poly.eval Q fzero) *ᶠ (-ᶠV.coeff 0) := by
  have hev := congrArg (fun p => Poly.eval p fzero) hEq
  rw [Poly.eval_sub, Poly.eval_smul, Poly.eval_const, Poly.eval_mul, Poly.eval_pow,
      Poly.eval_at_zero V] at hev
  -- F_e0 (k-1) 1 Q at 0 is 0 since k ≥ 1
  have hF0 : Poly.eval (F_e0 (k - 1) 1 Q) fzero = fzero := by
    unfold F_e0
    rw [Poly.eval_mul, Poly.eval_pow, Poly.eval_X, fpow_zero_succ, zero_mul]
  -- D_e0 (k-1) 1 Q at 0 is k * Q(0)
  have hD0 : Poly.eval (D_e0 (k - 1) 1 Q) fzero = fofNat k *ᶠ Poly.eval Q fzero := by
    unfold D_e0
    rw [Poly.eval_add, Poly.eval_smul, Poly.eval_smul, Poly.eval_mul, Poly.eval_X,
        zero_mul, mul_zero, add_zero]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
  rw [hF0, mul_zero, F.zero_add, hD0] at hev
  simp only [fpow, F.one_mul] at hev
  -- hev : -(N^2 * L) = (k * Q(0)) * (k * Q(0)) * V.coeff 0
  have hneg := congrArg F.neg hev
  rw [neg_neg, ← mul_neg] at hneg
  exact hneg

/-- **Lemma L5.3b (Strict negativity of `v_k`).**
    If `N² * L = (k * Q(0))² * (-v_k)` with `k ≥ 1`, `L > 0`, and `Q(0) ≠ 0`, then `v_k < 0`. -/
theorem vk_neg_of_level_pos (k n : Nat) (hk : 1 ≤ k) (Q V : Poly K) (L : K)
    (hL : fzero <ᶠ L) (hQ0 : Poly.eval Q fzero ≠ fzero)
    (hId : (fofNat (2 * n + k) *ᶠ fofNat (2 * n + k)) *ᶠ L =
           (fofNat k *ᶠ Poly.eval Q fzero) *ᶠ (fofNat k *ᶠ Poly.eval Q fzero) *ᶠ (-ᶠV.coeff 0)) :
    V.coeff 0 <ᶠ fzero := by
  have hN_pos : fzero <ᶠ (fofNat (2 * n + k) : K) := fofNat_pos (by omega)
  have hLHS_pos : fzero <ᶠ (fofNat (2 * n + k) *ᶠ fofNat (2 * n + k)) *ᶠ L :=
    F.mul_pos _ _ (F.mul_pos _ _ hN_pos hN_pos) hL
  have hkQ_ne : fofNat k *ᶠ Poly.eval Q fzero ≠ fzero :=
    mul_ne_zero (fofNat_ne_zero (by omega)) hQ0
  have hkQ2_pos : fzero <ᶠ (fofNat k *ᶠ Poly.eval Q fzero) *ᶠ (fofNat k *ᶠ Poly.eval Q fzero) :=
    sq_pos_of_ne_zero hkQ_ne
  rw [hId] at hLHS_pos
  -- Multiply by inv ((k*Q(0))^2) > 0 to deduce 0 < -V.coeff 0
  have hpos := F.mul_pos _ _ (inv_pos hkQ2_pos) hLHS_pos
  rw [← F.mul_assoc, inv_mul_cancel (ne_of_gt hkQ2_pos), F.one_mul] at hpos
  exact neg_pos.mp hpos

/-- **Lemma L5.3c (Boundary condition `V(1) = 0 ↔ ∑_{j=0}^k v_j = 0`).** -/
theorem V_eval_one_iff (k : Nat) (V : Poly K) (hV : Poly.DegLe V k) :
    Poly.eval V fone = fzero ↔ sumRange (k + 1) (fun j => V.coeff (k - j)) = fzero := by
  rw [Poly.eval_eq_evalBound hV, Poly.evalBound]
  have hsum : sumRange (k + 1) (fun i => V.coeff i *ᶠ fpow fone i) =
              sumRange (k + 1) (fun j => V.coeff (k - j)) := by
    rw [← sumRange_rev (k + 1) (fun i => V.coeff i *ᶠ fpow fone i)]
    apply sumRange_congr; intro j hj
    have h1 : k + 1 - 1 - j = k - j := by omega
    rw [h1, fpow_one, mul_one]
  rw [hsum]

end Recurrence
end SmoothingCore
