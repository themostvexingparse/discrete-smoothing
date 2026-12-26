import SmoothingCore.OrderedField

/-!
# Algebraic Core of the Zolotarev Elliptic Formulas

Lemmas LA.1, LA.2, and LB.1 over ANY linearly ordered field `K`,
with zero `sorry`, zero `axiom`, and standard Lean axioms only.

Proved here:
1. `zolotarev_double_zero_taylor` (LA.1 — Order 4, Class 1):
   From `Z² - 1 = G * V²`, `Z' = M (X - c) V`, and `Z(c) = 0`:
   `(X - c)² ∣ Z`, `G(c) < 0`, and the Taylor coefficient `z₂ = P(c)` satisfies
   `4 * (-G(c)) * z₂² = M²`.
2. `zolotarev_quadruple_zero_taylor` (LB.1 — Order 8, Class 2):
   From `Z² - 1 = G * V²`, `Z' = M (X - c) V`, and `1 + Z = (X - c)⁴ * P` (`P(c) ≠ 0`):
   `8 * (-G(c)) * P(c) = M²` (i.e. `z₄ = M² / (8 (-G(c)))`).
3. `zolotarev_distance_identities` & `zolotarev_modulus_recovery` (LA.2):
   With `γ = cn / dn²`, `ε = k k' sn² / dn²`, `cn² + sn² = 1`, `dn² + k² sn² = 1`, `k² + k'² = 1`:
   `(1 - γ)² + ε² = ((1 - cn)/dn)²`, `(1 + γ)² + ε² = ((1 + cn)/dn)²`,
   and `((R₊ + R₋)² - 4) / (4 R₊ R₋) = k²` — proving algebraic uniqueness of `k` from `(γ, ε)`.
-/

namespace SmoothingCore

open scoped SmoothingCore

section ZolotarevAlg

variable {K : Type} [F : OrderedField K]

private theorem lin_ne_zero (c : K) : Poly.sub (Poly.X : Poly K) (Poly.const c) ≠ Poly.zero := by
  intro h
  have h1 := congrArg (fun p => p.coeff 1) h
  change (Poly.X : Poly K).coeff 1 +ᶠ (-ᶠ(Poly.const c).coeff 1) = fzero at h1
  simp [Poly.X, Poly.const, neg_zero, add_zero] at h1
  exact F.zero_ne_one h1.symm

private theorem lin_pow_ne_zero (c : K) (m : Nat) :
    Poly.pow (Poly.sub (Poly.X : Poly K) (Poly.const c)) m ≠ Poly.zero := by
  induction m with
  | zero =>
    intro h
    have h0 := congrArg (fun p => p.coeff 0) h
    exact F.zero_ne_one h0.symm
  | succ k ih =>
    intro h
    rcases Poly.mul_eq_zero_p h with h1 | h2
    · exact ih h1
    · exact lin_ne_zero c h2

private theorem poly_mul_left_cancel {a b c : Poly K} (ha : a ≠ Poly.zero)
    (h : Poly.mul a b = Poly.mul a c) : b = c := by
  have hsub : Poly.mul a (Poly.sub b c) = Poly.zero := by
    rw [Poly.mul_sub_p, h, Poly.sub_self_p]
  rcases Poly.mul_eq_zero_p hsub with h0 | hbc
  · exact absurd h0 ha
  · ext i; exact sub_eq_zero.mp (congrArg (fun p => p.coeff i) hbc)

private theorem deriv_lin (c : K) :
    Poly.deriv (Poly.sub (Poly.X : Poly K) (Poly.const c)) = Poly.one := by
  rw [Poly.deriv_sub, Poly.deriv_X, Poly.deriv_const]
  ext i
  show (Poly.one : Poly K).coeff i +ᶠ (-ᶠfzero) = (Poly.one : Poly K).coeff i
  rw [neg_zero, add_zero]

private theorem two_eq : (fofNat 2 : K) = fone +ᶠ fone := by
  simp [fofNat, F.zero_add]

private theorem four_eq : (fofNat 4 : K) = fofNat 2 *ᶠ fofNat 2 := by
  rw [← fofNat_mul]

private theorem eight_eq : (fofNat 8 : K) = fofNat 2 *ᶠ fofNat 4 := by
  rw [← fofNat_mul]

private theorem sixteen_eq : (fofNat 16 : K) = fofNat 4 *ᶠ fofNat 4 := by
  rw [← fofNat_mul]

/-- **Lemma LA.1 (Double-zero Taylor coefficient for `k = 4`, Class 1).**
    From `Z² - 1 = G * V²`, `Z' = M (X - c) V`, and `Z(c) = 0`:
    1. `(X - c)² ∣ Z`, i.e., `∃ P, Z = (X - c)² * P`.
    2. `G(c) < 0` and `(-G(c)) * V(c)² = 1`.
    3. `2 * P(c) = M * V(c)` and `4 * (-G(c)) * P(c)² = M²`. -/
theorem zolotarev_double_zero_taylor (Z G V : Poly K) (c : K) (M : Nat)
    (hPell : Poly.sub (Poly.pow Z 2) Poly.one = Poly.mul G (Poly.pow V 2))
    (hDeriv : Poly.deriv Z = Poly.smul (fofNat M) (Poly.mul (Poly.sub Poly.X (Poly.const c)) V))
    (hZc : Poly.eval Z c = fzero) :
    ∃ P : Poly K,
      Z = Poly.mul (Poly.pow (Poly.sub Poly.X (Poly.const c)) 2) P ∧
      Poly.eval G c <ᶠ fzero ∧
      fofNat 2 *ᶠ Poly.eval P c = fofNat M *ᶠ Poly.eval V c ∧
      fofNat 4 *ᶠ (-ᶠPoly.eval G c) *ᶠ (Poly.eval P c *ᶠ Poly.eval P c) =
        fofNat M *ᶠ fofNat M := by
  -- Step 1: Z'(c) = 0, so (X - c)^2 divides Z
  have hZ'c : Poly.eval (Poly.deriv Z) c = fzero := by
    rw [hDeriv, Poly.eval_smul, Poly.eval_mul, Poly.eval_sub, Poly.eval_X, Poly.eval_const,
        sub_self, zero_mul, mul_zero]
  rcases Poly.double_root_divides hZc hZ'c with ⟨P, hZP⟩
  refine ⟨P, hZP, ?_, ?_, ?_⟩
  · -- Step 2: Evaluate Pell equation at c -> -1 = G(c) * V(c)^2, hence G(c) < 0
    have hPell_c := congrArg (fun p => Poly.eval p c) hPell
    rw [Poly.eval_sub, Poly.eval_pow, Poly.eval_one, Poly.eval_mul, Poly.eval_pow, hZc] at hPell_c
    simp only [fpow, F.one_mul, mul_zero, F.zero_add] at hPell_c
    have hGcVc : (-ᶠPoly.eval G c) *ᶠ (Poly.eval V c *ᶠ Poly.eval V c) = fone := by
      rw [neg_mul, ← hPell_c, neg_neg]
    have hVc_ne : Poly.eval V c ≠ fzero := by
      intro h0
      rw [h0, mul_zero, mul_zero] at hGcVc
      exact F.zero_ne_one hGcVc
    have hVsq_pos : fzero <ᶠ Poly.eval V c *ᶠ Poly.eval V c := sq_pos_of_ne_zero hVc_ne
    have hnegG_pos : fzero <ᶠ -ᶠPoly.eval G c := by
      have h1 := div_pos zero_lt_one hVsq_pos
      have heq : -ᶠPoly.eval G c = fone /ᶠ (Poly.eval V c *ᶠ Poly.eval V c) := by
        apply mul_right_cancel (ne_of_gt hVsq_pos)
        rw [div_mul_cancel (ne_of_gt hVsq_pos), hGcVc]
      rwa [heq]
    exact neg_pos.mp hnegG_pos
  · -- Step 3: Differentiate Z = (X - c)^2 * P and cancel (X - c)
    let L := Poly.sub (Poly.X : Poly K) (Poly.const c)
    have hd1 : Poly.deriv Z =
        Poly.mul L (Poly.add (Poly.smul (fofNat 2) P) (Poly.mul L (Poly.deriv P))) := by
      rw [hZP, Poly.deriv_mul, Poly.deriv_pow L 1, deriv_lin, Poly.mul_one_p]
      have hL1 : Poly.pow L 1 = L := by simp [Poly.pow, Poly.one_mul_p]
      have hL2 : Poly.pow L 2 = Poly.mul L L := by simp [Poly.pow, Poly.one_mul_p]
      rw [hL1, hL2, Poly.smul_mul_left, ← Poly.smul_mul_right, Poly.mul_assoc, ← Poly.mul_add]
    have hd2 : Poly.deriv Z = Poly.mul L (Poly.smul (fofNat M) V) := by
      rw [hDeriv, Poly.smul_mul_right]
    have hcancel := poly_mul_left_cancel (lin_ne_zero c) (hd1.symm.trans hd2)
    have hev := congrArg (fun p => Poly.eval p c) hcancel
    rw [Poly.eval_add, Poly.eval_smul, Poly.eval_mul, Poly.eval_smul] at hev
    have hLc : Poly.eval L c = fzero := by
      rw [Poly.eval_sub, Poly.eval_X, Poly.eval_const, sub_self]
    rw [hLc, zero_mul, add_zero] at hev
    exact hev
  · -- Step 4: Combine (-G(c)) * V(c)^2 = 1 and 2 * P(c) = M * V(c)
    let L := Poly.sub (Poly.X : Poly K) (Poly.const c)
    have hPell_c := congrArg (fun p => Poly.eval p c) hPell
    rw [Poly.eval_sub, Poly.eval_pow, Poly.eval_one, Poly.eval_mul, Poly.eval_pow, hZc] at hPell_c
    simp only [fpow, F.one_mul, mul_zero, F.zero_add] at hPell_c
    have hGcVc : (-ᶠPoly.eval G c) *ᶠ (Poly.eval V c *ᶠ Poly.eval V c) = fone := by
      rw [neg_mul, ← hPell_c, neg_neg]
    have h2P : fofNat 2 *ᶠ Poly.eval P c = fofNat M *ᶠ Poly.eval V c := by
      have hd1 : Poly.deriv Z =
          Poly.mul L (Poly.add (Poly.smul (fofNat 2) P) (Poly.mul L (Poly.deriv P))) := by
        rw [hZP, Poly.deriv_mul, Poly.deriv_pow L 1, deriv_lin, Poly.mul_one_p]
        have hL1 : Poly.pow L 1 = L := by simp [Poly.pow, Poly.one_mul_p]
        have hL2 : Poly.pow L 2 = Poly.mul L L := by simp [Poly.pow, Poly.one_mul_p]
        rw [hL1, hL2, Poly.smul_mul_left, ← Poly.smul_mul_right, Poly.mul_assoc, ← Poly.mul_add]
      have hd2 : Poly.deriv Z = Poly.mul L (Poly.smul (fofNat M) V) := by
        rw [hDeriv, Poly.smul_mul_right]
      have hcancel := poly_mul_left_cancel (lin_ne_zero c) (hd1.symm.trans hd2)
      have hev := congrArg (fun p => Poly.eval p c) hcancel
      rw [Poly.eval_add, Poly.eval_smul, Poly.eval_mul, Poly.eval_smul] at hev
      have hLc : Poly.eval L c = fzero := by
        rw [Poly.eval_sub, Poly.eval_X, Poly.eval_const, sub_self]
      rw [hLc, zero_mul, add_zero] at hev
      exact hev
    -- Compute: 4 * (-G(c)) * P(c)^2 = (-G(c)) * (2*P(c))^2 = (-G(c)) * (M*V(c))^2 = M^2 * ((-G(c)) * V(c)^2) = M^2
    calc fofNat 4 *ᶠ (-ᶠPoly.eval G c) *ᶠ (Poly.eval P c *ᶠ Poly.eval P c)
        = (-ᶠPoly.eval G c) *ᶠ ((fofNat 2 *ᶠ Poly.eval P c) *ᶠ (fofNat 2 *ᶠ Poly.eval P c)) := by
            rw [four_eq]
            rw [F.mul_comm (fofNat 2 *ᶠ fofNat 2) (-ᶠPoly.eval G c), F.mul_assoc (-ᶠPoly.eval G c)]
            congr 1
            rw [F.mul_assoc (fofNat 2), ← F.mul_assoc (fofNat 2) (Poly.eval P c),
                F.mul_comm (fofNat 2) (Poly.eval P c), F.mul_assoc (Poly.eval P c),
                ← F.mul_assoc (fofNat 2) (Poly.eval P c),
                F.mul_comm (Poly.eval P c) (fofNat 2)]
      _ = (-ᶠPoly.eval G c) *ᶠ ((fofNat M *ᶠ Poly.eval V c) *ᶠ (fofNat M *ᶠ Poly.eval V c)) := by
            rw [h2P]
      _ = (fofNat M *ᶠ fofNat M) *ᶠ ((-ᶠPoly.eval G c) *ᶠ (Poly.eval V c *ᶠ Poly.eval V c)) := by
            have hsq : (fofNat M *ᶠ Poly.eval V c) *ᶠ (fofNat M *ᶠ Poly.eval V c) =
                (fofNat M *ᶠ fofNat M) *ᶠ (Poly.eval V c *ᶠ Poly.eval V c) := by
              rw [F.mul_assoc (fofNat M), ← F.mul_assoc (Poly.eval V c) (fofNat M),
                  F.mul_comm (Poly.eval V c) (fofNat M), F.mul_assoc (fofNat M),
                  ← F.mul_assoc (fofNat M) (fofNat M)]
            rw [hsq, ← F.mul_assoc, F.mul_comm (-ᶠPoly.eval G c) (fofNat M *ᶠ fofNat M), F.mul_assoc]
      _ = fofNat M *ᶠ fofNat M := by rw [hGcVc, mul_one]

/-- **Lemma LB.1 (Quadruple-zero Taylor coefficient for `k = 8`, Class 2).**
    From `Z² - 1 = G * V²`, `Z' = M (X - c) V`, `M ≥ 1`, and `1 + Z = (X - c)⁴ * P`
    with `P(c) ≠ 0`:
    `8 * (-G(c)) * P(c) = M²` (hence `z₄ = P(c) = M² / (8 (-G(c)))`). -/
theorem zolotarev_quadruple_zero_taylor (Z G V P : Poly K) (c : K) (M : Nat) (hM : 1 ≤ M)
    (hPell : Poly.sub (Poly.pow Z 2) Poly.one = Poly.mul G (Poly.pow V 2))
    (hDeriv : Poly.deriv Z = Poly.smul (fofNat M) (Poly.mul (Poly.sub Poly.X (Poly.const c)) V))
    (hZ4 : Poly.add Poly.one Z = Poly.mul (Poly.pow (Poly.sub Poly.X (Poly.const c)) 4) P)
    (hPc : Poly.eval P c ≠ fzero) :
    fofNat 8 *ᶠ (-ᶠPoly.eval G c) *ᶠ Poly.eval P c = fofNat M *ᶠ fofNat M := by
  let L := Poly.sub (Poly.X : Poly K) (Poly.const c)
  have hM_ne : (fofNat M : K) ≠ fzero := fofNat_ne_zero (by omega)
  -- Step 1: Differentiate 1 + Z = L^4 * P -> Z' = L^3 * (4*P + L*P')
  have hd1 : Poly.deriv Z =
      Poly.mul L (Poly.mul (Poly.pow L 2) (Poly.add (Poly.smul (fofNat 4) P) (Poly.mul L (Poly.deriv P)))) := by
    have hdz : Poly.deriv Z = Poly.deriv (Poly.add Poly.one Z) := by
      rw [Poly.deriv_add, Poly.deriv_one, Poly.zero_add]
    rw [hdz, hZ4, Poly.deriv_mul, Poly.deriv_pow L 3, deriv_lin, Poly.mul_one_p]
    have hL3 : Poly.pow L 3 = Poly.mul L (Poly.pow L 2) := by
      rw [Poly.pow, Poly.mul_comm]
    have hL4 : Poly.pow L 4 = Poly.mul L (Poly.mul (Poly.pow L 2) L) := by
      rw [Poly.pow, hL3, Poly.mul_assoc]
    rw [hL3, hL4, Poly.smul_mul_left, Poly.mul_assoc L (Poly.pow L 2) P,
        ← Poly.smul_mul_right (fofNat 4) L (Poly.mul (Poly.pow L 2) P),
        ← Poly.smul_mul_right (fofNat 4) (Poly.pow L 2) P,
        Poly.mul_assoc L (Poly.mul (Poly.pow L 2) L) (Poly.deriv P),
        Poly.mul_assoc (Poly.pow L 2) L (Poly.deriv P),
        ← Poly.mul_add, ← Poly.mul_add]
  have hd2 : Poly.deriv Z = Poly.mul L (Poly.smul (fofNat M) V) := by
    rw [hDeriv, Poly.smul_mul_right]
  -- Cancel L to get M*V = L^2 * Q where Q = 4*P + L*P'
  let Q := Poly.add (Poly.smul (fofNat 4) P) (Poly.mul L (Poly.deriv P))
  have hMV : Poly.smul (fofNat M) V = Poly.mul (Poly.pow L 2) Q :=
    (poly_mul_left_cancel (lin_ne_zero c) (hd1.symm.trans hd2)).symm
  -- Step 2: Multiply Pell equation by M^2: M^2 * (Z^2 - 1) = G * (M * V)^2
  -- First note Z^2 - 1 = (1 + Z) * (Z - 1) = L^4 * P * (L^4 * P - 2)
  have hZsub : Poly.sub Z Poly.one = Poly.sub (Poly.mul (Poly.pow L 4) P) (Poly.const (fofNat 2)) := by
    have hZ : Z = Poly.sub (Poly.mul (Poly.pow L 4) P) Poly.one := by
      ext i
      have h := congrArg (fun p => p.coeff i) hZ4
      show Z.coeff i = (Poly.mul (Poly.pow L 4) P).coeff i -ᶠ (Poly.one : Poly K).coeff i
      rw [← h]; show Z.coeff i = ((Poly.one : Poly K).coeff i +ᶠ Z.coeff i) -ᶠ (Poly.one : Poly K).coeff i
      rw [F.add_comm ((Poly.one : Poly K).coeff i), add_sub_cancel]
    rw [hZ]
    ext i
    show ((Poly.mul (Poly.pow L 4) P).coeff i +ᶠ (-ᶠ(Poly.one : Poly K).coeff i)) +ᶠ (-ᶠ(Poly.one : Poly K).coeff i) =
         (Poly.mul (Poly.pow L 4) P).coeff i +ᶠ (-ᶠ(Poly.const (fofNat 2)).coeff i)
    rw [F.add_assoc, ← neg_add]
    congr 2
    cases i with
    | zero =>
      show fone +ᶠ fone = fofNat 2
      exact two_eq.symm
    | succ m =>
      show fzero +ᶠ fzero = fzero
      rw [add_zero]
  have hZ2 : Poly.sub (Poly.pow Z 2) Poly.one = Poly.mul (Poly.add Poly.one Z) (Poly.sub Z Poly.one) := by
    have hp2 : Poly.pow Z 2 = Poly.mul Z Z := by simp [Poly.pow, Poly.one_mul_p]
    rw [hp2, Poly.add_mul, Poly.mul_sub_p, Poly.mul_sub_p, Poly.one_mul_p, Poly.one_mul_p, Poly.mul_one_p]
    ext i
    change (Poly.mul Z Z).coeff i +ᶠ (-ᶠ(Poly.one : Poly K).coeff i) =
         (Z.coeff i +ᶠ (-ᶠ(Poly.one : Poly K).coeff i)) +ᶠ
         ((Poly.mul Z Z).coeff i +ᶠ (-ᶠZ.coeff i))
    rw [F.add_assoc (Z.coeff i), F.add_comm (-ᶠ(Poly.one : Poly K).coeff i),
        F.add_assoc ((Poly.mul Z Z).coeff i) (-ᶠZ.coeff i),
        F.add_comm ((Poly.mul Z Z).coeff i) ((-ᶠZ.coeff i) +ᶠ (-ᶠ(Poly.one : Poly K).coeff i)),
        ← F.add_assoc (Z.coeff i), ← F.add_assoc (Z.coeff i), add_right_neg, F.zero_add,
        F.add_comm (-ᶠ(Poly.one : Poly K).coeff i)]
  -- Now M^2 * (L^4 * P * (L^4 * P - 2)) = G * (L^2 * Q)^2 = L^4 * (G * Q^2)
  have hPellM : Poly.mul (Poly.pow L 4)
      (Poly.smul (fofNat M *ᶠ fofNat M) (Poly.mul P (Poly.sub (Poly.mul (Poly.pow L 4) P) (Poly.const (fofNat 2))))) =
      Poly.mul (Poly.pow L 4) (Poly.mul G (Poly.pow Q 2)) := by
    have hL4 : Poly.pow (Poly.pow L 2) 2 = Poly.pow L 4 := by
      simp only [Poly.pow, Poly.one_mul_p, Poly.mul_assoc]
    have hRHS : Poly.smul (fofNat M *ᶠ fofNat M) (Poly.mul G (Poly.pow V 2)) =
        Poly.mul (Poly.pow L 4) (Poly.mul G (Poly.pow Q 2)) := by
      have hsq : Poly.smul (fofNat M *ᶠ fofNat M) (Poly.pow V 2) = Poly.pow (Poly.smul (fofNat M) V) 2 := by
        simp only [Poly.pow, Poly.one_mul_p, Poly.smul_mul_left, Poly.smul_mul_right]
        ext i; exact F.mul_assoc _ _ _
      rw [← Poly.smul_mul_right, hsq, hMV]
      have hpq : Poly.pow (Poly.mul (Poly.pow L 2) Q) 2 =
          Poly.mul (Poly.pow L 4) (Poly.pow Q 2) := by
        simp only [Poly.pow, Poly.one_mul_p]
        rw [Poly.mul_assoc (Poly.mul L L), ← Poly.mul_assoc Q (Poly.mul L L) Q,
            Poly.mul_comm Q (Poly.mul L L), Poly.mul_assoc (Poly.mul L L) Q Q,
            ← Poly.mul_assoc (Poly.mul L L) (Poly.mul L L)]
        simp only [Poly.mul_assoc]
      rw [hpq, ← Poly.mul_assoc, Poly.mul_comm G (Poly.pow L 4), Poly.mul_assoc]
    rw [← hRHS, ← hPell, hZ2, hZ4, hZsub, Poly.mul_assoc, Poly.smul_mul_right]
  -- Cancel L^4 ≠ 0
  have hcan := poly_mul_left_cancel (lin_pow_ne_zero c 4) hPellM
  -- Evaluate at c!
  have hev := congrArg (fun p => Poly.eval p c) hcan
  have hLc : Poly.eval L c = fzero := by
    rw [Poly.eval_sub, Poly.eval_X, Poly.eval_const, sub_self]
  have hL4c : Poly.eval (Poly.pow L 4) c = fzero := by
    rw [Poly.eval_pow, hLc, fpow_zero_succ]
  have hQc : Poly.eval Q c = fofNat 4 *ᶠ Poly.eval P c := by
    show Poly.eval (Poly.add (Poly.smul (fofNat 4) P) (Poly.mul L (Poly.deriv P))) c = _
    rw [Poly.eval_add, Poly.eval_smul, Poly.eval_mul, hLc, zero_mul, add_zero]
  rw [Poly.eval_smul, Poly.eval_mul, Poly.eval_sub, Poly.eval_mul, hL4c, zero_mul,
      Poly.eval_const, F.zero_add, Poly.eval_mul, Poly.eval_pow, hQc] at hev
  simp only [fpow, F.one_mul] at hev
  -- hev : M^2 * (P(c) * (-2)) = G(c) * ((4*P(c)) * (4*P(c)))
  -- Negate both sides: 2 * M^2 * P(c) = 16 * (-G(c)) * P(c)^2
  have hneg : (fofNat M *ᶠ fofNat M) *ᶠ (fofNat 2 *ᶠ Poly.eval P c) =
      (fofNat 8 *ᶠ (-ᶠPoly.eval G c) *ᶠ Poly.eval P c) *ᶠ (fofNat 2 *ᶠ Poly.eval P c) := by
    have hL : (fofNat M *ᶠ fofNat M) *ᶠ (fofNat 2 *ᶠ Poly.eval P c) =
        -ᶠ((fofNat M *ᶠ fofNat M) *ᶠ (Poly.eval P c *ᶠ (-ᶠfofNat 2))) := by
      rw [mul_neg, mul_neg, neg_neg, F.mul_comm (Poly.eval P c) (fofNat 2)]
    rw [hL, hev]
    calc -ᶠ(Poly.eval G c *ᶠ ((fofNat 4 *ᶠ Poly.eval P c) *ᶠ (fofNat 4 *ᶠ Poly.eval P c)))
        = (-ᶠPoly.eval G c) *ᶠ (fofNat 16 *ᶠ (Poly.eval P c *ᶠ Poly.eval P c)) := by
            rw [← neg_mul, sixteen_eq]
            congr 1
            rw [F.mul_assoc (fofNat 4), ← F.mul_assoc (Poly.eval P c) (fofNat 4),
                F.mul_comm (Poly.eval P c) (fofNat 4), F.mul_assoc (fofNat 4),
                ← F.mul_assoc (fofNat 4) (fofNat 4)]
      _ = (fofNat 8 *ᶠ (-ᶠPoly.eval G c) *ᶠ Poly.eval P c) *ᶠ (fofNat 2 *ᶠ Poly.eval P c) := by
            have h16 : (fofNat 16 : K) = fofNat 8 *ᶠ fofNat 2 := by rw [← fofNat_mul]
            rw [h16]
            -- Rearrange products by associativity & commutativity
            rw [F.mul_assoc (fofNat 8 *ᶠ (-ᶠPoly.eval G c)) (Poly.eval P c),
                ← F.mul_assoc (Poly.eval P c) (fofNat 2) (Poly.eval P c),
                F.mul_comm (Poly.eval P c) (fofNat 2),
                F.mul_assoc (fofNat 2) (Poly.eval P c) (Poly.eval P c),
                F.mul_assoc (fofNat 8) (-ᶠPoly.eval G c),
                F.mul_comm (-ᶠPoly.eval G c) (fofNat 2 *ᶠ (Poly.eval P c *ᶠ Poly.eval P c)),
                ← F.mul_assoc (fofNat 8),
                F.mul_comm (-ᶠPoly.eval G c) ((fofNat 8 *ᶠ fofNat 2) *ᶠ (Poly.eval P c *ᶠ Poly.eval P c)),
                F.mul_assoc (fofNat 8) (fofNat 2) (Poly.eval P c *ᶠ Poly.eval P c)]
  have h2Pc_ne : fofNat 2 *ᶠ Poly.eval P c ≠ fzero :=
    mul_ne_zero (fofNat_ne_zero (by omega)) hPc
  exact (mul_right_cancel h2Pc_ne hneg).symm

/-- **Lemma LA.2a (Distance identities for Zolotarev branch points).**
    With `γ = cn / dn²`, `ε = k k' sn² / dn²`, `cn² + sn² = 1`, `dn² + k² sn² = 1`, `k² + k'² = 1`:
    `(1 - γ)² + ε² = ((1 - cn)/dn)²` and `(1 + γ)² + ε² = ((1 + cn)/dn)²`. -/
theorem zolotarev_distance_identities (k kp sn cn dn : K)
    (hdn : dn ≠ fzero)
    (h1 : cn *ᶠ cn +ᶠ sn *ᶠ sn = fone)
    (h2 : dn *ᶠ dn +ᶠ (k *ᶠ k) *ᶠ (sn *ᶠ sn) = fone)
    (h3 : k *ᶠ k +ᶠ kp *ᶠ kp = fone) :
    let γ := cn /ᶠ (dn *ᶠ dn)
    let ε := (k *ᶠ kp *ᶠ (sn *ᶠ sn)) /ᶠ (dn *ᶠ dn)
    ((fone -ᶠ γ) *ᶠ (fone -ᶠ γ) +ᶠ ε *ᶠ ε = ((fone -ᶠ cn) /ᶠ dn) *ᶠ ((fone -ᶠ cn) /ᶠ dn)) ∧
    ((fone +ᶠ γ) *ᶠ (fone +ᶠ γ) +ᶠ ε *ᶠ ε = ((fone +ᶠ cn) /ᶠ dn) *ᶠ ((fone +ᶠ cn) /ᶠ dn)) := by
  intro γ ε
  -- Key algebraic identity after clearing dn^4:
  -- (dn^2 ± cn)^2 + k^2 * kp^2 * sn^4 = dn^2 * (1 ± cn)^2
  -- Proof of common piece: dn^4 + cn^2 + k^2*kp^2*sn^4 = dn^2 * (1 + cn^2)
  have hd2_ne : dn *ᶠ dn ≠ fzero := mul_ne_zero hdn hdn
  have hd4_ne : (dn *ᶠ dn) *ᶠ (dn *ᶠ dn) ≠ fzero := mul_ne_zero hd2_ne hd2_ne
  -- From h2: k^2 * sn^2 = 1 - dn^2
  have hk2s2 : (k *ᶠ k) *ᶠ (sn *ᶠ sn) = fone -ᶠ dn *ᶠ dn := by
    apply add_left_cancel (c := dn *ᶠ dn)
    rw [F.add_comm (dn *ᶠ dn) (fone -ᶠ dn *ᶠ dn), sub_add_cancel]; exact h2
  -- From h1 & h2 & h3: kp^2 * sn^2 = dn^2 - cn^2
  have hkp2s2 : (kp *ᶠ kp) *ᶠ (sn *ᶠ sn) = dn *ᶠ dn -ᶠ cn *ᶠ cn := by
    apply add_left_cancel (c := (k *ᶠ k) *ᶠ (sn *ᶠ sn))
    rw [← add_mul, h3, F.one_mul]
    apply add_left_cancel (c := cn *ᶠ cn)
    rw [h1, ← F.add_assoc, F.add_comm (cn *ᶠ cn) ((k *ᶠ k) *ᶠ (sn *ᶠ sn)),
        F.add_assoc ((k *ᶠ k) *ᶠ (sn *ᶠ sn)), F.add_comm (cn *ᶠ cn) (dn *ᶠ dn -ᶠ cn *ᶠ cn),
        sub_add_cancel, F.add_comm ((k *ᶠ k) *ᶠ (sn *ᶠ sn)), h2]
  -- Therefore k^2 * kp^2 * sn^4 = (1 - dn^2) * (dn^2 - cn^2)
  have heps_num : (k *ᶠ kp *ᶠ (sn *ᶠ sn)) *ᶠ (k *ᶠ kp *ᶠ (sn *ᶠ sn)) =
      (fone -ᶠ dn *ᶠ dn) *ᶠ (dn *ᶠ dn -ᶠ cn *ᶠ cn) := by
    rw [← hk2s2, ← hkp2s2]
    -- Reassociate (k*kp*sn^2)*(k*kp*sn^2) = (k^2*sn^2)*(kp^2*sn^2)
    have hr : (k *ᶠ kp) *ᶠ (k *ᶠ kp) = (k *ᶠ k) *ᶠ (kp *ᶠ kp) := by
      rw [F.mul_assoc k, ← F.mul_assoc kp k, F.mul_comm kp k, F.mul_assoc k, ← F.mul_assoc k k]
    calc (k *ᶠ kp *ᶠ (sn *ᶠ sn)) *ᶠ (k *ᶠ kp *ᶠ (sn *ᶠ sn))
        = ((k *ᶠ kp) *ᶠ (k *ᶠ kp)) *ᶠ ((sn *ᶠ sn) *ᶠ (sn *ᶠ sn)) := by
            rw [F.mul_assoc (k *ᶠ kp), ← F.mul_assoc (sn *ᶠ sn) (k *ᶠ kp),
                F.mul_comm (sn *ᶠ sn) (k *ᶠ kp), F.mul_assoc (k *ᶠ kp),
                ← F.mul_assoc (k *ᶠ kp) (k *ᶠ kp)]
      _ = ((k *ᶠ k) *ᶠ (kp *ᶠ kp)) *ᶠ ((sn *ᶠ sn) *ᶠ (sn *ᶠ sn)) := by rw [hr]
      _ = ((k *ᶠ k) *ᶠ (sn *ᶠ sn)) *ᶠ ((kp *ᶠ kp) *ᶠ (sn *ᶠ sn)) := by
            rw [F.mul_assoc (k *ᶠ k), ← F.mul_assoc (kp *ᶠ kp) (sn *ᶠ sn),
                F.mul_comm (kp *ᶠ kp) (sn *ᶠ sn), F.mul_assoc (sn *ᶠ sn),
                ← F.mul_assoc (k *ᶠ k) (sn *ᶠ sn), F.mul_comm (sn *ᶠ sn) (kp *ᶠ kp)]
  -- Core identity: (dn^2)^2 + cn^2 + (1 - dn^2)*(dn^2 - cn^2) = dn^2 * (1 + cn^2)
  have hcore : (dn *ᶠ dn) *ᶠ (dn *ᶠ dn) +ᶠ cn *ᶠ cn +ᶠ (fone -ᶠ dn *ᶠ dn) *ᶠ (dn *ᶠ dn -ᶠ cn *ᶠ cn) =
      (dn *ᶠ dn) *ᶠ (fone +ᶠ cn *ᶠ cn) := by
    let D := dn *ᶠ dn
    let C := cn *ᶠ cn
    show D *ᶠ D +ᶠ C +ᶠ (fone -ᶠ D) *ᶠ (D -ᶠ C) = D *ᶠ (fone +ᶠ C)
    rw [sub_mul, F.one_mul, mul_sub, F.mul_add, mul_one, neg_sub]
    calc D *ᶠ D +ᶠ C +ᶠ (D -ᶠ C +ᶠ (D *ᶠ C -ᶠ D *ᶠ D))
        = (D *ᶠ D +ᶠ (-ᶠ(D *ᶠ D))) +ᶠ ((C +ᶠ (-ᶠC)) +ᶠ (D +ᶠ D *ᶠ C)) := by
            rw [F.add_comm (D *ᶠ C) (-ᶠ(D *ᶠ D)), ← F.add_assoc (D -ᶠ C),
                F.add_comm (D -ᶠ C) (-ᶠ(D *ᶠ D)), ← F.add_assoc (D *ᶠ D +ᶠ C),
                ← F.add_assoc (D *ᶠ D +ᶠ C), F.add_assoc (D *ᶠ D) C (-ᶠ(D *ᶠ D)),
                F.add_comm C (-ᶠ(D *ᶠ D)), ← F.add_assoc (D *ᶠ D),
                F.add_assoc (D *ᶠ D +ᶠ (-ᶠ(D *ᶠ D))) C,
                F.add_assoc (D *ᶠ D +ᶠ (-ᶠ(D *ᶠ D)))]
            congr 1
            rw [F.add_comm D (-ᶠC), ← F.add_assoc C (-ᶠC) D, F.add_assoc (C +ᶠ (-ᶠC)) D (D *ᶠ C)]
      _ = D +ᶠ D *ᶠ C := by rw [add_right_neg, add_right_neg, F.zero_add, F.zero_add]
  -- Helper to clear denominator dn^4 for both signs s ∈ {-1, +1}
  have hsign : ∀ s : K, s *ᶠ s = fone →
      (fone +ᶠ s *ᶠ γ) *ᶠ (fone +ᶠ s *ᶠ γ) +ᶠ ε *ᶠ ε =
      ((fone +ᶠ s *ᶠ cn) /ᶠ dn) *ᶠ ((fone +ᶠ s *ᶠ cn) /ᶠ dn) := by
    intro s hs2
    apply mul_right_cancel hd4_ne
    have hL1 : (fone +ᶠ s *ᶠ γ) *ᶠ (dn *ᶠ dn) = dn *ᶠ dn +ᶠ s *ᶠ cn := by
      rw [add_mul, F.one_mul, F.mul_assoc s, div_mul_cancel hd2_ne]
    have hL2 : ε *ᶠ (dn *ᶠ dn) = k *ᶠ kp *ᶠ (sn *ᶠ sn) := div_mul_cancel hd2_ne
    have hR1 : ((fone +ᶠ s *ᶠ cn) /ᶠ dn) *ᶠ (dn *ᶠ dn) = (fone +ᶠ s *ᶠ cn) *ᶠ dn := by
      rw [← F.mul_assoc, div_mul_cancel hdn]
    have hsq_mul : ∀ a b : K, (a *ᶠ a) *ᶠ (b *ᶠ b) = (a *ᶠ b) *ᶠ (a *ᶠ b) := fun a b => by
      rw [F.mul_assoc a, ← F.mul_assoc a b b, F.mul_comm a b, F.mul_assoc b, ← F.mul_assoc a b,
          F.mul_comm b a]
    rw [add_mul, hsq_mul, hsq_mul, hsq_mul, hL1, hL2, hR1, heps_num]
    let D := dn *ᶠ dn
    have h1_exp : (D +ᶠ s *ᶠ cn) *ᶠ (D +ᶠ s *ᶠ cn) =
        D *ᶠ D +ᶠ cn *ᶠ cn +ᶠ fofNat 2 *ᶠ (D *ᶠ (s *ᶠ cn)) := by
      rw [add_mul, F.mul_add, F.mul_add]
      have hsc2 : (s *ᶠ cn) *ᶠ (s *ᶠ cn) = cn *ᶠ cn := by
        rw [← hsq_mul, hs2, F.one_mul]
      rw [hsc2, F.mul_comm (s *ᶠ cn) D, two_eq, add_mul, F.one_mul]
      rw [F.add_assoc (D *ᶠ D), F.add_comm (D *ᶠ (s *ᶠ cn)) (D *ᶠ (s *ᶠ cn) +ᶠ cn *ᶠ cn),
          F.add_assoc (D *ᶠ (s *ᶠ cn)) (cn *ᶠ cn), F.add_comm (cn *ᶠ cn) (D *ᶠ (s *ᶠ cn)),
          ← F.add_assoc (D *ᶠ (s *ᶠ cn)) (D *ᶠ (s *ᶠ cn)),
          F.add_comm (D *ᶠ (s *ᶠ cn) +ᶠ D *ᶠ (s *ᶠ cn)) (cn *ᶠ cn),
          ← F.add_assoc (D *ᶠ D) (cn *ᶠ cn)]
    have h2_exp : ((fone +ᶠ s *ᶠ cn) *ᶠ dn) *ᶠ ((fone +ᶠ s *ᶠ cn) *ᶠ dn) =
        D *ᶠ (fone +ᶠ cn *ᶠ cn) +ᶠ fofNat 2 *ᶠ (D *ᶠ (s *ᶠ cn)) := by
      rw [← hsq_mul]
      have hsq : (fone +ᶠ s *ᶠ cn) *ᶠ (fone +ᶠ s *ᶠ cn) =
          (fone +ᶠ cn *ᶠ cn) +ᶠ fofNat 2 *ᶠ (s *ᶠ cn) := by
        rw [add_mul, F.mul_add, F.mul_add, F.one_mul, mul_one]
        have hsc2 : (s *ᶠ cn) *ᶠ (s *ᶠ cn) = cn *ᶠ cn := by
          rw [← hsq_mul, hs2, F.one_mul]
        rw [hsc2, two_eq, add_mul, F.one_mul]
        rw [F.add_assoc fone, ← F.add_assoc (s *ᶠ cn) (s *ᶠ cn),
            F.add_comm (s *ᶠ cn +ᶠ s *ᶠ cn) (cn *ᶠ cn), ← F.add_assoc fone]
      rw [hsq, F.mul_comm _ D, F.mul_add]
      congr 1
      rw [← F.mul_assoc, F.mul_comm D (fofNat 2), F.mul_assoc]
    rw [h1_exp, h2_exp]
    rw [F.add_assoc (D *ᶠ D +ᶠ cn *ᶠ cn), F.add_comm (fofNat 2 *ᶠ (D *ᶠ (s *ᶠ cn))),
        ← F.add_assoc (D *ᶠ D +ᶠ cn *ᶠ cn), hcore]
  constructor
  · have hneg := hsign (-ᶠfone) (by rw [neg_mul_neg, mul_one])
    simpa [neg_mul, F.one_mul] using hneg
  · have hpos := hsign fone (mul_one fone)
    simpa [F.one_mul] using hpos

/-- **Lemma LA.2b (Algebraic recovery of the elliptic modulus `k²` from `(R₊, R₋)`).**
    If `R₊ = (1 - cn)/dn` and `R₋ = (1 + cn)/dn` with `cn² + sn² = 1`, `dn² + k² sn² = 1`,
    `dn ≠ 0`, `sn ≠ 0`, then `((R₊ + R₋)² - 4) / (4 R₊ R₋) = k²`. -/
theorem zolotarev_modulus_recovery (k sn cn dn : K)
    (hdn : dn ≠ fzero) (hsn : sn ≠ fzero)
    (h1 : cn *ᶠ cn +ᶠ sn *ᶠ sn = fone)
    (h2 : dn *ᶠ dn +ᶠ (k *ᶠ k) *ᶠ (sn *ᶠ sn) = fone) :
    let Rp := (fone -ᶠ cn) /ᶠ dn
    let Rm := (fone +ᶠ cn) /ᶠ dn
    ((Rp +ᶠ Rm) *ᶠ (Rp +ᶠ Rm) -ᶠ fofNat 4) /ᶠ (fofNat 4 *ᶠ (Rp *ᶠ Rm)) = k *ᶠ k := by
  intro Rp Rm
  have hsum : Rp +ᶠ Rm = fofNat 2 /ᶠ dn := by
    show (fone -ᶠ cn) *ᶠ finv dn +ᶠ (fone +ᶠ cn) *ᶠ finv dn = fofNat 2 *ᶠ finv dn
    rw [← add_mul, F.add_assoc fone (-ᶠcn), ← F.add_assoc (-ᶠcn) fone, F.add_comm (-ᶠcn) fone,
        F.add_assoc fone (-ᶠcn) cn, F.add_left_neg, add_zero, two_eq]
  have hprod : Rp *ᶠ Rm = (sn *ᶠ sn) /ᶠ (dn *ᶠ dn) := by
    rw [div_mul_div]
    congr 1
    -- (1 - cn)*(1 + cn) = 1 - cn^2 = sn^2
    rw [sub_mul, F.one_mul, F.mul_add, mul_one,
        neg_add, F.add_assoc fone cn, ← F.add_assoc cn (-ᶠcn), add_right_neg, F.zero_add]
    apply add_left_cancel (c := cn *ᶠ cn)
    rw [h1, F.add_comm (cn *ᶠ cn), sub_add_cancel]
  have hden_ne : fofNat 4 *ᶠ (Rp *ᶠ Rm) ≠ fzero := by
    rw [hprod]
    exact mul_ne_zero (fofNat_ne_zero (by omega))
      (mul_ne_zero (mul_ne_zero hsn hsn) (inv_ne_zero (mul_ne_zero hdn hdn)))
  apply mul_right_cancel hden_ne
  rw [div_mul_cancel hden_ne, hsum, hprod]
  -- Goal: (2/dn)^2 - 4 = k^2 * (4 * (sn^2 / dn^2))
  apply mul_right_cancel (mul_ne_zero hdn hdn)
  have hL1 : ((fofNat 2 /ᶠ dn) *ᶠ (fofNat 2 /ᶠ dn)) *ᶠ (dn *ᶠ dn) = fofNat 4 := by
    rw [div_mul_div, div_mul_cancel (mul_ne_zero hdn hdn), four_eq]
  rw [sub_mul, hL1]
  have hR1 : (k *ᶠ k *ᶠ (fofNat 4 *ᶠ ((sn *ᶠ sn) /ᶠ (dn *ᶠ dn)))) *ᶠ (dn *ᶠ dn) =
      fofNat 4 *ᶠ ((k *ᶠ k) *ᶠ (sn *ᶠ sn)) := by
    rw [F.mul_assoc (k *ᶠ k), F.mul_assoc (fofNat 4), div_mul_cancel (mul_ne_zero hdn hdn),
        ← F.mul_assoc, F.mul_comm (k *ᶠ k) (fofNat 4), F.mul_assoc]
  rw [hR1]
  have hk2s2 : (k *ᶠ k) *ᶠ (sn *ᶠ sn) = fone -ᶠ dn *ᶠ dn := by
    apply add_left_cancel (c := dn *ᶠ dn)
    rw [F.add_comm (dn *ᶠ dn) (fone -ᶠ dn *ᶠ dn), sub_add_cancel]; exact h2
  rw [hk2s2, mul_sub, mul_one]

end ZolotarevAlg
end SmoothingCore
