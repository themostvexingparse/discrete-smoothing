import PaperB.Simple
import Mathlib.Algebra.DualNumber

/-!
# Paper A, Proposition 2.7, Step 3, from the Jacobian (the translation in `PaperB.Simple`)

The system of Paper A, Theorem 2.1, is the polynomial map `q ↦ (coefficients of S_Q, H_Q(1))` in the coefficients
`q` of `Q = t^m + q_{m-1} t^{m-1} + ⋯ + q_0`. Here `F_Q = D_Q² H_Q + R_Q` is the division by `D_Q²` (whose leading
coefficient `(k + 2e + hm)²` is a nonzero constant, `PaperB.coeff_Dpoly`, so that `H_Q` and `R_Q` are polynomial in
`q`), and `R_Q' = D_Q S_Q`. The derivative of a polynomial map `Φ` at `q` in the direction `δ` is the coefficient of
`ε` in `Φ(q + εδ)` over the dual numbers `K[ε]`, `ε² = 0`. So `δ` is in the kernel of the Jacobian at a solution exactly
when the division of `F` by `D²` at `Q̃ = Q + ε δQ` over `K[ε]` gives `S̃ = 0` and `H̃(1) = 0`.

`jacobian_injective`: let `Q` be a solution over an algebraically closed field of characteristic `0`, `δQ` of degree
`< m`, and let `H̃`, `R̃`, `S̃ ∈ K[ε][t]` satisfy `F_{Q̃} = D_{Q̃}² H̃ + R̃`, `R̃' = D_{Q̃} S̃`, `S̃ = 0`, and `H̃(1) = 0`
if `e = 0`. Then `δQ = 0`. The theorem holds for every such `H̃`, `R̃`, `S̃`; in particular for those of the division,
which also satisfy the degree bounds that make them unique. So the Jacobian is injective, hence invertible (it is
square: `m` unknowns and `m` equations).

The proof: write every polynomial over `K[ε]` as `a + ε b` with `a, b ∈ K[t]` (`lift a b`), expand to first order,
and apply `PaperB.simple` to the coefficient of `ε`.
-/

open Polynomial DualNumber TrivSqZeroExt

namespace PaperB

section Ring

variable {R : Type*} [CommRing R]

/-- `F_Q` over a commutative ring. -/
noncomputable def FpolyR (k h e : ℕ) (Q : R[X]) : R[X] := X ^ k * (X - 1) ^ (2 * e) * Q ^ h

/-- `D_Q` over a commutative ring. -/
noncomputable def DpolyR (k h e : ℕ) (Q : R[X]) : R[X] :=
  if e = 0 then C (k : R) * Q + C (h : R) * X * derivative Q
  else (C ((k + 2 : ℕ) : R) * X - C (k : R)) * Q + C (h : R) * X * (X - 1) * derivative Q

end Ring

variable {K : Type*} [Field K]

lemma FpolyR_eq (k h e : ℕ) (Q : K[X]) : FpolyR k h e Q = Fpoly k h e Q := rfl

lemma DpolyR_eq (k h e : ℕ) (Q : K[X]) : DpolyR k h e Q = Dpoly k h e Q := rfl

/-- `a + ε b`. -/
noncomputable def lift (a b : K[X]) : K[ε][X] := a.map (algebraMap K K[ε]) + C ε * b.map (algebraMap K K[ε])

lemma coeff_lift (a b : K[X]) (n : ℕ) :
    (lift a b).coeff n = inl (a.coeff n) + ε * inl (b.coeff n) := by
  rw [lift, coeff_add, coeff_map, coeff_C_mul, coeff_map, algebraMap_eq_inl]

lemma fst_coeff_lift (a b : K[X]) (n : ℕ) : ((lift a b).coeff n).fst = a.coeff n := by
  rw [coeff_lift, fst_add, fst_mul, fst_eps, fst_inl, fst_inl, zero_mul, add_zero]

lemma snd_coeff_lift (a b : K[X]) (n : ℕ) : ((lift a b).coeff n).snd = b.coeff n := by
  rw [coeff_lift, snd_add, DualNumber.snd_mul, snd_inl, snd_inl, fst_eps, snd_eps, fst_inl]
  ring

lemma lift_inj {a b c d : K[X]} (h : lift a b = lift c d) : a = c ∧ b = d := by
  refine ⟨?_, ?_⟩ <;> ext n
  · rw [← fst_coeff_lift a b, ← fst_coeff_lift c d, h]
  · rw [← snd_coeff_lift a b, ← snd_coeff_lift c d, h]

/-- The coefficient of `ε` of a polynomial over `K[ε]`. -/
noncomputable def sndPoly (P : K[ε][X]) : K[X] := ∑ n ∈ P.support, monomial n (P.coeff n).snd

lemma coeff_sndPoly (P : K[ε][X]) (n : ℕ) : (sndPoly P).coeff n = (P.coeff n).snd := by
  rw [sndPoly, finsetSum_coeff, Finset.sum_eq_single n]
  · simp [coeff_monomial]
  · intro b _ hb
    simp [coeff_monomial, Finsupp.single_apply, hb]
  · intro hn
    simp [coeff_monomial, notMem_support_iff.mp hn]

/-- Every polynomial over `K[ε]` is `a + ε b`. -/
lemma eq_lift (P : K[ε][X]) : P = lift (P.map (fstHom K K K : K[ε] →+* K)) (sndPoly P) := by
  refine Polynomial.ext fun n => ?_
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_coeff_lift, coeff_map]
    rfl
  · rw [snd_coeff_lift, coeff_sndPoly]

lemma lift_add (a b c d : K[X]) : lift a b + lift c d = lift (a + c) (b + d) := by
  simp only [lift, Polynomial.map_add]
  ring

lemma lift_sub (a b c d : K[X]) : lift a b - lift c d = lift (a - c) (b - d) := by
  simp only [lift, Polynomial.map_sub]
  ring

lemma lift_mul (a b c d : K[X]) : lift a b * lift c d = lift (a * c) (a * d + b * c) := by
  have he : (C ε : K[ε][X]) * C ε = 0 := by rw [← C_mul, eps_mul_eps, C_0]
  simp only [lift, Polynomial.map_add, Polynomial.map_mul]
  linear_combination (b.map (algebraMap K K[ε]) * d.map (algebraMap K K[ε])) * he

lemma lift_pow (a b : K[X]) (n : ℕ) : lift a b ^ n = lift (a ^ n) (C (n : K) * a ^ (n - 1) * b) := by
  induction n with
  | zero => simp [lift]
  | succ n ih =>
    rw [pow_succ, ih, lift_mul]
    have e2 : a ^ n * b + C (n : K) * a ^ (n - 1) * b * a = C ((n + 1 : ℕ) : K) * a ^ (n + 1 - 1) * b := by
      cases n with
      | zero => simp
      | succ j =>
        rw [show j + 1 + 1 - 1 = j + 1 from rfl, show j + 1 - 1 = j from rfl, pow_succ]
        push_cast
        simp only [map_add, map_one]
        ring
    rw [e2, pow_succ]

lemma lift_C (r : K) : (C (inl r) : K[ε][X]) = lift (C r) 0 := by
  simp [lift, algebraMap_eq_inl]

lemma lift_X : (X : K[ε][X]) = lift X 0 := by simp [lift]

lemma lift_one : (1 : K[ε][X]) = lift 1 0 := by simp [lift]

lemma lift_natCast (n : ℕ) : (C (n : K[ε]) : K[ε][X]) = lift (C (n : K)) 0 := by
  rw [← lift_C]
  congr 1

lemma derivative_lift (a b : K[X]) : derivative (lift a b) = lift (derivative a) (derivative b) := by
  simp only [lift, derivative_add, derivative_C_mul, derivative_map]

lemma FpolyR_lift (k h e : ℕ) (Q δQ : K[X]) :
    FpolyR k h e (lift Q δQ) =
      lift (Fpoly k h e Q) (X ^ k * (X - 1) ^ (2 * e) * (C (h : K) * Q ^ (h - 1) * δQ)) := by
  rw [FpolyR, lift_pow, lift_X, lift_one, lift_sub, lift_pow, lift_pow, lift_mul, lift_mul, Fpoly]
  congr 1
  simp

lemma DpolyR_lift (k h e : ℕ) (Q δQ : K[X]) :
    DpolyR k h e (lift Q δQ) = lift (Dpoly k h e Q) (Dpoly k h e δQ) := by
  unfold DpolyR Dpoly
  split_ifs <;>
  · simp only [lift_natCast, lift_X, lift_one, derivative_lift, lift_mul, lift_add, lift_sub]
    congr 1 <;> ring

lemma eval_one_lift (a b : K[X]) : (lift a b).eval 1 = inl (a.eval 1) + ε * inl (b.eval 1) := by
  rw [lift, eval_add, eval_mul, eval_C, eval_map, eval_map, eval₂_at_one, eval₂_at_one, algebraMap_eq_inl]

/-- **Paper A, Proposition 2.7, Step 3**: the Jacobian of the system is injective at every solution. -/
theorem jacobian_injective [CharZero K] [IsAlgClosed K] {k h e m : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (he : e ≤ 1)
    (hm : 1 ≤ m) {Q : K[X]} (hQ : IsSolution k h e m Q) {δQ : K[X]} (hδdeg : δQ.degree < m)
    {H R S : K[ε][X]}
    (hdiv : FpolyR k h e (lift Q δQ) = DpolyR k h e (lift Q δQ) ^ 2 * H + R)
    (hR : derivative R = DpolyR k h e (lift Q δQ) * S) (hS : S = 0) (h1 : e = 0 → H.eval 1 = 0) :
    δQ = 0 := by
  obtain ⟨hmon, hdeg, -⟩ := hQ
  set R₀ := R.map (fstHom K K K : K[ε] →+* K)
  set R₁ := sndPoly R
  have z : (0 : K[ε][X]) = lift 0 0 := by simp [lift]
  rw [hS, mul_zero, eq_lift R, derivative_lift] at hR
  obtain ⟨hr0, hr1⟩ := lift_inj (hR.trans z)
  have hRdec : R = lift (C (R₀.coeff 0)) (C (R₁.coeff 0)) := by
    rw [eq_lift R]
    exact congrArg₂ lift (eq_C_of_derivative_eq_zero hr0) (eq_C_of_derivative_eq_zero hr1)
  set L₀ := R₀.coeff 0
  set L₁ := R₁.coeff 0
  rw [hRdec, eq_lift H, FpolyR_lift, DpolyR_lift, lift_pow, lift_mul, lift_add] at hdiv
  obtain ⟨h0, hlin⟩ := lift_inj hdiv
  set H₀ := H.map (fstHom K K K : K[ε] →+* K)
  set H₁ := sndPoly H
  have hH1 : e = 0 → H₀.eval 1 = 0 ∧ H₁.eval 1 = 0 := by
    intro he0
    have := h1 he0
    rw [eq_lift H, eval_one_lift] at this
    have hf := congrArg TrivSqZeroExt.fst this
    have hs := congrArg TrivSqZeroExt.snd this
    rw [fst_add, fst_mul, fst_eps, fst_inl, fst_inl, zero_mul, add_zero, fst_zero] at hf
    rw [snd_add, DualNumber.snd_mul, snd_inl, snd_inl, fst_eps, snd_eps, fst_inl, snd_zero] at hs
    exact ⟨hf, by simpa using hs⟩
  have hsol : SolvesWith k h e Q H₀ L₀ := ⟨h0, fun he0 => (hH1 he0).1⟩
  refine (simple hk hh he hm hmon hdeg hsol hδdeg (δH := H₁) (δL := L₁) ?_ fun he0 => (hH1 he0).2).1
  rw [hlin]
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

end PaperB

#print axioms PaperB.jacobian_injective
