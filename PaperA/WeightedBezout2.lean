import PaperA.WeightedBezout
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# The number of solutions of a weighted system, second part
-/

open MvPolynomial Finset

namespace DiscreteSmoothing.Count

variable {K : Type*} [Field K] {m : ℕ}

/-- First-order Taylor formula. -/
lemma taylor {B : Type*} [CommRing B] [Algebra K B] (I : Ideal B) (p : Fin m → K) {v : Fin m → B} (hv : ∀ l, v l ∈ I)
    (u : MvPolynomial (Fin m) K) : aeval (fun l => algebraMap K B (p l) + v l) u - algebraMap K B (eval p u) -
      ∑ l, algebraMap K B (eval p (pderiv l u)) * v l ∈ I ^ 2 := by
  induction u using MvPolynomial.induction_on with
  | C c => simp
  | add u u' h h' =>
    have e : aeval (fun l => algebraMap K B (p l) + v l) (u + u') - algebraMap K B (eval p (u + u')) -
        ∑ l, algebraMap K B (eval p (pderiv l (u + u'))) * v l =
        (aeval (fun l => algebraMap K B (p l) + v l) u - algebraMap K B (eval p u) - ∑ l, algebraMap K B (eval p (pderiv l u)) * v l) +
        (aeval (fun l => algebraMap K B (p l) + v l) u' - algebraMap K B (eval p u') - ∑ l, algebraMap K B (eval p (pderiv l u')) * v l) := by
      simp only [map_add, add_mul, sum_add_distrib]; ring
    rw [e]; exact add_mem h h'
  | mul_X u j h =>
    set F := aeval (fun l => algebraMap K B (p l) + v l) u
    set c := algebraMap K B (eval p u) with hc
    set s := ∑ l, algebraMap K B (eval p (pderiv l u)) * v l with hs
    have hsI : s ∈ I := I.sum_mem fun l _ => I.mul_mem_left _ (hv l)
    have e1 : ∑ l, algebraMap K B (eval p (pderiv l (u * X j))) * v l = algebraMap K B (p j) * s + c * v j := by
      have e2 : ∀ l, algebraMap K B (eval p (pderiv l (u * X j))) * v l =
          algebraMap K B (p j) * (algebraMap K B (eval p (pderiv l u)) * v l) + if l = j then c * v l else 0 := fun l => by
        rw [Derivation.leibniz, pderiv_X]
        by_cases hl : l = j
        · subst hl; simp [hc]; ring
        · rw [ite_eq_right hl]; simp [Pi.single_apply, Ne.symm hl]; ring
      rw [sum_congr rfl fun l _ => e2 l, sum_add_distrib, ← mul_sum, sum_ite_eq' univ j, ite_eq_left (mem_univ j)]
    rw [e1, map_mul, map_mul, aeval_X, eval_X, map_mul]
    have e3 : F * (algebraMap K B (p j) + v j) - c * algebraMap K B (p j) - (algebraMap K B (p j) * s + c * v j) =
        algebraMap K B (p j) * (F - c - s) + ((F - c - s) + s) * v j := by ring
    change F * (algebraMap K B (p j) + v j) - c * algebraMap K B (p j) - (algebraMap K B (p j) * s + c * v j) ∈ I ^ 2
    rw [e3]
    refine add_mem ((I ^ 2).mul_mem_left _ h) ?_
    rw [pow_two] at h ⊢
    exact Ideal.mul_mem_mul (add_mem (Ideal.mul_le_left h) hsI) (hv j)

/-- The maximal ideal of a point. -/
noncomputable def mx (p : Fin m → K) : Ideal (MvPolynomial (Fin m) K) := RingHom.ker (eval p)

lemma mem_mx {p : Fin m → K} {u : MvPolynomial (Fin m) K} : u ∈ mx p ↔ eval p u = 0 := RingHom.mem_ker

/-- The Jacobian matrix. -/
noncomputable def jac (f : Fin m → MvPolynomial (Fin m) K) (p : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i l => eval p (pderiv l (f i))

lemma near {f : Fin m → MvPolynomial (Fin m) K} {p : Fin m → K} (hp : ∀ i, eval p (f i) = 0) (hJ : IsUnit (jac f p))
    {u : MvPolynomial (Fin m) K} (hu : eval p u = 0) : ∃ c : Fin m → K, u - ∑ k, C (c k) * f k ∈ mx p ^ 2 := by
  obtain ⟨B, hB⟩ := hJ.exists_left_inv
  let v : Fin m → MvPolynomial (Fin m) K := fun l => X l - C (p l)
  have hv : ∀ l, v l ∈ mx p := fun l => mem_mx.mpr (by simp [v])
  have hid : ∀ w : MvPolynomial (Fin m) K, aeval (fun l => algebraMap K (MvPolynomial (Fin m) K) (p l) + v l) w = w := fun w => by
    have : (fun l => algebraMap K (MvPolynomial (Fin m) K) (p l) + v l) = X := funext fun l => by simp [v, algebraMap_eq]
    rw [this, aeval_X_left_apply]
  have ht : ∀ w : MvPolynomial (Fin m) K, eval p w = 0 → w - ∑ l, C (eval p (pderiv l w)) * v l ∈ mx p ^ 2 := fun w hw => by
    have h := taylor (mx p) p hv w
    rw [hid, hw, map_zero, sub_zero] at h; exact h
  refine ⟨fun k => ∑ l, eval p (pderiv l u) * B l k, ?_⟩
  have e : u - ∑ k, C (∑ l, eval p (pderiv l u) * B l k) * f k = (u - ∑ l, C (eval p (pderiv l u)) * v l) -
      ∑ k, C (∑ l, eval p (pderiv l u) * B l k) * (f k - ∑ l, C (eval p (pderiv l (f k))) * v l) := by
    have e1 : ∑ k, C (∑ l, eval p (pderiv l u) * B l k) * ∑ l, C (eval p (pderiv l (f k))) * v l = ∑ l, C (eval p (pderiv l u)) * v l := by
      have e2 : ∀ k, C (∑ l, eval p (pderiv l u) * B l k) * ∑ l', C (eval p (pderiv l' (f k))) * v l' =
          ∑ l', C ((∑ l, eval p (pderiv l u) * B l k) * eval p (pderiv l' (f k))) * v l' := fun k => by
        rw [mul_sum]; exact sum_congr rfl fun l' _ => by rw [C_mul]; ring
      rw [sum_congr rfl fun k _ => e2 k, sum_comm]
      refine sum_congr rfl fun l' _ => ?_
      rw [← sum_mul, ← map_sum]
      congr 2
      have e3 : ∀ l, ∑ k, B l k * eval p (pderiv l' (f k)) = if l = l' then 1 else 0 := fun l => by
        have := congrFun (congrFun hB l) l'
        rwa [Matrix.mul_apply, Matrix.one_apply] at this
      calc ∑ k, (∑ l, eval p (pderiv l u) * B l k) * eval p (pderiv l' (f k)) =
            ∑ l, eval p (pderiv l u) * ∑ k, B l k * eval p (pderiv l' (f k)) := by
              simp only [sum_mul, mul_sum]; rw [sum_comm]
              exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
        _ = _ := by simp only [e3, mul_ite, mul_one, mul_zero]; rw [sum_ite_eq' univ l', ite_eq_left (mem_univ _)]
    simp only [mul_sub, sum_sub_distrib]
    rw [e1]; ring
  rw [e]
  exact sub_mem (ht u hu) (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (ht _ (hp k)))

/-- Interpolation at finitely many points. -/
lemma interp {s : ℕ} {p : Fin s → Fin m → K} (hp : Function.Injective p) :
    ∃ b : Fin s → MvPolynomial (Fin m) K, ∀ i j, eval (p i) (b j) = if i = j then 1 else 0 := by
  classical
  have h : ∀ i j, i ≠ j → ∃ q : MvPolynomial (Fin m) K, eval (p j) q = 1 ∧ eval (p i) q = 0 := fun i j hij => by
    obtain ⟨l, hl⟩ : ∃ l, p i l ≠ p j l := by
      by_contra hcon; push Not at hcon; exact hij (hp (funext hcon))
    refine ⟨C ((p j l - p i l)⁻¹) * (X l - C (p i l)), ?_, by simp⟩
    simp only [map_mul, map_sub, eval_C, eval_X]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hl))
  choose q hq1 hq0 using h
  refine ⟨fun j => ∏ i, if hij : i ≠ j then q i j hij else 1, fun i j => ?_⟩
  rw [map_prod]
  split_ifs with hij
  · subst hij
    refine prod_eq_one fun i' _ => ?_
    split_ifs with h
    · exact hq1 i' i h
    · exact map_one _
  · exact prod_eq_zero (mem_univ i) (by rw [dite_eq_left hij]; exact hq0 i j hij)

section
variable {f : Fin m → MvPolynomial (Fin m) K} {s : ℕ} {p : Fin s → Fin m → K}

/-- The ideal of the system contains everything that vanishes at the solutions. -/
lemma reduced [IsAlgClosed K] (hinj : Function.Injective p) (hp : ∀ j i, eval (p j) (f i) = 0) (hall : ∀ x, (∀ i, eval x (f i) = 0) → ∃ j, x = p j)
    (hJ : ∀ j, IsUnit (jac f (p j))) {u : MvPolynomial (Fin m) K} (hu : ∀ j, eval (p j) u = 0) : u ∈ Ideal.span (Set.range f) := by
  classical
  set I := Ideal.span (Set.range f) with hI
  let J : Ideal (MvPolynomial (Fin m) K) := ⨅ j ∈ (univ : Finset (Fin s)), mx (p j)
  have hJm : ∀ {w}, w ∈ J ↔ ∀ j, eval (p j) w = 0 := fun {w} => by
    simp only [J, Submodule.mem_iInf, mem_univ, forall_true_left]; exact forall_congr' fun j => mem_mx
  obtain ⟨b, hb⟩ := interp hinj
  have hcop : ∀ i j, i ≠ j → IsCoprime (mx (p i)) (mx (p j)) := fun i j hij => by
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨1 - b i, mem_mx.mpr (by rw [map_sub, map_one, hb, ite_eq_left rfl, sub_self]), b i, mem_mx.mpr (by rw [hb, ite_eq_right (Ne.symm hij)]), by ring⟩
  have h2 : (⨅ j ∈ (univ : Finset (Fin s)), mx (p j) ^ 2) ≤ J ^ 2 := by
    rw [← Ideal.prod_eq_iInf_of_pairwise_isCoprime fun i _ j _ hij => (hcop i j hij).pow, prod_pow]
    refine Ideal.pow_right_mono ?_ 2
    exact (Ideal.prod_eq_iInf_of_pairwise_isCoprime fun i _ j _ hij => hcop i j hij).le
  have hstep : J ≤ I ⊔ J ^ 2 := fun w hw => by
    choose c hc using fun j => near (hp j) (hJ j) (hJm.mp hw j)
    let h : Fin m → MvPolynomial (Fin m) K := fun k => ∑ j, C (c j k) * b j
    have h3 : w - ∑ k, h k * f k ∈ J ^ 2 := by
      refine h2 ?_
      simp only [Submodule.mem_iInf, mem_univ, forall_true_left]
      intro i
      have e : w - ∑ k, h k * f k = (w - ∑ k, C (c i k) * f k) - ∑ k, (h k - C (c i k)) * f k := by
        simp only [sub_mul, sum_sub_distrib]; ring
      rw [e]
      refine sub_mem (hc i) (Ideal.sum_mem _ fun k _ => ?_)
      rw [pow_two]
      refine Ideal.mul_mem_mul (mem_mx.mpr ?_) (mem_mx.mpr (hp i k))
      simp only [h, map_sub, map_sum, map_mul, eval_C, hb, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq univ i, ite_eq_left (mem_univ i), sub_self]
    have e : w = ∑ k, h k * f k + (w - ∑ k, h k * f k) := by ring
    rw [e]
    exact Submodule.add_mem_sup (Ideal.sum_mem _ fun k _ => I.mul_mem_left _ (Ideal.subset_span ⟨k, rfl⟩)) h3
  have hpow : ∀ n : ℕ, J ≤ I ⊔ J ^ (n + 1) := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]; exact le_sup_right
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      calc J ^ (n + 1) = J ^ n * J := pow_succ _ _
        _ ≤ J ^ n * (I ⊔ J ^ 2) := Ideal.mul_mono_right hstep
        _ = J ^ n * I ⊔ J ^ n * J ^ 2 := Ideal.mul_sup _ _ _
        _ ≤ I ⊔ J ^ (n + 1 + 1) := sup_le_sup Ideal.mul_le_right (by rw [← pow_add])
  have hrad : J ≤ I.radical := fun w hw => by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I]
    refine mem_vanishingIdeal_iff.mpr fun x hx => ?_
    obtain ⟨j, rfl⟩ := hall x fun i => by
      have := mem_zeroLocus_iff.mp hx (f i) (Ideal.subset_span ⟨i, rfl⟩)
      simpa [aeval_eq_eval] using this
    have := hJm.mp hw j
    simpa [aeval_eq_eval] using this
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian J)
  have h4 : J ≤ I := (hpow n).trans (sup_le le_rfl ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn))
  exact h4 (hJm.mpr hu)

/-- An endomorphism that is the identity to first order. -/
lemma theta {θ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K} (hθ : ∀ i, θ (X i) - X i ∈ idealOfVars (Fin m) K ^ 2) :
    ∀ ν (t : MvPolynomial (Fin m) K), t ∈ idealOfVars (Fin m) K ^ ν → θ t - t ∈ idealOfVars (Fin m) K ^ (ν + 1) := by
  set 𝔪 := idealOfVars (Fin m) K with h𝔪
  have hX : ∀ i, (X i : MvPolynomial (Fin m) K) ∈ 𝔪 := fun i => Ideal.subset_span ⟨i, rfl⟩
  have h0 : ∀ t, θ t - t ∈ 𝔪 := fun t => by
    induction t using MvPolynomial.induction_on with
    | C c => rw [← algebraMap_eq, AlgHom.commutes, sub_self]; exact 𝔪.zero_mem
    | add t t' h h' => rw [map_add, add_sub_add_comm]; exact add_mem h h'
    | mul_X t j h =>
      have e : θ (t * X j) - t * X j = θ t * (θ (X j) - X j) + (θ t - t) * X j := by rw [map_mul]; ring
      rw [e]
      exact add_mem (𝔪.mul_mem_left _ (Ideal.pow_le_self two_ne_zero (hθ j))) (𝔪.mul_mem_right _ h)
  have h1 : ∀ t ∈ 𝔪, θ t - t ∈ 𝔪 ^ 2 := fun t ht => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
    rw [← hc, map_sum, ← sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    have e : θ (c i * X i) - c i * X i = θ (c i) * (θ (X i) - X i) + (θ (c i) - c i) * X i := by rw [map_mul]; ring
    rw [e]
    refine add_mem (Ideal.mul_mem_left _ _ (hθ i)) ?_
    rw [pow_two]; exact Ideal.mul_mem_mul (h0 _) (hX i)
  intro ν
  induction ν with
  | zero => intro t _; rw [zero_add, pow_one]; exact h0 t
  | succ ν ih =>
    intro t ht
    rw [pow_succ] at ht
    refine Submodule.mul_induction_on ht (fun u hu v hv => ?_) fun u v hu hv => ?_
    · have hθv : θ v ∈ 𝔪 := by
        have := add_mem (h0 v) hv; rwa [sub_add_cancel] at this
      have e : θ (u * v) - u * v = (θ u - u) * θ v + u * (θ v - v) := by rw [map_mul]; ring
      rw [e]
      refine add_mem ?_ ?_
      · rw [pow_succ 𝔪 (ν + 1)]; exact Ideal.mul_mem_mul (ih u hu) hθv
      · have : 𝔪 ^ (ν + 1 + 1) = 𝔪 ^ ν * 𝔪 ^ 2 := by rw [← pow_add]
        rw [this]; exact Ideal.mul_mem_mul hu (h1 v hv)
    · rw [map_add, add_sub_add_comm]; exact add_mem hu hv

lemma eq_zero_of_pow {t : MvPolynomial (Fin m) K} (h : ∀ ν, t ∈ idealOfVars (Fin m) K ^ ν) : t = 0 := by
  by_contra h0
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.mp h0
  have := (mem_pow_idealOfVars_iff _ _).mp (h (β.degree + 1)) β (mem_support_iff.mpr hβ)
  omega

/-- The inverse of the linear part at a solution. -/
lemma local_inverse {p : Fin m → K} (hp : ∀ i, eval p (f i) = 0) (hJ : IsUnit (jac f p)) :
    ∃ ψ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K, (∀ u, ψ u - C (eval p u) ∈ idealOfVars (Fin m) K) ∧
      ∀ k, ψ (f k) - X k ∈ idealOfVars (Fin m) K ^ 2 := by
  classical
  obtain ⟨B, hB⟩ := hJ.exists_right_inv
  let v : Fin m → MvPolynomial (Fin m) K := fun l => ∑ k, C (B l k) * X k
  have hv : ∀ l, v l ∈ idealOfVars (Fin m) K := fun l =>
    Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  refine ⟨aeval fun l => algebraMap K _ (p l) + v l, fun u => ?_, fun k => ?_⟩
  · have h2 := Ideal.pow_le_self two_ne_zero (taylor (idealOfVars (Fin m) K) p hv u)
    have h3 := add_mem h2 (Ideal.sum_mem (idealOfVars (Fin m) K) fun l (_ : l ∈ univ) =>
      Ideal.mul_mem_left _ (algebraMap K _ (eval p (pderiv l u))) (hv l))
    rw [sub_add_cancel] at h3; exact h3
  · have h2 := taylor (idealOfVars (Fin m) K) p hv (f k)
    rw [hp, map_zero, sub_zero] at h2
    have e : ∑ l, algebraMap K (MvPolynomial (Fin m) K) (eval p (pderiv l (f k))) * v l = X k := by
      have e1 : ∀ l, algebraMap K (MvPolynomial (Fin m) K) (eval p (pderiv l (f k))) * v l =
          ∑ k', C (eval p (pderiv l (f k)) * B l k') * X k' := fun l => by
        simp only [v, mul_sum, algebraMap_eq]; exact sum_congr rfl fun k' _ => by rw [C_mul]; ring
      rw [sum_congr rfl fun l _ => e1 l, sum_comm]
      have e2 : ∀ k', ∑ l, C (eval p (pderiv l (f k)) * B l k') * X k' = if k = k' then (X k' : MvPolynomial (Fin m) K) else 0 := fun k' => by
        rw [← sum_mul, ← map_sum]
        have := congrFun (congrFun hB k) k'
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        change ∑ l, eval p (pderiv l (f k)) * B l k' = _ at this
        rw [this]; split_ifs <;> simp
      rw [sum_congr rfl fun k' _ => e2 k', sum_ite_eq univ k, ite_eq_left (mem_univ k)]
    rw [e] at h2; exact h2

lemma independent_step {i : Fin s} {ψ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K}
    (hψ : ∀ u, ψ u - C (eval (p i) u) ∈ idealOfVars (Fin m) K) (hθ' : ∀ k, ψ (f k) - X k ∈ idealOfVars (Fin m) K ^ 2)
    {b : Fin s → MvPolynomial (Fin m) K} (hb : ∀ j, eval (p i) (b j) = if i = j then 1 else 0) {t : Fin s → MvPolynomial (Fin m) K}
    (h : ∑ j, aeval f (t j) * b j = 0) {ν : ℕ} (ih : ∀ j, t j ∈ idealOfVars (Fin m) K ^ ν) : t i ∈ idealOfVars (Fin m) K ^ (ν + 1) := by
  classical
  let θ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K := ψ.comp (aeval f)
  have hθe : ∀ u, θ u = ψ (aeval f u) := fun u => rfl
  have hθ : ∀ k, θ (X k) - X k ∈ idealOfVars (Fin m) K ^ 2 := fun k => by rw [hθe, aeval_X]; exact hθ' k
  have hth : ∀ j, θ (t j) ∈ idealOfVars (Fin m) K ^ ν := fun j => by
    have := add_mem (Ideal.pow_le_pow_right (Nat.le_succ ν) (theta hθ ν (t j) (ih j))) (ih j)
    rwa [sub_add_cancel] at this
  have h5 : ∑ j, θ (t j) * ψ (b j) = 0 := by
    have := congrArg ψ h
    rw [map_sum, map_zero] at this
    rw [← this]; exact sum_congr rfl fun j _ => by rw [map_mul, hθe]
  have h6 : θ (t i) = -∑ j, θ (t j) * (ψ (b j) - C (eval (p i) (b j))) := by
    have e : ∑ j, θ (t j) * (ψ (b j) - C (eval (p i) (b j))) = ∑ j, θ (t j) * ψ (b j) - θ (t i) := by
      simp only [mul_sub, sum_sub_distrib]
      congr 1
      rw [sum_eq_single i (fun j _ hj => by rw [hb, ite_eq_right (Ne.symm hj), map_zero, mul_zero]) (fun h => absurd (mem_univ i) h), hb,
        ite_eq_left rfl, map_one, mul_one]
    rw [e, h5]; ring
  have h7 : θ (t i) ∈ idealOfVars (Fin m) K ^ (ν + 1) := by
    rw [h6, pow_succ]
    exact neg_mem (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (hth j) (hψ _))
  have h8 := sub_mem h7 (theta hθ ν (t i) (ih i))
  rwa [sub_sub_cancel] at h8

/-- The functions `b_j` with `b_j(p_i) = δ_ij` are independent over the polynomials in the `f_i`. -/
lemma independent (hp : ∀ j i, eval (p j) (f i) = 0) (hJ : ∀ j, IsUnit (jac f (p j))) {b : Fin s → MvPolynomial (Fin m) K}
    (hb : ∀ i j, eval (p i) (b j) = if i = j then 1 else 0) {t : Fin s → MvPolynomial (Fin m) K} (h : ∑ j, aeval f (t j) * b j = 0) :
    ∀ j, t j = 0 := by
  suffices h1 : ∀ ν j, t j ∈ idealOfVars (Fin m) K ^ ν from fun j => eq_zero_of_pow fun ν => h1 ν j
  intro ν
  induction ν with
  | zero => intro j; rw [pow_zero, Ideal.one_eq_top]; trivial
  | succ ν ih =>
    intro i
    obtain ⟨ψ, h1, h2⟩ := local_inverse (hp i) (hJ i)
    exact independent_step h1 h2 (hb i) h ih

end

end DiscreteSmoothing.Count

#print axioms DiscreteSmoothing.Count.reduced
#print axioms DiscreteSmoothing.Count.independent
