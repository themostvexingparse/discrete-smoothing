import Mathlib

/-!
# Paper B, Lemma 2.5(3): the average of `J(n)^θ`

`J n = ∏_{p ∣ n} p^{v_p(n) - 1} = n / rad(n)` (`J_mul_rad`), and `J₂ n = ∏_{p ∣ n, p odd} p^{v_p(n) - 1}` is `n / ρ(n)` for
`ρ(n)` = the odd radical times the power of `2` in `n`. `J₂ ≤ J` (`J₂_le_J`), so the bounds for `J` hold for `J₂`.

* `sum_J_rpow_le`: for `0 < θ < 1` there is `C` with `∑_{n ≤ T} J(n)^θ ≤ C T` for all `T`.
* `card_J_ge_le`: with the same `C`, `#{n ≤ T : J(n) ≥ X} ≤ C T / X^θ` for `X > 0`.

Proof (as in the paper, with the convolution replaced by the powerful part): `J(n) = J(v)` for the powerful part `v` of
`n`, so `∑_{n ≤ T} J(n)^θ ≤ T ∑_{d ≤ T} G(d)` with `G(d) = J(d)^θ/d` on powerful `d` and `0` otherwise. `G` is
multiplicative; by the Euler product over smooth numbers (Mathlib), `∑_{d ≤ T} G(d) ≤ ∏_{p ≤ T} (1 + p^{θ-2}(1 + K))`
with `K = 1/(1 - 2^{θ-1})`, and this is at most `exp((1 + K) ∑_n n^{θ-2})`.
-/

open Finset

namespace PaperB.Density

/-- `J(n) = n / rad(n)`. -/
def J (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)

/-- `n / ρ(n)`, `ρ(n)` the odd radical times the `2`-part of `n`. -/
def J₂ (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors with p ≠ 2, p ^ (n.factorization p - 1)

lemma factorization_pos {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.dvd_of_mem_primeFactors hp)

lemma J_mul_rad {n : ℕ} (hn : n ≠ 0) : J n * ∏ p ∈ n.primeFactors, p = n := by
  rw [J, ← prod_mul_distrib]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  rw [← pow_succ, Nat.sub_add_cancel (factorization_pos hp)]

lemma J₂_le_J (n : ℕ) : J₂ n ≤ J n := by
  refine prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ => ?_
  exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos

lemma J_pos (n : ℕ) : 0 < J n :=
  prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- Powerful numbers. -/
def Pw (d : ℕ) : Prop := d ≠ 0 ∧ ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p

/-- The powerful part `∏_{v_p(n) ≥ 2} p^{v_p(n)}`. -/
noncomputable def pwPart (n : ℕ) : ℕ := (n.factorization.filter fun p => 2 ≤ n.factorization p).prod (· ^ ·)

lemma factorization_pwPart (n : ℕ) :
    (pwPart n).factorization = n.factorization.filter fun p => 2 ≤ n.factorization p := by
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  rw [Finsupp.support_filter, mem_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

lemma pwPart_ne_zero (n : ℕ) : pwPart n ≠ 0 := by
  rw [pwPart, Finsupp.prod]
  refine prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ ?_
  rw [Finsupp.support_filter, mem_filter, Nat.support_factorization] at hp
  exact (Nat.prime_of_mem_primeFactors hp.1).ne_zero

lemma primeFactors_pwPart (n : ℕ) :
    (pwPart n).primeFactors = n.primeFactors.filter fun p => 2 ≤ n.factorization p := by
  rw [← Nat.support_factorization, factorization_pwPart, Finsupp.support_filter, Nat.support_factorization]

lemma pwPart_dvd {n : ℕ} (hn : n ≠ 0) : pwPart n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (pwPart_ne_zero n) hn, factorization_pwPart, Finsupp.le_def]
  intro p
  rw [Finsupp.filter_apply]
  split_ifs <;> simp

lemma pw_pwPart (n : ℕ) : Pw (pwPart n) := by
  refine ⟨pwPart_ne_zero n, fun p hp => ?_⟩
  rw [primeFactors_pwPart, mem_filter] at hp
  rw [factorization_pwPart, Finsupp.filter_apply, if_pos hp.2]
  exact hp.2

lemma J_pwPart (n : ℕ) : J (pwPart n) = J n := by
  rw [J, J, primeFactors_pwPart, factorization_pwPart]
  symm
  rw [← prod_filter_of_ne (p := fun p => 2 ≤ n.factorization p)]
  · refine prod_congr rfl fun p hp => ?_
    rw [mem_filter] at hp
    rw [Finsupp.filter_apply, if_pos hp.2]
  · intro p _ h1
    by_contra h2
    apply h1
    have : n.factorization p - 1 = 0 := by omega
    rw [this, pow_zero]

lemma factorization_eq_zero_of_not_mem {n p : ℕ} (hp : p ∉ n.primeFactors) : n.factorization p = 0 := by
  rw [← Nat.support_factorization] at hp
  exact Finsupp.notMem_support_iff.mp hp

lemma J_mul {m n : ℕ} (hmn : Nat.Coprime m n) (hm : m ≠ 0) (hn : n ≠ 0) : J (m * n) = J m * J n := by
  have hd := hmn.disjoint_primeFactors
  rw [J, Nat.primeFactors_mul hm hn, prod_union hd, Nat.factorization_mul_of_coprime hmn, J, J]
  congr 1 <;> refine prod_congr rfl fun p hp => ?_ <;> rw [Finsupp.add_apply]
  · rw [factorization_eq_zero_of_not_mem (Finset.disjoint_left.mp hd hp), add_zero]
  · rw [factorization_eq_zero_of_not_mem (Finset.disjoint_right.mp hd hp), zero_add]

lemma pw_mul {m n : ℕ} (hmn : Nat.Coprime m n) (hm : m ≠ 0) (hn : n ≠ 0) : Pw (m * n) ↔ Pw m ∧ Pw n := by
  have hd := hmn.disjoint_primeFactors
  simp only [Pw, Nat.primeFactors_mul hm hn, mem_union, Nat.factorization_mul_of_coprime hmn, Finsupp.add_apply,
    ne_eq, mul_eq_zero, hm, hn, or_self, not_false_eq_true, true_and]
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · have := h p (Or.inl hp)
      rwa [factorization_eq_zero_of_not_mem (Finset.disjoint_left.mp hd hp), add_zero] at this
    · have := h p (Or.inr hp)
      rwa [factorization_eq_zero_of_not_mem (Finset.disjoint_right.mp hd hp), zero_add] at this
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · rw [factorization_eq_zero_of_not_mem (Finset.disjoint_left.mp hd hp), add_zero]
      exact h1 p hp
    · rw [factorization_eq_zero_of_not_mem (Finset.disjoint_right.mp hd hp), zero_add]
      exact h2 p hp

open Classical in
/-- `G(d) = J(d)^θ / d` on powerful `d`, and `0` otherwise. -/
noncomputable def G (θ : ℝ) (d : ℕ) : ℝ := if Pw d then (J d : ℝ) ^ θ / d else 0

lemma G_nonneg (θ : ℝ) (d : ℕ) : 0 ≤ G θ d := by
  unfold G
  split_ifs
  · positivity
  · exact le_rfl

lemma G_one (θ : ℝ) : G θ 1 = 1 := by
  have h : Pw 1 := ⟨one_ne_zero, by simp⟩
  simp [G, h, J]

lemma G_zero (θ : ℝ) : G θ 0 = 0 := by
  simp [G, Pw]

lemma G_mul (θ : ℝ) {m n : ℕ} (hmn : Nat.Coprime m n) : G θ (m * n) = G θ m * G θ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at hmn
    subst hmn
    simp [G_zero, G_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at hmn
    subst hmn
    simp [G_zero, G_one]
  unfold G
  rw [J_mul hmn hm.ne' hn.ne']
  by_cases h1 : Pw m <;> by_cases h2 : Pw n
  · rw [if_pos ((pw_mul hmn hm.ne' hn.ne').mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity)]
    field_simp
  all_goals
    rw [if_neg (fun h => by have := (pw_mul hmn hm.ne' hn.ne').mp h; tauto)]
    simp [h1, h2]

/-- The local factor: `G(p^j)` for a prime `p`. -/
noncomputable def loc (θ : ℝ) (p : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j = 1 then 0 else (p : ℝ) ^ (θ - 2) * ((p : ℝ) ^ (θ - 1)) ^ (j - 2)

lemma G_prime_pow (θ : ℝ) {p : ℕ} (hp : p.Prime) (j : ℕ) : G θ (p ^ j) = loc θ p j := by
  have hx : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold loc
  split_ifs with h0 h1
  · rw [h0, pow_zero, G_one]
  · rw [h1, pow_one]
    have : ¬ Pw p := fun h => by
      have := h.2 p (by rw [hp.primeFactors]; exact mem_singleton_self p)
      rw [hp.factorization_self] at this
      omega
    simp [G, this]
  · have hpf : (p ^ j).primeFactors = {p} := Nat.primeFactors_prime_pow h0 hp
    have hfac : (p ^ j).factorization p = j := by rw [hp.factorization_pow, Finsupp.single_eq_same]
    have hpw : Pw (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero, fun q hq => by
      rw [hpf, mem_singleton] at hq
      rw [hq, hfac]
      omega⟩
    have hJ : J (p ^ j) = p ^ (j - 1) := by rw [J, hpf, prod_singleton, hfac]
    rw [G, if_pos hpw, hJ]
    push_cast
    rw [← Real.rpow_natCast_mul hx.le, ← Real.rpow_natCast, ← Real.rpow_sub hx, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_add hx]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

lemma hasSum_loc {θ : ℝ} (hθ : θ < 1) {p : ℕ} (hp : p.Prime) :
    HasSum (loc θ p) (1 + (p : ℝ) ^ (θ - 2) * (1 - (p : ℝ) ^ (θ - 1))⁻¹) := by
  have hx : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr0 : 0 ≤ (p : ℝ) ^ (θ - 1) := by positivity
  have hr1 : (p : ℝ) ^ (θ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((p : ℝ) ^ (θ - 2))
  refine (hasSum_nat_add_iff' 2).mp ?_
  convert h using 1
  · funext n
    simp [loc]
  · simp [loc, Finset.sum_range_succ]

lemma tsum_G_prime_pow_le {θ : ℝ} (hθ : θ < 1) {p : ℕ} (hp : p.Prime) :
    ∑' n : ℕ, G θ (p ^ n) ≤ 1 + (1 - (2 : ℝ) ^ (θ - 1))⁻¹ * (p : ℝ) ^ (θ - 2) := by
  have hx : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [tsum_congr (G_prime_pow θ hp), (hasSum_loc hθ hp).tsum_eq]
  have hs1 : (2 : ℝ) ^ (θ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hrs : (p : ℝ) ^ (θ - 1) ≤ (2 : ℝ) ^ (θ - 1) := Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
  have hinv : (1 - (p : ℝ) ^ (θ - 1))⁻¹ ≤ (1 - (2 : ℝ) ^ (θ - 1))⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  have hp0 : 0 ≤ (p : ℝ) ^ (θ - 2) := by positivity
  nlinarith

/-- The constant: `exp(K ∑_n n^{θ-2})`, `K = 1/(1 - 2^{θ-1})`. -/
noncomputable def Cθ (θ : ℝ) : ℝ := Real.exp ((1 - (2 : ℝ) ^ (θ - 1))⁻¹ * ∑' n : ℕ, (n : ℝ) ^ (θ - 2))

lemma sum_G_le {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) (T : ℕ) : ∑ d ∈ Ioc 0 T, G θ d ≤ Cθ θ := by
  classical
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ ↦ ‖G θ (p ^ n)‖) := fun hp => by
    simp_rw [Real.norm_of_nonneg (G_nonneg _ _), G_prime_pow θ hp]
    exact (hasSum_loc hθ hp).summable
  obtain ⟨-, hS⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum (G_one θ)
    (fun h => G_mul θ h) hsum (T + 1)
  have h1 : ∑ d ∈ Ioc 0 T, G θ d = ∑ x ∈ (Ioc 0 T).subtype (· ∈ (T + 1).smoothNumbers), G θ x := by
    rw [sum_subtype_eq_sum_filter, filter_true_of_mem]
    intro d hd
    rw [mem_Ioc] at hd
    exact Nat.mem_smoothNumbers_of_lt hd.1 (by omega)
  rw [h1]
  refine (sum_le_hasSum _ (fun i _ => G_nonneg _ _) hS).trans ?_
  set K := (1 - (2 : ℝ) ^ (θ - 1))⁻¹
  have hK : 0 ≤ K := by
    have : (2 : ℝ) ^ (θ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact inv_nonneg.mpr (by linarith)
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (θ - 2)) := Real.summable_nat_rpow.mpr (by linarith)
  calc ∏ p ∈ (T + 1).primesBelow, ∑' n : ℕ, G θ (p ^ n)
      ≤ ∏ p ∈ (T + 1).primesBelow, Real.exp (K * (p : ℝ) ^ (θ - 2)) := by
        refine prod_le_prod₀ (fun p _ => tsum_nonneg fun _ => G_nonneg _ _) fun p hp => ?_
        refine (tsum_G_prime_pow_le hθ (Nat.prime_of_mem_primesBelow hp)).trans ?_
        have := Real.add_one_le_exp (K * (p : ℝ) ^ (θ - 2))
        linarith
    _ = Real.exp (K * ∑ p ∈ (T + 1).primesBelow, (p : ℝ) ^ (θ - 2)) := by
        rw [mul_sum, Real.exp_sum]
    _ ≤ Cθ θ := by
        rw [Cθ]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK)
        exact hsumm.sum_le_tsum _ (fun i _ => by positivity)

/-- **Lemma 2.5(3)**, the sum. -/
theorem sum_J_rpow_le {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) (T : ℕ) :
    ∑ n ∈ Ioc 0 T, (J n : ℝ) ^ θ ≤ Cθ θ * T := by
  classical
  have step1 : ∀ n ∈ Ioc 0 T, (J n : ℝ) ^ θ ≤ ∑ d ∈ n.divisors with Pw d, (J d : ℝ) ^ θ := by
    intro n hn
    rw [mem_Ioc] at hn
    have hmem : pwPart n ∈ n.divisors.filter Pw :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨pwPart_dvd (by omega), by omega⟩, pw_pwPart n⟩
    calc (J n : ℝ) ^ θ = (J (pwPart n) : ℝ) ^ θ := by rw [J_pwPart]
      _ ≤ _ := single_le_sum (f := fun d => (J d : ℝ) ^ θ) (fun d _ => by positivity) hmem
  have step2 : ∑ n ∈ Ioc 0 T, ∑ d ∈ n.divisors with Pw d, (J d : ℝ) ^ θ =
      ∑ d ∈ Ioc 0 T with Pw d, ∑ n ∈ Ioc 0 T with d ∣ n, (J d : ℝ) ^ θ := by
    refine sum_comm' fun n d => ?_
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    constructor
    · rintro ⟨hn, ⟨hdn, -⟩, hpw⟩
      exact ⟨⟨hn, hdn⟩, ⟨Nat.pos_of_ne_zero hpw.1, (Nat.le_of_dvd hn.1 hdn).trans hn.2⟩, hpw⟩
    · rintro ⟨⟨hn, hdn⟩, -, hpw⟩
      exact ⟨hn, ⟨hdn, Nat.pos_iff_ne_zero.mp hn.1⟩, hpw⟩
  have step3 : ∀ d ∈ (Ioc 0 T).filter Pw,
      ∑ n ∈ Ioc 0 T with d ∣ n, (J d : ℝ) ^ θ ≤ T * G θ d := by
    intro d hd
    rw [mem_filter] at hd
    rw [sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, G, if_pos hd.2]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd.1).1
    have hc : ((T / d : ℕ) : ℝ) ≤ (T : ℝ) / d := Nat.cast_div_le
    have hJ : 0 ≤ (J d : ℝ) ^ θ := by positivity
    calc ((T / d : ℕ) : ℝ) * (J d : ℝ) ^ θ ≤ (T : ℝ) / d * (J d : ℝ) ^ θ := mul_le_mul_of_nonneg_right hc hJ
      _ = T * ((J d : ℝ) ^ θ / d) := by ring
  calc ∑ n ∈ Ioc 0 T, (J n : ℝ) ^ θ ≤ ∑ n ∈ Ioc 0 T, ∑ d ∈ n.divisors with Pw d, (J d : ℝ) ^ θ := sum_le_sum step1
    _ = _ := step2
    _ ≤ ∑ d ∈ Ioc 0 T with Pw d, (T : ℝ) * G θ d := sum_le_sum step3
    _ ≤ ∑ d ∈ Ioc 0 T, (T : ℝ) * G θ d :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => mul_nonneg (by positivity) (G_nonneg _ _)
    _ = T * ∑ d ∈ Ioc 0 T, G θ d := by rw [mul_sum]
    _ ≤ T * Cθ θ := mul_le_mul_of_nonneg_left (sum_G_le hθ0 hθ T) (by positivity)
    _ = Cθ θ * T := by ring

/-- **Lemma 2.5(3)**, the count. -/
theorem card_J_ge_le {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) (T : ℕ) {X : ℝ} (hX : 0 < X) :
    (#{n ∈ Ioc 0 T | X ≤ J n} : ℝ) ≤ Cθ θ * T / X ^ θ := by
  classical
  have hXθ : 0 < X ^ θ := Real.rpow_pos_of_pos hX θ
  rw [le_div_iff₀ hXθ]
  calc (#{n ∈ Ioc 0 T | X ≤ J n} : ℝ) * X ^ θ = ∑ n ∈ Ioc 0 T with X ≤ J n, X ^ θ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Ioc 0 T with X ≤ J n, (J n : ℝ) ^ θ := by
        refine sum_le_sum fun n hn => ?_
        exact Real.rpow_le_rpow hX.le (mem_filter.mp hn).2 hθ0.le
    _ ≤ ∑ n ∈ Ioc 0 T, (J n : ℝ) ^ θ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => by positivity
    _ ≤ Cθ θ * T := sum_J_rpow_le hθ0 hθ T

/-- **Lemma 2.5(3)** for both choices of `ρ`. -/
theorem lemma_2_5_3 {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) : ∃ C : ℝ, ∀ T : ℕ,
    ∑ n ∈ Ioc 0 T, (J n : ℝ) ^ θ ≤ C * T ∧ ∑ n ∈ Ioc 0 T, (J₂ n : ℝ) ^ θ ≤ C * T ∧
      ∀ X : ℝ, 0 < X → (#{n ∈ Ioc 0 T | X ≤ J n} : ℝ) ≤ C * T / X ^ θ ∧
        (#{n ∈ Ioc 0 T | X ≤ J₂ n} : ℝ) ≤ C * T / X ^ θ := by
  classical
  refine ⟨Cθ θ, fun T => ⟨sum_J_rpow_le hθ0 hθ T, ?_, fun X hX => ⟨card_J_ge_le hθ0 hθ T hX, ?_⟩⟩⟩
  · refine (sum_le_sum fun n _ => ?_).trans (sum_J_rpow_le hθ0 hθ T)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast J₂_le_J n) hθ0.le
  · refine le_trans ?_ (card_J_ge_le hθ0 hθ T hX)
    have hsub : (Ioc 0 T).filter (fun n => X ≤ J₂ n) ⊆ (Ioc 0 T).filter (fun n => X ≤ J n) := by
      intro n hn
      rw [mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.trans (by exact_mod_cast J₂_le_J n)⟩
    exact_mod_cast card_le_card hsub

end PaperB.Density

#print axioms PaperB.Density.J_mul_rad
#print axioms PaperB.Density.lemma_2_5_3
