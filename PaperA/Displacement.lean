import PaperA.ZeroShift
import PaperA.Integer3

/-!
# Corollary 5.10(2): the zeros and the peaks to first order
-/

open Filter Topology Asymptotics Set MeasureTheory

namespace DiscreteSmoothing.Limit

lemma sin_zero_pos {θ : ℝ} (h : 0 < θ) : Real.sin θ = 0 ↔ ∃ m : ℕ, θ = ((m : ℝ) + 1) * Real.pi := by
  constructor
  · intro h1
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h1
    have hn0 : 0 < n := by
      by_contra h2
      have h3 : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp h2
      nlinarith [Real.pi_pos]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
    exact ⟨m, by rw [← hn]; push_cast; ring⟩
  · rintro ⟨m, rfl⟩
    have := Real.sin_nat_mul_pi (m + 1)
    push_cast at this; exact this

lemma cos_zero_pos {θ : ℝ} (h : 0 < θ) : Real.cos θ = 0 ↔ ∃ m : ℕ, θ = ((m : ℝ) + 1 / 2) * Real.pi := by
  constructor
  · intro h1
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp h1
    have hn0 : 0 ≤ n := by
      by_contra h2
      have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith [Real.pi_pos]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    exact ⟨m, by rw [hn]; push_cast; ring⟩
  · rintro ⟨m, rfl⟩
    exact Real.cos_eq_zero_iff.mpr ⟨m, by push_cast; ring⟩

section
variable {q : ℕ} {W : Polynomial ℝ}

lemma vv_const (hWd : W.natDegree = q) (u : ℝ) : vv q (fun i _ => W.coeff i) 0 u = W.eval (u ^ 2) := by
  unfold vv
  rw [zero_mul, sub_zero, one_mul, Polynomial.eval_eq_sum_range, hWd]
  exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul]

lemma ph_const (hWd : W.natDegree = q) (z : ℝ) :
    ph q (fun i _ => W.coeff i) 0 z = ∫ u in (0 : ℝ)..z, u ^ q / Real.sqrt (W.eval (u ^ 2)) := by
  unfold ph; simp only [vv_const hWd]

/-- The displacement for points given by the values of the phase. -/
lemma displacement_core (hWp : ∀ s : ℝ, 0 ≤ s → 0 < W.eval s) (hWd : W.natDegree = q) {Ω : ℕ → ℝ → ℝ}
    (hΩ : ∀ i, (fun ε => Ω i ε - W.coeff i - ε * omc q W i) =O[𝓝 0] fun ε : ℝ => ε ^ 2) {c : ℕ → ℝ} (hc : StrictMono c) (hc0 : 0 < c 0)
    {x : ℕ → ℝ} (hx : StrictMono x) (hx0 : ∀ i, 0 < x i)
    (hxv : ∀ z, 0 < z → ((∃ i, z = x i) ↔ ∃ m, (∫ u in (0 : ℝ)..z, u ^ q / Real.sqrt (W.eval (u ^ 2))) = c m))
    {m : ℕ → ℕ} {y : ∀ n, Fin (m n) → ℝ} (hy : ∀ n, StrictMono (y n)) (hy0 : ∀ n i, 0 < y n i) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hyv : ∀ Z, 0 < Z → ∀ᶠ n in atTop, (∀ u ∈ Icc 0 Z, 0 < vv q Ω (ε n) u) → ∀ z, 0 < z → z ≤ Z →
      ((∃ i, z = y n i) ↔ ∃ l, ph q Ω (ε n) z = c l)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∃ h : j < m n, |y n ⟨j, h⟩ - x j - ε n * ((ww q W * x j - x j ^ 3) / 6)| ≤ C * ε n ^ 2 := by
  let Ω₀ : ℕ → ℝ → ℝ := fun i _ => W.coeff i
  have hpos0 : ∀ Z : ℝ, ∀ u ∈ Icc 0 Z, 0 < vv q Ω₀ 0 u := fun Z u _ => by rw [vv_const hWd]; exact hWp _ (sq_nonneg u)
  have hθ : ∀ z, (∫ u in (0 : ℝ)..z, u ^ q / Real.sqrt (W.eval (u ^ 2))) = ph q Ω₀ 0 z := fun z => (ph_const hWd z).symm
  simp only [hθ] at hxv
  -- the values at the `x i`
  have hlt : ∀ a b, 0 ≤ a → a < b → ph q Ω₀ 0 a < ph q Ω₀ 0 b := fun a b ha hab =>
    ph_strictMono (hpos0 b) (ha.trans hab.le) ⟨ha, hab.le⟩ ⟨ha.trans hab.le, le_rfl⟩ hab
  choose l hl using fun i => (hxv (x i) (hx0 i)).mp ⟨i, rfl⟩
  have hlm : StrictMono l := fun a b hab => hc.lt_iff_lt.mp (by rw [← hl, ← hl]; exact hlt _ _ (hx0 a).le (hx hab))
  set Z₀ := (x j + x (j + 1)) / 2 with hZ₀
  have hxj := hx (Nat.lt_succ_self j)
  have hZ₀1 : x j < Z₀ := by rw [hZ₀]; linarith
  have hZ₀2 : Z₀ < x (j + 1) := by rw [hZ₀]; linarith
  have hZ₀0 : 0 < Z₀ := (hx0 j).trans hZ₀1
  have hθj : ph q Ω₀ 0 (x j) = c j := by
    obtain ⟨_, _, h⟩ := numbering hZ₀0 (ph_strictMono (hpos0 Z₀) hZ₀0.le) (ph_continuousOn (hpos0 Z₀) hZ₀0.le) (ph_zero _ _ _) hc hc0
      (n := j + 1) (y := fun i => x i) (fun a b hab => hx hab) (fun i => hx0 i) (fun z hz hzZ => by
        rw [← hxv z hz]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩
          have : i < j + 1 := hx.lt_iff_lt.mp (by rw [← hi]; exact hzZ.trans_lt hZ₀2)
          exact ⟨⟨i, this⟩, hi⟩) (j := j)
      ((hc.monotone (hlm.le_apply (x := j))).trans_lt (by rw [← hl]; exact hlt _ _ (hx0 j).le hZ₀1))
    exact h
  obtain ⟨C, hC0, hC⟩ := phase_root hWp hWd hΩ (hx0 j) hZ₀1
  obtain ⟨C1, _, hC1⟩ := ph_expand hWd hWp hΩ hZ₀0
  refine ⟨C, hC0, ?_⟩
  -- the value `c j` is reached before `Z₀`
  have hval : ∀ᶠ e : ℝ in 𝓝 0, c j < ph q Ω e Z₀ := by
    set I := ∫ u in (0 : ℝ)..Z₀, -(u ^ q * v1 q W (omc q W) u / (2 * W.eval (u ^ 2) * Real.sqrt (W.eval (u ^ 2)))) with hI
    have h1 : Tendsto (fun e : ℝ => ph q Ω₀ 0 Z₀ + e * I - C1 * e ^ 2) (𝓝 0) (𝓝 (ph q Ω₀ 0 Z₀)) := by
      have h : Continuous fun e : ℝ => ph q Ω₀ 0 Z₀ + e * I - C1 * e ^ 2 := by fun_prop
      have h2 := h.tendsto 0; simpa using h2
    have h2 : c j < ph q Ω₀ 0 Z₀ := by rw [← hθj]; exact hlt _ _ (hx0 j).le hZ₀1
    filter_upwards [hC1, h1.eventually_const_lt h2] with e h3 h4
    have h5 := (abs_le.mp (h3.2 Z₀ ⟨hZ₀0.le, le_rfl⟩)).1
    rw [hθ] at h5; linarith
  filter_upwards [hε.eventually hC, hε.eventually hval, hyv Z₀ hZ₀0] with n h1 h2 h3
  obtain ⟨hp, h1⟩ := h1
  obtain ⟨h, h4, h5⟩ := numbering hZ₀0 (ph_strictMono hp hZ₀0.le) (ph_continuousOn hp hZ₀0.le) (ph_zero _ _ _) hc hc0 (hy n) (hy0 n) (h3 hp) h2
  exact ⟨h, h1 _ h4 (by rw [h5, hθ, hθj])⟩

end

/-- The second-order remainder of an analytic function. -/
lemma analytic_second {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) : (fun ε => f ε - f 0 - ε * deriv f 0) =O[𝓝 0] fun ε : ℝ => ε ^ 2 := by
  obtain ⟨C, _, hC⟩ := sq_of_deriv (f := fun ε => f ε - ε * deriv f 0) (f' := fun ε => deriv f ε - deriv f 0)
    (by
      filter_upwards [hf.eventually_analyticAt] with x hx
      exact (hx.differentiableAt.hasDerivAt.sub ((hasDerivAt_id x).mul_const _)).congr_deriv (by ring))
    (by simpa using hf.deriv.differentiableAt.isBigO_sub)
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  have : f x - f 0 - x * deriv f 0 = f x - x * deriv f 0 - (f 0 - 0 * deriv f 0) := by ring
  rw [this]; exact hx

/-- **Corollary 5.10(2).** Let `x 0 < x 1 < ...` be the positive zeros of the extremal function `g_k` and `p 0 < p 1 < ...` the positive
zeros of `k g_k + z g_k'`, i.e. the places of the peaks of `z^k g_k` (both sequences exist by `extremal_structure`; the paper numbers from
`1`). For every `n` let `P_n` be the extremal polynomial with the zeros `y n 0 < y n 1 < ...` and the peaks `t n 0 < t n 1 < ...` (they exist
by `exists_minData`). With `N = 2n + k` and `w = w_{k-2}`, for every fixed `j`:
`N √(y n j) = x j + (w x_j - x_j³)/(6 N²) + O(N⁻⁴)`, and the same for `t n j` and `p j`. -/
theorem zero_displacement {k : ℕ} (hk : 1 ≤ k) {g : ℂ → ℂ} (hg : IsExtremal k .class1 g) {W : Polynomial ℝ}
    (hW : ∀ z : ℂ, (limitConst k .class1 : ℂ) ^ 2 - z ^ (2 * k) * g z ^ 2 = (k * g z + z * deriv g z) ^ 2 * evalC W (z ^ 2))
    {x p : ℕ → ℝ} (hx : StrictMono x) (hx0 : ∀ i, 0 < x i) (hxz : ∀ z : ℝ, 0 < z → (g z = 0 ↔ ∃ i, z = x i))
    (hp : StrictMono p) (hp0 : ∀ i, 0 < p i) (hpz : ∀ z : ℝ, 0 < z → ((k : ℂ) * g z + z * deriv g z = 0 ↔ ∃ i, z = p i))
    {P : ℕ → Polynomial ℝ} {y : ∀ n, Fin n → ℝ} {t : ∀ n, Fin (n + 1) → ℝ} (hd : ∀ n, MinData k n (P n) (y n) (t n)) (j : ℕ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (∃ h : j < n, |(2 * n + k) * Real.sqrt (y n ⟨j, h⟩) -
        (x j + ((if k = 1 then 0 else W.coeff (k - 2)) * x j - x j ^ 3) / (6 * (2 * n + k) ^ 2))| ≤ C / (2 * n + k) ^ 4) ∧
      ∃ h : j < n + 1, |(2 * n + k) * Real.sqrt (t n ⟨j, h⟩) -
        (p j + ((if k = 1 then 0 else W.coeff (k - 2)) * p j - p j ^ 3) / (6 * (2 * n + k) ^ 2))| ≤ C / (2 * n + k) ^ 4 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hE := limitConst_pos hk0 .class1
  obtain ⟨W', _, hWd, _, huniq, hWp, _, _⟩ := integer_order hk hg
  obtain rfl := huniq W hW
  have hs := sine_formula hk hg hW hWp
  obtain ⟨Ω, _, hΩa, hΩ0, hΩd, hfin, _⟩ := analytic_expansion hk hg hW
  have hP : ∀ n, IsPolyMin ((k : ℝ) / 2) n (P n) := fun n => (hd n).min
  choose Wn hWnm hWnd _ hWnid hWnE _ using fun n => finite_shape hk (hP n)
  have hcoef := hfin P Wn hP hWnm hWnd hWnid
  have hqk : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
  have hww : ww (k - 1) W = if k = 1 then 0 else W.coeff (k - 2) := by
    unfold ww
    by_cases h : k = 1
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right h]; rfl
  have hΩ : ∀ i, (fun ε => Ω i ε - W.coeff i - ε * omc (k - 1) W i) =O[𝓝 0] fun ε : ℝ => ε ^ 2 := fun i => by
    have h1 := analytic_second (hΩa i)
    rw [hΩ0, hΩd] at h1
    unfold omc
    rw [hww, hqk]; exact h1
  set ε : ℕ → ℝ := fun n => ((2 * n + k : ℝ) ^ 2)⁻¹ with hεd
  have hN : ∀ n : ℕ, (0 : ℝ) < 2 * n + k := fun n => by positivity
  have hθ0 : ∀ z : ℝ, 0 < z → 0 < ∫ u in (0 : ℝ)..z, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2)) := fun z hz => by
    have h1 := ph_strictMono (q := k - 1) (Ω := fun i _ => W.coeff i) (ε := 0) (Z := z)
      (fun u _ => by rw [vv_const hWd]; exact hWp _ (sq_nonneg u)) hz.le ⟨le_rfl, hz.le⟩ ⟨hz.le, le_rfl⟩ hz
    rwa [ph_zero, ph_const hWd] at h1
  -- `g` and `D` through the phase
  have hgs : ∀ z : ℝ, (z : ℂ) ^ k * g z =
      ((limitConst k .class1 * Real.sin (∫ u in (0 : ℝ)..z, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2))) : ℝ) : ℂ) := fun z => by
    rw [← hs z]
    have : g z = (((g z).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hg.1.real z]
    rw [this]; push_cast; simp
  have hxv : ∀ z : ℝ, 0 < z → ((∃ i, z = x i) ↔ ∃ m : ℕ, (∫ u in (0 : ℝ)..z, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2))) =
      ((m : ℝ) + 1) * Real.pi) := fun z hz => by
    rw [← hxz z hz, ← sin_zero_pos (hθ0 z hz)]
    have hzk : (z : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hz.ne')
    constructor
    · intro h
      have h1 := hgs z
      rw [h, mul_zero] at h1
      exact (mul_eq_zero.mp (by exact_mod_cast h1.symm)).resolve_left hE.ne'
    · intro h
      have h1 := hgs z
      rw [h, mul_zero, Complex.ofReal_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hzk
  have hpv : ∀ z : ℝ, 0 < z → ((∃ i, z = p i) ↔ ∃ m : ℕ, (∫ u in (0 : ℝ)..z, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2))) =
      ((m : ℝ) + 1 / 2) * Real.pi) := fun z hz => by
    rw [← hpz z hz, ← cos_zero_pos (hθ0 z hz)]
    set θ := ∫ u in (0 : ℝ)..z, u ^ (k - 1) / Real.sqrt (W.eval (u ^ 2)) with hθ
    have h1 : ((k : ℂ) * g z + z * deriv g z) ^ 2 * ((W.eval (z ^ 2) : ℝ) : ℂ) = ((limitConst k .class1 * Real.cos θ : ℝ) : ℂ) ^ 2 := by
      have h2 := hW z
      have h3 : (z : ℂ) ^ (2 * k) * g z ^ 2 = ((z : ℂ) ^ k * g z) ^ 2 := by ring
      rw [← Complex.ofReal_pow z 2, evalC_ofReal, h3, hgs z] at h2
      rw [← h2, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
      congr 1
      rw [mul_pow, mul_pow, Real.cos_sq']; ring
    have hW0 : ((W.eval (z ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hWp _ (sq_nonneg z)).ne'
    constructor
    · intro h
      rw [h, zero_pow two_ne_zero, zero_mul] at h1
      have h4 := pow_eq_zero_iff two_ne_zero |>.mp h1.symm
      exact (mul_eq_zero.mp (by exact_mod_cast h4)).resolve_left hE.ne'
    · intro h
      rw [h, mul_zero, Complex.ofReal_zero, zero_pow two_ne_zero] at h1
      exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h1).resolve_right hW0)
  -- the finite problem
  have hvv : ∀ᶠ n : ℕ in atTop, ∀ u, vv (k - 1) Ω (ε n) u = (1 - ε n * u ^ 2) * (Wn n).eval (u ^ 2) := by
    filter_upwards [hcoef] with n hn u
    unfold vv
    rw [Polynomial.eval_eq_sum_range, hWnd n]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hn i, ← pow_mul]
  have hEn : ∀ n : ℕ, 0 < ((n : ℝ) + k / 2) ^ k * finiteConst k n .class1 := fun n => by
    have h1 : 0 < polyConst ((k : ℝ) / 2) n := (hd n).Lpos hk0
    rw [finiteConst_class1 hk0]; positivity
  have hfs : ∀ Z, 0 < Z → ∀ᶠ n : ℕ in atTop, (∀ u ∈ Icc 0 Z, 0 < vv (k - 1) Ω (ε n) u) → ∀ z ∈ Icc 0 Z,
      z ^ k * (P n).eval (ε n * z ^ 2) = ((n : ℝ) + k / 2) ^ k * finiteConst k n .class1 * Real.sin (ph (k - 1) Ω (ε n) z) := fun Z hZ => by
    filter_upwards [hvv] with n hn hpos z hz
    exact finite_sine hk (W := Wn n) (hP n).one (hEn n) (fun z => by have := hWnid n z; rwa [phiPoly_eval] at this) (hWnE n) hn hZ
      hpos z hz
  have hsqrt : ∀ (n : ℕ) (z s : ℝ), 0 < z → 0 < s → (z = (2 * n + k) * Real.sqrt s ↔ ε n * z ^ 2 = s) := fun n z s hz hs => by
    have hNn := hN n
    simp only [hεd]
    constructor
    · rintro rfl; rw [mul_pow, Real.sq_sqrt hs.le]; field_simp
    · rintro rfl
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hz.le, Real.sqrt_inv, Real.sqrt_sq hNn.le]; field_simp
  have hph0 : ∀ (n : ℕ) (Z z : ℝ), (∀ u ∈ Icc 0 Z, 0 < vv (k - 1) Ω (ε n) u) → 0 < z → z ≤ Z → 0 < ph (k - 1) Ω (ε n) z :=
    fun n Z z h hz hzZ => by
      have h1 := ph_strictMono h (hz.le.trans hzZ) ⟨le_rfl, hz.le.trans hzZ⟩ ⟨hz.le, hzZ⟩ hz
      rwa [ph_zero] at h1
  have hypos : ∀ (n : ℕ) i, 0 < (2 * n + k : ℝ) * Real.sqrt (y n i) := fun n i => mul_pos (hN n) (Real.sqrt_pos.mpr ((hd n).ypos i).1)
  have htpos : ∀ (n : ℕ) i, 0 < (2 * n + k : ℝ) * Real.sqrt (t n i) := fun n i => mul_pos (hN n) (Real.sqrt_pos.mpr ((hd n).tpos' i))
  obtain ⟨C1, hC10, h1⟩ := displacement_core hWp hWd hΩ (c := fun m => ((m : ℝ) + 1) * Real.pi)
    (fun a b hab => mul_lt_mul_of_pos_right (by have : (a : ℝ) < b := by exact_mod_cast hab
                                                linarith) Real.pi_pos) (by positivity) hx hx0 hxv
    (m := fun n => n) (y := fun n i => (2 * n + k) * Real.sqrt (y n i))
    (fun n a b hab => mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ((hd n).ypos a).1.le ((hd n).ymono hab)) (hN n)) hypos (eps_tendsto k)
    (fun Z hZ => by
      filter_upwards [hfs Z hZ] with n hn hpos z hz hzZ
      rw [← sin_zero_pos (hph0 n Z z hpos hz hzZ)]
      have h2 := hn hpos z ⟨hz.le, hzZ⟩
      have h3 : (P n).eval (ε n * z ^ 2) = 0 ↔ Real.sin (ph (k - 1) Ω (ε n) z) = 0 := by
        constructor
        · intro h; rw [h, mul_zero] at h2; exact (mul_eq_zero.mp h2.symm).resolve_left (hEn n).ne'
        · intro h; rw [h, mul_zero] at h2; exact (mul_eq_zero.mp h2).resolve_left (pow_pos hz k).ne'
      rw [← h3, (hd n).zeros]
      exact exists_congr fun i => hsqrt n z _ hz ((hd n).ypos i).1) j
  obtain ⟨C2, hC20, h2⟩ := displacement_core hWp hWd hΩ (c := fun m => ((m : ℝ) + 1 / 2) * Real.pi)
    (fun a b hab => mul_lt_mul_of_pos_right (by have : (a : ℝ) < b := by exact_mod_cast hab
                                                linarith) Real.pi_pos) (by positivity) hp hp0 hpv
    (m := fun n => n + 1) (y := fun n i => (2 * n + k) * Real.sqrt (t n i))
    (fun n a b hab => mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ((hd n).tpos' a).le ((hd n).tmono hab)) (hN n)) htpos (eps_tendsto k)
    (fun Z hZ => by
      filter_upwards [hfs Z hZ, hvv] with n hn hvn hpos z hz hzZ
      rw [← cos_zero_pos (hph0 n Z z hpos hz hzZ)]
      have h2 := hn hpos z ⟨hz.le, hzZ⟩
      have h3 := hWnid n z
      rw [phiPoly_eval] at h3
      change _ - (z ^ k * (P n).eval (ε n * z ^ 2)) ^ 2 = (2 * (critPoly ((k : ℝ) / 2) (P n)).eval (ε n * z ^ 2)) ^ 2 * (1 - ε n * z ^ 2) *
        (Wn n).eval (z ^ 2) at h3
      have hv := hpos z ⟨hz.le, hzZ⟩
      rw [h2, mul_assoc (_ ^ 2) _ (Polynomial.eval _ _), ← hvn z] at h3
      set E := ((n : ℝ) + k / 2) ^ k * finiteConst k n .class1 with hEE
      have h4 : (2 * (critPoly ((k : ℝ) / 2) (P n)).eval (ε n * z ^ 2)) ^ 2 * vv (k - 1) Ω (ε n) z =
          (E * Real.cos (ph (k - 1) Ω (ε n) z)) ^ 2 := by
        rw [← h3]; simp only [hEE]
        linear_combination (-(((n : ℝ) + k / 2) ^ k * finiteConst k n .class1) ^ 2) * Real.sin_sq_add_cos_sq (ph (k - 1) Ω (ε n) z)
      have h5 : (critPoly ((k : ℝ) / 2) (P n)).eval (ε n * z ^ 2) = 0 ↔ Real.cos (ph (k - 1) Ω (ε n) z) = 0 := by
        constructor
        · intro h
          rw [h, mul_zero, zero_pow two_ne_zero, zero_mul] at h4
          exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4.symm)).resolve_left (hEn n).ne'
        · intro h
          rw [h, mul_zero, zero_pow two_ne_zero] at h4
          have := pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h4).resolve_right hv.ne')
          linarith
      rw [← h5, (hd n).crit]
      constructor
      · rintro ⟨i, hi⟩
        have hi' := (hsqrt n z _ hz ((hd n).tpos' i)).mp hi
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
        · exact ⟨i, hi'⟩
        · exfalso
          rw [(hd n).tlast] at hi'
          rw [hvn z, hi'] at hv
          simp at hv
      · rintro ⟨i, hi⟩
        exact ⟨i.castSucc, (hsqrt n z _ hz ((hd n).tpos' _)).mpr hi⟩) j
  refine ⟨max C1 C2, ?_⟩
  have hfinal : ∀ (n : ℕ) (Y X C : ℝ), |Y - X - ε n * ((ww (k - 1) W * X - X ^ 3) / 6)| ≤ C * ε n ^ 2 → C ≤ max C1 C2 →
      |Y - (X + ((if k = 1 then 0 else W.coeff (k - 2)) * X - X ^ 3) / (6 * (2 * n + k) ^ 2))| ≤ max C1 C2 / (2 * n + k) ^ 4 :=
    fun n Y X C h hC => by
      have hNn := hN n
      have e1 : Y - (X + ((if k = 1 then 0 else W.coeff (k - 2)) * X - X ^ 3) / (6 * (2 * n + k) ^ 2)) =
          Y - X - ε n * ((ww (k - 1) W * X - X ^ 3) / 6) := by
        rw [hww]; simp only [hεd]; field_simp; ring
      have e2 : max C1 C2 / (2 * n + k : ℝ) ^ 4 = max C1 C2 * ε n ^ 2 := by simp only [hεd]; field_simp
      rw [e1, e2]
      exact h.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  filter_upwards [h1, h2] with n h1 h2
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  exact ⟨⟨a1, hfinal n _ _ C1 b1 (le_max_left _ _)⟩, a2, hfinal n _ _ C2 b2 (le_max_right _ _)⟩

end DiscreteSmoothing.Limit

#print axioms DiscreteSmoothing.Limit.zero_displacement
