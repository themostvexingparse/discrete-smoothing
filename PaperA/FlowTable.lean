import PaperA.Flow
import Mathlib.Data.Real.Basic

/-!
# The first four orders of the flow

`pc w1 w2 w3 w4 j r` is the coefficient of `ε^r X^j` in `P`. With these numbers the solution `V` of the flow equation has, up to the
order `ε⁴`, the form `(1 - ε X) W` with `W` monic of degree `k - 1` (`shape`). Here `u r x` is the coefficient of `ε^r X^{k+x}` of `V`.
-/

open PowerSeries

namespace DiscreteSmoothing.Limit.Flow

/-- The coefficients of `P`. -/
noncomputable def pc (w1 w2 w3 w4 : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => -w1/6
  | 0, 1 => -7*w1^2/90 - w2/45
  | 0, 2 => -31*w1^3/945 - 67*w1*w2/1890 - w3/315
  | 0, 3 => -127*w1^4/9450 - 1202*w1^2*w2/42525 - 116*w1*w3/14175 - 223*w2^2/42525 - 2*w4/4725
  | 1, 0 => 1/6
  | 1, 1 => w1/30
  | 1, 2 => 11*w1^2/630 - w2/315
  | 1, 3 => 37*w1^3/4725 + 19*w1*w2/9450 - w3/525
  | 2, 1 => 1/15
  | 2, 2 => 2*w1/105
  | 2, 3 => w1^2/105
  | 3, 2 => 4/105
  | 3, 3 => 4*w1/315
  | 4, 3 => 8/315
  | _, _ => 0

section
variable {w1 w2 w3 w4 : ℝ} {u : ℕ → ℤ → ℝ}
  (hr : ∀ (r : ℕ) (x : ℤ), ((r : ℝ) + 1) * u (r + 1) x =
    ∑ p ∈ Finset.antidiagonal r, ∑ j ∈ Finset.range 5, (2 * (x : ℝ) - 6 * j) * u p.1 (x - j) * pc w1 w2 w3 w4 j p.2)
  (h0 : ∀ x, 0 ≤ x → u 0 x = 0) (h1 : u 0 (-1) = 1) (h2 : u 0 (-2) = w1) (h3 : u 0 (-3) = w2) (h4 : u 0 (-4) = w3) (h5 : u 0 (-5) = w4)
include hr h0 h1 h2 h3 h4 h5

lemma step1 (x : ℤ) : u 1 x = (2 * x) * u 0 x * (-w1/6) + (2 * x - 6) * u 0 (x - 1) * (1/6) := by
  have := hr 0 x
  simp [Finset.sum_range_succ, pc] at this
  linear_combination this

lemma table1 : (∀ x, 1 ≤ x → u 1 x = 0) ∧ u 1 0 = -1 ∧ u 1 (-1) = -w1 ∧ u 1 (-2) = 2*w1^2/3 - 5*w2/3 ∧ u 1 (-3) = w1*w2 - 2*w3 ∧
    u 1 (-4) = 4*w1*w3/3 - 7*w4/3 := by
  have s := step1 hr h0 h1 h2 h3 h4 h5
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s, h0 x (by omega), h0 (x - 1) (by omega)]; ring
  · rw [s, h0 0 le_rfl, show (0 : ℤ) - 1 = -1 by norm_num, h1]; norm_num
  · rw [s, h1, show (-1 : ℤ) - 1 = -2 by norm_num, h2]; push_cast; ring
  · rw [s, h2, show (-2 : ℤ) - 1 = -3 by norm_num, h3]; push_cast; ring
  · rw [s, h3, show (-3 : ℤ) - 1 = -4 by norm_num, h4]; push_cast; ring
  · rw [s, h4, show (-4 : ℤ) - 1 = -5 by norm_num, h5]; push_cast; ring

lemma step2 (x : ℤ) : 2 * u 2 x = (2 * x) * u 0 x * (-7*w1^2/90 - w2/45) + (2 * x - 6) * u 0 (x - 1) * (w1/30) +
      (2 * x - 12) * u 0 (x - 2) * (1/15) + (2 * x) * u 1 x * (-w1/6) + (2 * x - 6) * u 1 (x - 1) * (1/6) := by
  have := hr 1 x
  simp [Finset.sum_range_succ, pc, Finset.Nat.antidiagonal_succ] at this
  linear_combination this

lemma table2 : (∀ x, 0 ≤ x → u 2 x = 0) ∧ u 2 (-1) = -2*w1^2/3 + 2*w2/3 ∧ u 2 (-2) = 17*w1^3/45 - 68*w1*w2/45 + 17*w3/15 ∧
    u 2 (-3) = 11*w1^2*w2/15 - 38*w1*w3/15 + w2^2/15 + 26*w4/15 := by
  have s := step2 hr h0 h1 h2 h3 h4 h5
  obtain ⟨a, a0, a1, a2, a3, a4⟩ := table1 hr h0 h1 h2 h3 h4 h5
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · have := s x
    rcases (by omega : x = 0 ∨ x = 1 ∨ 2 ≤ x) with rfl | rfl | hx
    · rw [h0 0 le_rfl, show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) - 2 = -2 by norm_num, h1, h2, a0, a1] at this
      push_cast at this; linarith
    · rw [h0 1 (by norm_num), show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num, h1, h0 0 le_rfl, a 1 le_rfl, a0] at this
      push_cast at this; linarith
    · rw [h0 x (by omega), h0 (x - 1) (by omega), h0 (x - 2) (by omega), a x (by omega), a (x - 1) (by omega)] at this
      linarith
  · have := s (-1)
    rw [show (-1 : ℤ) - 1 = -2 by norm_num, show (-1 : ℤ) - 2 = -3 by norm_num, h1, h2, h3, a1, a2] at this
    push_cast at this; linear_combination this / 2
  · have := s (-2)
    rw [show (-2 : ℤ) - 1 = -3 by norm_num, show (-2 : ℤ) - 2 = -4 by norm_num, h2, h3, h4, a2, a3] at this
    push_cast at this; linear_combination this / 2
  · have := s (-3)
    rw [show (-3 : ℤ) - 1 = -4 by norm_num, show (-3 : ℤ) - 2 = -5 by norm_num, h3, h4, h5, a3, a4] at this
    push_cast at this; linear_combination this / 2

lemma step3 (x : ℤ) : 3 * u 3 x = (2 * x) * u 0 x * (-31*w1^3/945 - 67*w1*w2/1890 - w3/315) +
      (2 * x - 6) * u 0 (x - 1) * (11*w1^2/630 - w2/315) + (2 * x - 12) * u 0 (x - 2) * (2*w1/105) +
      (2 * x - 18) * u 0 (x - 3) * (4/105) + (2 * x) * u 1 x * (-7*w1^2/90 - w2/45) + (2 * x - 6) * u 1 (x - 1) * (w1/30) +
      (2 * x - 12) * u 1 (x - 2) * (1/15) + (2 * x) * u 2 x * (-w1/6) + (2 * x - 6) * u 2 (x - 1) * (1/6) := by
  have := hr 2 x
  simp [Finset.sum_range_succ, pc, Finset.Nat.antidiagonal_succ] at this
  linear_combination this

lemma table3 : (∀ x, 0 ≤ x → u 3 x = 0) ∧ u 3 (-1) = -17*w1^3/45 + 23*w1*w2/45 - 2*w3/15 ∧
    u 3 (-2) = 62*w1^4/315 - 2887*w1^2*w2/2835 + 1238*w1*w3/945 - 43*w2^2/567 - 26*w4/63 := by
  have s := step3 hr h0 h1 h2 h3 h4 h5
  obtain ⟨a, a0, a1, a2, a3, a4⟩ := table1 hr h0 h1 h2 h3 h4 h5
  obtain ⟨b, b1, b2, b3⟩ := table2 hr h0 h1 h2 h3 h4 h5
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have := s x
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x) with rfl | rfl | rfl | hx
    · rw [h0 0 le_rfl, show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) - 2 = -2 by norm_num, show (0 : ℤ) - 3 = -3 by norm_num, h1, h2, h3,
        a0, a1, a2, b 0 le_rfl, b1] at this
      push_cast at this; linarith
    · rw [h0 1 (by norm_num), show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num, show (1 : ℤ) - 3 = -2 by norm_num, h1, h2,
        h0 0 le_rfl, a 1 le_rfl, a0, a1, b 1 (by norm_num), b 0 le_rfl] at this
      push_cast at this; linarith
    · rw [h0 2 (by norm_num), show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num, show (2 : ℤ) - 3 = -1 by norm_num, h1,
        h0 0 le_rfl, h0 1 (by norm_num), a 2 (by norm_num), a 1 le_rfl, a0, b 2 (by norm_num), b 1 (by norm_num)] at this
      push_cast at this; linarith
    · rw [h0 x (by omega), h0 (x - 1) (by omega), h0 (x - 2) (by omega), h0 (x - 3) (by omega), a x (by omega), a (x - 1) (by omega),
        a (x - 2) (by omega), b x (by omega), b (x - 1) (by omega)] at this
      linarith
  · have := s (-1)
    rw [show (-1 : ℤ) - 1 = -2 by norm_num, show (-1 : ℤ) - 2 = -3 by norm_num, show (-1 : ℤ) - 3 = -4 by norm_num, h1, h2, h3, h4,
      a1, a2, a3, b1, b2] at this
    push_cast at this; linear_combination this / 3
  · have := s (-2)
    rw [show (-2 : ℤ) - 1 = -3 by norm_num, show (-2 : ℤ) - 2 = -4 by norm_num, show (-2 : ℤ) - 3 = -5 by norm_num, h2, h3, h4, h5,
      a2, a3, a4, b2, b3] at this
    push_cast at this; linear_combination this / 3

lemma step4 (x : ℤ) : 4 * u 4 x = (2 * x) * u 0 x * (-127*w1^4/9450 - 1202*w1^2*w2/42525 - 116*w1*w3/14175 - 223*w2^2/42525 - 2*w4/4725) +
      (2 * x - 6) * u 0 (x - 1) * (37*w1^3/4725 + 19*w1*w2/9450 - w3/525) + (2 * x - 12) * u 0 (x - 2) * (w1^2/105) +
      (2 * x - 18) * u 0 (x - 3) * (4*w1/315) + (2 * x - 24) * u 0 (x - 4) * (8/315) +
      (2 * x) * u 1 x * (-31*w1^3/945 - 67*w1*w2/1890 - w3/315) +
      (2 * x - 6) * u 1 (x - 1) * (11*w1^2/630 - w2/315) + (2 * x - 12) * u 1 (x - 2) * (2*w1/105) +
      (2 * x - 18) * u 1 (x - 3) * (4/105) + (2 * x) * u 2 x * (-7*w1^2/90 - w2/45) + (2 * x - 6) * u 2 (x - 1) * (w1/30) +
      (2 * x - 12) * u 2 (x - 2) * (1/15) + (2 * x) * u 3 x * (-w1/6) + (2 * x - 6) * u 3 (x - 1) * (1/6) := by
  have := hr 3 x
  simp [Finset.sum_range_succ, pc, Finset.Nat.antidiagonal_succ] at this
  linear_combination this

lemma table4 : (∀ x, 0 ≤ x → u 4 x = 0) ∧
    u 4 (-1) = -62*w1^4/315 + 808*w1^2*w2/2835 - 104*w1*w3/945 + 26*w2^2/2835 + 4*w4/315 := by
  have s := step4 hr h0 h1 h2 h3 h4 h5
  obtain ⟨a, a0, a1, a2, a3, a4⟩ := table1 hr h0 h1 h2 h3 h4 h5
  obtain ⟨b, b1, b2, b3⟩ := table2 hr h0 h1 h2 h3 h4 h5
  obtain ⟨c, c1, c2⟩ := table3 hr h0 h1 h2 h3 h4 h5
  refine ⟨fun x hx => ?_, ?_⟩
  · have := s x
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 4 ≤ x) with rfl | rfl | rfl | rfl | hx
    · rw [h0 0 le_rfl, show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) - 2 = -2 by norm_num, show (0 : ℤ) - 3 = -3 by norm_num,
        show (0 : ℤ) - 4 = -4 by norm_num, h1, h2, h3, h4, a0, a1, a2, a3, b 0 le_rfl, b1, b2, c 0 le_rfl, c1] at this
      push_cast at this; linarith
    · rw [h0 1 (by norm_num), show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num, show (1 : ℤ) - 3 = -2 by norm_num,
        show (1 : ℤ) - 4 = -3 by norm_num, h1, h2, h3,
        h0 0 le_rfl, a 1 le_rfl, a0, a1, a2, b 1 (by norm_num), b 0 le_rfl, b1, c 1 (by norm_num), c 0 le_rfl] at this
      push_cast at this; linarith
    · rw [h0 2 (by norm_num), show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num, show (2 : ℤ) - 3 = -1 by norm_num,
        show (2 : ℤ) - 4 = -2 by norm_num, h1, h2,
        h0 0 le_rfl, h0 1 (by norm_num), a 2 (by norm_num), a 1 le_rfl, a0, a1, b 2 (by norm_num), b 1 (by norm_num), b 0 le_rfl,
        c 2 (by norm_num), c 1 (by norm_num)] at this
      push_cast at this; linarith
    · rw [h0 3 (by norm_num), show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) - 2 = 1 by norm_num, show (3 : ℤ) - 3 = 0 by norm_num,
        show (3 : ℤ) - 4 = -1 by norm_num, h1, h0 2 (by norm_num),
        h0 0 le_rfl, h0 1 (by norm_num), a 3 (by norm_num), a 2 (by norm_num), a 1 le_rfl, a0, b 3 (by norm_num), b 2 (by norm_num),
        b 1 (by norm_num), c 3 (by norm_num), c 2 (by norm_num)] at this
      push_cast at this; linarith
    · rw [h0 x (by omega), h0 (x - 1) (by omega), h0 (x - 2) (by omega), h0 (x - 3) (by omega), h0 (x - 4) (by omega), a x (by omega),
        a (x - 1) (by omega), a (x - 2) (by omega), a (x - 3) (by omega), b x (by omega), b (x - 1) (by omega), b (x - 2) (by omega),
        c x (by omega), c (x - 1) (by omega)] at this
      linarith
  · have := s (-1)
    rw [show (-1 : ℤ) - 1 = -2 by norm_num, show (-1 : ℤ) - 2 = -3 by norm_num, show (-1 : ℤ) - 3 = -4 by norm_num,
      show (-1 : ℤ) - 4 = -5 by norm_num, h1, h2, h3, h4, h5, a1, a2, a3, a4, b1, b2, b3, c1, c2] at this
    push_cast at this; linear_combination this / 4

/-- The coefficients of `V/(1 - ε X)` of the orders `1` to `4` in `ε` have degree less than `k - 1` in `X`. -/
theorem shape (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (x : ℤ) (hx : -1 ≤ x) :
    ∑ i ∈ Finset.range (r + 1), u i (x - ((r - i : ℕ) : ℤ)) = 0 := by
  obtain ⟨a, a0, a1, a2, a3, a4⟩ := table1 hr h0 h1 h2 h3 h4 h5
  obtain ⟨b, b1, b2, b3⟩ := table2 hr h0 h1 h2 h3 h4 h5
  obtain ⟨c, c1, c2⟩ := table3 hr h0 h1 h2 h3 h4 h5
  obtain ⟨d, d1⟩ := table4 hr h0 h1 h2 h3 h4 h5
  have W1 : ∀ x : ℤ, -1 ≤ x → u 0 (x - 1) + u 1 x = 0 := fun x hx => by
    rcases (by omega : x = -1 ∨ x = 0 ∨ 1 ≤ x) with rfl | rfl | hx
    · rw [show (-1 : ℤ) - 1 = -2 by norm_num, h2, a1]; ring
    · rw [show (0 : ℤ) - 1 = -1 by norm_num, h1, a0]; ring
    · rw [h0 _ (by omega), a x hx]; ring
  have W2 : ∀ x : ℤ, -1 ≤ x → u 0 (x - 2) + u 1 (x - 1) + u 2 x = 0 := fun x hx => by
    rcases (by omega : x = -1 ∨ 0 ≤ x) with rfl | hx
    · rw [show (-1 : ℤ) - 1 = -2 by norm_num, show (-1 : ℤ) - 2 = -3 by norm_num, h3, a2, b1]; ring
    · have := W1 (x - 1) (by omega)
      rw [show x - 1 - 1 = x - 2 by ring] at this
      rw [b x hx, this]; ring
  have W3 : ∀ x : ℤ, -1 ≤ x → u 0 (x - 3) + u 1 (x - 2) + u 2 (x - 1) + u 3 x = 0 := fun x hx => by
    rcases (by omega : x = -1 ∨ 0 ≤ x) with rfl | hx
    · rw [show (-1 : ℤ) - 1 = -2 by norm_num, show (-1 : ℤ) - 2 = -3 by norm_num, show (-1 : ℤ) - 3 = -4 by norm_num, h4, a3, b2, c1]; ring
    · have := W2 (x - 1) (by omega)
      rw [show x - 1 - 1 = x - 2 by ring, show x - 1 - 2 = x - 3 by ring] at this
      rw [c x hx, this]; ring
  have W4 : ∀ x : ℤ, -1 ≤ x → u 0 (x - 4) + u 1 (x - 3) + u 2 (x - 2) + u 3 (x - 1) + u 4 x = 0 := fun x hx => by
    rcases (by omega : x = -1 ∨ 0 ≤ x) with rfl | hx
    · rw [show (-1 : ℤ) - 1 = -2 by norm_num, show (-1 : ℤ) - 2 = -3 by norm_num, show (-1 : ℤ) - 3 = -4 by norm_num,
        show (-1 : ℤ) - 4 = -5 by norm_num, h5, a4, b3, c2, d1]; ring
    · have := W3 (x - 1) (by omega)
      rw [show x - 1 - 1 = x - 2 by ring, show x - 1 - 2 = x - 3 by ring, show x - 1 - 3 = x - 4 by ring] at this
      rw [d x hx, this]; ring
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl
  · simpa [Finset.sum_range_succ] using W1 x hx
  · simpa [Finset.sum_range_succ] using W2 x hx
  · simpa [Finset.sum_range_succ] using W3 x hx
  · simpa [Finset.sum_range_succ] using W4 x hx

end

end DiscreteSmoothing.Limit.Flow

#print axioms DiscreteSmoothing.Limit.Flow.shape
