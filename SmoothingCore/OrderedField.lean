/-!
# Ordered Fields and Univariate Polynomials over an Ordered Field (`OrderedField.lean`)

Self-contained Lean 4.36.0 core formalization (no Mathlib, zero `sorry`, zero `axiom`,
standard Lean axioms only). Provides:
1. `OrderedField K`: axioms and derived arithmetic/order lemmas (including characteristic 0).
2. Finite sums `sumRange` and products `prodRange` over `0 .. n - 1`.
3. `Poly K`: univariate polynomials with extensionality, ring operations, evaluation,
   formal derivative (`deriv`), product & power rules, `deriv p = 0 ↔ p = const (p.coeff 0)`,
   Euclidean division with remainder (`divMod_exists`, `divMod_unique`),
   factor theorem (`factor_theorem`), root-count bound (`eq_zero_of_roots`),
   and double-root divisibility (`double_root_divides`).
-/

namespace SmoothingCore

/-- Axioms of a linearly ordered field. Every ordered field automatically has
    characteristic zero (`fofNat_pos`, `fofNat_ne_zero`). -/
class OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  lt : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  mul_add : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : K, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : K, le a b → le (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

-- Direct syntactic notation on OrderedField projections so `rw` matches seamlessly.
scoped notation "fzero" => OrderedField.zero
scoped notation "fone" => OrderedField.one
scoped infixl:65 " +ᶠ " => OrderedField.add
scoped prefix:75 "-ᶠ" => OrderedField.neg
scoped notation:65 a:65 " -ᶠ " b:66 => OrderedField.add a (OrderedField.neg b)
scoped infixl:70 " *ᶠ " => OrderedField.mul
scoped notation "finv" => OrderedField.inv
scoped notation:70 a:70 " /ᶠ " b:71 => OrderedField.mul a (OrderedField.inv b)
scoped infix:50 " ≤ᶠ " => OrderedField.le
scoped infix:50 " <ᶠ " => OrderedField.lt

section FieldBasics

variable {K : Type} [F : OrderedField K]

def fofNat : Nat → K
  | 0 => fzero
  | n + 1 => fofNat n +ᶠ fone

def fpow (a : K) : Nat → K
  | 0 => fone
  | n + 1 => fpow a n *ᶠ a

def fsign (i : Nat) : K :=
  if i % 2 = 0 then fone else -ᶠfone

-- Basic ring laws
theorem add_zero (a : K) : a +ᶠ fzero = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem add_right_neg (a : K) : a +ᶠ (-ᶠa) = fzero := by
  rw [F.add_comm]; exact F.add_left_neg a

theorem sub_self (a : K) : a -ᶠ a = fzero := add_right_neg a

theorem neg_zero : -ᶠ(fzero : K) = fzero := by
  have h := F.add_left_neg (fzero : K)
  rw [add_zero] at h
  exact h

theorem sub_zero (a : K) : a -ᶠ fzero = a := by
  rw [neg_zero, add_zero]

theorem mul_one (a : K) : a *ᶠ fone = a := by
  rw [F.mul_comm]; exact F.one_mul a

theorem add_mul (a b c : K) : (a +ᶠ b) *ᶠ c = a *ᶠ c +ᶠ b *ᶠ c := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : c +ᶠ a = c +ᶠ b) : a = b := by
  have h1 : (-ᶠc) +ᶠ (c +ᶠ a) = (-ᶠc) +ᶠ (c +ᶠ b) := congrArg (F.add (-ᶠc)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a +ᶠ c = b +ᶠ c) : a = b := by
  apply add_left_cancel (c := c)
  rw [F.add_comm c a, F.add_comm c b]; exact h

theorem neg_eq_of_add_eq_zero {a b : K} (h : a +ᶠ b = fzero) : -ᶠa = b := by
  apply add_left_cancel (c := a)
  rw [add_right_neg, h]

theorem neg_neg (a : K) : -ᶠ(-ᶠa) = a :=
  neg_eq_of_add_eq_zero (F.add_left_neg a)

theorem neg_add (a b : K) : -ᶠ(a +ᶠ b) = (-ᶠa) +ᶠ (-ᶠb) := by
  apply neg_eq_of_add_eq_zero
  rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (-ᶠa), F.add_assoc (-ᶠa) b,
      add_right_neg, add_zero, add_right_neg]

theorem mul_zero (a : K) : a *ᶠ fzero = fzero := by
  apply add_left_cancel (c := a *ᶠ fzero)
  rw [← F.mul_add, F.zero_add, add_zero]

theorem zero_mul (a : K) : fzero *ᶠ a = fzero := by
  rw [F.mul_comm]; exact mul_zero a

theorem mul_neg (a b : K) : a *ᶠ (-ᶠb) = -ᶠ(a *ᶠ b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← F.mul_add, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : (-ᶠa) *ᶠ b = -ᶠ(a *ᶠ b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : K) : (-ᶠa) *ᶠ (-ᶠb) = a *ᶠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : K) : a *ᶠ (b -ᶠ c) = a *ᶠ b -ᶠ a *ᶠ c := by
  rw [F.mul_add, mul_neg]

theorem sub_mul (a b c : K) : (a -ᶠ b) *ᶠ c = a *ᶠ c -ᶠ b *ᶠ c := by
  rw [add_mul, neg_mul]

theorem sub_add_cancel (a b : K) : (a -ᶠ b) +ᶠ b = a := by
  rw [F.add_assoc, F.add_left_neg, add_zero]

theorem add_sub_cancel (a b : K) : (a +ᶠ b) -ᶠ b = a := by
  rw [F.add_assoc, add_right_neg, add_zero]

theorem sub_eq_zero {a b : K} : a -ᶠ b = fzero ↔ a = b := by
  constructor
  · intro h
    have h1 : (a -ᶠ b) +ᶠ b = fzero +ᶠ b := congrArg (fun x => x +ᶠ b) h
    rw [sub_add_cancel, F.zero_add] at h1
    exact h1
  · intro h; rw [h]; exact sub_self b

theorem neg_sub (a b : K) : -ᶠ(a -ᶠ b) = b -ᶠ a := by
  rw [neg_add, neg_neg, F.add_comm]

theorem inv_mul_cancel {a : K} (ha : a ≠ fzero) : finv a *ᶠ a = fone := by
  rw [F.mul_comm]; exact F.mul_inv_cancel a ha

theorem mul_eq_zero {a b : K} : a *ᶠ b = fzero ↔ a = fzero ∨ b = fzero := by
  constructor
  · intro h
    by_cases ha : a = fzero
    · exact Or.inl ha
    · right
      have h1 : finv a *ᶠ (a *ᶠ b) = finv a *ᶠ fzero := congrArg (F.mul (finv a)) h
      rw [← F.mul_assoc, inv_mul_cancel ha, F.one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

theorem mul_ne_zero {a b : K} (ha : a ≠ fzero) (hb : b ≠ fzero) : a *ᶠ b ≠ fzero := by
  intro h; rcases mul_eq_zero.mp h with rfl | rfl <;> contradiction

theorem div_mul_cancel {a b : K} (hb : b ≠ fzero) : (a /ᶠ b) *ᶠ b = a := by
  rw [F.mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ fzero) : (a *ᶠ b) /ᶠ b = a := by
  rw [F.mul_assoc, F.mul_inv_cancel b hb, mul_one]

theorem mul_left_cancel {a b c : K} (hc : c ≠ fzero) (h : c *ᶠ a = c *ᶠ b) : a = b := by
  have h1 : finv c *ᶠ (c *ᶠ a) = finv c *ᶠ (c *ᶠ b) := congrArg (F.mul (finv c)) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel hc, F.one_mul, F.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : K} (hc : c ≠ fzero) (h : a *ᶠ c = b *ᶠ c) : a = b := by
  apply mul_left_cancel hc
  rw [F.mul_comm c a, F.mul_comm c b]; exact h

theorem div_self {a : K} (ha : a ≠ fzero) : a /ᶠ a = fone := F.mul_inv_cancel a ha

theorem zero_div (a : K) : fzero /ᶠ a = fzero := zero_mul (finv a)

theorem div_mul_div (a b c d : K) :
    (a /ᶠ b) *ᶠ (c /ᶠ d) = (a *ᶠ c) /ᶠ (b *ᶠ d) := by
  by_cases hb : b = fzero
  · subst hb; rw [F.inv_zero, mul_zero, zero_mul, zero_mul, F.inv_zero, mul_zero]
  · by_cases hd : d = fzero
    · subst hd; rw [F.inv_zero, mul_zero, mul_zero, mul_zero, F.inv_zero, mul_zero]
    · apply mul_right_cancel (mul_ne_zero hb hd)
      rw [div_mul_cancel (mul_ne_zero hb hd)]
      calc ((a /ᶠ b) *ᶠ (c /ᶠ d)) *ᶠ (b *ᶠ d)
          = ((a /ᶠ b) *ᶠ b) *ᶠ ((c /ᶠ d) *ᶠ d) := by
              rw [F.mul_assoc (a /ᶠ b), ← F.mul_assoc (c /ᶠ d) b d,
                  F.mul_comm (c /ᶠ d) b, F.mul_assoc b, ← F.mul_assoc (a /ᶠ b) b]
        _ = a *ᶠ c := by rw [div_mul_cancel hb, div_mul_cancel hd]

theorem inv_ne_zero {a : K} (ha : a ≠ fzero) : finv a ≠ fzero := by
  intro h
  have h1 := F.mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact F.zero_ne_one h1

-- Order lemmas
theorem lt_irrefl (a : K) : ¬ (a <ᶠ a) := by
  intro h; exact ((F.lt_iff_le_not_le a a).mp h).2 (F.le_refl a)

theorem le_of_lt {a b : K} (h : a <ᶠ b) : a ≤ᶠ b :=
  ((F.lt_iff_le_not_le a b).mp h).1

theorem ne_of_lt {a b : K} (h : a <ᶠ b) : a ≠ b := by
  intro heq; subst heq; exact lt_irrefl a h

theorem ne_of_gt {a b : K} (h : b <ᶠ a) : a ≠ b := (ne_of_lt h).symm

theorem lt_trans {a b c : K} (hab : a <ᶠ b) (hbc : b <ᶠ c) : a <ᶠ c := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.le_trans a b c (le_of_lt hab) (le_of_lt hbc), ?_⟩
  intro hca
  exact ((F.lt_iff_le_not_le a b).mp hab).2 (F.le_trans b c a (le_of_lt hbc) hca)

theorem lt_of_le_of_lt {a b c : K} (hab : a ≤ᶠ b) (hbc : b <ᶠ c) : a <ᶠ c := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.le_trans a b c hab (le_of_lt hbc), ?_⟩
  intro hca
  exact ((F.lt_iff_le_not_le b c).mp hbc).2 (F.le_trans c a b hca hab)

theorem lt_of_lt_of_le {a b c : K} (hab : a <ᶠ b) (hbc : b ≤ᶠ c) : a <ᶠ c := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.le_trans a b c (le_of_lt hab) hbc, ?_⟩
  intro hca
  exact ((F.lt_iff_le_not_le a b).mp hab).2 (F.le_trans b c a hbc hca)

theorem lt_or_ge (a b : K) : a <ᶠ b ∨ b ≤ᶠ a := by
  by_cases h : b ≤ᶠ a
  · exact Or.inr h
  · left
    rw [F.lt_iff_le_not_le]
    rcases F.le_total a b with hab | hba
    · exact ⟨hab, h⟩
    · exact absurd hba h

theorem lt_trichotomy (a b : K) : a <ᶠ b ∨ a = b ∨ b <ᶠ a := by
  rcases lt_or_ge a b with h | h
  · exact Or.inl h
  · rcases lt_or_ge b a with h2 | h2
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (F.le_antisymm a b h2 h))

theorem add_le_add_right {a b : K} (h : a ≤ᶠ b) (c : K) : a +ᶠ c ≤ᶠ b +ᶠ c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_lt_add_left {a b : K} (h : a <ᶠ b) (c : K) : c +ᶠ a <ᶠ c +ᶠ b := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.add_le_add_left a b c (le_of_lt h), ?_⟩
  intro hle
  have h1 := F.add_le_add_left (c +ᶠ b) (c +ᶠ a) (-ᶠc) hle
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact ((F.lt_iff_le_not_le a b).mp h).2 h1

theorem add_lt_add_right {a b : K} (h : a <ᶠ b) (c : K) : a +ᶠ c <ᶠ b +ᶠ c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact add_lt_add_left h c

theorem add_le_add {a b c d : K} (h1 : a ≤ᶠ b) (h2 : c ≤ᶠ d) : a +ᶠ c ≤ᶠ b +ᶠ d :=
  F.le_trans _ (b +ᶠ c) _ (add_le_add_right h1 c) (F.add_le_add_left c d b h2)

theorem add_pos {a b : K} (ha : fzero <ᶠ a) (hb : fzero <ᶠ b) : fzero <ᶠ a +ᶠ b := by
  have h1 : fzero +ᶠ fzero <ᶠ a +ᶠ fzero := add_lt_add_right ha fzero
  rw [add_zero, add_zero] at h1
  have h2 : a +ᶠ fzero <ᶠ a +ᶠ b := add_lt_add_left hb a
  rw [add_zero] at h2
  exact lt_trans h1 h2

theorem add_nonpos {a b : K} (ha : a ≤ᶠ fzero) (hb : b ≤ᶠ fzero) : a +ᶠ b ≤ᶠ fzero := by
  have h := add_le_add ha hb
  rw [add_zero] at h; exact h

theorem add_nonneg {a b : K} (ha : fzero ≤ᶠ a) (hb : fzero ≤ᶠ b) : fzero ≤ᶠ a +ᶠ b := by
  have h := add_le_add ha hb
  rw [add_zero] at h; exact h

theorem sub_pos {a b : K} : fzero <ᶠ a -ᶠ b ↔ b <ᶠ a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [F.zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-ᶠb)
    rw [add_right_neg] at h1
    exact h1

theorem sub_neg {a b : K} : a -ᶠ b <ᶠ fzero ↔ a <ᶠ b := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [sub_add_cancel, F.zero_add] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-ᶠb)
    rw [add_right_neg] at h1
    exact h1

theorem neg_pos {a : K} : fzero <ᶠ -ᶠa ↔ a <ᶠ fzero := by
  have h := @sub_pos K F fzero a
  rw [F.zero_add] at h
  exact h

theorem neg_neg_of_pos {a : K} (h : fzero <ᶠ a) : -ᶠa <ᶠ fzero := by
  have h1 := add_lt_add_right h (-ᶠa)
  rw [F.zero_add, add_right_neg] at h1
  exact h1

theorem neg_le_zero {a : K} (h : fzero ≤ᶠ a) : -ᶠa ≤ᶠ fzero := by
  have h1 := add_le_add_right h (-ᶠa)
  rw [F.zero_add, add_right_neg] at h1
  exact h1

theorem neg_nonneg {a : K} (h : a ≤ᶠ fzero) : fzero ≤ᶠ -ᶠa := by
  have h1 := add_le_add_right h (-ᶠa)
  rw [add_right_neg, F.zero_add] at h1
  exact h1

theorem zero_lt_one : (fzero : K) <ᶠ fone := by
  rcases lt_trichotomy (fzero : K) fone with h | h | h
  · exact h
  · exact absurd h F.zero_ne_one
  · have hneg : fzero <ᶠ -ᶠ(fone : K) := neg_pos.mpr h
    have hsq : fzero <ᶠ (-ᶠ(fone : K)) *ᶠ (-ᶠ(fone : K)) := F.mul_pos _ _ hneg hneg
    rw [neg_mul_neg, mul_one] at hsq
    exact hsq

theorem mul_nonneg {a b : K} (ha : fzero ≤ᶠ a) (hb : fzero ≤ᶠ b) : fzero ≤ᶠ a *ᶠ b := by
  rcases lt_or_ge fzero a with ha' | ha'
  · rcases lt_or_ge fzero b with hb' | hb'
    · exact le_of_lt (F.mul_pos a b ha' hb')
    · have : b = fzero := F.le_antisymm b fzero hb' hb
      subst this; rw [mul_zero]; exact F.le_refl _
  · have : a = fzero := F.le_antisymm a fzero ha' ha
    subst this; rw [zero_mul]; exact F.le_refl _

theorem mul_neg_of_pos_of_neg {a b : K} (ha : fzero <ᶠ a) (hb : b <ᶠ fzero) : a *ᶠ b <ᶠ fzero := by
  have h1 := F.mul_pos a (-ᶠb) ha (neg_pos.mpr hb)
  rw [mul_neg] at h1
  exact neg_pos.mp h1

theorem mul_neg_of_neg_of_pos {a b : K} (ha : a <ᶠ fzero) (hb : fzero <ᶠ b) : a *ᶠ b <ᶠ fzero := by
  rw [F.mul_comm]; exact mul_neg_of_pos_of_neg hb ha

theorem mul_pos_of_neg_of_neg {a b : K} (ha : a <ᶠ fzero) (hb : b <ᶠ fzero) : fzero <ᶠ a *ᶠ b := by
  have h1 := F.mul_pos (-ᶠa) (-ᶠb) (neg_pos.mpr ha) (neg_pos.mpr hb)
  rw [neg_mul_neg] at h1; exact h1

theorem mul_nonpos_of_nonneg_of_nonpos {a b : K} (ha : fzero ≤ᶠ a) (hb : b ≤ᶠ fzero) :
    a *ᶠ b ≤ᶠ fzero := by
  have h := mul_nonneg ha (neg_nonneg hb)
  rw [mul_neg] at h
  have h2 := neg_le_zero h
  rw [neg_neg] at h2
  exact h2

theorem mul_nonpos_of_nonpos_of_nonneg {a b : K} (ha : a ≤ᶠ fzero) (hb : fzero ≤ᶠ b) :
    a *ᶠ b ≤ᶠ fzero := by
  rw [F.mul_comm]; exact mul_nonpos_of_nonneg_of_nonpos hb ha

theorem sq_nonneg (a : K) : fzero ≤ᶠ a *ᶠ a := by
  rcases lt_or_ge fzero a with ha | ha
  · exact le_of_lt (F.mul_pos a a ha ha)
  · have h := mul_nonneg (neg_nonneg ha) (neg_nonneg ha)
    rwa [neg_mul_neg] at h

theorem sq_pos_of_ne_zero {a : K} (ha : a ≠ fzero) : fzero <ᶠ a *ᶠ a := by
  rcases lt_trichotomy fzero a with h | h | h
  · exact F.mul_pos a a h h
  · exact absurd h.symm ha
  · exact mul_pos_of_neg_of_neg h h

theorem inv_pos {a : K} (ha : fzero <ᶠ a) : fzero <ᶠ finv a := by
  rcases lt_trichotomy (fzero : K) (finv a) with h | h | h
  · exact h
  · exfalso
    have h1 := F.mul_inv_cancel a (ne_of_gt ha)
    rw [← h, mul_zero] at h1
    exact F.zero_ne_one h1
  · exfalso
    have h1 := mul_neg_of_pos_of_neg ha h
    rw [F.mul_inv_cancel a (ne_of_gt ha)] at h1
    exact lt_irrefl fzero (lt_trans zero_lt_one h1)

theorem inv_neg {a : K} (ha : a <ᶠ fzero) : finv a <ᶠ fzero := by
  have hpos := inv_pos (neg_pos.mpr ha)
  have heq : finv (-ᶠa) = -ᶠ(finv a) := by
    apply mul_left_cancel (ne_of_gt (neg_pos.mpr ha))
    rw [F.mul_inv_cancel (-ᶠa) (ne_of_gt (neg_pos.mpr ha)),
        neg_mul_neg, F.mul_inv_cancel a (ne_of_lt ha)]
  rw [heq] at hpos
  exact neg_pos.mp hpos

theorem div_pos {a b : K} (ha : fzero <ᶠ a) (hb : fzero <ᶠ b) : fzero <ᶠ a /ᶠ b :=
  F.mul_pos a (finv b) ha (inv_pos hb)

theorem div_neg_of_pos_of_neg {a b : K} (ha : fzero <ᶠ a) (hb : b <ᶠ fzero) : a /ᶠ b <ᶠ fzero :=
  mul_neg_of_pos_of_neg ha (inv_neg hb)

theorem div_neg_of_neg_of_pos {a b : K} (ha : a <ᶠ fzero) (hb : fzero <ᶠ b) : a /ᶠ b <ᶠ fzero :=
  mul_neg_of_neg_of_pos ha (inv_pos hb)

theorem div_pos_of_neg_of_neg {a b : K} (ha : a <ᶠ fzero) (hb : b <ᶠ fzero) : fzero <ᶠ a /ᶠ b :=
  mul_pos_of_neg_of_neg ha (inv_neg hb)

-- Characteristic zero: fofNat n > 0 for n > 0
theorem fofNat_add (m n : Nat) : fofNat (m + n) = (fofNat m : K) +ᶠ fofNat n := by
  induction n with
  | zero => simp [fofNat, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, fofNat, ih, fofNat, F.add_assoc]

theorem fofNat_mul (m n : Nat) : fofNat (m * n) = (fofNat m : K) *ᶠ fofNat n := by
  induction n with
  | zero => simp [fofNat, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, fofNat_add, ih, fofNat, F.mul_add, mul_one]

theorem fofNat_pos {n : Nat} (hn : 0 < n) : (fzero : K) <ᶠ fofNat n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [fofNat, F.zero_add]
      exact zero_lt_one
    | succ m =>
      rw [fofNat]
      exact add_pos (ih (Nat.succ_pos m)) zero_lt_one

theorem fofNat_ne_zero {n : Nat} (hn : n ≠ 0) : (fofNat n : K) ≠ fzero :=
  ne_of_gt (fofNat_pos (Nat.pos_of_ne_zero hn))

theorem fpow_add (a : K) (m n : Nat) : fpow a (m + n) = fpow a m *ᶠ fpow a n := by
  induction n with
  | zero => simp [fpow, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, fpow, ih, fpow, F.mul_assoc]

theorem fpow_mul (a b : K) (n : Nat) : fpow (a *ᶠ b) n = fpow a n *ᶠ fpow b n := by
  induction n with
  | zero => simp [fpow, mul_one]
  | succ k ih =>
    rw [fpow, fpow, fpow, ih]
    rw [F.mul_assoc (fpow a k), ← F.mul_assoc (fpow b k) a b, F.mul_comm (fpow b k) a,
        F.mul_assoc a, ← F.mul_assoc (fpow a k) a]

theorem fpow_zero_succ (n : Nat) : fpow (fzero : K) (n + 1) = fzero := by
  rw [fpow, mul_zero]

theorem fpow_one (n : Nat) : fpow (fone : K) n = fone := by
  induction n with
  | zero => rfl
  | succ k ih => rw [fpow, ih, mul_one]

theorem fpow_pos {a : K} (ha : fzero <ᶠ a) (n : Nat) : fzero <ᶠ fpow a n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => rw [fpow]; exact F.mul_pos _ _ ih ha

theorem fpow_ne_zero {a : K} (ha : a ≠ fzero) (n : Nat) : fpow a n ≠ fzero := by
  induction n with
  | zero => exact F.zero_ne_one.symm
  | succ k ih => rw [fpow]; exact mul_ne_zero ih ha

theorem fsign_succ (i : Nat) : (fsign (i + 1) : K) = -ᶠ(fsign i) := by
  unfold fsign
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [h, h1, neg_neg]

theorem fsign_mul_self (i : Nat) : (fsign i : K) *ᶠ fsign i = fone := by
  unfold fsign
  split
  · exact mul_one fone
  · rw [neg_mul_neg, mul_one]

-- Finite sums over 0 .. n-1
def sumRange : Nat → (Nat → K) → K
  | 0, _ => fzero
  | n + 1, f => sumRange n f +ᶠ f n

theorem sumRange_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => (fzero : K)) = fzero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih, add_zero]

theorem sumRange_add (n : Nat) (f g : Nat → K) :
    sumRange n (fun i => f i +ᶠ g i) = sumRange n f +ᶠ sumRange n g := by
  induction n with
  | zero => simp [sumRange, add_zero]
  | succ k ih =>
    simp only [sumRange, ih]
    rw [F.add_assoc, ← F.add_assoc (sumRange k g) (f k), F.add_comm (sumRange k g) (f k),
        F.add_assoc (f k), ← F.add_assoc (sumRange k f)]

theorem sumRange_neg (n : Nat) (f : Nat → K) :
    sumRange n (fun i => -ᶠ(f i)) = -ᶠ(sumRange n f) := by
  induction n with
  | zero => simp [sumRange, neg_zero]
  | succ k ih => simp only [sumRange, ih, neg_add]

theorem sumRange_mul_left (n : Nat) (c : K) (f : Nat → K) :
    sumRange n (fun i => c *ᶠ f i) = c *ᶠ sumRange n f := by
  induction n with
  | zero => simp [sumRange, mul_zero]
  | succ k ih => simp only [sumRange, ih, F.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → K) (c : K) :
    sumRange n (fun i => f i *ᶠ c) = sumRange n f *ᶠ c := by
  induction n with
  | zero => simp [sumRange, zero_mul]
  | succ k ih => simp only [sumRange, ih, add_mul]

theorem sumRange_succ_zero (n : Nat) (f : Nat → K) :
    sumRange (n + 1) f = f 0 +ᶠ sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange, F.zero_add, add_zero]
  | succ k ih =>
    rw [sumRange, ih, sumRange, F.add_assoc]

theorem sumRange_extend {m n : Nat} (hmn : m ≤ n) {f : Nat → K}
    (hz : ∀ i, m ≤ i → i < n → f i = fzero) :
    sumRange n f = sumRange m f := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm; rfl
  | succ k ih =>
    by_cases h : m = k + 1
    · subst h; rfl
    · have hmk : m ≤ k := by omega
      rw [sumRange, hz k hmk (Nat.lt_succ_self k), add_zero]
      exact ih hmk (fun i h1 h2 => hz i h1 (Nat.lt_succ_of_lt h2))

theorem sumRange_single {n k : Nat} (hk : k < n) (f : Nat → K)
    (hz : ∀ i, i < n → i ≠ k → f i = fzero) :
    sumRange n f = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumRange]
    by_cases hkm : k = m
    · subst hkm
      have h0 : sumRange k f = fzero := by
        apply Eq.trans (b := sumRange k (fun _ => fzero))
        · exact sumRange_congr (fun i hi => hz i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
        · exact sumRange_zero k
      rw [h0, F.zero_add]
    · have hklt : k < m := by omega
      rw [hz m (Nat.lt_succ_self m) (Ne.symm hkm), add_zero]
      exact ih hklt (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)

theorem sumRange_comm (m n : Nat) (f : Nat → Nat → K) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumRange, sumRange_zero]
  | succ k ih =>
    simp only [sumRange, ih, sumRange_add]

theorem sumRange_rev (n : Nat) (f : Nat → K) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_succ_zero]
    have h1 : k + 1 - 1 - 0 = k := by omega
    rw [h1]
    have h2 : sumRange k (fun i => f (k + 1 - 1 - (i + 1))) = sumRange k (fun i => f (k - 1 - i)) := by
      apply sumRange_congr; intro i hi
      congr 1; omega
    rw [h2, ih, sumRange, F.add_comm]

theorem sumRange_nonpos {n : Nat} {f : Nat → K} (h : ∀ i, i < n → f i ≤ᶠ fzero) :
    sumRange n f ≤ᶠ fzero := by
  induction n with
  | zero => exact F.le_refl fzero
  | succ k ih =>
    rw [sumRange]
    exact add_nonpos (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- If every term is `≤ 0` and their sum is `0`, then EVERY term is `0`! -/
theorem sumRange_eq_zero_of_nonpos {n : Nat} {f : Nat → K}
    (hle : ∀ i, i < n → f i ≤ᶠ fzero) (hsum : sumRange n f = fzero) :
    ∀ i, i < n → f i = fzero := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [sumRange] at hsum
    have hs : sumRange k f ≤ᶠ fzero := sumRange_nonpos (fun i hi => hle i (Nat.lt_succ_of_lt hi))
    have hk : f k ≤ᶠ fzero := hle k (Nat.lt_succ_self k)
    have hfk0 : f k = fzero := by
      apply F.le_antisymm _ _ hk
      have h1 : fzero ≤ᶠ -ᶠ(sumRange k f) := neg_nonneg hs
      have h2 : -ᶠ(sumRange k f) = f k := neg_eq_of_add_eq_zero hsum
      rw [← h2]; exact h1
    have hs0 : sumRange k f = fzero := by
      rw [hfk0, add_zero] at hsum; exact hsum
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hfk0
    · exact ih (fun j hj => hle j (Nat.lt_succ_of_lt hj)) hs0 i (by omega)

-- Finite products over 0 .. n-1
def prodRange : Nat → (Nat → K) → K
  | 0, _ => fone
  | n + 1, f => prodRange n f *ᶠ f n

theorem prodRange_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    prodRange n f = prodRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem prodRange_mul (n : Nat) (f g : Nat → K) :
    prodRange n (fun i => f i *ᶠ g i) = prodRange n f *ᶠ prodRange n g := by
  induction n with
  | zero => simp [prodRange, mul_one]
  | succ k ih =>
    simp only [prodRange, ih]
    rw [F.mul_assoc (prodRange k f), ← F.mul_assoc (prodRange k g) (f k),
        F.mul_comm (prodRange k g) (f k), F.mul_assoc (f k), ← F.mul_assoc (prodRange k f)]

theorem prodRange_one (n : Nat) : prodRange n (fun _ => (fone : K)) = fone := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [prodRange, ih, mul_one]

theorem prodRange_pos {n : Nat} {f : Nat → K} (h : ∀ i, i < n → fzero <ᶠ f i) :
    fzero <ᶠ prodRange n f := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih =>
    rw [prodRange]
    exact F.mul_pos _ _ (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem prodRange_ne_zero {n : Nat} {f : Nat → K} (h : ∀ i, i < n → f i ≠ fzero) :
    prodRange n f ≠ fzero := by
  induction n with
  | zero => exact F.zero_ne_one.symm
  | succ k ih =>
    rw [prodRange]
    exact mul_ne_zero (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem prodRange_eq_zero_of_exists {n k : Nat} (hk : k < n) {f : Nat → K} (hz : f k = fzero) :
    prodRange n f = fzero := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [prodRange]
    by_cases hkm : k = m
    · subst hkm; rw [hz, mul_zero]
    · rw [ih (by omega), zero_mul]

/-! ## Univariate Polynomials over an Ordered Field -/

/-- A univariate polynomial over `K`, represented by its coefficient sequence `coeff : Nat → K`
    together with a proof of finite support. -/
structure Poly (K : Type) [OrderedField K] where
  coeff : Nat → K
  support : ∃ N : Nat, ∀ i : Nat, N ≤ i → coeff i = fzero

namespace Poly

@[ext]
theorem ext {p q : Poly K} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q; simp only [mk.injEq]; funext i; exact h i

def zero : Poly K := ⟨fun _ => fzero, ⟨0, fun _ _ => rfl⟩⟩

def const (c : K) : Poly K :=
  ⟨fun i => if i = 0 then c else fzero,
   ⟨1, fun i hi => by
      have hne : i ≠ 0 := by omega
      simp [hne]⟩⟩

def one : Poly K := const fone

def X : Poly K :=
  ⟨fun i => if i = 1 then fone else fzero,
   ⟨2, fun i hi => by
      have hne : i ≠ 1 := by omega
      simp [hne]⟩⟩

def add (p q : Poly K) : Poly K :=
  ⟨fun i => p.coeff i +ᶠ q.coeff i, by
    rcases p.support with ⟨Np, hp⟩
    rcases q.support with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun i hi => ?_⟩
    rw [hp i (Nat.le_trans (Nat.le_max_left _ _) hi),
        hq i (Nat.le_trans (Nat.le_max_right _ _) hi), add_zero]⟩

def neg (p : Poly K) : Poly K :=
  ⟨fun i => -ᶠ(p.coeff i), by
    rcases p.support with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp i hi, neg_zero]⟩

def sub (p q : Poly K) : Poly K := add p (neg q)

def smul (c : K) (p : Poly K) : Poly K :=
  ⟨fun i => c *ᶠ p.coeff i, by
    rcases p.support with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp i hi, mul_zero]⟩

def mul (p q : Poly K) : Poly K :=
  ⟨fun n => sumRange (n + 1) (fun i => p.coeff i *ᶠ q.coeff (n - i)), by
    rcases p.support with ⟨Np, hp⟩
    rcases q.support with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    apply Eq.trans (b := sumRange (n + 1) (fun _ => fzero))
    · apply sumRange_congr; intro i hi
      by_cases h1 : Np ≤ i
      · rw [hp i h1, zero_mul]
      · have h2 : Nq ≤ n - i := by omega
        rw [hq (n - i) h2, mul_zero]
    · exact sumRange_zero (n + 1)⟩

def pow (p : Poly K) : Nat → Poly K
  | 0 => one
  | n + 1 => mul (pow p n) p

def deriv (p : Poly K) : Poly K :=
  ⟨fun i => fofNat (i + 1) *ᶠ p.coeff (i + 1), by
    rcases p.support with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp (i + 1) (by omega), mul_zero]⟩

/-- Polynomial degree bound predicate: `DegLe p d` means all coefficients at index `> d` vanish. -/
def DegLe (p : Poly K) (d : Nat) : Prop :=
  ∀ i : Nat, d < i → p.coeff i = fzero

/-- `HasDeg p d` means `DegLe p d` and `p.coeff d ≠ 0`. -/
def HasDeg (p : Poly K) (d : Nat) : Prop :=
  DegLe p d ∧ p.coeff d ≠ fzero

/-- `IsMonic p d` means `DegLe p d` and `p.coeff d = 1`. -/
def IsMonic (p : Poly K) (d : Nat) : Prop :=
  DegLe p d ∧ p.coeff d = fone

theorem IsMonic.hasDeg {p : Poly K} {d : Nat} (h : IsMonic p d) : HasDeg p d :=
  ⟨h.1, by rw [h.2]; exact F.zero_ne_one.symm⟩

-- Ring identities for Poly K
theorem add_comm (p q : Poly K) : add p q = add q p := by
  ext i; exact F.add_comm _ _

theorem add_assoc (p q r : Poly K) : add (add p q) r = add p (add q r) := by
  ext i; exact F.add_assoc _ _ _

theorem zero_add (p : Poly K) : add zero p = p := by
  ext i; exact F.zero_add _

theorem add_zero_p (p : Poly K) : add p zero = p := by
  ext i; exact add_zero _

theorem add_left_neg_p (p : Poly K) : add (neg p) p = zero := by
  ext i; exact F.add_left_neg _

theorem add_right_neg_p (p : Poly K) : add p (neg p) = zero := by
  ext i; exact add_right_neg _

theorem sub_self_p (p : Poly K) : sub p p = zero := add_right_neg_p p

theorem mul_comm (p q : Poly K) : mul p q = mul q p := by
  ext n
  show sumRange (n + 1) (fun i => p.coeff i *ᶠ q.coeff (n - i)) =
       sumRange (n + 1) (fun i => q.coeff i *ᶠ p.coeff (n - i))
  rw [← sumRange_rev (n + 1) (fun i => q.coeff i *ᶠ p.coeff (n - i))]
  apply sumRange_congr; intro i hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, F.mul_comm]

theorem mul_add (p q r : Poly K) : mul p (add q r) = add (mul p q) (mul p r) := by
  ext n
  show sumRange (n + 1) (fun i => p.coeff i *ᶠ (q.coeff (n - i) +ᶠ r.coeff (n - i))) =
       sumRange (n + 1) (fun i => p.coeff i *ᶠ q.coeff (n - i)) +ᶠ
       sumRange (n + 1) (fun i => p.coeff i *ᶠ r.coeff (n - i))
  rw [← sumRange_add]
  apply sumRange_congr; intro i _
  exact F.mul_add _ _ _

theorem add_mul (p q r : Poly K) : mul (add p q) r = add (mul p r) (mul q r) := by
  rw [mul_comm, mul_add, mul_comm r p, mul_comm r q]

theorem mul_zero_p (p : Poly K) : mul p zero = zero := by
  ext n
  show sumRange (n + 1) (fun i => p.coeff i *ᶠ fzero) = fzero
  apply Eq.trans (b := sumRange (n + 1) (fun _ => fzero))
  · exact sumRange_congr (fun i _ => mul_zero _)
  · exact sumRange_zero (n + 1)

theorem zero_mul_p (p : Poly K) : mul zero p = zero := by
  rw [mul_comm]; exact mul_zero_p p

theorem const_mul (c : K) (p : Poly K) : mul (const c) p = smul c p := by
  ext n
  show sumRange (n + 1) (fun i => (if i = 0 then c else fzero) *ᶠ p.coeff (n - i)) = c *ᶠ p.coeff n
  rw [sumRange_single (k := 0) (Nat.zero_lt_succ n)]
  · simp
  · intro i _ hi; simp [hi, zero_mul]

theorem one_mul_p (p : Poly K) : mul one p = p := by
  rw [one, const_mul]
  ext i; exact F.one_mul _

theorem mul_one_p (p : Poly K) : mul p one = p := by
  rw [mul_comm]; exact one_mul_p p

theorem mul_neg_p (p q : Poly K) : mul p (neg q) = neg (mul p q) := by
  ext n
  show sumRange (n + 1) (fun i => p.coeff i *ᶠ (-ᶠq.coeff (n - i))) =
       -ᶠ(sumRange (n + 1) (fun i => p.coeff i *ᶠ q.coeff (n - i)))
  rw [← sumRange_neg]
  exact sumRange_congr (fun i _ => mul_neg _ _)

theorem neg_mul_p (p q : Poly K) : mul (neg p) q = neg (mul p q) := by
  rw [mul_comm, mul_neg_p, mul_comm]

theorem mul_sub_p (p q r : Poly K) : mul p (sub q r) = sub (mul p q) (mul p r) := by
  rw [sub, mul_add, mul_neg_p, sub]

theorem sub_mul_p (p q r : Poly K) : mul (sub p q) r = sub (mul p r) (mul q r) := by
  rw [mul_comm, mul_sub_p, mul_comm r p, mul_comm r q]

theorem mul_assoc (p q r : Poly K) : mul (mul p q) r = mul p (mul q r) := by
  ext n
  show sumRange (n + 1) (fun k =>
         sumRange (k + 1) (fun a => p.coeff a *ᶠ q.coeff (k - a)) *ᶠ r.coeff (n - k)) =
       sumRange (n + 1) (fun a =>
         p.coeff a *ᶠ sumRange (n - a + 1) (fun b => q.coeff b *ᶠ r.coeff (n - a - b)))
  have hL : sumRange (n + 1) (fun k =>
              sumRange (k + 1) (fun a => p.coeff a *ᶠ q.coeff (k - a)) *ᶠ r.coeff (n - k)) =
            sumRange (n + 1) (fun k =>
              sumRange (n + 1) (fun a =>
                if a ≤ k then (p.coeff a *ᶠ q.coeff (k - a)) *ᶠ r.coeff (n - k) else fzero)) := by
    apply sumRange_congr; intro k hk
    rw [← sumRange_mul_right]
    symm
    apply Eq.trans (b := sumRange (k + 1) (fun a =>
      if a ≤ k then (p.coeff a *ᶠ q.coeff (k - a)) *ᶠ r.coeff (n - k) else fzero))
    · exact sumRange_extend (m := k + 1) (by omega) (fun a ha _ => by
        have hnot : ¬ (a ≤ k) := by omega
        simp [hnot])
    · apply sumRange_congr; intro a ha
      have hle : a ≤ k := by omega
      simp [hle]
  rw [hL, sumRange_comm]
  apply sumRange_congr; intro a ha
  rw [← sumRange_mul_left]
  have hshift : ∀ m : Nat,
      sumRange (a + m) (fun k =>
        if a ≤ k then (p.coeff a *ᶠ q.coeff (k - a)) *ᶠ r.coeff (n - k) else fzero) =
      sumRange m (fun b =>
        p.coeff a *ᶠ (q.coeff b *ᶠ r.coeff (n - a - b))) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero, sumRange]
      apply Eq.trans (b := sumRange a (fun _ => fzero))
      · apply sumRange_congr; intro k hk
        have hnot : ¬ (a ≤ k) := by omega
        simp [hnot]
      · exact sumRange_zero a
    | succ m' ih =>
      rw [Nat.add_succ, sumRange, ih, sumRange]
      have hle : a ≤ a + m' := Nat.le_add_right a m'
      simp only [hle, ite_true]
      have hsub1 : a + m' - a = m' := by omega
      have hsub2 : n - (a + m') = n - a - m' := by omega
      rw [hsub1, hsub2, F.mul_assoc]
  have hn : n + 1 = a + (n - a + 1) := by omega
  rw [hn, hshift (n - a + 1)]

theorem smul_eq_const_mul (c : K) (p : Poly K) : smul c p = mul (const c) p :=
  (const_mul c p).symm

theorem smul_add (c : K) (p q : Poly K) : smul c (add p q) = add (smul c p) (smul c q) := by
  ext i; exact F.mul_add _ _ _

theorem smul_mul_left (c : K) (p q : Poly K) : mul (smul c p) q = smul c (mul p q) := by
  rw [smul_eq_const_mul, mul_assoc, ← smul_eq_const_mul]

theorem smul_mul_right (c : K) (p q : Poly K) : mul p (smul c q) = smul c (mul p q) := by
  rw [mul_comm, smul_mul_left, mul_comm]

theorem pow_add (p : Poly K) (m n : Nat) : pow p (m + n) = mul (pow p m) (pow p n) := by
  induction n with
  | zero => simp [pow, mul_one_p]
  | succ k ih => rw [Nat.add_succ, pow, ih, pow, mul_assoc]

theorem mul_X_coeff (p : Poly K) (n : Nat) :
    (mul X p).coeff n = if n = 0 then fzero else p.coeff (n - 1) := by
  show sumRange (n + 1) (fun i => (if i = 1 then fone else fzero) *ᶠ p.coeff (n - i)) = _
  cases n with
  | zero =>
    simp [sumRange, F.zero_add, zero_mul]
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [sumRange_single (k := 1) (by omega)]
    · simp [F.one_mul]
    · intro i _ hi; simp [hi, zero_mul]

theorem pow_X_coeff (k n : Nat) :
    (pow (X : Poly K) k).coeff n = if n = k then fone else fzero := by
  induction k generalizing n with
  | zero =>
    simp [pow, one, const]
  | succ m ih =>
    rw [pow, mul_comm, mul_X_coeff]
    cases n with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ih r]
      by_cases h : r = m
      · subst h; simp
      · have hne : r + 1 ≠ m + 1 := by omega
        simp [h]

-- Derivative rules
theorem deriv_const (c : K) : deriv (const c) = zero := by
  ext i
  show fofNat (i + 1) *ᶠ (if i + 1 = 0 then c else fzero) = fzero
  simp [mul_zero]

theorem deriv_one : deriv (one : Poly K) = zero := deriv_const fone

theorem deriv_X : deriv (X : Poly K) = one := by
  ext i
  cases i with
  | zero =>
    show fofNat 1 *ᶠ (if 1 = 1 then fone else fzero) = if 0 = 0 then fone else fzero
    simp [fofNat, F.zero_add, mul_one]
  | succ m =>
    show fofNat (m + 2) *ᶠ (if m + 2 = 1 then fone else fzero) = if m + 1 = 0 then fone else fzero
    have h1 : m + 2 ≠ 1 := by omega
    simp [h1, mul_zero]

theorem deriv_add (p q : Poly K) : deriv (add p q) = add (deriv p) (deriv q) := by
  ext i; exact F.mul_add _ _ _

theorem deriv_neg (p : Poly K) : deriv (neg p) = neg (deriv p) := by
  ext i; exact mul_neg _ _

theorem deriv_sub (p q : Poly K) : deriv (sub p q) = sub (deriv p) (deriv q) := by
  rw [sub, deriv_add, deriv_neg, sub]

theorem deriv_smul (c : K) (p : Poly K) : deriv (smul c p) = smul c (deriv p) := by
  ext i
  show fofNat (i + 1) *ᶠ (c *ᶠ p.coeff (i + 1)) = c *ᶠ (fofNat (i + 1) *ᶠ p.coeff (i + 1))
  rw [← F.mul_assoc, F.mul_comm (fofNat (i + 1)) c, F.mul_assoc]

/-- Product rule for formal polynomial derivatives over any ordered field. -/
theorem deriv_mul (p q : Poly K) : deriv (mul p q) = add (mul (deriv p) q) (mul p (deriv q)) := by
  ext n
  show fofNat (n + 1) *ᶠ sumRange (n + 2) (fun i => p.coeff i *ᶠ q.coeff (n + 1 - i)) =
       sumRange (n + 1) (fun i => (fofNat (i + 1) *ᶠ p.coeff (i + 1)) *ᶠ q.coeff (n - i)) +ᶠ
       sumRange (n + 1) (fun i => p.coeff i *ᶠ (fofNat (n - i + 1) *ᶠ q.coeff (n - i + 1)))
  rw [← sumRange_mul_left]
  have hsplit : sumRange (n + 2) (fun i => fofNat (n + 1) *ᶠ (p.coeff i *ᶠ q.coeff (n + 1 - i))) =
      sumRange (n + 2) (fun i => fofNat i *ᶠ (p.coeff i *ᶠ q.coeff (n + 1 - i))) +ᶠ
      sumRange (n + 2) (fun i => fofNat (n + 1 - i) *ᶠ (p.coeff i *ᶠ q.coeff (n + 1 - i))) := by
    rw [← sumRange_add]
    apply sumRange_congr; intro i hi
    have hsum : i + (n + 1 - i) = n + 1 := by omega
    have hf : (fofNat (n + 1) : K) = fofNat i +ᶠ fofNat (n + 1 - i) := by
      rw [← fofNat_add, hsum]
    rw [hf, SmoothingCore.add_mul]
  rw [hsplit]
  congr 1
  · rw [sumRange_succ_zero]
    simp only [fofNat, zero_mul, F.zero_add]
    apply sumRange_congr; intro i hi
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub, F.mul_assoc]
  · rw [sumRange]
    have h0 : n + 1 - (n + 1) = 0 := by omega
    rw [h0, fofNat, zero_mul, add_zero]
    apply sumRange_congr; intro i hi
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub, ← F.mul_assoc, F.mul_comm (fofNat (n - i + 1)) (p.coeff i), F.mul_assoc]

/-- Power rule: `(p^(m+1))' = (m+1) * p^m * p'`. -/
theorem deriv_pow (p : Poly K) (m : Nat) :
    deriv (pow p (m + 1)) = smul (fofNat (m + 1)) (mul (pow p m) (deriv p)) := by
  induction m with
  | zero =>
    simp only [pow, one_mul_p]
    rw [fofNat, fofNat, F.zero_add, smul_eq_const_mul, ← one, one_mul_p]
  | succ k ih =>
    rw [pow, deriv_mul, ih]
    rw [smul_mul_left, mul_assoc, mul_comm (deriv p) p, ← mul_assoc]
    ext i
    show fofNat (k + 1) *ᶠ (mul (pow p (k + 1)) (deriv p)).coeff i +ᶠ
         (mul (pow p (k + 1)) (deriv p)).coeff i =
         fofNat (k + 2) *ᶠ (mul (pow p (k + 1)) (deriv p)).coeff i
    have h2 : (fofNat (k + 2) : K) = fofNat (k + 1) +ᶠ fone := rfl
    rw [h2, SmoothingCore.add_mul, F.one_mul]

/-- In an ordered field (characteristic 0), `p' = 0` iff `p` is constant! -/
theorem deriv_eq_zero_iff (p : Poly K) : deriv p = zero ↔ p = const (p.coeff 0) := by
  constructor
  · intro h
    ext i
    cases i with
    | zero => simp [const]
    | succ m =>
      simp only [const, Nat.succ_ne_zero, ite_false]
      have hi : (deriv p).coeff m = fzero := congrArg (fun q => q.coeff m) h
      have hne : (fofNat (m + 1) : K) ≠ fzero := fofNat_ne_zero (Nat.succ_ne_zero m)
      rcases mul_eq_zero.mp hi with h0 | h0
      · exact absurd h0 hne
      · exact h0
  · intro h; rw [h, deriv_const]

-- Degree lemmas
theorem degLe_of_le {p : Poly K} {d1 d2 : Nat} (h1 : DegLe p d1) (hle : d1 ≤ d2) : DegLe p d2 :=
  fun i hi => h1 i (by omega)

theorem degLe_const (c : K) : DegLe (const c) 0 := by
  intro i hi
  have hne : i ≠ 0 := by omega
  simp [const, hne]

theorem degLe_X : DegLe (X : Poly K) 1 := by
  intro i hi
  have hne : i ≠ 1 := by omega
  simp [X, hne]

theorem degLe_add {p q : Poly K} {d : Nat} (hp : DegLe p d) (hq : DegLe q d) :
    DegLe (add p q) d := by
  intro i hi; show p.coeff i +ᶠ q.coeff i = fzero
  rw [hp i hi, hq i hi, add_zero]

theorem degLe_neg {p : Poly K} {d : Nat} (hp : DegLe p d) : DegLe (neg p) d := by
  intro i hi; show -ᶠ(p.coeff i) = fzero; rw [hp i hi, neg_zero]

theorem degLe_sub {p q : Poly K} {d : Nat} (hp : DegLe p d) (hq : DegLe q d) :
    DegLe (sub p q) d := degLe_add hp (degLe_neg hq)

theorem degLe_smul {p : Poly K} {d : Nat} (c : K) (hp : DegLe p d) : DegLe (smul c p) d := by
  intro i hi; show c *ᶠ p.coeff i = fzero; rw [hp i hi, mul_zero]

theorem degLe_mul {p q : Poly K} {dp dq : Nat} (hp : DegLe p dp) (hq : DegLe q dq) :
    DegLe (mul p q) (dp + dq) := by
  intro n hn
  show sumRange (n + 1) (fun i => p.coeff i *ᶠ q.coeff (n - i)) = fzero
  apply Eq.trans (b := sumRange (n + 1) (fun _ => fzero))
  · apply sumRange_congr; intro i hi
    by_cases h1 : dp < i
    · rw [hp i h1, zero_mul]
    · have h2 : dq < n - i := by omega
      rw [hq (n - i) h2, mul_zero]
  · exact sumRange_zero (n + 1)

theorem mul_coeff_top {p q : Poly K} {dp dq : Nat} (hp : DegLe p dp) (hq : DegLe q dq) :
    (mul p q).coeff (dp + dq) = p.coeff dp *ᶠ q.coeff dq := by
  show sumRange (dp + dq + 1) (fun i => p.coeff i *ᶠ q.coeff (dp + dq - i)) = _
  rw [sumRange_single (k := dp) (by omega)]
  · have hsub : dp + dq - dp = dq := by omega
    rw [hsub]
  · intro i hi hne
    by_cases h1 : dp < i
    · rw [hp i h1, zero_mul]
    · have h2 : dq < dp + dq - i := by omega
      rw [hq (dp + dq - i) h2, mul_zero]

theorem hasDeg_mul {p q : Poly K} {dp dq : Nat} (hp : HasDeg p dp) (hq : HasDeg q dq) :
    HasDeg (mul p q) (dp + dq) :=
  ⟨degLe_mul hp.1 hq.1, by rw [mul_coeff_top hp.1 hq.1]; exact mul_ne_zero hp.2 hq.2⟩

theorem isMonic_mul {p q : Poly K} {dp dq : Nat} (hp : IsMonic p dp) (hq : IsMonic q dq) :
    IsMonic (mul p q) (dp + dq) :=
  ⟨degLe_mul hp.1 hq.1, by rw [mul_coeff_top hp.1 hq.1, hp.2, hq.2, mul_one]⟩

theorem degLe_pow {p : Poly K} {d : Nat} (hp : DegLe p d) (m : Nat) :
    DegLe (pow p m) (m * d) := by
  induction m with
  | zero =>
    rw [pow, Nat.zero_mul]; exact degLe_const fone
  | succ k ih =>
    rw [pow, Nat.succ_mul]
    exact degLe_mul ih hp

theorem isMonic_pow {p : Poly K} {d : Nat} (hp : IsMonic p d) (m : Nat) :
    IsMonic (pow p m) (m * d) := by
  induction m with
  | zero =>
    rw [pow, Nat.zero_mul]; exact ⟨degLe_const fone, rfl⟩
  | succ k ih =>
    rw [pow, Nat.succ_mul]
    exact isMonic_mul ih hp

theorem degLe_deriv {p : Poly K} {d : Nat} (hp : DegLe p (d + 1)) :
    DegLe (deriv p) d := by
  intro i hi
  show fofNat (i + 1) *ᶠ p.coeff (i + 1) = fzero
  rw [hp (i + 1) (by omega), mul_zero]

theorem eq_zero_of_degLe_zero {p : Poly K} (hd : DegLe p 0) (h0 : p.coeff 0 = fzero) :
    p = zero := by
  ext i
  cases i with
  | zero => exact h0
  | succ m => exact hd (m + 1) (Nat.succ_pos m)

/-- Every nonzero polynomial has an exact degree `d`. -/
theorem exists_hasDeg {p : Poly K} (hp : p ≠ zero) : ∃ d : Nat, HasDeg p d := by
  rcases p.support with ⟨N, hN⟩
  have haux : ∀ m : Nat, (∀ i, m ≤ i → p.coeff i = fzero) → ∃ d : Nat, HasDeg p d := by
    intro m
    induction m with
    | zero =>
      intro hz
      exfalso; apply hp; ext i; exact hz i (Nat.zero_le i)
    | succ k ih =>
      intro hz
      by_cases hck : p.coeff k = fzero
      · exact ih (fun i hi => by
          by_cases hik : i = k
          · subst hik; exact hck
          · exact hz i (by omega))
      · exact ⟨k, ⟨fun i hi => hz i (by omega), hck⟩⟩
  exact haux N hN

/-- Integral domain property for `Poly K`. -/
theorem mul_eq_zero_p {p q : Poly K} (h : mul p q = zero) : p = zero ∨ q = zero := by
  by_cases hp : p = zero
  · exact Or.inl hp
  · by_cases hq : q = zero
    · exact Or.inr hq
    · exfalso
      rcases exists_hasDeg hp with ⟨dp, hdp⟩
      rcases exists_hasDeg hq with ⟨dq, hdq⟩
      have htop := (hasDeg_mul hdp hdq).2
      rw [h] at htop
      exact htop rfl

theorem hasDeg_unique {p : Poly K} {d1 d2 : Nat} (h1 : HasDeg p d1) (h2 : HasDeg p d2) :
    d1 = d2 := by
  apply Classical.byContradiction; intro hne
  by_cases hlt : d1 < d2
  · exact h2.2 (h1.1 d2 hlt)
  · exact h1.2 (h2.1 d1 (by omega))

-- Evaluation of polynomials
def evalBound (p : Poly K) (N : Nat) (x : K) : K :=
  sumRange (N + 1) (fun i => p.coeff i *ᶠ fpow x i)

theorem evalBound_eq {p : Poly K} {N1 N2 : Nat} (h1 : ∀ i, N1 < i → p.coeff i = fzero)
    (h2 : ∀ i, N2 < i → p.coeff i = fzero) (x : K) :
    evalBound p N1 x = evalBound p N2 x := by
  unfold evalBound
  by_cases hle : N1 ≤ N2
  · symm
    exact sumRange_extend (by omega) (fun i hi _ => by rw [h1 i (by omega), zero_mul])
  · exact sumRange_extend (by omega) (fun i hi _ => by rw [h2 i (by omega), zero_mul])

noncomputable def eval (p : Poly K) (x : K) : K :=
  evalBound p (Classical.choose p.support) x

theorem eval_eq_evalBound {p : Poly K} {N : Nat} (hN : DegLe p N) (x : K) :
    eval p x = evalBound p N x := by
  unfold eval
  have hs := Classical.choose_spec p.support
  exact evalBound_eq (fun i hi => hs i (by omega)) hN x

theorem eval_zero (x : K) : eval (zero : Poly K) x = fzero := by
  rw [eval_eq_evalBound (N := 0) (fun _ _ => rfl)]
  show fzero +ᶠ (fzero *ᶠ fone) = fzero
  rw [zero_mul, add_zero]

theorem eval_const (c x : K) : eval (const c) x = c := by
  rw [eval_eq_evalBound (N := 0) (degLe_const c)]
  show fzero +ᶠ ((if 0 = 0 then c else fzero) *ᶠ fone) = c
  simp [F.zero_add, mul_one]

theorem eval_one (x : K) : eval (one : Poly K) x = fone := eval_const fone x

theorem eval_X (x : K) : eval (X : Poly K) x = x := by
  rw [eval_eq_evalBound (N := 1) degLe_X]
  show (fzero +ᶠ ((if 0 = 1 then fone else fzero) *ᶠ fone)) +ᶠ
       ((if 1 = 1 then fone else fzero) *ᶠ (fone *ᶠ x)) = x
  simp [zero_mul, F.zero_add, F.one_mul]

theorem eval_at_zero (p : Poly K) : eval p fzero = p.coeff 0 := by
  rcases p.support with ⟨N, hN⟩
  rw [eval_eq_evalBound (N := N) (fun i hi => hN i (by omega))]
  unfold evalBound
  rw [sumRange_single (k := 0) (Nat.zero_lt_succ N)]
  · simp [fpow, mul_one]
  · intro i _ hi
    cases i with
    | zero => contradiction
    | succ m => rw [fpow_zero_succ, mul_zero]

theorem eval_add (p q : Poly K) (x : K) : eval (add p q) x = eval p x +ᶠ eval q x := by
  rcases p.support with ⟨Np, hp⟩
  rcases q.support with ⟨Nq, hq⟩
  let M := max Np Nq
  have hpM : DegLe p M := fun i hi => hp i (by omega)
  have hqM : DegLe q M := fun i hi => hq i (by omega)
  rw [eval_eq_evalBound (degLe_add hpM hqM), eval_eq_evalBound hpM, eval_eq_evalBound hqM]
  unfold evalBound
  rw [← sumRange_add]
  apply sumRange_congr; intro i _
  exact SmoothingCore.add_mul _ _ _

theorem eval_neg (p : Poly K) (x : K) : eval (neg p) x = -ᶠ(eval p x) := by
  rcases p.support with ⟨N, hN⟩
  have hM : DegLe p N := fun i hi => hN i (by omega)
  rw [eval_eq_evalBound (degLe_neg hM), eval_eq_evalBound hM]
  unfold evalBound
  rw [← sumRange_neg]
  apply sumRange_congr; intro i _
  exact neg_mul _ _

theorem eval_sub (p q : Poly K) (x : K) : eval (sub p q) x = eval p x -ᶠ eval q x := by
  rw [sub, eval_add, eval_neg]

theorem eval_smul (c : K) (p : Poly K) (x : K) : eval (smul c p) x = c *ᶠ eval p x := by
  rcases p.support with ⟨N, hN⟩
  have hM : DegLe p N := fun i hi => hN i (by omega)
  rw [eval_eq_evalBound (degLe_smul c hM), eval_eq_evalBound hM]
  unfold evalBound
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro i _
  exact F.mul_assoc _ _ _

theorem eval_mul (p q : Poly K) (x : K) : eval (mul p q) x = eval p x *ᶠ eval q x := by
  rcases p.support with ⟨Np, hp⟩
  rcases q.support with ⟨Nq, hq⟩
  have hpM : DegLe p Np := fun i hi => hp i (by omega)
  have hqM : DegLe q Nq := fun i hi => hq i (by omega)
  rw [eval_eq_evalBound (degLe_mul hpM hqM), eval_eq_evalBound hpM, eval_eq_evalBound hqM]
  unfold evalBound
  rw [← sumRange_mul_right]
  have hR : sumRange (Np + 1) (fun i =>
              (p.coeff i *ᶠ fpow x i) *ᶠ sumRange (Nq + 1) (fun j => q.coeff j *ᶠ fpow x j)) =
            sumRange (Np + 1) (fun i =>
              sumRange (Nq + 1) (fun j => (p.coeff i *ᶠ q.coeff j) *ᶠ fpow x (i + j))) := by
    apply sumRange_congr; intro i _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro j _
    rw [fpow_add]
    rw [F.mul_assoc (p.coeff i), ← F.mul_assoc (fpow x i) (q.coeff j),
        F.mul_comm (fpow x i) (q.coeff j), F.mul_assoc (q.coeff j), ← F.mul_assoc (p.coeff i)]
  rw [hR]
  have hL : sumRange (Np + Nq + 1) (fun n => (mul p q).coeff n *ᶠ fpow x n) =
            sumRange (Np + Nq + 1) (fun n =>
              sumRange (Np + 1) (fun i =>
                if i ≤ n then (p.coeff i *ᶠ q.coeff (n - i)) *ᶠ fpow x n else fzero)) := by
    apply sumRange_congr; intro n hn
    show sumRange (n + 1) (fun i => p.coeff i *ᶠ q.coeff (n - i)) *ᶠ fpow x n = _
    rw [← sumRange_mul_right]
    have h1 : sumRange (Np + Nq + 1) (fun i =>
                if i ≤ n then (p.coeff i *ᶠ q.coeff (n - i)) *ᶠ fpow x n else fzero) =
              sumRange (n + 1) (fun i => (p.coeff i *ᶠ q.coeff (n - i)) *ᶠ fpow x n) := by
      apply Eq.trans (b := sumRange (n + 1) (fun i =>
        if i ≤ n then (p.coeff i *ᶠ q.coeff (n - i)) *ᶠ fpow x n else fzero))
      · exact sumRange_extend (m := n + 1) (by omega) (fun i hi _ => by
          have hnot : ¬ (i ≤ n) := by omega
          simp [hnot])
      · apply sumRange_congr; intro i hi
        have hle : i ≤ n := by omega
        simp [hle]
    have h2 : sumRange (Np + Nq + 1) (fun i =>
                if i ≤ n then (p.coeff i *ᶠ q.coeff (n - i)) *ᶠ fpow x n else fzero) =
              sumRange (Np + 1) (fun i =>
                if i ≤ n then (p.coeff i *ᶠ q.coeff (n - i)) *ᶠ fpow x n else fzero) := by
      exact sumRange_extend (m := Np + 1) (by omega) (fun i hi _ => by
        split
        · rw [hpM i (by omega), zero_mul, zero_mul]
        · rfl)
    rw [← h1, h2]
  rw [hL, sumRange_comm]
  apply sumRange_congr; intro i hi
  have hshift : ∀ m : Nat,
      sumRange (i + m) (fun n =>
        if i ≤ n then (p.coeff i *ᶠ q.coeff (n - i)) *ᶠ fpow x n else fzero) =
      sumRange m (fun j => (p.coeff i *ᶠ q.coeff j) *ᶠ fpow x (i + j)) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero, sumRange]
      apply Eq.trans (b := sumRange i (fun _ => fzero))
      · apply sumRange_congr; intro n hn
        have hnot : ¬ (i ≤ n) := by omega
        simp [hnot]
      · exact sumRange_zero i
    | succ m' ih =>
      rw [Nat.add_succ, sumRange, ih, sumRange]
      have hle : i ≤ i + m' := Nat.le_add_right i m'
      simp only [hle, ite_true]
      have hsub : i + m' - i = m' := by omega
      rw [hsub]
  have htot : Np + Nq + 1 = i + (Np + Nq + 1 - i) := by omega
  rw [htot, hshift]
  exact sumRange_extend (m := Nq + 1) (by omega) (fun j hj _ => by
    rw [hqM j (by omega), mul_zero, zero_mul])

theorem eval_pow (p : Poly K) (m : Nat) (x : K) : eval (pow p m) x = fpow (eval p x) m := by
  induction m with
  | zero => exact eval_one x
  | succ k ih => rw [pow, eval_mul, ih, fpow]

-- Polynomial Euclidean division
/-- Existence of polynomial Euclidean division `f = g * H + R` with `R = 0 ∨ deg R < dg`. -/
theorem divMod_exists (f g : Poly K) {dg : Nat} (hg : HasDeg g dg) :
    ∃ H R : Poly K, f = add (mul g H) R ∧ (R = zero ∨ ∃ dr, dr < dg ∧ DegLe R dr) := by
  rcases f.support with ⟨Nf, hNf⟩
  have haux : ∀ m : Nat, ∀ p : Poly K, DegLe p m →
      ∃ H R : Poly K, p = add (mul g H) R ∧ (R = zero ∨ ∃ dr, dr < dg ∧ DegLe R dr) := by
    intro m
    induction m with
    | zero =>
      intro p hp
      by_cases hdg : dg = 0
      · subst hdg
        let c := p.coeff 0 /ᶠ g.coeff 0
        refine ⟨const c, zero, ?_, Or.inl rfl⟩
        rw [add_zero_p, mul_comm, const_mul]
        ext i
        cases i with
        | zero =>
          show p.coeff 0 = (p.coeff 0 /ᶠ g.coeff 0) *ᶠ g.coeff 0
          rw [div_mul_cancel hg.2]
        | succ k =>
          rw [hp (k + 1) (Nat.succ_pos k)]
          show fzero = c *ᶠ g.coeff (k + 1)
          rw [hg.1 (k + 1) (Nat.succ_pos k), mul_zero]
      · refine ⟨zero, p, ?_, Or.inr ⟨0, by omega, hp⟩⟩
        rw [mul_zero_p, zero_add]
    | succ k ih =>
      intro p hp
      by_cases hlt : k + 1 < dg
      · refine ⟨zero, p, ?_, Or.inr ⟨k + 1, hlt, hp⟩⟩
        rw [mul_zero_p, zero_add]
      · let s := k + 1 - dg
        let c := p.coeff (k + 1) /ᶠ g.coeff dg
        let term := smul c (pow (X : Poly K) s)
        let p' := sub p (mul g term)
        have hp' : DegLe p' k := by
          intro i hi
          show p.coeff i +ᶠ (-ᶠ(mul g term).coeff i) = fzero
          have hm : (mul g term).coeff i = c *ᶠ (if s ≤ i then g.coeff (i - s) else fzero) := by
            rw [smul_mul_right]
            show c *ᶠ sumRange (i + 1) (fun j => g.coeff j *ᶠ (pow (X : Poly K) s).coeff (i - j)) = _
            congr 1
            by_cases hsi : s ≤ i
            · simp only [hsi, ite_true]
              rw [sumRange_single (k := i - s) (by omega)]
              · have hsub : i - (i - s) = s := by omega
                rw [hsub, pow_X_coeff]; simp [mul_one]
              · intro j hj hne
                rw [pow_X_coeff]
                have hne2 : i - j ≠ s := by omega
                simp [hne2, mul_zero]
            · simp only [hsi, ite_false]
              apply Eq.trans (b := sumRange (i + 1) (fun _ => fzero))
              · apply sumRange_congr; intro j hj
                rw [pow_X_coeff]
                have hne2 : i - j ≠ s := by omega
                simp [hne2, mul_zero]
              · exact sumRange_zero (i + 1)
          rw [hm]
          by_cases hik : i = k + 1
          · subst hik
            have hsi : s ≤ k + 1 := by omega
            have hsub : k + 1 - s = dg := by omega
            simp only [hsi, ite_true, hsub]
            show p.coeff (k + 1) +ᶠ (-ᶠ((p.coeff (k + 1) /ᶠ g.coeff dg) *ᶠ g.coeff dg)) = fzero
            rw [div_mul_cancel hg.2, add_right_neg]
          · have hgt : k + 1 < i := by omega
            rw [hp i hgt, F.zero_add]
            by_cases hsi : s ≤ i
            · simp only [hsi, ite_true]
              rw [hg.1 (i - s) (by omega), mul_zero, neg_zero]
            · simp only [hsi, ite_false, mul_zero, neg_zero]
        rcases ih p' hp' with ⟨H', R', hEq', hR'⟩
        refine ⟨add term H', R', ?_, hR'⟩
        rw [mul_add, add_assoc, ← hEq']
        ext i
        show p.coeff i = (mul g term).coeff i +ᶠ (p.coeff i +ᶠ (-ᶠ(mul g term).coeff i))
        rw [F.add_comm (p.coeff i), ← F.add_assoc, add_right_neg, F.zero_add]
  exact haux Nf f (fun i hi => hNf i (by omega))

/-- Uniqueness of polynomial Euclidean division `f = g * H + R` with `R = 0 ∨ deg R < dg`. -/
theorem divMod_unique {f g H1 R1 H2 R2 : Poly K} {dg : Nat} (hg : HasDeg g dg)
    (heq1 : f = add (mul g H1) R1) (hR1 : R1 = zero ∨ ∃ dr, dr < dg ∧ DegLe R1 dr)
    (heq2 : f = add (mul g H2) R2) (hR2 : R2 = zero ∨ ∃ dr, dr < dg ∧ DegLe R2 dr) :
    H1 = H2 ∧ R1 = R2 := by
  have hdiff : mul g (sub H1 H2) = sub R2 R1 := by
    rw [mul_sub_p]
    ext i
    have h1 : (mul g H1).coeff i +ᶠ R1.coeff i = (mul g H2).coeff i +ᶠ R2.coeff i :=
      congrArg (fun p => p.coeff i) (heq1.symm.trans heq2)
    show (mul g H1).coeff i -ᶠ (mul g H2).coeff i = R2.coeff i -ᶠ R1.coeff i
    apply add_right_cancel (c := (mul g H2).coeff i +ᶠ R1.coeff i)
    calc ((mul g H1).coeff i -ᶠ (mul g H2).coeff i) +ᶠ ((mul g H2).coeff i +ᶠ R1.coeff i)
        = (mul g H1).coeff i +ᶠ R1.coeff i := by
            rw [← F.add_assoc, F.add_assoc ((mul g H1).coeff i), F.add_left_neg, add_zero]
      _ = (mul g H2).coeff i +ᶠ R2.coeff i := h1
      _ = (R2.coeff i -ᶠ R1.coeff i) +ᶠ ((mul g H2).coeff i +ᶠ R1.coeff i) := by
            rw [F.add_comm ((mul g H2).coeff i) (R1.coeff i), ← F.add_assoc,
                F.add_assoc (R2.coeff i), F.add_left_neg, add_zero, F.add_comm (R2.coeff i)]
  have hH : sub H1 H2 = zero := by
    apply Classical.byContradiction; intro hne
    rcases exists_hasDeg hne with ⟨dh, hdh⟩
    have hprod := hasDeg_mul hg hdh
    have hRdeg : ∀ i, dg ≤ i → (sub R2 R1).coeff i = fzero := by
      intro i hi
      have h1 : R1.coeff i = fzero := by
        rcases hR1 with rfl | ⟨dr, hdr, hle⟩
        · rfl
        · exact hle i (by omega)
      have h2 : R2.coeff i = fzero := by
        rcases hR2 with rfl | ⟨dr, hdr, hle⟩
        · rfl
        · exact hle i (by omega)
      show R2.coeff i +ᶠ (-ᶠR1.coeff i) = fzero
      rw [h1, h2, neg_zero, add_zero]
    have hc := hRdeg (dg + dh) (Nat.le_add_right dg dh)
    rw [← hdiff] at hc
    exact hprod.2 hc
  have hH12 : H1 = H2 := by
    ext i; exact sub_eq_zero.mp (congrArg (fun p => p.coeff i) hH)
  have hR12 : R1 = R2 := by
    rw [hH12] at heq1
    ext i
    have h := congrArg (fun p => p.coeff i) (heq1.symm.trans heq2)
    exact add_left_cancel h
  exact ⟨hH12, hR12⟩

/-- Factor theorem: `eval p r = 0` iff `(X - const r)` divides `p`. -/
theorem factor_theorem (p : Poly K) (r : K) :
    eval p r = fzero ↔ ∃ q : Poly K, p = mul (sub X (const r)) q := by
  constructor
  · intro hev
    have hlin : HasDeg (sub (X : Poly K) (const r)) 1 := by
      refine ⟨degLe_sub degLe_X (degLe_of_le (degLe_const r) (Nat.zero_le 1)), ?_⟩
      show (X : Poly K).coeff 1 +ᶠ (-ᶠ(const r).coeff 1) ≠ fzero
      simp [X, const, neg_zero, add_zero]
      exact F.zero_ne_one.symm
    rcases divMod_exists p (sub X (const r)) hlin with ⟨q, rem, hEq, hrem⟩
    have hrem_const : rem = const (rem.coeff 0) := by
      rcases hrem with rfl | ⟨dr, hdr, hle⟩
      · ext i; cases i <;> rfl
      · have hdr0 : dr = 0 := by omega
        subst hdr0
        ext i
        cases i with
        | zero => rfl
        | succ m =>
          simp only [const, Nat.succ_ne_zero, ite_false]
          exact hle (m + 1) (Nat.succ_pos m)
    have hrem0 : rem.coeff 0 = fzero := by
      have h1 := congrArg (fun s => eval s r) hEq
      rw [hev, eval_add, eval_mul, eval_sub, eval_X, eval_const, sub_self, zero_mul,
          F.zero_add, hrem_const, eval_const] at h1
      exact h1.symm
    have hrem_zero : rem = zero := by
      rw [hrem_const, hrem0]
      ext i; cases i <;> rfl
    rw [hrem_zero, add_zero_p] at hEq
    exact ⟨q, hEq⟩
  · rintro ⟨q, rfl⟩
    rw [eval_mul, eval_sub, eval_X, eval_const, sub_self, zero_mul]

/-- If `deg p ≤ d + 1` and `p = (X - r) * q`, then `deg q ≤ d`. -/
theorem degLe_of_mul_linear {p q : Poly K} {r : K} {d : Nat}
    (hp : DegLe p (d + 1)) (heq : p = mul (sub X (const r)) q) : DegLe q d := by
  apply Classical.byContradiction; intro hnot
  have hqne : q ≠ zero := by
    intro h0; subst h0; apply hnot; intro i _; rfl
  rcases exists_hasDeg hqne with ⟨dq, hdq⟩
  have hdg_gt : d < dq := by
    apply Classical.byContradiction; intro hle
    apply hnot
    exact degLe_of_le hdq.1 (by omega)
  have hlin : HasDeg (sub (X : Poly K) (const r)) 1 := by
    refine ⟨degLe_sub degLe_X (degLe_of_le (degLe_const r) (Nat.zero_le 1)), ?_⟩
    show (X : Poly K).coeff 1 +ᶠ (-ᶠ(const r).coeff 1) ≠ fzero
    simp [X, const, neg_zero, add_zero]; exact F.zero_ne_one.symm
  have hmul_deg := hasDeg_mul hlin hdq
  rw [← heq] at hmul_deg
  exact hmul_deg.2 (hp (1 + dq) (by omega))

/-- Root-count theorem: a polynomial of degree `≤ n` vanishing at `n + 1` pairwise distinct
    points must be identically zero! -/
theorem eq_zero_of_roots : ∀ (n : Nat) (p : Poly K) (x : Nat → K),
    DegLe p n →
    (∀ i j, i < n + 1 → j < n + 1 → i ≠ j → x i ≠ x j) →
    (∀ i, i < n + 1 → eval p (x i) = fzero) →
    p = zero := by
  intro n
  induction n with
  | zero =>
    intro p x hp _ hroots
    have h0 := hroots 0 (Nat.zero_lt_succ 0)
    have hp_const : p = const (p.coeff 0) := by
      ext i
      cases i with
      | zero => rfl
      | succ m =>
        simp only [const, Nat.succ_ne_zero, ite_false]
        exact hp (m + 1) (Nat.succ_pos m)
    rw [hp_const, eval_const] at h0
    exact eq_zero_of_degLe_zero hp h0
  | succ k ih =>
    intro p x hp hdist hroots
    rcases (factor_theorem p (x (k + 1))).mp (hroots (k + 1) (Nat.lt_succ_self (k + 1))) with ⟨q, hq⟩
    have hqdeg : DegLe q k := degLe_of_mul_linear hp hq
    have hqroots : ∀ i, i < k + 1 → eval q (x i) = fzero := by
      intro i hi
      have h1 := hroots i (Nat.lt_succ_of_lt hi)
      rw [hq, eval_mul, eval_sub, eval_X, eval_const] at h1
      have hne : x i -ᶠ x (k + 1) ≠ fzero := by
        intro h0
        exact hdist i (k + 1) (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self (k + 1)) (by omega)
          (sub_eq_zero.mp h0)
      rcases mul_eq_zero.mp h1 with h0 | h0
      · exact absurd h0 hne
      · exact h0
    have hq0 : q = zero := ih q x hqdeg
      (fun i j hi hj => hdist i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
      hqroots
    rw [hq, hq0, mul_zero_p]

/-- Double-root divisibility: if `eval p r = 0` and `eval (deriv p) r = 0`,
    then `(X - const r)^2` divides `p`. -/
theorem double_root_divides {p : Poly K} {r : K}
    (h0 : eval p r = fzero) (h1 : eval (deriv p) r = fzero) :
    ∃ q : Poly K, p = mul (pow (sub X (const r)) 2) q := by
  rcases (factor_theorem p r).mp h0 with ⟨q1, hq1⟩
  have hd : deriv p = add q1 (mul (sub X (const r)) (deriv q1)) := by
    rw [hq1, deriv_mul, deriv_sub, deriv_X, deriv_const]
    have hsub0 : sub (one : Poly K) zero = one := by
      ext i; show one.coeff i +ᶠ (-ᶠfzero) = one.coeff i; rw [neg_zero, add_zero]
    rw [hsub0, one_mul_p]
  have hq1_r : eval q1 r = fzero := by
    have he := congrArg (fun s => eval s r) hd
    rw [h1, eval_add, eval_mul, eval_sub, eval_X, eval_const, sub_self, zero_mul, add_zero] at he
    exact he.symm
  rcases (factor_theorem q1 r).mp hq1_r with ⟨q2, hq2⟩
  refine ⟨q2, ?_⟩
  rw [hq1, hq2, ← mul_assoc]
  congr 1
  simp [pow, one_mul_p]

end Poly
end FieldBasics
end SmoothingCore
