/-! The rule of the kernel world.py, written in Lean and proven correct there. Lean 4.36, no libraries.

A proof of the kernel is data: cuts, and at each leaf a sum of products. `check` calculates whether it is right, and
`refuted` says: what `check` accepts can't all hold at the same time, in any ordered field K, for example the real numbers.
So for each single proof Lean's own small kernel only has to calculate `check ... = true`. Nothing in this file is assumed:
`#print axioms` at the end of every file made from it shows on what it rests. The plan: docs/design/55-one-judge.md -/
open Lean.Grind
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Rule
section
attribute [local instance] Semiring.natCast Ring.intCast
/-- a formula, as data -/
abbrev E := CommRing.Expr
/-- which number each letter is -/
abbrev V (K : Type) := CommRing.Context K
/-- both formulas multiply out to the same polynomial -/
noncomputable def same (a b : E) : Bool := a.toPoly_k.beq' b.toPoly_k
theorem same_ok {K : Type} [CommRing K] (v : V K) {a b : E} (h : same a b = true) : a.denote v = b.denote v := by
  have h2 : a.toPoly_k = b.toPoly_k := by simpa [same] using h
  apply CommRing.Expr.eq_of_toPoly_eq
  rw [← CommRing.Expr.toPoly_k_eq_toPoly, ← CommRing.Expr.toPoly_k_eq_toPoly, h2]; simp

/-! ### equations -/
/-- the sum of factor * law -/
def comb : List (E × E) → E
  | [] => .num 0
  | (f, l) :: t => .add (.mul f l) (comb t)
/-- all these laws hold: each is zero -/
def Laws {K : Type} [CommRing K] (v : V K) : List (E × E) → Prop
  | [] => True
  | (_, l) :: t => l.denote v = 0 ∧ Laws v t
/-- the sum of c * F^2 -/
def squares : List (Nat × E) → E
  | [] => .num 0
  | (c, f) :: t => .add (.mul (.natCast c) (.mul f f)) (squares t)
/-- every F with c > 0 is zero -/
def AllZero {K : Type} [CommRing K] (v : V K) : List (Nat × E) → Prop
  | [] => True
  | (c, f) :: t => (0 < c → f.denote v = 0) ∧ AllZero v t
theorem comb_zero {K : Type} [CommRing K] (v : V K) : ∀ L, Laws v L → (comb L).denote v = 0
  | [], _ => by show (OfNat.ofNat 0 : K) = 0; rfl
  | (f, l) :: t, h => by
    have h1 := comb_zero v t h.2
    show f.denote v * l.denote v + (comb t).denote v = 0
    rw [h1, h.1]; grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem cancel {n : Nat} {a : K} (p : 0 < n) (h : (n : K)*a = 0) : a = 0 := by
  have q : (0 : K) < n := OrderedRing.pos_natCast_of_pos n p
  rcases Std.lt_trichotomy a 0 with c | c | c
  · have := OrderedRing.mul_pos q (show (0 : K) < -a by grind); grind
  · exact c
  · have := OrderedRing.mul_pos q c; grind
/-- an equation from equations: n*g = sum of factor*law, n > 0 -/
theorem equation (v : V K) (n : Nat) (g : E) (L : List (E × E)) (p : 0 < n) (c : same (.mul (.natCast n) g) (comb L) = true) (h : Laws v L) : g.denote v = 0 := by
  have e := same_ok v c
  rw [comb_zero v L h] at e
  exact cancel p e
/-- laws that contradict each other: n = sum of factor*law, n > 0 -/
theorem contradiction (v : V K) (n : Nat) (L : List (E × E)) (p : 0 < n) (c : same (.natCast n) (comb L) = true) (h : Laws v L) : False := by
  have e : (n : K) = _ := same_ok v c
  rw [comb_zero v L h] at e
  have q : (0 : K) < n := OrderedRing.pos_natCast_of_pos n p
  grind
theorem squares_nonneg (v : V K) : ∀ S, 0 ≤ (squares S).denote v
  | [] => by show (0 : K) ≤ OfNat.ofNat 0; exact Std.le_refl _
  | (c, f) :: t => by
    have h1 := squares_nonneg v t
    show (0 : K) ≤ (c : K)*(f.denote v * f.denote v) + (squares t).denote v
    have q : (0 : K) ≤ c := OrderedRing.natCast_nonneg
    have s : 0 ≤ (f.denote v)^2 := OrderedRing.sq_nonneg
    have m := OrderedRing.mul_nonneg q s
    grind
theorem squares_zero (v : V K) : ∀ S, (squares S).denote v = 0 → AllZero v S
  | [], _ => trivial
  | (c, f) :: t, h => by
    have h1 := squares_nonneg v t
    have h : (c : K)*(f.denote v * f.denote v) + (squares t).denote v = 0 := h
    have q : (0 : K) ≤ c := OrderedRing.natCast_nonneg
    have s : 0 ≤ (f.denote v)^2 := OrderedRing.sq_nonneg
    have m := OrderedRing.mul_nonneg q s
    have z : (squares t).denote v = 0 := by grind
    have y : (c : K)*(f.denote v)^2 = 0 := by grind
    refine ⟨fun p => ?_, squares_zero v t z⟩
    have x := cancel p y
    rcases Std.lt_trichotomy (f.denote v) 0 with a | a | a
    · have := OrderedRing.mul_pos (show (0 : K) < -(f.denote v) by grind) (show (0 : K) < -(f.denote v) by grind); grind
    · exact a
    · have := OrderedRing.mul_pos a a; grind
/-- a sum of c*F^2 that is zero: every F with c > 0 is zero -/
theorem sum_of_squares (v : V K) (S : List (Nat × E)) (L : List (E × E)) (c : same (squares S) (comb L) = true) (h : Laws v L) : AllZero v S :=
  squares_zero v S (by rw [same_ok v c, comb_zero v L h])

/-! ### inequalities, ranges and cuts -/
/-- c * (the product of these known things, by their numbers) * s^2 -/
structure Term where
  c : Nat
  at_ : List Nat
  sq : Option E
/-- a proof by cases. At a leaf an identity: sum of terms = sum of factor * equation. At a cut either 0 ≤ e or 0 ≤ -e -/
inductive Tree where
  | leaf (T : List Term) (F : List E)
  | cut (e : E) (a b : Tree)
/-- what isn't below zero (true: it is above zero) -/
abbrev Known := List (E × Bool)
def item (P : Known) (i : Nat) : E := match P[i]? with | some p => p.1 | none => .num 0
def above (P : Known) (i : Nat) : Bool := match P[i]? with | some p => p.2 | none => false
def prod (P : Known) : List Nat → E
  | [] => .num 1
  | i :: t => .mul (item P i) (prod P t)
def allAbove (P : Known) : List Nat → Bool
  | [] => true
  | i :: t => above P i && allAbove P t
def square : Option E → E
  | none => .num 1
  | some s => .mul s s
def Term.e (P : Known) (t : Term) : E := .mul (.natCast t.c) (.mul (prod P t.at_) (square t.sq))
/-- is this term above zero for sure? -/
def Term.sure (P : Known) (t : Term) : Bool := Nat.blt 0 t.c && (allAbove P t.at_ && t.sq.isNone)
def sum (P : Known) : List Term → E
  | [] => .num 0
  | t :: r => .add (t.e P) (sum P r)
def anySure (P : Known) : List Term → Bool
  | [] => false
  | t :: r => t.sure P || anySure P r
def pair : List E → List E → List (E × E)
  | f :: F, q :: Q => (f, q) :: pair F Q
  | _, _ => []
noncomputable def check (Q : List E) : Known → Tree → Bool
  | P, .leaf T F => anySure P T && same (sum P T) (comb (pair F Q))
  | P, .cut e a b => check Q (P ++ [(e, false)]) a && check Q (P ++ [(.neg e, false)]) b
/-- everything on the list is what it is said to be -/
def Holds (v : V K) : Known → Prop
  | [] => True
  | p :: P => (match p.2 with | true => 0 < p.1.denote v | false => 0 ≤ p.1.denote v) ∧ Holds v P
/-- these are zero -/
def Zeros (v : V K) : List E → Prop
  | [] => True
  | q :: Q => q.denote v = 0 ∧ Zeros v Q
/-- each of these formulas multiplies out to nothing -/
noncomputable def nothing : List E → Bool
  | [] => true
  | e :: L => same e (.num 0) && nothing L
theorem zeros (v : V K) : ∀ L, nothing L = true → Zeros v L
  | [], _ => trivial
  | e :: L, h => by
    simp only [nothing, Bool.and_eq_true] at h
    exact ⟨(same_ok v h.1).trans (show (OfNat.ofNat 0 : K) = 0 from rfl), zeros v L h.2⟩
theorem one_above : (0 : K) < 1 := OrderedRing.zero_lt_one
theorem item_ok (v : V K) : ∀ (P : Known) (i : Nat), Holds v P → 0 ≤ (item P i).denote v ∧ (above P i = true → 0 < (item P i).denote v)
  | [], i, _ => ⟨by show (0 : K) ≤ OfNat.ofNat 0; exact Std.le_refl _, by intro h; simp [above] at h⟩
  | (e, true) :: P, 0, h => ⟨Std.le_of_lt h.1, fun _ => h.1⟩
  | (e, false) :: P, 0, h => ⟨h.1, by intro s; simp [above] at s⟩
  | p :: P, i+1, h => by
    have r := item_ok v P i h.2
    simpa [item, above] using r
theorem prod_nonneg (v : V K) (P : Known) (h : Holds v P) : ∀ l, 0 ≤ (prod P l).denote v
  | [] => by show (0 : K) ≤ OfNat.ofNat 1; exact Std.le_of_lt one_above
  | i :: t => by
    show (0 : K) ≤ (item P i).denote v * (prod P t).denote v
    exact OrderedRing.mul_nonneg (item_ok v P i h).1 (prod_nonneg v P h t)
theorem prod_above (v : V K) (P : Known) (h : Holds v P) : ∀ l, allAbove P l = true → 0 < (prod P l).denote v
  | [], _ => by show (0 : K) < OfNat.ofNat 1; exact one_above
  | i :: t, a => by
    simp only [allAbove, Bool.and_eq_true] at a
    show (0 : K) < (item P i).denote v * (prod P t).denote v
    exact OrderedRing.mul_pos ((item_ok v P i h).2 a.1) (prod_above v P h t a.2)
theorem square_nonneg (v : V K) : ∀ s, 0 ≤ (square s).denote v
  | none => by show (0 : K) ≤ OfNat.ofNat 1; exact Std.le_of_lt one_above
  | some s => by
    show (0 : K) ≤ s.denote v * s.denote v
    have q : 0 ≤ (s.denote v)^2 := OrderedRing.sq_nonneg
    grind
theorem term_nonneg (v : V K) (P : Known) (h : Holds v P) (t : Term) : 0 ≤ (t.e P).denote v := by
  show (0 : K) ≤ (t.c : K) * ((prod P t.at_).denote v * (square t.sq).denote v)
  exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (OrderedRing.mul_nonneg (prod_nonneg v P h t.at_) (square_nonneg v t.sq))
theorem term_above (v : V K) (P : Known) (h : Holds v P) : ∀ t : Term, t.sure P = true → 0 < (t.e P).denote v
  | ⟨c, l, some s⟩, a => by simp [Term.sure] at a
  | ⟨c, l, none⟩, a => by
    simp only [Term.sure, Bool.and_eq_true] at a
    have c0 : 0 < c := by simpa [Nat.blt_eq] using a.1
    show (0 : K) < (c : K) * ((prod P l).denote v * OfNat.ofNat 1)
    exact OrderedRing.mul_pos (OrderedRing.pos_natCast_of_pos _ c0) (OrderedRing.mul_pos (prod_above v P h l a.2.1) one_above)
theorem sum_nonneg (v : V K) (P : Known) (h : Holds v P) : ∀ T, 0 ≤ (sum P T).denote v
  | [] => by show (0 : K) ≤ OfNat.ofNat 0; exact Std.le_refl _
  | t :: r => by
    have a := term_nonneg v P h t
    have b := sum_nonneg v P h r
    show 0 ≤ (t.e P).denote v + (sum P r).denote v
    grind
theorem sum_above (v : V K) (P : Known) (h : Holds v P) : ∀ T, anySure P T = true → 0 < (sum P T).denote v
  | [], s => by simp [anySure] at s
  | t :: r, s => by
    have a := term_nonneg v P h t
    have b := sum_nonneg v P h r
    show 0 < (t.e P).denote v + (sum P r).denote v
    simp only [anySure, Bool.or_eq_true] at s
    rcases s with s | s
    · have := term_above v P h t s; grind
    · have := sum_above v P h r s; grind
theorem laws_pair (v : V K) : ∀ (F Q : List E), Zeros v Q → Laws v (pair F Q)
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | f :: F, q :: Q, h => ⟨h.1, laws_pair v F Q h.2⟩
theorem holds_add (v : V K) (e : E) (g : 0 ≤ e.denote v) : ∀ P : Known, Holds v P → Holds v (P ++ [(e, false)])
  | [], _ => ⟨g, trivial⟩
  | _ :: P, h => ⟨h.1, holds_add v e g P h.2⟩
theorem flip {a : K} (h : a ≤ 0) : 0 ≤ -a := by grind
theorem flip_ {a : K} (h : a < 0) : 0 < -a := by grind
/-- the kernel's rule: what `check` accepts can't all hold -/
theorem refuted (v : V K) (Q : List E) (z : Zeros v Q) : ∀ (t : Tree) (P : Known), check Q P t = true → Holds v P → False
  | .leaf T F, P, c, h => by
    simp only [check, Bool.and_eq_true] at c
    have a := sum_above v P h T c.1
    rw [same_ok v c.2, comb_zero v _ (laws_pair v F Q z)] at a
    grind
  | .cut e a b, P, c, h => by
    simp only [check, Bool.and_eq_true] at c
    rcases Std.le_total (a := (0 : K)) (b := e.denote v) with g | g
    · exact refuted v Q z a _ c.1 (holds_add v e g P h)
    · exact refuted v Q z b _ c.2 (holds_add v (.neg e) (by show (0 : K) ≤ -(e.denote v); grind) P h)

/-! ### from n to n+1 (world.steps; docs/design/56-step-by-step.md)
The letters have values `a k` at each place k. `Moves v w m` with m = [(i, j), ...]: letter i has the value in w that letter j had in v. So S is what S_next was one place before -/
def look : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (i, j) :: t, x => bif Nat.beq i x then some j else look t x
/-- the same formula with other letters -/
def ren (m : List (Nat × Nat)) : E → E
  | .num k => .num k
  | .natCast k => .natCast k
  | .intCast k => .intCast k
  | .var i => .var (match look m i with | some j => j | none => i)
  | .neg a => .neg (ren m a)
  | .add a b => .add (ren m a) (ren m b)
  | .sub a b => .sub (ren m a) (ren m b)
  | .mul a b => .mul (ren m a) (ren m b)
  | .pow a k => .pow (ren m a) k
/-- every letter of this formula is on the list -/
def covers (m : List (Nat × Nat)) : E → Bool
  | .num _ | .natCast _ | .intCast _ => true
  | .var i => (look m i).isSome
  | .neg a | .pow a _ => covers m a
  | .add a b | .sub a b | .mul a b => covers m a && covers m b
def Moves {K : Type} (v w : V K) : List (Nat × Nat) → Prop
  | [] => True
  | (i, j) :: t => Lean.RArray.get w i = Lean.RArray.get v j ∧ Moves v w t
theorem look_ok {K : Type} (v w : V K) : ∀ (m : List (Nat × Nat)) (x j : Nat), Moves v w m → look m x = some j → Lean.RArray.get w x = Lean.RArray.get v j
  | [], _, _, _, h => by simp [look] at h
  | (i, j) :: t, x, y, h, e => by
    simp only [look] at e
    cases b : Nat.beq i x with
    | true => rw [b] at e; simp at e; have := Nat.eq_of_beq_eq_true b; subst this; subst e; exact h.1
    | false => rw [b] at e; exact look_ok v w t x y h.2 e
theorem renamed {K : Type} [CommRing K] (v w : V K) (m : List (Nat × Nat)) (h : Moves v w m) : ∀ e : E, covers m e = true → e.denote w = (ren m e).denote v
  | .num _, _ | .natCast _, _ | .intCast _, _ => rfl
  | .var i, c => by
    simp only [covers] at c
    cases e : look m i with
    | none => rw [e] at c; simp at c
    | some j => simp only [ren, e]; exact look_ok v w m i j h e
  | .neg a, c => by show -(a.denote w) = -((ren m a).denote v); rw [renamed v w m h a c]
  | .pow a k, c => by show (a.denote w)^k = ((ren m a).denote v)^k; rw [renamed v w m h a c]
  | .add a b, c => by
    simp only [covers, Bool.and_eq_true] at c
    show a.denote w + b.denote w = (ren m a).denote v + (ren m b).denote v; rw [renamed v w m h a c.1, renamed v w m h b c.2]
  | .sub a b, c => by
    simp only [covers, Bool.and_eq_true] at c
    show a.denote w - b.denote w = (ren m a).denote v - (ren m b).denote v; rw [renamed v w m h a c.1, renamed v w m h b c.2]
  | .mul a b, c => by
    simp only [covers, Bool.and_eq_true] at c
    show a.denote w * b.denote w = (ren m a).denote v * (ren m b).denote v; rw [renamed v w m h a c.1, renamed v w m h b c.2]
/-- n counts, so it is never below its start. lo: n - start, f: the law for the start, g: the law n_next = n + 1 -/
theorem counted (a : Nat → V K) (m : List (Nat × Nat)) (mv : ∀ k, Moves (a k) (a (k+1)) m) (lo f g : E) (c0 : same lo f = true) (c1 : same (ren m lo) (.add (.add lo g) (.num 1)) = true) (c : covers m lo = true)
    (h0 : f.denote (a 0) = 0) (hg : ∀ k, g.denote (a k) = 0) : ∀ k, 0 ≤ lo.denote (a k)
  | 0 => by rw [same_ok (a 0) c0, h0]; exact Std.le_refl _
  | k+1 => by
    have i := counted a m mv lo f g c0 c1 c h0 hg k
    have o := one_above (K := K)
    rw [renamed (a k) (a (k+1)) m (mv k) lo c, same_ok (a k) c1]
    show (0 : K) ≤ (lo.denote (a k) + g.denote (a k)) + OfNat.ofNat 1
    rw [hg k]; grind
theorem counted_next (v : V K) (lo lo2 g : E) (c : same lo2 (.add lo g) = true) (h : 0 ≤ lo.denote v) (hg : g.denote v = 0) : 0 ≤ lo2.denote v := by
  rw [same_ok v c]; show (0 : K) ≤ lo.denote v + g.denote v; rw [hg]; grind
/-- out of the two refuted opposites, or out of one, the claim itself -/
theorem claim_eq {v : V K} {e : E} (h : e.denote v < 0 → False) (g : (CommRing.Expr.mul (.num (-1)) e).denote v < 0 → False) : e.denote v = 0 := by
  have g : (-1 : K) * e.denote v < 0 → False := g
  rcases Std.lt_trichotomy (e.denote v) 0 with c | c | c
  · exact (h c).elim
  · exact c
  · exact (g (by grind)).elim
theorem claim_le {v : V K} {e : E} (g : (CommRing.Expr.mul (.num (-1)) e).denote v < 0 → False) : e.denote v ≤ 0 := by
  have g : (-1 : K) * e.denote v < 0 → False := g
  rcases Std.lt_trichotomy (e.denote v) 0 with c | c | c
  · exact Std.le_of_lt c
  · rw [c]; exact Std.le_refl _
  · exact (g (by grind)).elim
theorem claim_lt {v : V K} {e : E} (g : (CommRing.Expr.mul (.num (-1)) e).denote v ≤ 0 → False) : e.denote v < 0 := by
  have g : (-1 : K) * e.denote v ≤ 0 → False := g
  rcases Std.lt_trichotomy (e.denote v) 0 with c | c | c
  · exact c
  · exact (g (by rw [c]; grind)).elim
  · exact (g (by grind)).elim
end
end Rule
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

-- always 823543*t_^5*y^2 - 1647086*t_^6*y + 823543*t_^7 - 12500*y^7 = 823543*t_^5*y^2 - 1647086*t_^6*y + 823543*t_^7 - 12500*y^7
-- the letters: 0 = t_, 1 = y
theorem r1_ask1 (v : Rule.V K)
 : CommRing.Expr.denote v (.add (.add (.add (.add (.mul (.mul (.num 823543) (.pow (.var 0) 5)) (.pow (.var 1) 2)) (.mul (.num (-1)) (.mul (.mul (.num 1647086) (.pow (.var 0) 6)) (.var 1)))) (.mul (.num 823543) (.pow (.var 0) 7))) (.mul (.num (-1)) (.mul (.num 12500) (.pow (.var 1) 7)))) (.mul (.num (-1)) (.add (.add (.add (.mul (.mul (.num 823543) (.pow (.var 0) 5)) (.pow (.var 1) 2)) (.mul (.num (-1)) (.mul (.mul (.num 1647086) (.pow (.var 0) 6)) (.var 1)))) (.mul (.num 823543) (.pow (.var 0) 7))) (.mul (.num (-1)) (.mul (.num 12500) (.pow (.var 1) 7)))))) = 0 :=
  Rule.equation v 1 (.add (.add (.add (.add (.mul (.mul (.num 823543) (.pow (.var 0) 5)) (.pow (.var 1) 2)) (.mul (.num (-1)) (.mul (.mul (.num 1647086) (.pow (.var 0) 6)) (.var 1)))) (.mul (.num 823543) (.pow (.var 0) 7))) (.mul (.num (-1)) (.mul (.num 12500) (.pow (.var 1) 7)))) (.mul (.num (-1)) (.add (.add (.add (.mul (.mul (.num 823543) (.pow (.var 0) 5)) (.pow (.var 1) 2)) (.mul (.num (-1)) (.mul (.mul (.num 1647086) (.pow (.var 0) 6)) (.var 1)))) (.mul (.num 823543) (.pow (.var 0) 7))) (.mul (.num (-1)) (.mul (.num 12500) (.pow (.var 1) 7)))))) [] (by decide) (by decide +kernel) trivial

-- always -500*y^5 - 1400*y^4 - 2940*y^3 - 5488*y^2 - 9604*y + 16807 = -500*y^5 - 1400*y^4 - 2940*y^3 - 5488*y^2 - 9604*y + 16807
-- the letters: 0 = y
theorem r2_ask1 (v : Rule.V K)
 : CommRing.Expr.denote v (.add (.add (.add (.add (.add (.add (.mul (.num (-500)) (.pow (.var 0) 5)) (.mul (.num (-1)) (.mul (.num 1400) (.pow (.var 0) 4)))) (.mul (.num (-1)) (.mul (.num 2940) (.pow (.var 0) 3)))) (.mul (.num (-1)) (.mul (.num 5488) (.pow (.var 0) 2)))) (.mul (.num (-1)) (.mul (.num 9604) (.var 0)))) (.num 16807)) (.mul (.num (-1)) (.add (.add (.add (.add (.add (.mul (.num (-500)) (.pow (.var 0) 5)) (.mul (.num (-1)) (.mul (.num 1400) (.pow (.var 0) 4)))) (.mul (.num (-1)) (.mul (.num 2940) (.pow (.var 0) 3)))) (.mul (.num (-1)) (.mul (.num 5488) (.pow (.var 0) 2)))) (.mul (.num (-1)) (.mul (.num 9604) (.var 0)))) (.num 16807)))) = 0 :=
  Rule.equation v 1 (.add (.add (.add (.add (.add (.add (.mul (.num (-500)) (.pow (.var 0) 5)) (.mul (.num (-1)) (.mul (.num 1400) (.pow (.var 0) 4)))) (.mul (.num (-1)) (.mul (.num 2940) (.pow (.var 0) 3)))) (.mul (.num (-1)) (.mul (.num 5488) (.pow (.var 0) 2)))) (.mul (.num (-1)) (.mul (.num 9604) (.var 0)))) (.num 16807)) (.mul (.num (-1)) (.add (.add (.add (.add (.add (.mul (.num (-500)) (.pow (.var 0) 5)) (.mul (.num (-1)) (.mul (.num 1400) (.pow (.var 0) 4)))) (.mul (.num (-1)) (.mul (.num 2940) (.pow (.var 0) 3)))) (.mul (.num (-1)) (.mul (.num 5488) (.pow (.var 0) 2)))) (.mul (.num (-1)) (.mul (.num 9604) (.var 0)))) (.num 16807)))) [] (by decide) (by decide +kernel) trivial

-- always ((((((500 * ((911 / 1000))^5) + (1400 * ((911 / 1000))^4)) + (2940 * ((911 / 1000))^3)) + (5488 * ((911 / 1000))^2)) + (9604 * (911 / 1000))) - 16807) < 0
-- the letters: none
theorem r3_ask1_1 (v : Rule.V K)
  -- the opposite of the claim
  (h0 : CommRing.Expr.denote v (.num 4656619099649) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [0], none⟩, ⟨4656619099649, [], none⟩] [])
  [((.neg (.num 4656619099649)), false)] (by decide +kernel) ⟨(Rule.flip (a := CommRing.Expr.denote v (.num 4656619099649)) h0), trivial⟩

-- always 0 < ((((((500 * ((912 / 1000))^5) + (1400 * ((912 / 1000))^4)) + (2940 * ((912 / 1000))^3)) + (5488 * ((912 / 1000))^2)) + (9604 * (912 / 1000))) - 16807)
-- the letters: none
theorem r4_ask1_1 (v : Rule.V K)
  -- the opposite of the claim
  (h0 : CommRing.Expr.denote v (.num 7464566321) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [0], none⟩, ⟨7464566321, [], none⟩] [])
  [((.neg (.num 7464566321)), false)] (by decide +kernel) ⟨(Rule.flip (a := CommRing.Expr.denote v (.num 7464566321)) h0), trivial⟩

-- always 0 < (((((2500 * (y)^4) + (5600 * (y)^3)) + (8820 * (y)^2)) + (10976 * y)) + 9604)
-- the letters: 0 = y
theorem r5_ask1_1 (v : Rule.V K)
  -- y from 0 to 1
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- y from 0 to 1
  (r1 : 0 ≤ CommRing.Expr.denote v (.add (.num 1) (.mul (.num (-1)) (.var 0))))
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.add (.add (.add (.add (.mul (.num 2500) (.pow (.var 0) 4)) (.mul (.num 5600) (.pow (.var 0) 3))) (.mul (.num 8820) (.pow (.var 0) 2))) (.mul (.num 10976) (.var 0))) (.num 9604)))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨11516, [2], none⟩, ⟨17594528, [], some (.var 0)⟩, ⟨10862, [1, 2], none⟩, ⟨34484500, [], some (.mul (.mul (.num 1) (.var 0)) (.pow (.var 0) 2))⟩, ⟨11250400, [0, 1], some (.var 0)⟩, ⟨17165, [1, 1, 2], none⟩, ⟨8428000, [1, 1], some (.pow (.var 0) 2)⟩, ⟨379770972, [], none⟩] [])
  [((.var 0), false), ((.add (.num 1) (.mul (.num (-1)) (.var 0))), false), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.add (.add (.add (.add (.mul (.num 2500) (.pow (.var 0) 4)) (.mul (.num 5600) (.pow (.var 0) 3))) (.mul (.num 8820) (.pow (.var 0) 2))) (.mul (.num 10976) (.var 0))) (.num 9604))))), false)] (by decide +kernel) ⟨r0, r1, (Rule.flip h2), trivial⟩

-- always 1594323*x^9 + 3188646*q*x^7 - 3188646*x^8 - 3188646*q*x^6 + 1594323*q^2*x^5 + 1594323*x^7 = 1594323*x^9 + 3188646*q*x^7 - 3188646*x^8 - 3188646*q*x^6 + 1594323*q^2*x^5 + 1594323*x^7
-- the letters: 0 = x, 1 = q
theorem r6_ask1 (v : Rule.V K)
 : CommRing.Expr.denote v (.add (.add (.add (.add (.add (.add (.mul (.num 1594323) (.pow (.var 0) 9)) (.mul (.mul (.num 3188646) (.var 1)) (.pow (.var 0) 7))) (.mul (.num (-1)) (.mul (.num 3188646) (.pow (.var 0) 8)))) (.mul (.num (-1)) (.mul (.mul (.num 3188646) (.var 1)) (.pow (.var 0) 6)))) (.mul (.mul (.num 1594323) (.pow (.var 1) 2)) (.pow (.var 0) 5))) (.mul (.num 1594323) (.pow (.var 0) 7))) (.mul (.num (-1)) (.add (.add (.add (.add (.add (.mul (.num 1594323) (.pow (.var 0) 9)) (.mul (.mul (.num 3188646) (.var 1)) (.pow (.var 0) 7))) (.mul (.num (-1)) (.mul (.num 3188646) (.pow (.var 0) 8)))) (.mul (.num (-1)) (.mul (.mul (.num 3188646) (.var 1)) (.pow (.var 0) 6)))) (.mul (.mul (.num 1594323) (.pow (.var 1) 2)) (.pow (.var 0) 5))) (.mul (.num 1594323) (.pow (.var 0) 7))))) = 0 :=
  Rule.equation v 1 (.add (.add (.add (.add (.add (.add (.mul (.num 1594323) (.pow (.var 0) 9)) (.mul (.mul (.num 3188646) (.var 1)) (.pow (.var 0) 7))) (.mul (.num (-1)) (.mul (.num 3188646) (.pow (.var 0) 8)))) (.mul (.num (-1)) (.mul (.mul (.num 3188646) (.var 1)) (.pow (.var 0) 6)))) (.mul (.mul (.num 1594323) (.pow (.var 1) 2)) (.pow (.var 0) 5))) (.mul (.num 1594323) (.pow (.var 0) 7))) (.mul (.num (-1)) (.add (.add (.add (.add (.add (.mul (.num 1594323) (.pow (.var 0) 9)) (.mul (.mul (.num 3188646) (.var 1)) (.pow (.var 0) 7))) (.mul (.num (-1)) (.mul (.num 3188646) (.pow (.var 0) 8)))) (.mul (.num (-1)) (.mul (.mul (.num 3188646) (.var 1)) (.pow (.var 0) 6)))) (.mul (.mul (.num 1594323) (.pow (.var 1) 2)) (.pow (.var 0) 5))) (.mul (.num 1594323) (.pow (.var 0) 7))))) [] (by decide) (by decide +kernel) trivial

-- always 0 < ((((3645 * ((2411 / 10000))^3) - (19926 * ((2411 / 10000))^2)) + (14553 * (2411 / 10000))) - 2401)
-- the letters: none
theorem r7_ask1_1 (v : Rule.V K)
  -- the opposite of the claim
  (h0 : CommRing.Expr.denote v (.num 106032703099) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [0], none⟩, ⟨106032703099, [], none⟩] [])
  [((.neg (.num 106032703099)), false)] (by decide +kernel) ⟨(Rule.flip (a := CommRing.Expr.denote v (.num 106032703099)) h0), trivial⟩

-- always ((((((((19683 * ((3 / 5))^5) - (8748 * ((3 / 5))^4)) + (((17496 * q) - 5832) * ((3 / 5))^3)) + (((14580 * q) - 3780) * ((3 / 5))^2)) + (((((-5832) * (q)^2) + (11016 * q)) - 2352) * (3 / 5))) - (7452 * (q)^2)) + (7476 * q)) - 1372) < 0
-- the letters: 0 = q
theorem r8_ask1_1 (v : Rule.V K)
  -- q from 241/1000 to 2411/10000
  (r0 : 0 ≤ CommRing.Expr.denote v (.add (.mul (.num 1000) (.var 0)) (.num (-241))))
  -- q from 241/1000 to 2411/10000
  (r1 : 0 ≤ CommRing.Expr.denote v (.add (.num 2411) (.mul (.num 10000) (.mul (.num (-1)) (.var 0)))))
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.add (.add (.add (.add (.add (.add (.num 1240029) (.mul (.num 25) (.mul (.add (.mul (.num 17496) (.var 0)) (.num (-5832))) (.num 27)))) (.mul (.num 125) (.mul (.add (.mul (.num 14580) (.var 0)) (.num (-3780))) (.num 9)))) (.mul (.num 625) (.mul (.add (.add (.mul (.num (-5832)) (.pow (.var 0) 2)) (.mul (.num 11016) (.var 0))) (.num (-2352))) (.num 3)))) (.mul (.num 3125) (.mul (.num (-1)) (.mul (.num 7452) (.pow (.var 0) 2))))) (.mul (.num 3125) (.mul (.num 7476) (.var 0)))) (.mul (.num 3125) (.num (-1372))))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨110799307049590959200, [2], none⟩, ⟨3803869774794813443721, [2], none⟩, ⟨15783692011596736281, [1, 0, 2], none⟩, ⟨15783692011596736281, [0, 1, 2], none⟩, ⟨315739332729908156061, [0, 0, 2], none⟩, ⟨3540689747600, [2, 2], none⟩, ⟨363424219486563599136180000, [1], some (.var 0)⟩, ⟨22371702286253446620000, [1, 1], some (.var 0)⟩, ⟨866814612251112732040451600, [], none⟩] [])
  [((.add (.mul (.num 1000) (.var 0)) (.num (-241))), false), ((.add (.num 2411) (.mul (.num 10000) (.mul (.num (-1)) (.var 0)))), false), ((.neg (.mul (.num (-1)) (.add (.add (.add (.add (.add (.add (.num 1240029) (.mul (.num 25) (.mul (.add (.mul (.num 17496) (.var 0)) (.num (-5832))) (.num 27)))) (.mul (.num 125) (.mul (.add (.mul (.num 14580) (.var 0)) (.num (-3780))) (.num 9)))) (.mul (.num 625) (.mul (.add (.add (.mul (.num (-5832)) (.pow (.var 0) 2)) (.mul (.num 11016) (.var 0))) (.num (-2352))) (.num 3)))) (.mul (.num 3125) (.mul (.num (-1)) (.mul (.num 7452) (.pow (.var 0) 2))))) (.mul (.num 3125) (.mul (.num 7476) (.var 0)))) (.mul (.num 3125) (.num (-1372)))))), false)] (by decide +kernel) ⟨r0, r1, (Rule.flip h2), trivial⟩

-- always 0 < ((((((((19683 * ((13 / 20))^5) - (8748 * ((13 / 20))^4)) + (((17496 * q) - 5832) * ((13 / 20))^3)) + (((14580 * q) - 3780) * ((13 / 20))^2)) + (((((-5832) * (q)^2) + (11016 * q)) - 2352) * (13 / 20))) - (7452 * (q)^2)) + (7476 * q)) - 1372)
-- the letters: 0 = q
theorem r9_ask1_1 (v : Rule.V K)
  -- q from 241/1000 to 2411/10000
  (r0 : 0 ≤ CommRing.Expr.denote v (.add (.mul (.num 1000) (.var 0)) (.num (-241))))
  -- q from 241/1000 to 2411/10000
  (r1 : 0 ≤ CommRing.Expr.denote v (.add (.num 2411) (.mul (.num 10000) (.mul (.num (-1)) (.var 0)))))
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.add (.add (.add (.add (.add (.add (.num 2311127559) (.mul (.num 400) (.mul (.add (.mul (.num 17496) (.var 0)) (.num (-5832))) (.num 2197)))) (.mul (.num 8000) (.mul (.add (.mul (.num 14580) (.var 0)) (.num (-3780))) (.num 169)))) (.mul (.num 160000) (.mul (.add (.add (.mul (.num (-5832)) (.pow (.var 0) 2)) (.mul (.num 11016) (.var 0))) (.num (-2352))) (.num 13)))) (.mul (.num 3200000) (.mul (.num (-1)) (.mul (.num 7452) (.pow (.var 0) 2))))) (.mul (.num 3200000) (.mul (.num 7476) (.var 0)))) (.mul (.num 3200000) (.num (-1372)))))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨307088923021896418473252875, [2], none⟩, ⟨1274227896356416674162875, [1, 0, 2], none⟩, ⟨1274227896356416674162875, [0, 1, 2], none⟩, ⟨25489845179810310315930375, [0, 0, 2], none⟩, ⟨104179450244384064273722, [0, 2], none⟩, ⟨361862036192025871540749335973888000, [0], some (.var 0)⟩, ⟨294935377457164937077, [0, 0, 2], none⟩, ⟨20083015652673455465333870592000, [0, 1], some (.var 0)⟩, ⟨137263289176197772703892274374318365, [], none⟩] [])
  [((.add (.mul (.num 1000) (.var 0)) (.num (-241))), false), ((.add (.num 2411) (.mul (.num 10000) (.mul (.num (-1)) (.var 0)))), false), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.add (.add (.add (.add (.add (.add (.num 2311127559) (.mul (.num 400) (.mul (.add (.mul (.num 17496) (.var 0)) (.num (-5832))) (.num 2197)))) (.mul (.num 8000) (.mul (.add (.mul (.num 14580) (.var 0)) (.num (-3780))) (.num 169)))) (.mul (.num 160000) (.mul (.add (.add (.mul (.num (-5832)) (.pow (.var 0) 2)) (.mul (.num 11016) (.var 0))) (.num (-2352))) (.num 13)))) (.mul (.num 3200000) (.mul (.num (-1)) (.mul (.num 7452) (.pow (.var 0) 2))))) (.mul (.num 3200000) (.mul (.num 7476) (.var 0)))) (.mul (.num 3200000) (.num (-1372))))))), false)] (by decide +kernel) ⟨r0, r1, (Rule.flip h2), trivial⟩

-- always 0 < (((1863 * (q)^2) - (1869 * q)) + 343)
-- the letters: 0 = q
theorem r10_ask1_1 (v : Rule.V K)
  -- q from 241/1000 to 2411/10000
  (r0 : 0 ≤ CommRing.Expr.denote v (.add (.mul (.num 1000) (.var 0)) (.num (-241))))
  -- q from 241/1000 to 2411/10000
  (r1 : 0 ≤ CommRing.Expr.denote v (.add (.num 2411) (.mul (.num 10000) (.mul (.num (-1)) (.var 0)))))
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.add (.add (.mul (.num 1863) (.pow (.var 0) 2)) (.mul (.num (-1)) (.mul (.num 1869) (.var 0)))) (.num 343)))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨76942009915810, [2], none⟩, ⟨16716164651748900, [2], none⟩, ⟨69361679052900, [1, 0, 2], none⟩, ⟨69361679052900, [0, 1, 2], none⟩, ⟨1387521388854900, [0, 0, 2], none⟩, ⟨181244467410, [0, 2], none⟩, ⟨27902626062708483, [1], some (.var 0)⟩, ⟨5361859256247, [1, 1], some (.var 0)⟩, ⟨11408897991610000, [], none⟩] [])
  [((.add (.mul (.num 1000) (.var 0)) (.num (-241))), false), ((.add (.num 2411) (.mul (.num 10000) (.mul (.num (-1)) (.var 0)))), false), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.add (.add (.mul (.num 1863) (.pow (.var 0) 2)) (.mul (.num (-1)) (.mul (.num 1869) (.var 0)))) (.num 343))))), false)] (by decide +kernel) ⟨r0, r1, (Rule.flip h2), trivial⟩

-- always ((((1 / 2))^2 - (1 / 2)) + q) < 0
-- the letters: 0 = q
theorem r11_ask1_1 (v : Rule.V K)
  -- q from 241/1000 to 2411/10000
  (r0 : 0 ≤ CommRing.Expr.denote v (.add (.mul (.num 1000) (.var 0)) (.num (-241))))
  -- q from 241/1000 to 2411/10000
  (r1 : 0 ≤ CommRing.Expr.denote v (.add (.num 2411) (.mul (.num 10000) (.mul (.num (-1)) (.var 0)))))
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.add (.num (-1)) (.mul (.num 4) (.var 0)))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨43699, [2], none⟩, ⟨580810, [2], none⟩, ⟨2410, [1, 0, 2], none⟩, ⟨2410, [0, 1, 2], none⟩, ⟨48210, [0, 0, 2], none⟩, ⟨89, [0, 2], none⟩, ⟨4000, [1], some (.var 0)⟩, ⟨22250, [], none⟩] [])
  [((.add (.mul (.num 1000) (.var 0)) (.num (-241))), false), ((.add (.num 2411) (.mul (.num 10000) (.mul (.num (-1)) (.var 0)))), false), ((.neg (.mul (.num (-1)) (.add (.num (-1)) (.mul (.num 4) (.var 0))))), false)] (by decide +kernel) ⟨r0, r1, (Rule.flip h2), trivial⟩

-- always 0 < ((((3 / 5))^2 - (3 / 5)) + q)
-- the letters: 0 = q
theorem r12_ask1_1 (v : Rule.V K)
  -- q from 241/1000 to 2411/10000
  (r0 : 0 ≤ CommRing.Expr.denote v (.add (.mul (.num 1000) (.var 0)) (.num (-241))))
  -- q from 241/1000 to 2411/10000
  (r1 : 0 ≤ CommRing.Expr.denote v (.add (.num 2411) (.mul (.num 10000) (.mul (.num (-1)) (.var 0)))))
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.add (.num (-6)) (.mul (.num 25) (.var 0))))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨3345465600, [2], none⟩, ⟨13881600, [1, 0, 2], none⟩, ⟨13881600, [0, 1, 2], none⟩, ⟨277689600, [0, 0, 2], none⟩, ⟨173761, [0, 2], none⟩, ⟨1452025000, [0], some (.var 0)⟩, ⟨481, [0, 0, 2], none⟩, ⟨83636640, [], none⟩] [])
  [((.add (.mul (.num 1000) (.var 0)) (.num (-241))), false), ((.add (.num 2411) (.mul (.num 10000) (.mul (.num (-1)) (.var 0)))), false), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.add (.num (-6)) (.mul (.num 25) (.var 0)))))), false)] (by decide +kernel) ⟨r0, r1, (Rule.flip h2), trivial⟩

#print axioms r1_ask1
#print axioms r2_ask1
#print axioms r3_ask1_1
#print axioms r4_ask1_1
#print axioms r5_ask1_1
#print axioms r6_ask1
#print axioms r7_ask1_1
#print axioms r8_ask1_1
#print axioms r9_ask1_1
#print axioms r10_ask1_1
#print axioms r11_ask1_1
#print axioms r12_ask1_1
