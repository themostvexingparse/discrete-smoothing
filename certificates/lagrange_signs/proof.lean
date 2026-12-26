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

-- always -a0*x0 + a0*x1 = -a0*x0 + a0*x1
-- the letters: 0 = a0, 1 = x0, 2 = x1
theorem r1_ask1 (v : Rule.V K)
 : CommRing.Expr.denote v (.add (.add (.mul (.mul (.num (-1)) (.var 0)) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.num (-1)) (.add (.mul (.mul (.num (-1)) (.var 0)) (.var 1)) (.mul (.var 0) (.var 2))))) = 0 :=
  Rule.equation v 1 (.add (.add (.mul (.mul (.num (-1)) (.var 0)) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.num (-1)) (.add (.mul (.mul (.num (-1)) (.var 0)) (.var 1)) (.mul (.var 0) (.var 2))))) [] (by decide) (by decide +kernel) trivial

-- always 0 < (x1 * (x1 - x0))
-- the letters: 0 = x0, 1 = x1
theorem r2_ask1_1 (v : Rule.V K)
  -- h1
  (h0 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0)
  -- h2
  (h1 : CommRing.Expr.denote v (.add (.var 0) (.mul (.num (-1)) (.var 1))) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.mul (.var 1) (.add (.var 1) (.mul (.num (-1)) (.var 0)))))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [2], none⟩, ⟨1, [0, 1], none⟩, ⟨1, [1, 1], none⟩] [])
  [((.neg (.mul (.num (-1)) (.var 0))), true), ((.neg (.add (.var 0) (.mul (.num (-1)) (.var 1)))), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.mul (.var 1) (.add (.var 1) (.mul (.num (-1)) (.var 0))))))), false)] (by decide +kernel) ⟨(Rule.flip_ h0), (Rule.flip_ h1), (Rule.flip h2), trivial⟩

-- always ((-x0) * (x1 - x0)) < 0
-- the letters: 0 = x0, 1 = x1
theorem r3_ask1_1 (v : Rule.V K)
  -- h1
  (h0 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0)
  -- h2
  (h1 : CommRing.Expr.denote v (.add (.var 0) (.mul (.num (-1)) (.var 1))) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.mul (.num (-1)) (.var 0)) (.add (.var 1) (.mul (.num (-1)) (.var 0))))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [2], none⟩, ⟨1, [0, 1], none⟩] [])
  [((.neg (.mul (.num (-1)) (.var 0))), true), ((.neg (.add (.var 0) (.mul (.num (-1)) (.var 1)))), true), ((.neg (.mul (.num (-1)) (.mul (.mul (.num (-1)) (.var 0)) (.add (.var 1) (.mul (.num (-1)) (.var 0)))))), false)] (by decide +kernel) ⟨(Rule.flip_ h0), (Rule.flip_ h1), (Rule.flip h2), trivial⟩

-- always u0 <= 0
-- the letters: 0 = u0, 1 = w1
theorem r4_ask1_1 (v : Rule.V K)
  -- u0 from -inf to 0
  (r0 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)))
  -- h2
  (h1 : CommRing.Expr.denote v (.var 1) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [1, 2], none⟩, ⟨1, [0, 1], none⟩] [])
  [((.mul (.num (-1)) (.var 0)), false), ((.neg (.var 1)), true), ((.neg (.mul (.num (-1)) (.var 0))), true)] (by decide +kernel) ⟨r0, (Rule.flip_ h1), (Rule.flip_ h2), trivial⟩

-- always u0 >= 0
-- the letters: 0 = u1, 1 = u0, 2 = w0, 3 = w1
theorem r4_ask2_1 (v : Rule.V K)
  -- u1 from 0 to inf
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- u0 from -inf to 0
  (r1 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)))
  -- h1
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 2)) < 0)
  -- h2
  (h3 : CommRing.Expr.denote v (.var 3) < 0)
  -- h3
  (h4 : CommRing.Expr.denote v (.add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) = 0)
  -- the opposite of the claim
  (h5 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.var 1))) < 0) : False :=
  Rule.refuted v [(.add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))] ⟨h4, trivial⟩
  (.leaf [⟨1, [2, 4], none⟩, ⟨1, [0, 3], none⟩] [(.num (-1))])
  [((.var 0), false), ((.mul (.num (-1)) (.var 1)), false), ((.neg (.mul (.num (-1)) (.var 2))), true), ((.neg (.var 3)), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.var 1)))), true)] (by decide +kernel) ⟨r0, r1, (Rule.flip_ h2), (Rule.flip_ h3), (Rule.flip_ h5), trivial⟩

-- always u1 <= 0
-- the letters: 0 = u1, 1 = u0, 2 = w0, 3 = w1
theorem r5_ask1_1 (v : Rule.V K)
  -- u1 from 0 to inf
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- u0 from -inf to 0
  (r1 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)))
  -- h1
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 2)) < 0)
  -- h2
  (h3 : CommRing.Expr.denote v (.var 3) < 0)
  -- h3
  (h4 : CommRing.Expr.denote v (.add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) = 0)
  -- the opposite of the claim
  (h5 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0) : False :=
  Rule.refuted v [(.add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))] ⟨h4, trivial⟩
  (.leaf [⟨1, [3, 4], none⟩, ⟨1, [1, 2], none⟩] [(.num (-1))])
  [((.var 0), false), ((.mul (.num (-1)) (.var 1)), false), ((.neg (.mul (.num (-1)) (.var 2))), true), ((.neg (.var 3)), true), ((.neg (.mul (.num (-1)) (.var 0))), true)] (by decide +kernel) ⟨r0, r1, (Rule.flip_ h2), (Rule.flip_ h3), (Rule.flip_ h5), trivial⟩

-- always u1 >= 0
-- the letters: 0 = u1, 1 = w0
theorem r5_ask2_1 (v : Rule.V K)
  -- u1 from 0 to inf
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- h1
  (h1 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.var 0))) < 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [1, 2], none⟩, ⟨1, [0, 1], none⟩] [])
  [((.var 0), false), ((.neg (.mul (.num (-1)) (.var 1))), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.var 0)))), true)] (by decide +kernel) ⟨r0, (Rule.flip_ h1), (Rule.flip_ h2), trivial⟩

-- always a0*x0*x1^2 - a0*x0*x2^2 - a0*x0^2*x1 + a0*x0^2*x2 + a0*x1*x2^2 - a0*x1^2*x2 = a0*x0*x1^2 - a0*x0*x2^2 - a0*x0^2*x1 + a0*x0^2*x2 + a0*x1*x2^2 - a0*x1^2*x2
-- the letters: 0 = a0, 1 = x0, 2 = x1, 3 = x2
theorem r6_ask1 (v : Rule.V K)
 : CommRing.Expr.denote v (.add (.add (.add (.add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 2)) (.mul (.num (-1)) (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 2)))) (.mul (.num (-1)) (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)))) (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 2))) (.mul (.num (-1)) (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.var 3)))) (.mul (.num (-1)) (.add (.add (.add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 2)) (.mul (.num (-1)) (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 2)))) (.mul (.num (-1)) (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)))) (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 2))) (.mul (.num (-1)) (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.var 3)))))) = 0 :=
  Rule.equation v 1 (.add (.add (.add (.add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 2)) (.mul (.num (-1)) (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 2)))) (.mul (.num (-1)) (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)))) (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 2))) (.mul (.num (-1)) (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.var 3)))) (.mul (.num (-1)) (.add (.add (.add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 2)) (.mul (.num (-1)) (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 2)))) (.mul (.num (-1)) (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)))) (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 2))) (.mul (.num (-1)) (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.var 3)))))) [] (by decide) (by decide +kernel) trivial

-- always 0 < ((x1 * x2) * (x2 - x1))
-- the letters: 0 = x0, 1 = x1, 2 = x2
theorem r7_ask1_1 (v : Rule.V K)
  -- h1
  (h0 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0)
  -- h2
  (h1 : CommRing.Expr.denote v (.add (.var 0) (.mul (.num (-1)) (.var 1))) < 0)
  -- h3
  (h2 : CommRing.Expr.denote v (.add (.var 1) (.mul (.num (-1)) (.var 2))) < 0)
  -- the opposite of the claim
  (h3 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.mul (.mul (.var 1) (.var 2)) (.add (.var 2) (.mul (.num (-1)) (.var 1)))))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [3], none⟩, ⟨1, [0, 0, 2], none⟩, ⟨2, [0, 1, 2], none⟩, ⟨1, [0, 2, 2], none⟩, ⟨1, [1, 1, 2], none⟩, ⟨1, [1, 2, 2], none⟩] [])
  [((.neg (.mul (.num (-1)) (.var 0))), true), ((.neg (.add (.var 0) (.mul (.num (-1)) (.var 1)))), true), ((.neg (.add (.var 1) (.mul (.num (-1)) (.var 2)))), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.mul (.mul (.var 1) (.var 2)) (.add (.var 2) (.mul (.num (-1)) (.var 1))))))), false)] (by decide +kernel) ⟨(Rule.flip_ h0), (Rule.flip_ h1), (Rule.flip_ h2), (Rule.flip h3), trivial⟩

-- always (((-x0) * x2) * (x2 - x0)) < 0
-- the letters: 0 = x0, 1 = x1, 2 = x2
theorem r8_ask1_1 (v : Rule.V K)
  -- h1
  (h0 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0)
  -- h2
  (h1 : CommRing.Expr.denote v (.add (.var 0) (.mul (.num (-1)) (.var 1))) < 0)
  -- h3
  (h2 : CommRing.Expr.denote v (.add (.var 1) (.mul (.num (-1)) (.var 2))) < 0)
  -- the opposite of the claim
  (h3 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.mul (.mul (.num (-1)) (.var 0)) (.var 2)) (.add (.var 2) (.mul (.num (-1)) (.var 0))))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [3], none⟩, ⟨1, [0, 0, 1], none⟩, ⟨1, [0, 0, 2], none⟩, ⟨1, [0, 1, 1], none⟩, ⟨2, [0, 1, 2], none⟩, ⟨1, [0, 2, 2], none⟩] [])
  [((.neg (.mul (.num (-1)) (.var 0))), true), ((.neg (.add (.var 0) (.mul (.num (-1)) (.var 1)))), true), ((.neg (.add (.var 1) (.mul (.num (-1)) (.var 2)))), true), ((.neg (.mul (.num (-1)) (.mul (.mul (.mul (.num (-1)) (.var 0)) (.var 2)) (.add (.var 2) (.mul (.num (-1)) (.var 0)))))), false)] (by decide +kernel) ⟨(Rule.flip_ h0), (Rule.flip_ h1), (Rule.flip_ h2), (Rule.flip h3), trivial⟩

-- always 0 < ((x0 * x1) * (x1 - x0))
-- the letters: 0 = x0, 1 = x1
theorem r9_ask1_1 (v : Rule.V K)
  -- h1
  (h0 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0)
  -- h2
  (h1 : CommRing.Expr.denote v (.add (.var 0) (.mul (.num (-1)) (.var 1))) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.mul (.mul (.var 0) (.var 1)) (.add (.var 1) (.mul (.num (-1)) (.var 0)))))) ≤ 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [2], none⟩, ⟨1, [0, 0, 1], none⟩, ⟨1, [0, 1, 1], none⟩] [])
  [((.neg (.mul (.num (-1)) (.var 0))), true), ((.neg (.add (.var 0) (.mul (.num (-1)) (.var 1)))), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.mul (.mul (.var 0) (.var 1)) (.add (.var 1) (.mul (.num (-1)) (.var 0))))))), false)] (by decide +kernel) ⟨(Rule.flip_ h0), (Rule.flip_ h1), (Rule.flip h2), trivial⟩

-- always u0 <= 0
-- the letters: 0 = u0, 1 = w1
theorem r10_ask1_1 (v : Rule.V K)
  -- u0 from -inf to 0
  (r0 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)))
  -- h2
  (h1 : CommRing.Expr.denote v (.var 1) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [1, 2], none⟩, ⟨1, [0, 1], none⟩] [])
  [((.mul (.num (-1)) (.var 0)), false), ((.neg (.var 1)), true), ((.neg (.mul (.num (-1)) (.var 0))), true)] (by decide +kernel) ⟨r0, (Rule.flip_ h1), (Rule.flip_ h2), trivial⟩

-- always u0 >= 0
-- the letters: 0 = u2, 1 = u1, 2 = u0, 3 = w0, 4 = w1, 5 = w2
theorem r10_ask2_1 (v : Rule.V K)
  -- u2 from -inf to 0
  (r0 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)))
  -- u1 from 0 to inf
  (r1 : 0 ≤ CommRing.Expr.denote v (.var 1))
  -- u0 from -inf to 0
  (r2 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 2)))
  -- h1
  (h3 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 3)) < 0)
  -- h2
  (h4 : CommRing.Expr.denote v (.var 4) < 0)
  -- h3
  (h5 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 5)) < 0)
  -- h4
  (h6 : CommRing.Expr.denote v (.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 0) (.var 5))) = 0)
  -- the opposite of the claim
  (h7 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.var 2))) < 0) : False :=
  Rule.refuted v [(.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 0) (.var 5)))] ⟨h6, trivial⟩
  (.leaf [⟨1, [3, 6], none⟩, ⟨1, [1, 4], none⟩, ⟨1, [0, 5], none⟩] [(.num (-1))])
  [((.mul (.num (-1)) (.var 0)), false), ((.var 1), false), ((.mul (.num (-1)) (.var 2)), false), ((.neg (.mul (.num (-1)) (.var 3))), true), ((.neg (.var 4)), true), ((.neg (.mul (.num (-1)) (.var 5))), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.var 2)))), true)] (by decide +kernel) ⟨r0, r1, r2, (Rule.flip_ h3), (Rule.flip_ h4), (Rule.flip_ h5), (Rule.flip_ h7), trivial⟩

-- always u1 <= 0
-- the letters: 0 = u2, 1 = u1, 2 = u0, 3 = w0, 4 = w1, 5 = w2
theorem r11_ask1_1 (v : Rule.V K)
  -- u2 from -inf to 0
  (r0 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)))
  -- u1 from 0 to inf
  (r1 : 0 ≤ CommRing.Expr.denote v (.var 1))
  -- u0 from -inf to 0
  (r2 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 2)))
  -- h1
  (h3 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 3)) < 0)
  -- h2
  (h4 : CommRing.Expr.denote v (.var 4) < 0)
  -- h3
  (h5 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 5)) < 0)
  -- h4
  (h6 : CommRing.Expr.denote v (.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 0) (.var 5))) = 0)
  -- the opposite of the claim
  (h7 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)) < 0) : False :=
  Rule.refuted v [(.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 0) (.var 5)))] ⟨h6, trivial⟩
  (.leaf [⟨1, [4, 6], none⟩, ⟨1, [2, 3], none⟩, ⟨1, [0, 5], none⟩] [(.num (-1))])
  [((.mul (.num (-1)) (.var 0)), false), ((.var 1), false), ((.mul (.num (-1)) (.var 2)), false), ((.neg (.mul (.num (-1)) (.var 3))), true), ((.neg (.var 4)), true), ((.neg (.mul (.num (-1)) (.var 5))), true), ((.neg (.mul (.num (-1)) (.var 1))), true)] (by decide +kernel) ⟨r0, r1, r2, (Rule.flip_ h3), (Rule.flip_ h4), (Rule.flip_ h5), (Rule.flip_ h7), trivial⟩

-- always u1 >= 0
-- the letters: 0 = u1, 1 = w0
theorem r11_ask2_1 (v : Rule.V K)
  -- u1 from 0 to inf
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- h1
  (h1 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.var 0))) < 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [1, 2], none⟩, ⟨1, [0, 1], none⟩] [])
  [((.var 0), false), ((.neg (.mul (.num (-1)) (.var 1))), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.var 0)))), true)] (by decide +kernel) ⟨r0, (Rule.flip_ h1), (Rule.flip_ h2), trivial⟩

-- always u2 <= 0
-- the letters: 0 = u2, 1 = w0
theorem r12_ask1_1 (v : Rule.V K)
  -- u2 from -inf to 0
  (r0 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)))
  -- h1
  (h1 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [1, 2], none⟩, ⟨1, [0, 1], none⟩] [])
  [((.mul (.num (-1)) (.var 0)), false), ((.neg (.mul (.num (-1)) (.var 1))), true), ((.neg (.mul (.num (-1)) (.var 0))), true)] (by decide +kernel) ⟨r0, (Rule.flip_ h1), (Rule.flip_ h2), trivial⟩

-- always u2 >= 0
-- the letters: 0 = u2, 1 = u1, 2 = u0, 3 = w0, 4 = w1, 5 = w2
theorem r12_ask2_1 (v : Rule.V K)
  -- u2 from -inf to 0
  (r0 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)))
  -- u1 from 0 to inf
  (r1 : 0 ≤ CommRing.Expr.denote v (.var 1))
  -- u0 from -inf to 0
  (r2 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 2)))
  -- h1
  (h3 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 3)) < 0)
  -- h2
  (h4 : CommRing.Expr.denote v (.var 4) < 0)
  -- h3
  (h5 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 5)) < 0)
  -- h4
  (h6 : CommRing.Expr.denote v (.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 0) (.var 5))) = 0)
  -- the opposite of the claim
  (h7 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.var 0))) < 0) : False :=
  Rule.refuted v [(.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 0) (.var 5)))] ⟨h6, trivial⟩
  (.leaf [⟨1, [5, 6], none⟩, ⟨1, [2, 3], none⟩, ⟨1, [1, 4], none⟩] [(.num (-1))])
  [((.mul (.num (-1)) (.var 0)), false), ((.var 1), false), ((.mul (.num (-1)) (.var 2)), false), ((.neg (.mul (.num (-1)) (.var 3))), true), ((.neg (.var 4)), true), ((.neg (.mul (.num (-1)) (.var 5))), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.var 0)))), true)] (by decide +kernel) ⟨r0, r1, r2, (Rule.flip_ h3), (Rule.flip_ h4), (Rule.flip_ h5), (Rule.flip_ h7), trivial⟩

-- always -a0*x0*x1^2*x2^3 + a0*x0*x1^2*x3^3 + a0*x0*x1^3*x2^2 - a0*x0*x1^3*x3^2 - a0*x0*x2^2*x3^3 + a0*x0*x2^3*x3^2 + a0*x0^2*x1*x2^3 - a0*x0^2*x1*x3^3 - a0*x0^2*x1^3*x2 + a0*x0^2*x1^3*x3 + a0*x0^2*x2*x3^3 - a0*x0^2*x2^3*x3 - a0*x0^3*x1*x2^2 + a0*x0^3*x1*x3^2 + a0*x0^3*x1^2*x2 - a0*x0^3*x1^2*x3 - a0*x0^3*x2*x3^2 + a0*x0^3*x2^2*x3 + a0*x1*x2^2*x3^3 - a0*x1*x2^3*x3^2 - a0*x1^2*x2*x3^3 + a0*x1^2*x2^3*x3 + a0*x1^3*x2*x3^2 - a0*x1^3*x2^2*x3 = -a0*x0*x1^2*x2^3 + a0*x0*x1^2*x3^3 + a0*x0*x1^3*x2^2 - a0*x0*x1^3*x3^2 - a0*x0*x2^2*x3^3 + a0*x0*x2^3*x3^2 + a0*x0^2*x1*x2^3 - a0*x0^2*x1*x3^3 - a0*x0^2*x1^3*x2 + a0*x0^2*x1^3*x3 + a0*x0^2*x2*x3^3 - a0*x0^2*x2^3*x3 - a0*x0^3*x1*x2^2 + a0*x0^3*x1*x3^2 + a0*x0^3*x1^2*x2 - a0*x0^3*x1^2*x3 - a0*x0^3*x2*x3^2 + a0*x0^3*x2^2*x3 + a0*x1*x2^2*x3^3 - a0*x1*x2^3*x3^2 - a0*x1^2*x2*x3^3 + a0*x1^2*x2^3*x3 + a0*x1^3*x2*x3^2 - a0*x1^3*x2^2*x3
-- the letters: 0 = a0, 1 = x0, 2 = x1, 3 = x2, 4 = x3
theorem r13_ask1 (v : Rule.V K)
 : CommRing.Expr.denote v (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.num (-1)) (.var 0)) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 3) 3)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 4) 3))) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 3)) (.pow (.var 3) 2))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 3)) (.pow (.var 4) 2)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 2)) (.pow (.var 4) 3)))) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 3)) (.pow (.var 4) 2))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)) (.pow (.var 3) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)) (.pow (.var 4) 3)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 2) 3)) (.var 3)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 2) 3)) (.var 4))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 3)) (.pow (.var 4) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 3) 3)) (.var 4)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 2)) (.pow (.var 3) 2)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 2)) (.pow (.var 4) 2))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 2) 2)) (.var 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 2) 2)) (.var 4)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 3)) (.pow (.var 4) 2)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 3) 2)) (.var 4))) (.mul (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 2)) (.pow (.var 4) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 3)) (.pow (.var 4) 2)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.var 3)) (.pow (.var 4) 3)))) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.pow (.var 3) 3)) (.var 4))) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 3)) (.var 3)) (.pow (.var 4) 2))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 3)) (.pow (.var 3) 2)) (.var 4)))) (.mul (.num (-1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.num (-1)) (.var 0)) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 3) 3)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 4) 3))) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 3)) (.pow (.var 3) 2))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 3)) (.pow (.var 4) 2)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 2)) (.pow (.var 4) 3)))) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 3)) (.pow (.var 4) 2))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)) (.pow (.var 3) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)) (.pow (.var 4) 3)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 2) 3)) (.var 3)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 2) 3)) (.var 4))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 3)) (.pow (.var 4) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 3) 3)) (.var 4)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 2)) (.pow (.var 3) 2)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 2)) (.pow (.var 4) 2))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 2) 2)) (.var 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 2) 2)) (.var 4)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 3)) (.pow (.var 4) 2)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 3) 2)) (.var 4))) (.mul (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 2)) (.pow (.var 4) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 3)) (.pow (.var 4) 2)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.var 3)) (.pow (.var 4) 3)))) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.pow (.var 3) 3)) (.var 4))) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 3)) (.var 3)) (.pow (.var 4) 2))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 3)) (.pow (.var 3) 2)) (.var 4)))))) = 0 :=
  Rule.equation v 1 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.num (-1)) (.var 0)) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 3) 3)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 4) 3))) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 3)) (.pow (.var 3) 2))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 3)) (.pow (.var 4) 2)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 2)) (.pow (.var 4) 3)))) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 3)) (.pow (.var 4) 2))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)) (.pow (.var 3) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)) (.pow (.var 4) 3)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 2) 3)) (.var 3)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 2) 3)) (.var 4))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 3)) (.pow (.var 4) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 3) 3)) (.var 4)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 2)) (.pow (.var 3) 2)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 2)) (.pow (.var 4) 2))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 2) 2)) (.var 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 2) 2)) (.var 4)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 3)) (.pow (.var 4) 2)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 3) 2)) (.var 4))) (.mul (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 2)) (.pow (.var 4) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 3)) (.pow (.var 4) 2)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.var 3)) (.pow (.var 4) 3)))) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.pow (.var 3) 3)) (.var 4))) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 3)) (.var 3)) (.pow (.var 4) 2))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 3)) (.pow (.var 3) 2)) (.var 4)))) (.mul (.num (-1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.num (-1)) (.var 0)) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 3) 3)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 4) 3))) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 3)) (.pow (.var 3) 2))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 3)) (.pow (.var 4) 2)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 2)) (.pow (.var 4) 3)))) (.mul (.mul (.mul (.var 0) (.var 1)) (.pow (.var 3) 3)) (.pow (.var 4) 2))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)) (.pow (.var 3) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)) (.pow (.var 4) 3)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 2) 3)) (.var 3)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 2) 3)) (.var 4))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 3)) (.pow (.var 4) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.pow (.var 3) 3)) (.var 4)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 2)) (.pow (.var 3) 2)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 2)) (.pow (.var 4) 2))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 2) 2)) (.var 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 2) 2)) (.var 4)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.var 3)) (.pow (.var 4) 2)))) (.mul (.mul (.mul (.var 0) (.pow (.var 1) 3)) (.pow (.var 3) 2)) (.var 4))) (.mul (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 2)) (.pow (.var 4) 3))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.var 2)) (.pow (.var 3) 3)) (.pow (.var 4) 2)))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.var 3)) (.pow (.var 4) 3)))) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 2)) (.pow (.var 3) 3)) (.var 4))) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 3)) (.var 3)) (.pow (.var 4) 2))) (.mul (.num (-1)) (.mul (.mul (.mul (.var 0) (.pow (.var 2) 3)) (.pow (.var 3) 2)) (.var 4)))))) [] (by decide) (by decide +kernel) trivial

-- always u0 <= 0
-- the letters: 0 = u0, 1 = w1
theorem r14_ask1_1 (v : Rule.V K)
  -- u0 from -inf to 0
  (r0 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)))
  -- h2
  (h1 : CommRing.Expr.denote v (.var 1) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [1, 2], none⟩, ⟨1, [0, 1], none⟩] [])
  [((.mul (.num (-1)) (.var 0)), false), ((.neg (.var 1)), true), ((.neg (.mul (.num (-1)) (.var 0))), true)] (by decide +kernel) ⟨r0, (Rule.flip_ h1), (Rule.flip_ h2), trivial⟩

-- always u0 >= 0
-- the letters: 0 = u3, 1 = u2, 2 = u1, 3 = u0, 4 = w0, 5 = w1, 6 = w2, 7 = w3
theorem r14_ask2_1 (v : Rule.V K)
  -- u3 from 0 to inf
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- u2 from -inf to 0
  (r1 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)))
  -- u1 from 0 to inf
  (r2 : 0 ≤ CommRing.Expr.denote v (.var 2))
  -- u0 from -inf to 0
  (r3 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 3)))
  -- h1
  (h4 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 4)) < 0)
  -- h2
  (h5 : CommRing.Expr.denote v (.var 5) < 0)
  -- h3
  (h6 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 6)) < 0)
  -- h4
  (h7 : CommRing.Expr.denote v (.var 7) < 0)
  -- h5
  (h8 : CommRing.Expr.denote v (.add (.add (.add (.mul (.var 3) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6))) (.mul (.var 0) (.var 7))) = 0)
  -- the opposite of the claim
  (h9 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.var 3))) < 0) : False :=
  Rule.refuted v [(.add (.add (.add (.mul (.var 3) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6))) (.mul (.var 0) (.var 7)))] ⟨h8, trivial⟩
  (.leaf [⟨1, [4, 8], none⟩, ⟨1, [2, 5], none⟩, ⟨1, [1, 6], none⟩, ⟨1, [0, 7], none⟩] [(.num (-1))])
  [((.var 0), false), ((.mul (.num (-1)) (.var 1)), false), ((.var 2), false), ((.mul (.num (-1)) (.var 3)), false), ((.neg (.mul (.num (-1)) (.var 4))), true), ((.neg (.var 5)), true), ((.neg (.mul (.num (-1)) (.var 6))), true), ((.neg (.var 7)), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.var 3)))), true)] (by decide +kernel) ⟨r0, r1, r2, r3, (Rule.flip_ h4), (Rule.flip_ h5), (Rule.flip_ h6), (Rule.flip_ h7), (Rule.flip_ h9), trivial⟩

-- always u1 <= 0
-- the letters: 0 = u3, 1 = u2, 2 = u1, 3 = u0, 4 = w0, 5 = w1, 6 = w2, 7 = w3
theorem r15_ask1_1 (v : Rule.V K)
  -- u3 from 0 to inf
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- u2 from -inf to 0
  (r1 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)))
  -- u1 from 0 to inf
  (r2 : 0 ≤ CommRing.Expr.denote v (.var 2))
  -- u0 from -inf to 0
  (r3 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 3)))
  -- h1
  (h4 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 4)) < 0)
  -- h2
  (h5 : CommRing.Expr.denote v (.var 5) < 0)
  -- h3
  (h6 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 6)) < 0)
  -- h4
  (h7 : CommRing.Expr.denote v (.var 7) < 0)
  -- h5
  (h8 : CommRing.Expr.denote v (.add (.add (.add (.mul (.var 3) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6))) (.mul (.var 0) (.var 7))) = 0)
  -- the opposite of the claim
  (h9 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 2)) < 0) : False :=
  Rule.refuted v [(.add (.add (.add (.mul (.var 3) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6))) (.mul (.var 0) (.var 7)))] ⟨h8, trivial⟩
  (.leaf [⟨1, [5, 8], none⟩, ⟨1, [3, 4], none⟩, ⟨1, [1, 6], none⟩, ⟨1, [0, 7], none⟩] [(.num (-1))])
  [((.var 0), false), ((.mul (.num (-1)) (.var 1)), false), ((.var 2), false), ((.mul (.num (-1)) (.var 3)), false), ((.neg (.mul (.num (-1)) (.var 4))), true), ((.neg (.var 5)), true), ((.neg (.mul (.num (-1)) (.var 6))), true), ((.neg (.var 7)), true), ((.neg (.mul (.num (-1)) (.var 2))), true)] (by decide +kernel) ⟨r0, r1, r2, r3, (Rule.flip_ h4), (Rule.flip_ h5), (Rule.flip_ h6), (Rule.flip_ h7), (Rule.flip_ h9), trivial⟩

-- always u1 >= 0
-- the letters: 0 = u1, 1 = w0
theorem r15_ask2_1 (v : Rule.V K)
  -- u1 from 0 to inf
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- h1
  (h1 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.var 0))) < 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [1, 2], none⟩, ⟨1, [0, 1], none⟩] [])
  [((.var 0), false), ((.neg (.mul (.num (-1)) (.var 1))), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.var 0)))), true)] (by decide +kernel) ⟨r0, (Rule.flip_ h1), (Rule.flip_ h2), trivial⟩

-- always u2 <= 0
-- the letters: 0 = u2, 1 = w0
theorem r16_ask1_1 (v : Rule.V K)
  -- u2 from -inf to 0
  (r0 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)))
  -- h1
  (h1 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [1, 2], none⟩, ⟨1, [0, 1], none⟩] [])
  [((.mul (.num (-1)) (.var 0)), false), ((.neg (.mul (.num (-1)) (.var 1))), true), ((.neg (.mul (.num (-1)) (.var 0))), true)] (by decide +kernel) ⟨r0, (Rule.flip_ h1), (Rule.flip_ h2), trivial⟩

-- always u2 >= 0
-- the letters: 0 = u3, 1 = u2, 2 = u1, 3 = u0, 4 = w0, 5 = w1, 6 = w2, 7 = w3
theorem r16_ask2_1 (v : Rule.V K)
  -- u3 from 0 to inf
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- u2 from -inf to 0
  (r1 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)))
  -- u1 from 0 to inf
  (r2 : 0 ≤ CommRing.Expr.denote v (.var 2))
  -- u0 from -inf to 0
  (r3 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 3)))
  -- h1
  (h4 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 4)) < 0)
  -- h2
  (h5 : CommRing.Expr.denote v (.var 5) < 0)
  -- h3
  (h6 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 6)) < 0)
  -- h4
  (h7 : CommRing.Expr.denote v (.var 7) < 0)
  -- h5
  (h8 : CommRing.Expr.denote v (.add (.add (.add (.mul (.var 3) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6))) (.mul (.var 0) (.var 7))) = 0)
  -- the opposite of the claim
  (h9 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.var 1))) < 0) : False :=
  Rule.refuted v [(.add (.add (.add (.mul (.var 3) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6))) (.mul (.var 0) (.var 7)))] ⟨h8, trivial⟩
  (.leaf [⟨1, [6, 8], none⟩, ⟨1, [3, 4], none⟩, ⟨1, [2, 5], none⟩, ⟨1, [0, 7], none⟩] [(.num (-1))])
  [((.var 0), false), ((.mul (.num (-1)) (.var 1)), false), ((.var 2), false), ((.mul (.num (-1)) (.var 3)), false), ((.neg (.mul (.num (-1)) (.var 4))), true), ((.neg (.var 5)), true), ((.neg (.mul (.num (-1)) (.var 6))), true), ((.neg (.var 7)), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.var 1)))), true)] (by decide +kernel) ⟨r0, r1, r2, r3, (Rule.flip_ h4), (Rule.flip_ h5), (Rule.flip_ h6), (Rule.flip_ h7), (Rule.flip_ h9), trivial⟩

-- always u3 <= 0
-- the letters: 0 = u3, 1 = u2, 2 = u1, 3 = u0, 4 = w0, 5 = w1, 6 = w2, 7 = w3
theorem r17_ask1_1 (v : Rule.V K)
  -- u3 from 0 to inf
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- u2 from -inf to 0
  (r1 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)))
  -- u1 from 0 to inf
  (r2 : 0 ≤ CommRing.Expr.denote v (.var 2))
  -- u0 from -inf to 0
  (r3 : 0 ≤ CommRing.Expr.denote v (.mul (.num (-1)) (.var 3)))
  -- h1
  (h4 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 4)) < 0)
  -- h2
  (h5 : CommRing.Expr.denote v (.var 5) < 0)
  -- h3
  (h6 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 6)) < 0)
  -- h4
  (h7 : CommRing.Expr.denote v (.var 7) < 0)
  -- h5
  (h8 : CommRing.Expr.denote v (.add (.add (.add (.mul (.var 3) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6))) (.mul (.var 0) (.var 7))) = 0)
  -- the opposite of the claim
  (h9 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 0)) < 0) : False :=
  Rule.refuted v [(.add (.add (.add (.mul (.var 3) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6))) (.mul (.var 0) (.var 7)))] ⟨h8, trivial⟩
  (.leaf [⟨1, [7, 8], none⟩, ⟨1, [3, 4], none⟩, ⟨1, [2, 5], none⟩, ⟨1, [1, 6], none⟩] [(.num (-1))])
  [((.var 0), false), ((.mul (.num (-1)) (.var 1)), false), ((.var 2), false), ((.mul (.num (-1)) (.var 3)), false), ((.neg (.mul (.num (-1)) (.var 4))), true), ((.neg (.var 5)), true), ((.neg (.mul (.num (-1)) (.var 6))), true), ((.neg (.var 7)), true), ((.neg (.mul (.num (-1)) (.var 0))), true)] (by decide +kernel) ⟨r0, r1, r2, r3, (Rule.flip_ h4), (Rule.flip_ h5), (Rule.flip_ h6), (Rule.flip_ h7), (Rule.flip_ h9), trivial⟩

-- always u3 >= 0
-- the letters: 0 = u3, 1 = w0
theorem r17_ask2_1 (v : Rule.V K)
  -- u3 from 0 to inf
  (r0 : 0 ≤ CommRing.Expr.denote v (.var 0))
  -- h1
  (h1 : CommRing.Expr.denote v (.mul (.num (-1)) (.var 1)) < 0)
  -- the opposite of the claim
  (h2 : CommRing.Expr.denote v (.mul (.num (-1)) (.mul (.num (-1)) (.var 0))) < 0) : False :=
  Rule.refuted v [] trivial
  (.leaf [⟨1, [1, 2], none⟩, ⟨1, [0, 1], none⟩] [])
  [((.var 0), false), ((.neg (.mul (.num (-1)) (.var 1))), true), ((.neg (.mul (.num (-1)) (.mul (.num (-1)) (.var 0)))), true)] (by decide +kernel) ⟨r0, (Rule.flip_ h1), (Rule.flip_ h2), trivial⟩

#print axioms r1_ask1
#print axioms r2_ask1_1
#print axioms r3_ask1_1
#print axioms r4_ask1_1
#print axioms r4_ask2_1
#print axioms r5_ask1_1
#print axioms r5_ask2_1
#print axioms r6_ask1
#print axioms r7_ask1_1
#print axioms r8_ask1_1
#print axioms r9_ask1_1
#print axioms r10_ask1_1
#print axioms r10_ask2_1
#print axioms r11_ask1_1
#print axioms r11_ask2_1
#print axioms r12_ask1_1
#print axioms r12_ask2_1
#print axioms r13_ask1
#print axioms r14_ask1_1
#print axioms r14_ask2_1
#print axioms r15_ask1_1
#print axioms r15_ask2_1
#print axioms r16_ask1_1
#print axioms r16_ask2_1
#print axioms r17_ask1_1
#print axioms r17_ask2_1
