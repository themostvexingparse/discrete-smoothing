import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# Paper B, Lemma 2.6 (Generation)

Paper B, Lemma 2.6: *Let `Γ` act on a finite set `Ω`.*
1. *If `Γ` is transitive and `|Ω|` is prime, `Γ` is primitive.*
2. *If `Γ` is primitive and contains a transposition, `Γ` is the symmetric group.*
3. *If `Γ` is primitive and contains a `3`-cycle, `Γ` contains the alternating group.*

In the paper `Γ` is a Galois group acting faithfully on the roots of a polynomial, so it is a subgroup of the
permutations of `Ω`; this is how it is stated here: `G : Subgroup (Equiv.Perm α)` with its natural action, `α`
finite. Mathlib's `MulAction.IsPreprimitive G α` is "transitive, and every block is trivial", which is the paper's
"primitive". All three parts are in Mathlib (the last two are Jordan's theorems); this file only restates them in the
paper's form.
-/

open Equiv MulAction

namespace PaperB

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- **Paper B, Lemma 2.6(1).** A transitive group of permutations of a set of prime size is primitive. -/
theorem generation_one (G : Subgroup (Perm α)) [IsPretransitive G α] (hp : (Nat.card α).Prime) :
    IsPreprimitive G α :=
  IsPreprimitive.of_prime_card hp

/-- **Paper B, Lemma 2.6(2).** A primitive group of permutations that contains a transposition is the whole
symmetric group. -/
theorem generation_two (G : Subgroup (Perm α)) (hG : IsPreprimitive G α) (g : Perm α) (hg : g.IsSwap)
    (hgG : g ∈ G) : G = ⊤ :=
  Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hG g hg hgG

/-- **Paper B, Lemma 2.6(3).** A primitive group of permutations that contains a `3`-cycle contains the alternating
group. -/
theorem generation_three (G : Subgroup (Perm α)) (hG : IsPreprimitive G α) (g : Perm α) (hg : g.IsThreeCycle)
    (hgG : g ∈ G) : alternatingGroup α ≤ G :=
  Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG hg hgG

end PaperB

#print axioms PaperB.generation_one
#print axioms PaperB.generation_two
#print axioms PaperB.generation_three
