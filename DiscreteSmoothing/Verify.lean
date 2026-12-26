import DiscreteSmoothing.Main

/-!
# Axiom Audit for the Full Mathlib Formalization

Prints the exact axioms used by all main theorems and convention checks in `Main.lean`.
Expected output: strictly `[propext, Classical.choice, Quot.sound]`, with zero
`sorryAx`, zero custom axioms, and zero `Lean.ofReduceBool` / `native_decide`.
-/

#print axioms DiscreteSmoothing.fwdDiffPow_conv_square_summable
#print axioms DiscreteSmoothing.smoothingRatio_set_nonempty_and_bddAbove
#print axioms DiscreteSmoothing.main_smoothing_theorem
#print axioms DiscreteSmoothing.smoothingRatio_sInf_eq_optimalConstant
#print axioms DiscreteSmoothing.class1_recurrence_theorem
