# A complete run from a clean checkout

Made on 26 December 2026 on a Google Colab CPU machine (8 cores), from a fresh unpacked copy of commit `2c7debeb42671fe11b17fb209d8d89bd6ce44d3b` of the branch that became this repository's state, with `bash reproduce/vm_run.sh`. The Python versions are those of `requirements.txt` (here with Python 3.13). The Lean build downloaded Mathlib's cache with `lake exe cache get`.

The output of every script is in `reproduce/output/`, the Lean build log in `reproduce/output/lean_build.txt`. What the run printed:

```
commit: 2c7debeb42671fe11b17fb209d8d89bd6ce44d3b
date: 2026-12-26 15:27 UTC
machine: Linux 6.6.159+ x86_64, 8 cores
Python 3.13.18
mpmath                                   1.3.0
numpy                                    2.2.6
python-flint                             0.9.0
scipy                                    1.18.1
sympy                                    1.14.0
=== numerics
python 3.13.18
mpmath 1.3.0
sympy 1.14.0
flint 0.9.0
numpy 2.2.6
scipy 1.18.1
check_density_two            exit 0      3.5 s
check_fourth_coefficient     exit 0     82.0 s
check_marked_trees           exit 0     10.3 s
check_one_root               exit 0      0.7 s
check_profiles               exit 0      5.9 s
check_two_roots              exit 0      2.1 s
check_width_three            exit 0      0.4 s
class_two_even_orders        exit 0      4.6 s
constants                    exit 0      6.3 s
elliptic                     exit 0     30.8 s
limit_constants              exit 0      3.1 s
limit_correction             exit 0      2.1 s
limit_real_exponent          exit 0      2.2 s
log_coefficients             exit 0      2.2 s
log_coefficients_general     exit 0     27.4 s
lp_check                     exit 0     36.1 s
recurrence_check             exit 0     21.7 s
second_order_correction      exit 0      1.3 s
all passed
run_all exit: 0
=== Lean
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
Lake version 5.0.0-src+611c117 (Lean version 4.36.0)
cache get exit: 0
lake build exit: 0
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
errors or sorry in the build log: 0
axioms printed by the build:
DiscreteSmoothing/Faithful.lean:405:0: 'DiscreteSmoothing.answer' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Faithful.lean:406:0: 'DiscreteSmoothing.complex_iff_real' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Faithful.lean:407:0: 'DiscreteSmoothing.class2_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Faithful.lean:408:0: 'DiscreteSmoothing.conv_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Faithful.lean:409:0: 'DiscreteSmoothing.smoothingRatio_eq_sSup_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Faithful.lean:410:0: 'DiscreteSmoothing.division' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Faithful.lean:411:0: 'DiscreteSmoothing.remainder_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Faithful.lean:412:0: 'DiscreteSmoothing.recurrence_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Ruleset.lean:191:0: 'DiscreteSmoothing.equations_written_out' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Ruleset.lean:192:0: 'DiscreteSmoothing.ruleset' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Ruleset.lean:193:0: 'DiscreteSmoothing.ruleset_class1' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Ruleset.lean:194:0: 'DiscreteSmoothing.ruleset_class2_even' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Ruleset.lean:195:0: 'DiscreteSmoothing.ruleset_class2_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Ruleset.lean:196:0: 'DiscreteSmoothing.without_unknown' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Verify.lean:11:0: 'DiscreteSmoothing.fwdDiffPow_conv_square_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Verify.lean:12:0: 'DiscreteSmoothing.smoothingRatio_set_nonempty_and_bddAbove' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Verify.lean:13:0: 'DiscreteSmoothing.main_smoothing_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Verify.lean:14:0: 'DiscreteSmoothing.smoothingRatio_sInf_eq_optimalConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteSmoothing/Verify.lean:15:0: 'DiscreteSmoothing.class1_recurrence_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:16:0: 'SmoothingCore.fofNat_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:17:0: 'SmoothingCore.sumRange_eq_zero_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:18:0: 'SmoothingCore.Poly.deriv_mul' depends on axioms: [propext, Quot.sound]
SmoothingCore/VerifyAll.lean:19:0: 'SmoothingCore.Poly.deriv_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:20:0: 'SmoothingCore.Poly.deriv_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:21:0: 'SmoothingCore.Poly.divMod_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:22:0: 'SmoothingCore.Poly.divMod_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:23:0: 'SmoothingCore.Poly.factor_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:24:0: 'SmoothingCore.Poly.eq_zero_of_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:25:0: 'SmoothingCore.Poly.double_root_divides' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:28:0: 'SmoothingCore.lagrange_interp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:29:0: 'SmoothingCore.lagrangeWeight_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:30:0: 'SmoothingCore.equioscillation_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:31:0: 'SmoothingCore.class1_sharp_bound_and_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:32:0: 'SmoothingCore.class2_sharp_bound_and_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:35:0: 'SmoothingCore.chebT_hasDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:36:0: 'SmoothingCore.chebT_repr_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:37:0: 'SmoothingCore.chebT_repr_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:38:0: 'SmoothingCore.chebT_eval_zero_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:39:0: 'SmoothingCore.deriv_F_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:40:0: 'SmoothingCore.deriv_F_e1' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:41:0: 'SmoothingCore.D_e0_hasDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:42:0: 'SmoothingCore.D_e1_hasDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:43:0: 'SmoothingCore.deriv_remainder_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:44:0: 'SmoothingCore.S_eq_zero_iff_R_const' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:45:0: 'SmoothingCore.degLe_S' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:46:0: 'SmoothingCore.double_roots_prod_divides' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:47:0: 'SmoothingCore.root_recovery_class1' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:48:0: 'SmoothingCore.root_recovery_class2' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:51:0: 'SmoothingCore.ode_iff_const_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:52:0: 'SmoothingCore.deriv_prod_coeff' depends on axioms: [propext, Quot.sound]
SmoothingCore/VerifyAll.lean:53:0: 'SmoothingCore.ode_lhs_coeff_desc' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:54:0: 'SmoothingCore.ode_iff_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:55:0: 'SmoothingCore.level_from_vk' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:56:0: 'SmoothingCore.vk_neg_of_level_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:57:0: 'SmoothingCore.V_eval_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:60:0: 'SmoothingCore.zolotarev_double_zero_taylor' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:61:0: 'SmoothingCore.zolotarev_quadruple_zero_taylor' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:62:0: 'SmoothingCore.zolotarev_distance_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
SmoothingCore/VerifyAll.lean:63:0: 'SmoothingCore.zolotarev_modulus_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
theorems with axioms beyond propext, Classical.choice, Quot.sound: 0
CLEAN-RUN-END
```

Every script in `numerics/` exited with 0. The Lean build had no errors and no `sorry`; every printed theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound` (one on two of them).
