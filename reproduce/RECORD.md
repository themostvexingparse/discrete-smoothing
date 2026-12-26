# A complete run from a clean checkout

Made on 26 December 2026 (22:53 to 23:11 UTC) on a Google Colab CPU machine (8 cores), from a fresh clone of commit `fe9a346f4380a091a7e4093a02f616ce42cf156c` of the branch `papers`, with `bash reproduce/vm_run.sh`. The Python versions are those of `requirements.txt` (here with Python 3.13). The Lean build downloaded Mathlib's cache with `lake exe cache get` and then ran `lake build` on all libraries (`DiscreteSmoothing`, `SmoothingCore`, `PaperA`, `PaperB`).

The output of every script is in `reproduce/output/`, the Lean build log in `reproduce/output/lean_build.txt`; it contains the axioms printed by every Lean file. The commit that adds this record changes only `reproduce/RECORD.md` and `reproduce/output/`.

What the run printed:

```
commit: fe9a346f4380a091a7e4093a02f616ce42cf156c
date: 2026-12-26 22:53 UTC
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
check_density_two            exit 0      2.4 s
check_fourth_coefficient     exit 0     61.9 s
check_marked_trees           exit 0      7.4 s
check_one_root               exit 0      0.5 s
check_order_four_odd         exit 0      4.3 s
check_profiles               exit 0      4.1 s
check_two_roots              exit 0      1.5 s
check_width_three            exit 0      0.3 s
check_width_three_reductions exit 0      0.8 s
class_two_even_orders        exit 0      3.2 s
constants                    exit 0      4.9 s
elliptic                     exit 0     21.1 s
flow_coefficients            exit 0      0.9 s
limit_constants              exit 0      2.4 s
limit_correction             exit 0      1.6 s
limit_real_exponent          exit 0      1.5 s
log_coefficients             exit 0      1.6 s
log_coefficients_general     exit 0     20.5 s
lp_check                     exit 0     25.6 s
recurrence_check             exit 0     16.6 s
second_order_correction      exit 0      0.9 s
all passed
run_all exit: 0
=== Lean
commit: fe9a346f4380a091a7e4093a02f616ce42cf156c
working tree clean: no
date: 2026-12-26 22:57 UTC
machine: Linux 6.6.159+ x86_64, 8 cores
info: downloading https://releases.lean-lang.org/lean4/v4.36.0/lean-4.36.0-linux.tar.zst
info: installing /content/final/.lake/elan-home/toolchains/leanprover--lean4---v4.36.0
Lake version 5.0.0-src+611c117 (Lean version 4.36.0)
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
cache get exit: 0
lake build exit: 0
errors or sorry in the build log: 0
theorems whose axioms were printed: 282
of these with axioms beyond propext, Classical.choice, Quot.sound: 0
axiom, sorry, admit or native_decide in the sources: 0
```

Every script in `numerics/` exited with 0. The Lean build had no errors and no `sorry`; all 282 theorems whose axioms are printed depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound` (some on fewer). The line "working tree clean: no" of the Lean part has one cause: the numerical scripts had already written their output into `reproduce/output/` (five files there were new or changed); no other file differed from the commit.
