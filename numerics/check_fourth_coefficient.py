"""The third and fourth coefficients of 09 (Section 9) against the computer algebra, exactly.

Runs numerics/log_coefficients_general.py at order 4 with the random rational top coefficients of
seeds 1..8, and compares the coefficients it prints for eps^2, eps^3, eps^4 of log(cal_E)/k with the
formulas stated in open-questions/09-first-correction.md, as exact rational numbers. The fourth
coefficient has five monomials, so five seeds determine it and three more test it. This checks the
formulas against the computer algebra; it does not check the computer algebra itself.

    python numerics/check_fourth_coefficient.py      (about a minute)
"""
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def formulas(w, w1, w2, w3):
    return {2: Fraction(7 * w * w + 2 * w1, 180),
            3: Fraction(62 * w ** 3 + 67 * w * w1 + 6 * w2, 5670),
            4: Fraction(1143 * w ** 4 + 2404 * w * w * w1 + 446 * w1 * w1 + 696 * w * w2 + 36 * w3, 340200)}


def main():
    bad = []
    for seed in range(1, 9):
        out = subprocess.run([sys.executable, "-B", str(HERE / "log_coefficients_general.py"), "4", str(seed)],
                             capture_output=True, text=True, timeout=300).stdout
        got = {int(m): Fraction(v) for m, v in re.findall(r"\[eps\^(\d)\] log cal_E / k = (\S+)", out)}
        # sympy prints rationals as 3/2, so parse each entry with Fraction
        ws = [Fraction(x.strip()) for x in re.search(r"W top coefficients \[(.*)\]", out).group(1).split(",")]
        want = formulas(*ws[:4])
        ok = all(got.get(m) == want[m] for m in (2, 3, 4))
        print(f"seed {seed}: top coefficients {[str(x) for x in ws[:4]]}  eps^4 coefficient {got.get(4)}  formula {want[4]}  "
              f"{'agrees' if ok else 'DIFFERS'}", flush=True)
        if not ok:
            bad.append(seed)
    print("all 8 seeds agree exactly" if not bad else f"seeds that differ: {bad}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
