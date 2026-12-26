"""Run every script in numerics/ and record its output in reproduce/output/.

    python reproduce/run_all.py            all scripts
    python reproduce/run_all.py NAME ...   only these (file names without .py)

Each script gets a time limit of 15 minutes. The summary at the end lists the exit code and the time
of each; a nonzero exit code means that a check failed or did not finish.
"""
import platform
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "reproduce" / "output"
# Scripts that need arguments to reproduce what the notes state.
ARGS = {"log_coefficients_general": ["3"]}   # order 3 symbolic; order 4 is check_fourth_coefficient.py


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    names = sys.argv[1:] or sorted(p.stem for p in (ROOT / "numerics").glob("*.py"))
    print("python", platform.python_version())
    for mod in ("mpmath", "sympy", "flint", "numpy", "scipy"):
        try:
            print(mod, __import__(mod).__version__)
        except Exception as exc:  # report, do not hide
            print(mod, "not available:", exc)
    summary = []
    for name in names:
        start = time.time()
        try:
            run = subprocess.run([sys.executable, "-B", str(ROOT / "numerics" / f"{name}.py"), *ARGS.get(name, [])],
                                 cwd=ROOT,
                                 capture_output=True, text=True, timeout=900)
            code, text = run.returncode, run.stdout + run.stderr
        except subprocess.TimeoutExpired as exc:
            code, text = "timeout", (exc.stdout or "") if isinstance(exc.stdout, str) else ""
        (OUT / f"{name}.txt").write_text(text, encoding="utf8")
        summary.append((name, code, time.time() - start))
        print(f"{name:28s} exit {code}  {time.time() - start:7.1f} s", flush=True)
    failed = [s for s in summary if s[1] != 0]
    print("all passed" if not failed else f"FAILED: {[s[0] for s in failed]}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
