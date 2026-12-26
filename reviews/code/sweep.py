import sys, time
import mpmath as mp
from remez_finite import remez

k = int(sys.argv[1]); nmax = int(sys.argv[2]); nmin = int(sys.argv[3]) if len(sys.argv) > 3 else 0
for n in range(nmin, nmax + 1):
    t0 = time.time()
    M, coef, ext = remez(k, n)
    N = 2 * n + k
    E = mp.mpf(N) ** k * M
    extra = ""
    if k == 2:
        nu = mp.mpf(N) / 2
        pred = 4 * nu * mp.tan(mp.pi / (4 * nu))
        extra = " closed_form_4nu_tan=" + mp.nstr(pred, 20) + " diff=" + mp.nstr(E - pred, 3)
    if k == 1:
        extra = " (2n+1)M-1=" + mp.nstr(E - 1, 3)
    print("k=%d n=%d E_nu=%s time=%.1fs%s" % (k, n, mp.nstr(E, 22), time.time() - t0, extra), flush=True)
