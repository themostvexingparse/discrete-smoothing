import sys, re
import mpmath as mp

mp.mp.dps = 50
k = int(sys.argv[1]); path = sys.argv[2]; lo = int(sys.argv[3]); deg = int(sys.argv[4])
pts = []
for line in open(path):
    m = re.match(r"k=(\d+) n=(\d+) E_nu=([0-9.]+)", line)
    if m and int(m.group(2)) >= lo:
        n = int(m.group(2)); N = 2 * n + k
        pts.append((mp.mpf(1) / N**2, mp.mpf(m.group(3))))
A = mp.matrix(len(pts), deg + 1); b = mp.matrix(len(pts), 1)
for i, (e, E) in enumerate(pts):
    for j in range(deg + 1):
        A[i, j] = e**j
    b[i] = E
x = mp.qr_solve(A, b)[0]
E0 = x[0]
c = [x[j] / E0 for j in range(deg + 1)]
c1, c2, c3 = c[1], c[2], c[3]
L1 = c1
L2 = c2 - c1**2 / 2
L3 = c3 - c1 * c2 + c1**3 / 3
print("k=%d deg=%d E=%s c1=%s c2=%s c3=%s | log coeffs L1=%s L2=%s L3=%s" % (
    k, deg, mp.nstr(E0, 12), mp.nstr(c1, 9), mp.nstr(c2, 9), mp.nstr(c3, 6),
    mp.nstr(L1, 9), mp.nstr(L2, 9), mp.nstr(L3, 6)))
