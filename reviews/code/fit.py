import sys, re
import mpmath as mp

mp.mp.dps = 40
k = int(sys.argv[1]); path = sys.argv[2]; lo = int(sys.argv[3]); deg = int(sys.argv[4])
pts = []
for line in open(path):
    m = re.match(r"k=(\d+) n=(\d+) E_nu=([0-9.]+)", line)
    if m and int(m.group(2)) >= lo:
        n = int(m.group(2)); E = mp.mpf(m.group(3))
        N = 2 * n + k
        pts.append((mp.mpf(1) / N**2, E))
# fit E(eps) = sum_{j<=deg} b_j eps^j by least squares
A = mp.matrix(len(pts), deg + 1); b = mp.matrix(len(pts), 1)
for i, (e, E) in enumerate(pts):
    for j in range(deg + 1):
        A[i, j] = e**j
    b[i] = E
x = mp.qr_solve(A, b)[0]
E0 = x[0]
print("k=%d points=%d deg=%d  E1(k)=%s" % (k, len(pts), deg, mp.nstr(E0, 12)))
print("  c1=%s  c2=%s" % (mp.nstr(x[1] / E0, 9), mp.nstr(x[2] / E0, 9)))
