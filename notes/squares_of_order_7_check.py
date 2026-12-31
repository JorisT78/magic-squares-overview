#!/usr/bin/env python3
# squares_of_order_7_check.py -- the check script of the note "Squares of order 7 and sums of squares: two sections
# continuing 'An explicit infinite family of 5 x 5 additive-multiplicative magic squares over Z'"
# (squares_of_order_7.pdf; the note it continues is by J. Bellver-Arnau,
# https://github.com/jesusbellver/add-mult-magic-squares-5x5).
#
# It recomputes every number of Tables 6 to 8 of the note and the formulas named in its paragraph "Computations"
# from the definitions of the text itself, in exact arithmetic (Python fractions; sympy for the identities in a
# variable), with its own group law for a Weierstrass equation y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6.
#
# Run:   python squares_of_order_7_check.py          (Python 3.8 or later with sympy; a few seconds)
# Every check prints [ok] or [FAIL].  Checks marked (+) compare with a stored copy of a square that was found by a
# separate search; checks marked (-) are negative controls, something that must NOT hold.  The last line gives the
# number of checks, and the exit status is 1 if a check failed.
# NOT shown by this script: anything outside the listed instances, and that the squares are the smallest of their
# kind.  The option --tex FILE writes the tables of the note as LaTeX macros to FILE (used to build the note).
import sys, math, itertools, time
from fractions import Fraction as Fr

T0 = time.time()
NCHK = 0
FAIL = []


def chk(name, cond):
    global NCHK
    NCHK += 1
    print("  [%s] %s" % ("ok" if cond else "FAIL", name))
    if not cond:
        FAIL.append(name)


class Curve:
    def __init__(self, a1, a2, a3, a4=0, a6=0):
        self.a1, self.a2, self.a3, self.a4, self.a6 = (Fr(t) for t in (a1, a2, a3, a4, a6))

    def on(self, P):
        if P is None:
            return True
        x, y = P
        return y * y + self.a1 * x * y + self.a3 * y == x ** 3 + self.a2 * x * x + self.a4 * x + self.a6

    def neg(self, P):
        if P is None:
            return None
        x, y = P
        return (x, -y - self.a1 * x - self.a3)

    def slope(self, P, Q):
        """lambda(P, Q): chord, or tangent if P = Q; None if undefined"""
        if P is None or Q is None:
            return None
        (x1, y1), (x2, y2) = P, Q
        if x1 != x2:
            return (y2 - y1) / (x2 - x1)
        if y1 != y2 or 2 * y1 + self.a1 * x1 + self.a3 == 0:
            return None
        return (3 * x1 * x1 + 2 * self.a2 * x1 + self.a4 - self.a1 * y1) / (2 * y1 + self.a1 * x1 + self.a3)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        lam = self.slope(P, Q)
        if lam is None:
            return None
        x1, y1 = P
        x3 = lam * lam + self.a1 * lam - self.a2 - x1 - Q[0]
        y3 = -(lam + self.a1) * x3 - (y1 - lam * x1) - self.a3
        return (x3, y3)

    def mul(self, n, P):
        if n < 0:
            return self.mul(-n, self.neg(P))
        R = None
        for _ in range(n):
            R = self.add(R, P)
        return R

    def Phi(self, X1, X2, X3):
        l1 = self.slope(X1, X2)
        S = self.add(X1, X2)
        l2 = self.slope(S, X3)
        if l1 is None or l2 is None or self.add(S, X3) is None:
            return None
        return -(l1 + l2 + self.a1)


def lines_of_direction(n, d):
    seen, out = set(), []
    for i in range(n):
        for j in range(n):
            L = frozenset(((i + h * d[0]) % n, (j + h * d[1]) % n) for h in range(n))
            if L not in seen:
                seen.add(L)
                out.append(sorted(L))
    return out


def to_coprime_integers(M):
    den = 1
    for r in M:
        for v in r:
            den = den * v.denominator // math.gcd(den, v.denominator)
    I = [[int(v * den) for v in r] for r in M]
    g = 0
    for r in I:
        for v in r:
            g = math.gcd(g, v)
    I = [[v // g for v in r] for r in I]
    if sum(1 for r in I for v in r if v < 0) > sum(1 for r in I for v in r if v > 0):
        I = [[-v for v in r] for r in I]
    return I


def bimagic_normal(M):
    lo = min(v for r in M for v in r)
    D = [[v - lo for v in r] for r in M]
    den = 1
    for r in D:
        for v in r:
            den = den * v.denominator // math.gcd(den, v.denominator)
    I = [[int(v * den) for v in r] for r in D]
    g = 0
    for r in I:
        for v in r:
            g = math.gcd(g, v)
    return [[v // g + 1 for v in r] for r in I]


def smaller_form(B):
    """B: a square of positive integers with least entry 1.  Its reflection x -> max + 1 - x is the square obtained in
    the same way from the negative of the original square.  Returns (the one of the two with the smaller sum of the
    first row, True if that is the reflection)."""
    m = max(v for r in B for v in r)
    R = [[m + 1 - v for v in r] for r in B]
    return (R, True) if sum(R[0]) < sum(B[0]) else (B, False)


def factor_str(n):
    n = abs(n)
    out = []
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append("%d^%d" % (p, e) if e > 1 else "%d" % p)
        p += 1
    if n > 1:
        out.append(str(n))
    return " . ".join(out)


def show(M):
    w = max(len(str(v)) for r in M for v in r)
    for r in M:
        print("      " + " ".join(str(v).rjust(w) for v in r))


# ------------------------------------------------------------------------------------------ order 7: the curve
print("1. the curve E_d with a point of order 7")
from sympy import symbols, simplify, factor, Rational as SR, cancel
ds = symbols("d")
bs, cs = ds ** 3 - ds ** 2, ds ** 2 - ds


def sadd(P, Q, a1, a2, a3):
    (x1, y1), (x2, y2) = P, Q
    lam = cancel((y2 - y1) / (x2 - x1)) if cancel(x1 - x2) != 0 else cancel((3 * x1 ** 2 + 2 * a2 * x1 - a1 * y1) / (2 * y1 + a1 * x1 + a3))
    x3 = cancel(lam ** 2 + a1 * lam - a2 - x1 - x2)
    y3 = cancel(-(lam + a1) * x3 - (y1 - lam * x1) - a3)
    return (x3, y3)


a1s, a2s, a3s = 1 - cs, -bs, -bs
Ts = (SR(0), SR(0))
mults = {1: Ts}
P2 = sadd(Ts, Ts, a1s, a2s, a3s)
mults[2] = P2
mults[3] = sadd(P2, Ts, a1s, a2s, a3s)
mults[4] = sadd(mults[3], Ts, a1s, a2s, a3s)
mults[5] = sadd(mults[4], Ts, a1s, a2s, a3s)
mults[6] = sadd(mults[5], Ts, a1s, a2s, a3s)
want = {1: (0, 0), 2: (bs, bs * cs), 3: (cs, bs - cs), 4: (cs, cs ** 2), 5: (bs, 0), 6: (0, bs)}
chk("on E_d: T = (0,0), 2T = (b, bc), 3T = (c, b - c), 4T = (c, c^2), 5T = (b, 0), 6T = (0, b) (b = d^3 - d^2, c = d^2 - d)",
    all(simplify(mults[k][0] - want[k][0]) == 0 and simplify(mults[k][1] - want[k][1]) == 0 for k in range(1, 7)))
x6, y6 = mults[6]
chk("6T = -T, so 7T = O, identically in d", simplify(x6) == 0 and simplify(y6 + a1s * 0 + a3s - 0) == 0 and simplify(y6 - bs) == 0)
xx, yy = symbols("x y")
Fw = yy ** 2 + a1s * xx * yy + a3s * yy - (xx ** 3 + a2s * xx ** 2)
b2, b4, b6 = a1s ** 2 + 4 * a2s, a1s * a3s, a3s ** 2
b8 = a2s * a3s ** 2             # a4 = a6 = 0:  b8 = a1^2 a6 + 4 a2 a6 - a1 a3 a4 + a2 a3^2 - a4^2 = a2 a3^2
disc = factor(-b2 ** 2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6)
print("   discriminant of E_d:", disc)
chk("the discriminant is d^7 (d - 1)^7 (d^3 - 8 d^2 + 5 d + 1)",
    simplify(disc - ds ** 7 * (ds - 1) ** 7 * (ds ** 3 - 8 * ds ** 2 + 5 * ds + 1)) == 0)
# second route for the discriminant: the curve is singular exactly at the roots (numerical values of d)
from sympy import discriminant as sdisc, Poly as SPoly, nroots
cub = xx ** 3 + a2s * xx ** 2 + ((a1s * xx + a3s) / 2) ** 2      # y completed: (y + (a1 x + a3)/2)^2 = cub
dx = factor(sdisc(cub, xx))
print("   discriminant of the cubic in x after completing the square:", dx)
chk("(+) second route: the cubic x^3 + a2 x^2 + ((a1 x + a3)/2)^2 has discriminant d^7 (d-1)^7 (d^3 - 8d^2 + 5d + 1)/16",
    simplify(dx - ds ** 7 * (ds - 1) ** 7 * (ds ** 3 - 8 * ds ** 2 + 5 * ds + 1) / 16) == 0)

# ------------------------------------------------------------------------------------------ order 7: coordinates
print("2. the coordinates of order 7")
N7 = 7
IDX7 = list(range(-3, 4))


def k7(i, j):
    return ((3 * i + j) % 7, (3 * j - i) % 7, (-2 * i - 4 * j) % 7)


chk("k1 + k2 + k3 = 0 and (i, j) -> (k1, k2) is a bijection of (Z/7)^2",
    all(sum(k7(i, j)) % 7 == 0 for i in IDX7 for j in IDX7) and len({k7(i, j)[:2] for i in IDX7 for j in IDX7}) == 49)
DIRS7 = [(0, 1), (1, 0)] + [(1, c) for c in range(1, 7)]
good = [d for d in DIRS7 if all((a * d[0] + b * d[1]) % 7 != 0 for a, b in ((3, 1), (-1, 3), (-2, -4)))]
chk("the directions along which k1, k2, k3 all change are (0,1), (1,0), (1,1), (1,6), (1,2); the others (1,3), (1,4), (1,5)",
    good == [(0, 1), (1, 0), (1, 1), (1, 2), (1, 6)])

# ------------------------------------------------------------------------------------------ order 7: add-mult
print("3. the add-mult square of order 7 (Table 6)")
d = Fr(-45, 11)
b7, c7 = d ** 3 - d ** 2, d ** 2 - d
E7 = Curve(1 - c7, -b7, -b7)
T7 = (Fr(0), Fr(0))
X0 = (Fr(-1400, 11), Fr(-392000, 1331))
Y0 = (Fr(-22680, 121), Fr(-25719120, 14641))
Z0 = (Fr(7560, 11), Fr(35985600, 1331))
U = E7.add(X0, E7.mul(5, T7))
V = E7.add(Y0, E7.mul(6, T7))
W = E7.add(Z0, E7.mul(3, T7))
print("   d = %s, b = %s, c = %s" % (d, b7, c7))
print("   U = %s\n   V = %s\n   W = %s" % (U, V, W))
chk("U, V, W lie on E_d, 7T = O, and none of them is a multiple of T", all(E7.on(P) for P in (U, V, W, X0, Y0, Z0))
    and E7.mul(7, T7) is None and all(P not in [E7.mul(h, T7) for h in range(7)] for P in (U, V, W)))


def square7(E, T, U, V, W):
    M = []
    for i in IDX7:
        row = []
        for j in IDX7:
            k1, k2, k3 = k7(i, j)
            row.append(E.Phi(E.add(U, E.mul(k1, T)), E.add(V, E.mul(k2, T)), E.add(W, E.mul(k3, T))))
        M.append(row)
    return M


M7 = square7(E7, T7, U, V, W)
I7 = to_coprime_integers(M7)
REC7 = [[972400, 599760, 1244400, 943250, 631125, 603330, 896954], [701250, 937125, 559130, 1063010, 649264, 746640, 1234800],
        [553520, 674050, 874944, 1178100, 624750, 879750, 1106105], [1239504, 752675, 1044225, 583440, 959225, 616000, 696150],
        [606645, 888000, 818125, 571200, 1245335, 1055054, 706860], [957950, 1361360, 595595, 867969, 720720, 707625, 680000],
        [859950, 678249, 754800, 684250, 1060800, 1282820, 570350]]
show(I7)
chk("(+) the matrix (M_ij), i, j = -3..3, scaled to coprime integers, is the stored copy of the square found by the search", I7 == REC7)
flat = [v for r in I7 for v in r]
S7, P7 = sum(I7[0]), math.prod(I7[0])
chk("49 distinct positive integers, largest 1 361 360, S = 5 891 219", len(set(flat)) == 49 and min(flat) > 0 and max(flat) == 1361360 and S7 == 5891219)
cnt = {}
for dd in DIRS7:
    L = lines_of_direction(7, dd)
    cnt[dd] = sum(1 for ln in L if sum(I7[a][b] for a, b in ln) == S7 and math.prod(I7[a][b] for a, b in ln) == P7)
chk("all 7 lines of each of the five good directions have the sum S and the product P (35 lines)", all(cnt[dd] == 7 for dd in good))
chk("(-) no line of the directions (1,3), (1,4), (1,5) has both", all(cnt[dd] == 0 for dd in DIRS7 if dd not in good))
bad7 = [ln for dd in DIRS7 if dd not in good for ln in lines_of_direction(7, dd)]
chk("(-) Table 6: none of the 21 lines of K1, K2, K3 has the sum S, and none has the product P",
    len(bad7) == 21 and not any(sum(I7[a][b] for a, b in ln) == S7 for ln in bad7)
    and not any(math.prod(I7[a][b] for a, b in ln) == P7 for ln in bad7))
sw = [r[:] for r in I7]
sw[0][0], sw[0][1] = sw[0][1], sw[0][0]
chk("(-) with two entries exchanged the columns are no longer magic", any(sum(sw[i][j] for i in range(7)) != S7 for j in range(7)))
print("   P = %d = %s" % (P7, factor_str(P7)))

# ------------------------------------------------------------------------------------------ slope squares: identities
print("4. the slope and its square as sums of waves (exact instances)")
okid = True
for E, pts in ((E7, [X0, Y0, Z0, U, V, W]),):
    for P, Q in itertools.permutations(pts, 2):
        lam = E.slope(P, Q)
        R = E.add(P, Q)
        okid &= (lam + E.a1 / 2) ** 2 == P[0] + Q[0] + R[0] + E.a2 + E.a1 ** 2 / 4
chk("(lam + a1/2)^2 = x(X1) + x(X2) + x(X1 + X2) + a2 + a1^2/4 on 30 pairs of points", okid)

print("5. the bimagic square of order 7 (Table 7)")
d2 = Fr(15, 7)
bb, cc = d2 ** 3 - d2 ** 2, d2 ** 2 - d2
Eb7 = Curve(1 - cc, -bb, -bb)
X0b = (Fr(-1800, 2401), Fr(360000, 117649))
Y0b = (Fr(-40, 49), Fr(800, 343))
Ub = Eb7.add(X0b, Eb7.mul(5, T7))
Vb = Eb7.add(Y0b, Eb7.mul(6, T7))
print("   d = %s, b = %s, c = %s\n   U = %s\n   V = %s" % (d2, bb, cc, Ub, Vb))
L7 = [[Eb7.slope(Eb7.add(Ub, Eb7.mul(k7(i, j)[0], T7)), Eb7.add(Vb, Eb7.mul(k7(i, j)[1], T7))) for j in IDX7] for i in IDX7]
B7 = bimagic_normal(L7)
RECB = [[316174, 217075, 37038, 146719, 47125, 185758, 32371], [9010, 110683, 84643, 345346, 86659, 201774, 144145],
        [35971, 176034, 219649, 69070, 137710, 22933, 320893], [108538, 112594, 324325, 24883, 48621, 114049, 249250],
        [102675, 1, 66925, 208858, 188098, 324754, 90949], [211693, 320398, 196054, 79509, 116689, 18019, 39898],
        [198199, 45475, 53626, 107875, 357358, 114973, 104754]]
show(B7)
neg7 = [[357359 - v for v in r] for r in RECB]
chk("(+) the slope square, normalised (smallest entry 1, coprime differences), is the stored copy of the square found by the search",
    B7 == RECB)
chk("(-) its reflection x -> 357359 - x, the form obtained from -L(U, V), is another square, with a larger sum",
    smaller_form(B7) == (B7, False) and neg7 != B7 and sum(neg7[0]) > sum(B7[0]))
Bf = [v for r in B7 for v in r]
S1, S2 = sum(B7[0]), sum(v * v for v in B7[0])
cb = {}
for dd in DIRS7:
    L = lines_of_direction(7, dd)
    cb[dd] = sum(1 for ln in L if sum(B7[a][b] for a, b in ln) == S1 and sum(B7[a][b] ** 2 for a, b in ln) == S2)
chk("49 distinct positive integers; the 35 good lines have one sum and one sum of squares; the other 21 lines not",
    len(set(Bf)) == 49 and min(Bf) == 1 and all(cb[dd] == 7 for dd in good) and all(cb[dd] == 0 for dd in DIRS7 if dd not in good))
print("   largest entry %d, S1 = %d, S2 = %d" % (max(Bf), S1, S2))
nsum = [ln for ln in bad7 if sum(B7[a][b] for a, b in ln) == S1]
nsq = [ln for ln in bad7 if sum(B7[a][b] ** 2 for a, b in ln) == S2]
print("   Table 7: lines of K1, K2, K3 with the sum S1: %d (k1 = %s), with the sum of squares S2: %d" % (
    len(nsum), sorted({k7(a - 3, b - 3)[0] for ln in nsum for a, b in ln}), len(nsq)))
chk("(-) Table 7: none of the 21 lines of K1, K2, K3 has the sum of squares S2; exactly one, the line k1 = 4, has the sum S1",
    len(nsq) == 0 and len(nsum) == 1 and {k7(a - 3, b - 3)[0] for a, b in nsum[0]} == {4})
chk("(-) the sums of cubes of the rows are not all equal", len({sum(v ** 3 for v in r) for r in B7}) > 1)

# ------------------------------------------------------------------------------------------ order 5
print("6. slope squares of order 5 on E_b (coordinates (7) of the note)")
IDX5 = list(range(-2, 3))


def k5(i, j):
    return ((-(i + j)) % 5, (2 * j - i) % 5, (2 * i - j) % 5)


def slope5(E, U, V):
    T = (Fr(0), Fr(0))
    return [[E.slope(E.add(U, E.mul(k5(i, j)[0], T)), E.add(V, E.mul(k5(i, j)[1], T))) for j in IDX5] for i in IDX5]


def cond24(B):
    S1, S2 = sum(B[0]), sum(v * v for v in B[0])
    lines = [B[i] for i in range(5)] + [[B[i][j] for i in range(5)] for j in range(5)]
    lines += [[B[i][i] for i in range(5)], [B[i][4 - i] for i in range(5)]]
    return sum((sum(l) == S1) + (sum(v * v for v in l) == S2) for l in lines), S1, S2, lines[-1]


# Table 8 (left): a slope square with 22 of the 24 conditions, in the form with the smaller sum, which comes from -L(U, V)
bq = Fr(-5, 63)
Eq = Curve(1 - bq, -bq, -bq)
U5, V5 = (Fr(-20, 189), Fr(80, 3969)), (Fr(-1, 12), Fr(1, 216))
chk("b = -5/63: U = (-20/189, 80/3969) and V = (-1/12, 1/216) lie on E_b and are not multiples of T",
    Eq.on(U5) and Eq.on(V5) and all(P not in [Eq.mul(h, (Fr(0), Fr(0))) for h in range(5)] for P in (U5, V5)))
REC5 = [[1, 108, 364, 158, 230], [374, 130, 218, 6, 133], [174, 28, 188, 385, 86], [196, 386, 81, 164, 34], [116, 209, 10, 148, 378]]
forms5 = {}
for c in range(5):
    Pc = bimagic_normal(slope5(Eq, U5, Eq.add(V5, Eq.mul(c, (Fr(0), Fr(0))))))
    forms5[c] = (Pc, smaller_form(Pc))
B5pos, (B5, refl5) = forms5[0]
show(B5)
chk("(+) the slope square L(U, V), in the form with the smaller sum, is the stored copy of the square with largest entry 386 found by the search",
    B5 == REC5)
chk("(-) the stored copy is the form obtained from -L(U, V), not the one from L(U, V), whose sum is larger; with V + cT, c = 1..4, in the place of V the square is not the stored copy, in neither form",
    refl5 and B5pos != REC5 and sum(B5pos[0]) > sum(B5[0]) and all(forms5[c][0] != REC5 and forms5[c][1][0] != REC5 for c in range(1, 5)))
n24, S1q, S2q, anti = cond24(B5)
f5 = sorted(v for r in B5 for v in r)
print("   conditions %d of 24, S1 = %d (%d for the other form), S2 = %d, anti-diagonal sum %d, sum of squares %d"
      % (n24, S1q, sum(B5pos[0]), S2q, sum(anti), sum(v * v for v in anti)))
c15 = 0
for dd in [(0, 1), (1, 0), (1, 1)]:
    for ln in lines_of_direction(5, dd):
        c15 += (sum(B5[a][b] for a, b in ln) == S1q and sum(B5[a][b] ** 2 for a, b in ln) == S2q)
chk("25 distinct positive integers, least 1, largest 386; the 15 lines of R, C, D have one sum and one sum of squares; 22 of the 24 conditions: the anti-diagonal has neither the sum nor the sum of squares",
    len(set(f5)) == 25 and f5[0] == 1 and f5[-1] == 386 and c15 == 15 and n24 == 22 and sum(anti) != S1q and sum(v * v for v in anti) != S2q)

# symbolic: the defect of the sums of squares at A
ts = symbols("t")
bt = (ts ** 2 - 1) / (2 * ts)
A = (bt / 2, bt * (1 + ts) / 4)
a1t, a2t, a3t = 1 - bt, -bt, -bt
chk("A = (b/2, b(1+t)/4) lies on E_b for b = (t^2 - 1)/(2t)",
    simplify(A[1] ** 2 + a1t * A[0] * A[1] + a3t * A[1] - A[0] ** 3 - a2t * A[0] ** 2) == 0)
Tm = {1: (SR(0), SR(0)), 2: (bt, bt ** 2), 3: (bt, SR(0)), 4: (SR(0), bt)}
xs = [sadd(A, Tm[h], a1t, a2t, a3t)[0] for h in range(1, 5)]
D_A = simplify(4 * A[0] - sum(xs))
print("   4 x(A) - sum_{h=1..4} x(A + hT) =", factor(D_A), "  and  -2(1 + b^2) =", factor(simplify(-2 * (1 + bt ** 2))))
chk("4 x(A) - sum_(h=1..4) x(A + hT) = -2 (1 + b^2)", simplify(D_A + 2 * (1 + bt ** 2)) == 0)
cq = symbols("c")
bc_ = cq ** 2 * (2 * cq - 1) / (cq - 1) ** 2
a1c, a2c, a3c = 1 - bc_, -bc_, -bc_
H = (-cq ** 2, cancel(-(a1c * (-cq ** 2) + a3c) / 2))
chk("H = (-c^2, .) is a point of order 2 of E_b for b = c^2 (2c - 1)/(c - 1)^2",
    simplify(H[1] ** 2 + a1c * H[0] * H[1] + a3c * H[1] - H[0] ** 3 - a2c * H[0] ** 2) == 0)
Tc = {1: (SR(0), SR(0)), 2: (bc_, bc_ ** 2), 3: (bc_, SR(0)), 4: (SR(0), bc_)}
D_H = factor(simplify(4 * H[0] - sum(sadd(H, Tc[h], a1c, a2c, a3c)[0] for h in range(1, 5))))
print("   4 x(H) - sum x(H + hT) =", D_H)
chk("4 x(H) - sum x(H + hT) = -2 c (c^2 - 3c + 1)(2c^2 - 2c + 1)/(c - 1)^3",
    simplify(D_H + 2 * cq * (cq ** 2 - 3 * cq + 1) * (2 * cq ** 2 - 2 * cq + 1) / (cq - 1) ** 3) == 0)
chk("b^2 - 11 b - 1 = (c^2 - 3c + 1)(4c^2 - 2c - 1)... : c^2 - 3c + 1 divides the numerator of b^2 - 11b - 1",
    simplify(((bc_ ** 2 - 11 * bc_ - 1) * (cq - 1) ** 4).subs(cq, (3 + 5 ** SR(1, 2)) / 2)) == 0)

# a square with 23 of the 24 conditions: U = A
print("7. a slope square with U = A (23 of 24 conditions)")


def rat_points(E, H):
    out = []
    for q in range(1, H + 1):
        for p in range(-H * 3, H * 3 + 1):
            if math.gcd(p, q) != 1:
                continue
            x = Fr(p, q)
            # y^2 + (a1 x + a3) y - (x^3 + a2 x^2) = 0
            B_ = E.a1 * x + E.a3
            C_ = -(x ** 3 + E.a2 * x * x)
            disc = B_ * B_ - 4 * C_
            if disc < 0:
                continue
            n_, d_ = disc.numerator, disc.denominator
            rn, rd = math.isqrt(n_), math.isqrt(d_)
            if rn * rn == n_ and rd * rd == d_:
                for sgn in (1, -1):
                    out.append((x, (-B_ + sgn * Fr(rn, rd)) / 2))
    return out


best = None
for p in range(-9, 10):
    for q in range(1, 10):
        if p == 0 or abs(p) == q or math.gcd(p, q) != 1:
            continue
        t = Fr(p, q)
        b = (t * t - 1) / (2 * t)
        if b * b - 11 * b - 1 == 0:
            continue
        E = Curve(1 - b, -b, -b)
        Apt = (b / 2, b * (1 + t) / 4)
        tors = [E.mul(h, (Fr(0), Fr(0))) for h in range(5)]
        for Vp in rat_points(E, 12):
            if Vp in tors:
                continue
            try:
                Ls = slope5(E, Apt, Vp)
            except ZeroDivisionError:
                continue
            if any(v is None for r in Ls for v in r):
                continue
            if len({v for r in Ls for v in r}) < 25:
                continue
            Bn = bimagic_normal(Ls)
            mx = max(v for r in Bn for v in r)
            if best is None or mx < best[0]:
                best = (mx, t, b, Apt, Vp, Bn)
mx, t, b, Apt, Vbox, Bbox = best
print("   smallest largest entry in the box |p|, q <= 9, points with denominators <= 12: %d  (t = %s, b = %s, A = (%s, %s), V = (%s, %s))"
      % (mx, t, b, Apt[0], Apt[1], Vbox[0], Vbox[1]))
show(Bbox)
# Table 8 (right) shows this square in the form with the smaller sums, which comes from -L(U, V), and with V moved by a
# multiple of T, which shifts the rows and the columns cyclically and keeps the anti-diagonal: the layout of the stored copy.
REC6 = [[1, 255, 271, 98, 417], [343, 418, 137, 57, 87], [117, 71, 105, 451, 298], [395, 277, 66, 291, 13], [186, 21, 463, 145, 227]]
E6 = Curve(1 - b, -b, -b)
forms = {}
for c in range(5):
    Vc = E6.add(Vbox, E6.mul(c, (Fr(0), Fr(0))))
    Pc = bimagic_normal(slope5(E6, Apt, Vc))
    forms[c] = (Vc, Pc, smaller_form(Pc))
hit = [c for c in range(5) if forms[c][2][0] == REC6]
chk("(+) for exactly one c in 0..4 the slope square L(A, V + cT), in the form with the smaller sum, is the stored copy of the square with largest entry 463",
    len(hit) == 1)
cT = hit[0]
Vp, Bpos, (Bn, refl) = forms[cT]
print("   c = %d, V + cT = (%s, %s); the form with the smaller sum comes from -L(U, V): %s" % (cT, Vp[0], Vp[1], refl))
show(Bn)
chk("(-) the stored copy is the form obtained from -L(A, V + cT), not the one obtained from L(A, V + cT), whose sum is larger",
    refl and Bpos != REC6 and sum(Bpos[0]) > sum(Bn[0]))
chk("(-) for the other four c the square is not the stored copy, in neither form",
    all(forms[c][1] != REC6 and forms[c][2][0] != REC6 for c in range(5) if c != cT))
n24, S1a, S2a, anti = cond24(Bn)
print("   conditions %d of 24, S1 = %d, S2 = %d; anti-diagonal: sum %d, sum of squares %d" % (n24, S1a, S2a, sum(anti), sum(v * v for v in anti)))
chk("with U = A: 25 distinct positive integers, least 1, largest 463; 23 of the 24 conditions; the anti-diagonal has the sum and not the sum of squares",
    len({v for r in Bn for v in r}) == 25 and min(v for r in Bn for v in r) == 1 and max(v for r in Bn for v in r) == mx == 463
    and n24 == 23 and sum(anti) == S1a and sum(v * v for v in anti) != S2a)
c15a = 0
for dd in [(0, 1), (1, 0), (1, 1)]:
    for ln in lines_of_direction(5, dd):
        c15a += (sum(Bn[a][b_] for a, b_ in ln) == S1a and sum(Bn[a][b_] ** 2 for a, b_ in ln) == S2a)
chk("with U = A: the 15 lines of R, C, D have one sum and one sum of squares", c15a == 15)
# ------------------------------------------------------------------------------------------ further facts of the text
print("8. further facts used in the text")
UW = E7.add(U, W)
chk("U + W is not a multiple of T (Table 6), and 2U is not O", UW not in [E7.mul(h, T7) for h in range(7)] and E7.add(U, U) is not None)
# The add-mult square of order 7 from the literature that the text uses as a comparison is not recomputed here.


def points_not_O(E, T, U, V, W):
    """none of the points U + k1 T, V + k2 T, W + k3 T, their sums two by two and U + V + W is O (over the 49 cells)"""
    if E.add(E.add(U, V), W) is None:
        return False
    for i in IDX7:
        for j in IDX7:
            k1, k2, k3 = k7(i, j)
            X = [E.add(U, E.mul(k1, T)), E.add(V, E.mul(k2, T)), E.add(W, E.mul(k3, T))]
            if any(P is None for P in X):
                return False
            if any(X[a] == E.neg(X[c]) for a, c in ((0, 1), (0, 2), (1, 2))):
                return False
    return True


def chords_only(E, T, U, V, W):
    """in every cell x(U + k1 T) != x(V + k2 T) and x(U + V + (k1 + k2) T) != x(W + k3 T): both slopes of Phi are slopes of chords"""
    for i in IDX7:
        for j in IDX7:
            k1, k2, k3 = k7(i, j)
            X1, X2, X3 = E.add(U, E.mul(k1, T)), E.add(V, E.mul(k2, T)), E.add(W, E.mul(k3, T))
            S12 = E.add(X1, X2)
            if X1 is None or X2 is None or X3 is None or S12 is None or X1[0] == X2[0] or S12[0] == X3[0]:
                return False
    return True


def disc_of(E):
    b2, b4, b6 = E.a1 ** 2 + 4 * E.a2, 2 * E.a4 + E.a1 * E.a3, E.a3 ** 2 + 4 * E.a6
    b8 = E.a1 ** 2 * E.a6 + 4 * E.a2 * E.a6 - E.a1 * E.a3 * E.a4 + E.a2 * E.a3 ** 2 - E.a4 ** 2
    return -b2 ** 2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6


chk("the four curves of Tables 6, 7 and 8 are non-singular: their discriminants are not 0, and that of E_d at d = -45/11 is d^7 (d - 1)^7 (d^3 - 8d^2 + 5d + 1)",
    all(disc_of(E_) != 0 for E_ in (E7, Eb7, Eq, E6)) and disc_of(E7) == d ** 7 * (d - 1) ** 7 * (d ** 3 - 8 * d ** 2 + 5 * d + 1)
    and disc_of(Curve(1, 0, 0)) == 0)
chk("Table 6: none of the points U + k1 T, V + k2 T, W + k3 T, their sums two by two and U + V + W is O",
    points_not_O(E7, T7, U, V, W))
chk("Table 6: in every cell U + k1 T and V + k2 T have different x, and so have their sum and W + k3 T: both slopes are slopes of chords",
    chords_only(E7, T7, U, V, W))
chk("(-) with V in the place of U this test fails (the two points coincide in the cells with k1 = k2)", not chords_only(E7, T7, V, V, W))
chk("(-) with W replaced by -U - V this test fails (U + V + W = O)", not points_not_O(E7, T7, U, V, E7.neg(E7.add(U, V))))
chk("x(U) is not 0, beta or gamma, the x-coordinates of the multiples of T other than O", U[0] not in (0, b7, c7))

# ------------------------------------------------------------------------------------------ Proposition 9.5 at an instance
print("9. the proof of Proposition 9.5 at an instance: Q = nU close to O")
KQ = 25
Q, xs_ = None, {}
for n_ in range(1, KQ + 1):
    Q = E7.add(Q, U)
    xs_[n_] = abs(Q[0])
print("   |x(nU)| for n = 1..%d, rounded: %s" % (KQ, " ".join("%.3g" % float(v) for v in xs_.values())))
chk("of the multiples nU, n = 1..25, the last has by far the largest |x|: |x(25 U)| > 10^5, all others < 10^3",
    xs_[KQ] > 10 ** 5 and all(v < 1000 for n_, v in xs_.items() if n_ != KQ))
MQ = square7(E7, T7, U, E7.add(V, Q), W)
fq = [v for r in MQ for v in r]
chk("M(U, V + 25 U, W): the points of the 49 cells and their sums are not O, both slopes are slopes of chords, and the 49 entries are finite",
    points_not_O(E7, T7, U, E7.add(V, Q), W) and chords_only(E7, T7, U, E7.add(V, Q), W) and all(v is not None for v in fq))
ratio = [MQ[i][j] / M7[i][j] for i in range(7) for j in range(7)]
print("   entry of M(U, V + 25 U, W) / entry of M(U, V, W): between %.4f and %.4f; x(25 U) has %d digits in the numerator"
      % (float(min(ratio)), float(max(ratio)), len(str(abs(Q[0].numerator)))))
chk("its 49 entries are distinct and negative, as those of M(U, V, W), each between 0.8 and 1.2 times the entry of M(U, V, W) in the same cell",
    len(set(fq)) == 49 and all(v < 0 for v in fq) and all(v < 0 for r in M7 for v in r) and all(Fr(4, 5) < q_ < Fr(6, 5) for q_ in ratio))
SQ_, PQ_ = sum(MQ[0]), math.prod(MQ[0])
cq_ = {dd: sum(1 for ln in lines_of_direction(7, dd) if sum(MQ[a][b_] for a, b_ in ln) == SQ_ and math.prod(MQ[a][b_] for a, b_ in ln) == PQ_)
       for dd in DIRS7}
chk("its 35 good lines have one sum and one product, and none of the other 21 lines has both",
    all(cq_[dd] == 7 for dd in good) and all(cq_[dd] == 0 for dd in DIRS7 if dd not in good))
chk("it is not a multiple of M(U, V, W)", len(set(ratio)) > 1)
M1 = square7(E7, T7, U, E7.add(V, U), W)
f1 = [v for r in M1 for v in r]
chk("(-) for Q = U, which is not close to O, the square M(U, V + U, W) has entries of both signs",
    all(v is not None for v in f1) and any(v > 0 for v in f1) and any(v < 0 for v in f1))


def frac_tex(q):
    q = Fr(q)
    if q.denominator == 1:
        return str(q.numerator)
    sgn = "-" if q < 0 else ""
    return "%s\\tfrac{%d}{%d}" % (sgn, abs(q.numerator), q.denominator)


def pt_tex(P):
    return "\\bigl(%s,\\,%s\\bigr)" % (frac_tex(P[0]), frac_tex(P[1]))


def grp(n):
    s_ = str(abs(n))
    out = ""
    if len(s_) <= 4:          # four digits without a space, as in the note
        return ("-" if n < 0 else "") + s_
    while len(s_) > 3:
        out = "\\," + s_[-3:] + out
        s_ = s_[:-3]
    return ("-" if n < 0 else "") + s_ + out


def tab(M, spec=None):
    n = len(M)
    rows = " \\\\\n".join(" & ".join(str(v) for v in r) for r in M)
    return "\\begin{tabular}{%s}\n%s\n\\end{tabular}" % (spec or ("r" * n), rows)


def ptex(n):
    out = []
    m = abs(n)
    q_ = 2
    while q_ * q_ <= m:
        e = 0
        while m % q_ == 0:
            m //= q_
            e += 1
        if e:
            out.append("%d^{%d}" % (q_, e) if e > 1 else "%d" % q_)
        q_ += 1
    if m > 1:
        out.append(str(m))
    return "\\cdot ".join(out)


fig = []
for i in IDX7:
    cells = []
    for j in IDX7:
        k1, k2, k3 = k7(i, j)
        txt = "%d%d%d" % (k1, k2, k3)
        cells.append("\\textbf{%s}" % txt if (i + j) % 7 == 0 else txt)
    fig.append(" & ".join(cells))
figtex = "\\begin{tabular}{|c|c|c|c|c|c|c|}\n\\hline\n" + " \\\\ \\hline\n".join(fig) + " \\\\ \\hline\n\\end{tabular}"
n24b, S1b, S2b, antib = cond24(B5)
out = []
out.append("% generated by squares_of_order_7_check.py --tex; do not edit")
out.append("\\newcommand{\\figkseven}{%s}" % figtex)
out.append("\\newcommand{\\tabsix}{%s}" % tab(I7))
out.append("\\newcommand{\\tabseven}{%s}" % tab(B7))
out.append("\\newcommand{\\tabeightl}{%s}" % tab(B5))
out.append("\\newcommand{\\tabeightr}{%s}" % tab(Bn))
out.append("\\newcommand{\\sixd}{%s}\\newcommand{\\sixbeta}{%s}\\newcommand{\\sixgamma}{%s}" % (frac_tex(d), frac_tex(b7), frac_tex(c7)))
out.append("\\newcommand{\\sixU}{%s}\\newcommand{\\sixV}{%s}\\newcommand{\\sixW}{%s}" % (pt_tex(U), pt_tex(V), pt_tex(W)))
out.append("\\newcommand{\\sixS}{%s}\\newcommand{\\sixP}{%s}\\newcommand{\\sixmax}{%s}" % (grp(S7), ptex(P7), grp(max(flat))))
out.append("\\newcommand{\\sevend}{%s}\\newcommand{\\sevenbeta}{%s}\\newcommand{\\sevengamma}{%s}" % (frac_tex(d2), frac_tex(bb), frac_tex(cc)))
out.append("\\newcommand{\\sevenU}{%s}\\newcommand{\\sevenV}{%s}" % (pt_tex(Ub), pt_tex(Vb)))
out.append("\\newcommand{\\sevenSone}{%s}\\newcommand{\\sevenStwo}{%s}\\newcommand{\\sevenmax}{%s}" % (grp(S1), grp(S2), grp(max(Bf))))
out.append("\\newcommand{\\eightlb}{%s}\\newcommand{\\eightlU}{%s}\\newcommand{\\eightlV}{%s}" % (frac_tex(bq), pt_tex(U5), pt_tex(V5)))
out.append("\\newcommand{\\eightlSoneother}{%s}" % grp(sum(B5pos[0])))
out.append("\\newcommand{\\eightlSone}{%s}\\newcommand{\\eightlStwo}{%s}\\newcommand{\\eightlmax}{%s}" % (grp(S1b), grp(S2b), grp(max(f5))))
out.append("\\newcommand{\\eightlanti}{%s}\\newcommand{\\eightlantisq}{%s}" % (grp(sum(antib)), grp(sum(v * v for v in antib))))
out.append("\\newcommand{\\eightrt}{%s}\\newcommand{\\eightrb}{%s}\\newcommand{\\eightrU}{%s}\\newcommand{\\eightrV}{%s}"
           % (frac_tex(t), frac_tex(b), pt_tex(Apt), pt_tex(Vp)))
out.append("\\newcommand{\\eightrSone}{%s}\\newcommand{\\eightrStwo}{%s}\\newcommand{\\eightrmax}{%s}" % (grp(S1a), grp(S2a), grp(mx)))
out.append("\\newcommand{\\eightrSoneother}{%s}" % grp(sum(Bpos[0])))
out.append("\\newcommand{\\eightrantisq}{%s}" % grp(sum(v * v for v in anti)))
print()
print("checks run: %d, failed: %d, time %.1f s" % (NCHK, len(FAIL), time.time() - T0))
if FAIL:
    print("FAILED: " + "; ".join(FAIL))
    sys.exit(1)
if "--tex" in sys.argv:                     # only after all checks have passed
    tp = sys.argv[sys.argv.index("--tex") + 1]
    out.append("\\newcommand{\\nchecks}{%d}" % NCHK)
    with open(tp, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(out) + "\n")
    print("LaTeX tables written to " + tp)
