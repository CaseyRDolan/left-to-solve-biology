"""Exact SAIRS certificates. Only the Python standard library is required."""
from fractions import Fraction as F
from itertools import product
import json
from math import comb, prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Poly:
    """Sparse polynomials over Q. A sorted string represents a monomial."""
    def __init__(self, terms):
        self.terms = {k: v for k, v in terms.items() if v}

    @staticmethod
    def of(x):
        if isinstance(x, Poly):
            return x
        require(isinstance(x, (int, F)), "non-rational coefficient")
        return Poly({"": x})

    def __add__(self, other):
        out = self.terms.copy()
        for k, v in Poly.of(other).terms.items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = {}
        for k, v in self.terms.items():
            for j, w in Poly.of(other).terms.items():
                a = "".join(sorted(k + j))
                out[a] = out.get(a, 0) + v*w
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        require(type(n) is int and n >= 0, "bad power")
        out = Poly.of(1)
        for _ in range(n):
            out = out * self
        return out


def symbols(names):
    return tuple(Poly({c: 1}) for c in names)


def bernstein(p):
    """Coefficients of p on [0,1]^2 in the tensor Bernstein basis."""
    require(p.terms and all(set(k) <= set("xy") for k in p.terms), "variables")
    a = {(k.count("x"), k.count("y")): v for k, v in p.terms.items()}
    m = max(i for i, j in a)
    n = max(j for i, j in a)
    for u in range(m+1):
        for v in range(n+1):
            yield sum(c * F(comb(u, i)*comb(v, j), comb(m, i)*comb(n, j))
                      for (i, j), c in a.items() if i <= u and j <= v)


def four_forms():
    """The general argument, last case. Parameters are scaled to max(a,b)=1."""
    x, y = symbols("xy")
    n = (1+x)*F(1, 2)
    h = 1+n*y
    W = h*(1+n)-n                         # h ell
    count = 0
    coeffs = [[], []]
    for b, d, (l, N) in product((n, 1), (1+4*n, F(4, 3)+n),
                                ((n+h, 1+2*n), (1, 1))):
        # eta = ell/d, H0 = b/ell, q0 = b*l/(h*N).
        # Multiply the symmetric matrix of twice the form by R = 4 h d N.
        R = 4*h*d*N
        aa = 2*R
        bb = 8*W*N
        cc = 8*b*b*l
        bc = 2*b*h*N
        A = R + 4*W*N - 3*h*d*N
        B = 4*b*l*d + 4*b*h*N - 3*b*d*N
        step = 3*(h-b)*d*N
        for ab, ac in ((A, B), (A, B-step), (A+step, B), (A-step, B-step)):
            minor = bb*cc - bc**2
            det = aa*minor - ab**2*cc + 2*ab*ac*bc - ac**2*bb
            for i, polynomial in enumerate((minor, det)):
                coeffs[i].extend(bernstein(polynomial))
            count += 1
    require(count == 32, "endpoint matrices")
    for group in coeffs:
        require(min(group) > 0, ("nonpositive Bernstein coefficient", min(group)))
    return {"matrices": count, "coefficient_counts": [len(c) for c in coeffs],
            "least_coefficients": [str(min(c)) for c in coeffs]}


def identities():
    """Compare coefficients after clearing the positive denominators in sections 1-3."""
    checks = []

    def zero(p, label):
        require(not p.terms, (label, p.terms))
        checks.append(label)

    a, b, al, g, m, p, q, u = symbols("abigmpqu")
    # u = mu + gamma.  Check equilibrium with S*,A*,I* multiplied by P*D.
    P = b*p + al*q
    k = b+al
    C, D = a+b+g, a*b+g*k
    margin = P*u-m*a*b
    s0, a0, i0 = a*b*D, b*margin, al*margin
    den = P*D
    force0 = p*a0+q*i0
    zero(al*a0-b*i0, "I equilibrium")
    zero(force0*s0-a*a0*den, "A equilibrium")
    zero((u*den-m*s0-g*(a0+i0))*den-force0*s0, "S equilibrium")
    zero(m*C-D-((m-g)*C+g*(a-al+g)-a*b), "case boundary")

    z, r, X, R, L, lam = symbols("zrXRLF")
    # z = p/P, H = 1+zr.  Use alpha A = (r+b)I and PS = X+ab.
    sig = a*b*z
    ell = a+b-sig
    H = 1+z*r
    J = g*(1-k*z)
    U = r*(r+ell)                  # H T
    W = a*b*H+g*(r+k)              # H Q
    F0 = r*r+C*r+D
    zero(H*X-ell*r-((X+a*b)*H-a*(r+b)-b*r), "I'' / I")
    zero(U+a*b*H-(r+a)*(r+b), "T lower endpoint")
    zero(H*X+W-(H*(X+a*b)+g*(r+k)), "S loss")
    zero(W-D*H-J*r, "H Q")
    zero((sig+g)*H-z*W-J, "H^2 Q'")
    zero(U+W-F0, "H(T+Q)")
    zero(ell*r*F0-D*U-r*r*(ell*(C+r)-D), "tangent value")
    zero((m+ell+lam)*(m*ell+C*lam)-D*lam -
         ((m+ell)*m*ell+C*lam**2+lam*(m*ell+(m+ell)*C-D)), "cubic")
    zero((b+g)*C-D-(b*b+g*(a+b-al+g)), "cubic sign")

    # Here a = M, b = n, with no order needed in the identities.
    zero(ell*(C-b)-D-(a*(a-sig)+g*(ell-k)), "negative r margin")
    E2 = ell**2+2*ell*(sig+g)-2*D
    zero(E2-(a*a+b*b-sig**2-2*g*(k-ell)), "positive r margin")
    zero((2*D*ell*r+ell**2*r*r)*W-2*D**2*U -
         r*r*(D*E2+ell**2*(sig+g)*r), "exp lower bound")

    x, t, Q, K, c = symbols("xtQKc")
    # c = kappa*I, R = ell*r/D.  Multiply V' by H(1+x)(1+t)^2.
    d = (1+x)*(1+t)**2
    dx = m*(L-Q*x)-c*H*Q*(1+x)
    raw = (H*x*(1+t)**2*dx - J*K*Q*(x-t)*d
           + c*H**2*Q*x*d - m*L*H*(R*d+(x-t)*(1+x)))
    dissip = (-m*L*H*(R*d-t*(1+x)*(1+t)+(x-t)**2)
              - m*Q*H*x*x*(1+t)**2 + J*K*Q*(t-x)*d)
    zero(raw-dissip, "log storage derivative")
    zero((t-x)+x*(1+t)-t*(1+x), "mixed sign remainder")
    zero(x*x-((1+x)*x-x), "log upper bound remainder")
    return checks


class Interval:
    """Closed rational intervals. All division is by a strictly positive interval."""
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        require(self.lo <= self.hi, "reversed interval")

    @staticmethod
    def of(x):
        return x if isinstance(x, Interval) else Interval(x)

    def __add__(self, other):
        y = Interval.of(other)
        return Interval(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        y = Interval.of(other)
        vals = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = Interval.of(other)
        require(y.lo > 0, "denominator")
        return self * Interval(1/y.hi, 1/y.lo)

    def ends(self):
        return [str(self.lo), str(self.hi)]


RATES = ("mu", "nu", "gamma", "alpha", "delta_A", "delta_I", "beta_A", "beta_I")
BOXES = {
    "Edge": (("1/1000", "1/100"), ("1/10", "1/5"), (39, 40), (980, 1000),
             ("1/100", "1/50"), ("14/5", "31/10"), (5, 10), (20, 50)),
    "Wide": (("1/1000", "1/10"), ("1/1000", "1/10"), (1, 2), (4, 8),
             ("1/4", 2), (3, 6), (7, 64), (128, 1024))
}


def certify(name, endpoints):
    box = [Interval(*pair) for pair in endpoints]
    require(len(box) == 8 and all(0 < y.lo < y.hi for y in box), "8D")
    mu, nu, g, al, da, di, p, q = box
    a, b, m = al+da+mu, di+mu, g+mu+nu
    k, h, P = al+b, b+al*q/p, b*p+al*q
    C, D = a+b+g, a*b+g*k
    # Rearrange abp/P to reduce interval dependency on alpha.
    sig = b/(b/a+q/(p*(1+(da+mu)/al)))
    ell = a+b-sig
    S0 = 1-nu/m
    S = a*b/P
    R0 = S0/S
    A = b*m*(S0-S)/D
    I = al*m*(S0-S)/D
    rec = (da*A+di*I+nu*S)/(mu+g)
    eq = dict(S=S, A=A, I=I, R=rec)
    # Conservation gives an additional simultaneous bound on each coordinate.
    for key, value in eq.items():
        upper = 1-sum(y.lo for key2, y in eq.items() if key2 != key)
        eq[key] = Interval(value.lo, min(value.hi, upper))
    require(all(0 < y.lo <= y.hi < 1 for y in eq.values()), "equilibrium")
    # Enclose the min and max even when the order of a and b can change.
    M = Interval(max(a.lo, b.lo), max(a.hi, b.hi))
    n = Interval(min(a.lo, b.lo), min(a.hi, b.hi))
    # Each margin holds everywhere on this leaf, without parameter sampling.
    margins = {
        "beta_A - delta_I": p-di, "R0 - 1": R0-1,
        "L": P*(S0-S), "h - M": h-M, "g": g, "M - g": M-g,
        "h - k": al*(q-p)/p, "k - n (lower bound alpha)": al,
        "m - g": mu+nu, "D - mC": a*b-g*(da+mu+g)-(mu+nu)*C,
        "H(-n)": 1-n/h, "ell - n": M*(1-n/h),
        "J": g*al*(q-p)/P, "m H(-n) - J": (mu+nu)*(1-n/h)+g*(k-n)/h,
        "F(-n)": g*(k-n), "8g - min(a,b)": 8*g-n,
        "ell(C-n) - D": M*M*(1-n/h)+g*(da+mu-sig),
        "ell^2 + 2ell(sigma+g) - 2D": M*M+n*n*(1-M/h)*(1+M/h)+2*g*(da+mu-sig),
    }
    if name == "Edge":
        # t_desk = D/(m ell), s_desk = 1-b/h
        excess = (a*b-g*(da+mu)-(mu+nu)*(a+b)+m*sig)/(m*ell)
        margins.update({"s_desk - 15/16": F(1, 16)-b/h,
                        "t_desk - 1": excess,
                        "10/9 - t_desk": F(1, 9)-excess,
                        "R0 - 7/4": R0-F(7, 4), "nu - delta_A": nu-da})
        U = (mu+nu)*S+a*A
        margins["failure of 2b in PR442"] = 2500*(g/U)*(g/U)*(g/U)*(g/U)*S-169
    pivots = {"I equation": b, "A equation": P, "S equation": D, "R equation": mu+g}
    for key, val in (margins | pivots).items():
        require(val.lo > 0, (name, key, val.ends()))
    volume = prod(y.hi-y.lo for y in box)
    print(json.dumps({"box": name, "rates": {k: v.ends() for k, v in zip(RATES, box)},
                      "R0": R0.ends(), "equilibrium": {k: v.ends() for k, v in eq.items()},
                      "uniqueness_positive_divisors": {k: str(v.lo) for k, v in pivots.items()},
                      "section_3_lower_bounds": {k: str(v.lo) for k, v in margins.items()},
                      "volume": str(volume)}))
    return volume


if __name__ == "__main__":
    print(json.dumps({"polynomial_identities": identities(), "section_7": four_forms()}))
    require(BOXES["Edge"][2][0] > BOXES["Wide"][2][1], "disjoint gamma intervals")
    total = sum(certify(name, pairs) for name, pairs in BOXES.items())
    print(json.dumps({"interval": [str(total), str(total)]}))
