"""Reproduce every check in note 16.
Install: python3 -m pip install python-flint==0.9.0
Run without -O: python3 认证示例.py
"""
if not __debug__:
    raise RuntimeError("Run without -O: certification requires assertions.")

import flint
from flint import arb, acb, ctx
from fractions import Fraction


def exact_checks():
    # Section 2: the certificate 641 * 6700417 for F_5 = 2^32 + 1
    assert 2**32 + 1 == 4294967297
    assert 641 * 6700417 == 2**32 + 1
    # Section 3: rational bounds for sqrt(2)
    assert Fraction("1.414")**2 < 2 < Fraction("1.415")**2


def theta(t):
    return (acb(arb(1)/4, t/2).lgamma().imag
            - t*arb.pi().log()/2)


def Z(t):
    w = acb(0, theta(t)).exp()*acb(arb(1)/2, t).zeta()
    assert w.imag.contains(0)
    return w.real


def sign(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    raise ValueError("Sign not certified; stop.")


def local_checks():
    # Section 3: lambda_1 > 0
    e = arb.const_euler()
    g = (4*arb.pi()).log()
    assert arb("0.57721") < e < arb("0.57722")
    assert arb("2.53102") < g < arb("2.53103")
    lam = 1 + e/2 - g/2
    assert arb("0.02309") < lam < arb("0.02310")
    # Section 4: a sign change of Z near the first zero
    assert arb("-0.000019941389") < Z(arb("14.1347"))
    assert Z(arb("14.1347")) < arb("-0.000019941387")
    assert arb("0.000059374978") < Z(arb("14.1348"))
    assert Z(arb("14.1348")) < arb("0.000059374981")


def count_and_integrate():
    # Section 5: Turing's criterion for RH(600)
    assert arb(600) > 168*arb.pi()
    right = []
    previous = sign(Z(arb(0)))
    for k in range(1, 12201):
        current = sign(Z(arb(k)/20))
        if current != previous:
            right.append(k)
        previous = current
    m = sum(k <= 12000 for k in right)
    tail = [k for k in right if k > 12000]
    assert m == 341
    assert tail == [12033, 12052, 12073, 12093,
                    12128, 12169, 12188]
    area = Fraction(10*m) + sum(
        (Fraction(12200-k, 20) for k in tail), Fraction(0))
    assert area == Fraction(17216, 5)

    J = arb(0)
    for k in range(60000, 61000):
        X = arb(2*k+1)/200 + arb(0, arb(1)/200)
        J += theta(X)/100
    J /= arb.pi()
    assert arb("3433.6") < J < arb("3433.8")
    A = arb(area.numerator)/area.denominator
    Q = A - 10 - J
    L = arb("-0.6")
    U = arb("2.067") + arb("0.059")*arb(610).log()
    assert Q > L
    assert U < arb("2.446")
    assert L + 10 > U
    print(ctx.prec, "bits: m(600) =", m,
          "; m(610) =", len(right))
    print("J in (3433.6, 3433.8); Q > -0.6; U < 2.446")
    print("Turing test passed: 9.4 > 2.446")


if __name__ == "__main__":
    exact_checks()
    print("python-flint", flint.__version__)
    for bits in (160, 224):
        with ctx.workprec(bits):
            local_checks()
            count_and_integrate()
