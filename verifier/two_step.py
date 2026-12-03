"""Exact replay of the two-step DRS bound for 0 < lambda <= phi.

The two branches use the sharp cap and 11/6 respectively.
"""
from fractions import Fraction as Q
from itertools import permutations

from verifier.pure_poly import mv_vars, p_bernstein_unit, p_exact_div
from verifier.rational_core import require


def reduced_coefficients(poly, endpoint):
    """Reduce in s=1/r_* modulo 7s^2-2s-1, then evaluate the affine remainder."""
    coefficients = [Q(0)] * (1 + max(m[0] for m in poly.terms))
    powers = [Q(1), endpoint]
    for monomial, value in poly.terms.items():
        t_power, s_power, *rest = monomial
        require(not any(rest), "unexpected trajectory variable")
        while len(powers) <= s_power:
            powers.append((2*powers[-1] + powers[-2])/7)
        coefficients[t_power] += value * powers[s_power]
    return coefficients


def determinant(matrix, size):
    total = 0
    for order in permutations(range(size)):
        inversions = sum(order[i] > order[j] for i in range(size) for j in range(i+1, size))
        term = (-1)**inversions
        for i, j in enumerate(order):
            term *= matrix[i][j]
        total += term
    return total


def verify_branch(*, overrelaxed):
    t, s, w, a, b, c, u, v = mv_vars(8)
    lam = 1+t if overrelaxed else t
    h, j = 1+lam, 1+2*lam
    den = 2*h*j
    # Every weight in this block is multiplied by den.
    if overrelaxed:
        inv_rho = Q(6, 11)
        smooth = {
            (0, 1): j*lam*(-lam**2+9*lam-3), (0, 2): 8*j**2,
            (0, 3): j*(lam**3-lam**2+7*lam+4),
            (1, 0): 2*den, (1, 2): 8*j, (1, 3): j*(lam**3+lam**2-3*lam+2),
            (2, 1): den*(lam**2-5*lam+7), (2, 3): den*(-lam**2+5*lam+1),
        }
        p, q, reverse = 8*lam*h**2, 8*h**3, 0*t
    else:
        inv_rho = s
        smooth = {
            (0, 1): j*lam*(4*lam+1), (0, 2): j*(lam**2+15*lam+8),
            (0, 3): j*(lam**2+6*lam+4), (1, 0): 2*j*lam*(lam+3),
            (1, 2): j*(lam**2+lam+6), (1, 3): j*lam**2, (2, 0): 2*den*(1-lam),
            (2, 1): 3*den, (2, 3): den*(3*lam+2),
        }
        p, q, reverse = 2*h*lam*(5*lam+3), 2*h*(3*lam**2+9*lam+4), den*(1-lam)
    for weight in (*smooth.values(), p, q, reverse):
        if not weight.is_zero():
            require(min(p_bernstein_unit(reduced_coefficients(weight, Q(0)))) >= 0, "negative multiplier")
    require((p+q-4*h*den).is_zero(), "nonsmooth balance")

    x1, y1 = w-a, w-2*a-u
    w2 = w-lam*(a+u)
    x2, y2 = w2-b, w2-2*b-v
    positions, gradients = (0, x1, x2, y2), (0, a, b, c)
    balance = [0*t for _ in positions]
    # Scaled gap after subtracting the slacks. Check function-value balance separately.
    residual = den**2*w**2 + den*(-p*u*y1-q*v*y2
                    + (p+reverse)*v*(y1-y2)+reverse*u*(y2-y1))
    for (i, k), weight in smooth.items():
        balance[i] += weight
        balance[k] -= weight
        residual += den*weight*(gradients[k]*(positions[i]-positions[k])
                                + inv_rho*(gradients[i]-gradients[k])**2/2)
    require(all(f.is_zero() for f in balance[1:3]) and
            (balance[3]+4*h*den).is_zero(), "smooth balance")

    center = (smooth[0, 1]*a+smooth[0, 2]*b+smooth[0, 3]*c+p*u+q*v)/2
    residual -= (den*w-center)**2
    # In the new coordinates u stands for the old u-v; v must disappear.
    residual = residual.subs({6: u+v})
    if overrelaxed:
        residual -= 16*lam*h**3*(1+lam-lam**2)*(u+j*(a-c)/8)**2
        size = 3
        divisors = (176*h**2, 484*h**2, 5324*h)
        endpoints = (Q(6, 11),)
    else:
        size = 4
        divisors = (16*h**2, 16*h**2, 8*h, 32*h**2*j**2)
        endpoints = (Q(6, 11), Q(11, 20))

    # The coefficients of the remaining quadratic form are polynomials in t and s.
    block = [[0*t for _ in range(size)] for _ in range(size)]
    for powers, value in residual.terms.items():
        et, es, ew, ea, eb, ec, eu, ev = powers
        require(ew+ev == 0 and ea+eb+ec+eu == 2 and (size == 4 or eu == 0),
                "unexpected residual monomial")
        i, k = [index for index, exponent in enumerate((ea, eb, ec, eu)) for _ in range(exponent)]
        term = value*t**et*s**es
        if i != k:
            term = term/2
            block[k][i] += term
        block[i][k] += term

    minima = []
    for order, divisor in enumerate(divisors, 1):
        numerator = divisor*determinant(block, order)
        scale = den**(2*order)
        if not overrelaxed and order >= 3:
            scale *= lam
        controls = []
        for endpoint in endpoints:
            co = p_exact_div(reduced_coefficients(numerator, endpoint),
                             reduced_coefficients(scale, endpoint))
            controls.extend(p_bernstein_unit(co))
        require(min(controls) > 0, "nonpositive principal minor")
        minima.append(str(min(controls)))
    return minima


def verify_two_step_theorem():
    # The positive root 1/r_* of 7s^2-2s-1 lies between the two rational endpoints.
    for x, sign in ((Q(6, 11), -1), (Q(11, 20), 1)):
        require(sign*(7*x*x-2*x-1) > 0, "incorrect inverse cap bracket")
    # 4D = 5-(2*lambda-1)^2, so the explicit square has nonnegative
    # weight up to and including phi, where its coefficient vanishes.
    lam, = mv_vars(1)
    require((4*(1+lam-lam**2)-5+(2*lam-1)**2).is_zero(), "golden factor")
    return {"golden_factor": "1+lambda-lambda^2", "bernstein_minima": {
        "(0,1] at r_*": verify_branch(overrelaxed=False),
        "[1,phi] at 11/6": verify_branch(overrelaxed=True),
    }}
