"""Exact small-relaxation prefix, star startup and shifted tail."""
from fractions import Fraction as Q
from itertools import product
from math import comb

from verifier.pure_poly import QSqrt2, mv_vars, p_bernstein_unit
from verifier.rational_core import require


RHO = Q(64, 35)


def _verify_kappa_exact_r_star_and_dr() -> None:
    """Verify 5*(2+t)*kappa(t, r_*) >= 2*t over Q(sqrt(2))[t] and -d/dr kappa(t, r) > 0 on t, r > 0."""
    star = QSqrt2(Q(-1), Q(2))
    # kappa(t, star) constant term 2*(8 - (1 + star)^2) == 0
    num = [
        QSqrt2(0, 0),
        2 * (11 - 3 * star - star * star),
        10 - 2 * star,
        QSqrt2(1, 0),
    ]
    den = [
        14 + 4 * star,
        22 + 4 * star,
        10 + star,
        QSqrt2(1, 0),
    ]
    require(all(c.is_pos() for c in den), "Denominator of kappa(t, r_*) not positive")
    # Check polynomial P(t) = 5*(2+t)*num(t) - 2*t*den(t) has all coefficients > 0 in Q(sqrt(2))
    p = [QSqrt2(0, 0) for _ in range(5)]
    for i, c in enumerate(num):
        p[i] = p[i] + 10 * c
        p[i + 1] = p[i + 1] + 5 * c
    for i, c in enumerate(den):
        p[i + 1] = p[i + 1] - 2 * c
    require(all(c.is_pos() for c in p if c != 0) and any(c != 0 for c in p),
            "Exact r_* terminal inequality 5*(2+t)*kappa(t, r_*) >= 2*t failed")

    # Check -d/dr kappa(t, r) > 0 for all t > 0, r > 0 via bivariate MVPoly
    t_s, r_s = mv_vars(2)
    num_mv = t_s**3 + (10 - 2 * r_s) * t_s**2 + 2 * (11 - 3 * r_s - r_s**2) * t_s + 2 * (8 - (1 + r_s) ** 2)
    den_mv = t_s**3 + (10 + r_s) * t_s**2 + (22 + 4 * r_s) * t_s + 14 + 4 * r_s
    neg_dr_num = -(num_mv.diff(1) * den_mv - num_mv * den_mv.diff(1))
    require(bool(neg_dr_num.terms) and all(c > 0 for c in neg_dr_num.terms.values()),
            "d/dr kappa(t, r) < 0 check failed")
    require(all(c > 0 for c in den_mv.terms.values()), "kappa denominator bivariate positivity failed")


def verify_three_point_terminal_and_local_energy() -> None:
    """Verify exact local energy identities and three-point terminal decomposition in Q."""
    # Variables: 0:i, 1:l, 2:r, 3:a, 4:b, 5:d, 6:D, 7:J, 8:S, 9:theta
    i, l, r, a, b, d, D, J, S, theta = mv_vars(10)
    t_i, u_i = (i - 1) * l, i * l
    raw = 2 * l * J + u_i * (2 * (1 + t_i) * d * D - u_i * D * D - 2 * d * b + 2 * a * D + 2 * S)
    # Clear denominator r to stay pure polynomial in MVPoly!
    # r * residual:
    r_residual = r * raw - 2 * i * ((1 + t_i) * (D - b) * (l * d - b - D) * r + t_i * (l * d * b * r - (r + 1) * b * b))
    # Substituted r*corrected*u_i: evaluate at J -> a^2/(2r), S -> b^2/(2r) => r*raw + l*(i*(a-b)^2 - (i-1)*a^2):
    r_sub = (
        l * a * a
        + u_i * (2 * r * (1 + t_i) * d * D - r * u_i * D * D - 2 * r * d * b + 2 * r * a * D + b * b)
        - 2 * i * ((1 + t_i) * (D - b) * (l * d - b - D) * r + t_i * (l * d * b * r - (r + 1) * b * b))
    )
    r_corrected = r_sub + l * (i * (a - b) ** 2 - (i - 1) * a * a)
    # r * l * target (clear u_i = i * l too -> multiply by r * i * l^2):
    target_num = (
        2 * a * a * l
        + 2 * i * r * l * a * D
        - 2 * i * l * a * b
        + i * ((2 - l) * i * l + 2 * (1 - l)) * r * D * D
        + i * (2 * i * l - 2 * r) * b * b
    )
    require((r_corrected - target_num).is_zero(), "Scaled potential step identity failed")

    # Local energy square completion: multiply by 2 * r * (2 - theta)
    r_2mt = 2 * r * (2 - theta)
    local_cleared = (
        theta * (l * J + u_i * S) * r_2mt
        + (2 - theta) * (l * (2 * r * J - a * a) + u_i * (2 * r * S - b * b)) * (2 - theta)
        + l * ((2 - theta) * a + 2 * r * i * D) ** 2
        + i * (2 * (1 + t_i) * (2 - theta) - (l * (2 - theta) + 2 * r) * u_i) * (2 * r) * D * D
        + i * (4 * t_i * (2 - theta) - 4 * r * (2 - theta) + (2 - theta) * (2 - theta) * l) * b * b
    )
    require((r_residual * 2 * (2 - theta) - local_cleared).is_zero(), "Local energy square completion failed")

    # Shifted potential gradient difference identity
    require(((a * a - (a - b) ** 2 - 2 * a * b + b * b)).is_zero(), "Shifted gradient identity failed")

    # Three-point terminal decomposition: 0:t, 1:r, 2:x, 3:d, 4:a, 5:c, 6:fx, 7:fy, 8:g
    t, rv, x, dv, av, cv, fx, fy, gv = mv_vars(9)
    yv = x - dv
    qv = x - (t + 2) * dv
    # Clear denominators r and (t + 2)^2:
    # k = 4*(1+t)/(2+t), h = k*(1+t)
    # 2*r*(2+t)^2 * (raw_term - weighted_slacks - res_term) == 0
    k_num = 4 * (1 + t)
    den_t = 2 + t
    h_num = k_num * (1 + t)
    s0 = 2 * rv * (av * x - fx) - av * av
    s1 = 2 * rv * fx - av * av
    s2 = 2 * rv * (cv * yv - fy) - cv * cv
    s3 = 2 * rv * (fx - fy - cv * dv) - (av - cv) ** 2
    s4 = (dv - av) * yv - gv
    raw_term = (x + av) ** 2 + 2 * t * (fx + gv) + t * (t + 2) * dv * dv - 4 * (1 + t) * (fy + gv)
    # 2*r*raw_term - (2*(2+t)*s0 + k*s1 + k*s2 + h*s3 + 4*r*(2+t)*s4) - 2*r*res_term
    lhs_term = (
        2 * rv * (den_t ** 2) * raw_term
        - (den_t ** 2) * (2 * den_t * s0 + 4 * rv * den_t * s4)
        - den_t * (k_num * s1 + k_num * s2 + h_num * s3)
    )
    A_num = 3 * t + 4
    B_num = (k_num * rv - h_num)
    C_num_cleared = 4 * (1 + t) * (den_t ** 2) - 8 * rv * (1 + t) ** 2
    res_cleared = (
        2 * rv * (den_t * (qv + av) - 2 * (1 + t) * cv) ** 2
        + 2 * (den_t ** 2) * A_num * av * av
        + 2 * den_t * B_num * av * cv
        + C_num_cleared * cv * cv
    )
    # Simplify C = 2*(1+t)/r - k^2/4 = 2*(1+t)/r - 4*(1+t)^2/(2+t)^2 => 2*r*(2+t)^2*C = 4*(1+t)*(2+t)^2 - 8*r*(1+t)^2
    require((lhs_term - res_cleared).is_zero(), "Three-point terminal identity failed")

    # Scaled terminal determinant (A - t/r)*C - B^2 and kappa(t, r) identity
    t_m, r_m = mv_vars(2)
    det_scaled = 12 * t_m**2 + (36 - 4 * r_m**2 - 8 * r_m) * t_m + 4 * (8 - (1 + r_m) ** 2)
    k_p_d = 4 * (1 + t_m)  # * (t + 2)
    B_p_num = k_p_d * (r_m - 1 - t_m)  # / (2 * r * (t + 2))
    C_p_num = 8 * (1 + t_m) * (t_m + 2) ** 2 - r_m * k_p_d**2  # / (4 * r * (t + 2)^2)
    # 4 * r^2 * (t+2)^2 * ((A_p - t/r)*C_p - B_p^2) = (2t + 4) * C_p_num - B_p_num^2
    lhs_det = (2 * t_m + 4) * C_p_num - B_p_num**2
    require((lhs_det - 4 * (t_m + 1) * det_scaled).is_zero(), "Scaled terminal determinant formula mismatch")

    # Evaluate the scaled terminal determinant at the small-band cap for t=1+z.
    z_m = mv_vars(1)[0]
    det_tail = 12*(z_m+1)**2 + (36-4*RHO**2-8*RHO)*(z_m+1) + 4*(8-(1+RHO)**2)
    require(all(det_tail.terms.get((p,), 0) > 0 for p in range(3)), "shifted terminal determinant")

    # Schur complement: 1 - linear^T block^{-1} linear == kappa(t, r)
    # block = [[1 + A_p, B_p - k_p/2], [B_p - k_p/2, C_p + k_p^2/4]], linear = [1, -k_p/2]
    td = t_m + 2
    kp = 4 * (1 + t_m)
    m00 = r_m + 3 * t_m + 4  # * r
    m01_cleared = -kp * (1 + t_m)  # / (2 * r * td)
    m11_cleared = 2 * (1 + t_m)  # C + k^2/4 = 2*(1+t)/r  -> / r !!
    # So block = [[m00/r, m01_cleared/(2*r*td)], [m01_cleared/(2*r*td), m11_cleared/r]]
    # det(block) * (4 * r^2 * td^2) = 4 * td^2 * m00 * m11_cleared - m01_cleared^2
    det_blk = 4 * (td**2) * m00 * m11_cleared - m01_cleared**2
    # adj_quad = v^T adj(block) v = m11 + k * m01 + (k^2/4) * m00
    # Wait: linear = [1, -k/2], adj(block) = [[M11, -M01], [-M01, M00]], so v^T adj(M) v = M11 + k*M01 + (k^2/4)*M00
    # Cleared by 4 * r^2 * td^2:
    v_adj_v = 4 * (td**2) * r_m * m11_cleared + 2 * kp * r_m * m01_cleared + (kp**2) * r_m * m00
    kap_num = t_m**3 + (10 - 2 * r_m) * t_m**2 + 2 * (11 - 3 * r_m - r_m**2) * t_m + 2 * (8 - (1 + r_m) ** 2)
    kap_den = t_m**3 + (10 + r_m) * t_m**2 + (22 + 4 * r_m) * t_m + 14 + 4 * r_m
    require(((det_blk - v_adj_v) * kap_den - det_blk * kap_num).is_zero(),
            "Three-point Schur complement kappa(t, r) mismatch")


def _star_scaled_residual(n: int, lam: Q, rho: Q) -> list[list[Q]]:
    """Reduced quadratic form of lambda * (R^2 - W_n) in basis (a_0..a_{n-1}, d_0-d_{n-1}..d_{n-2}-d_{n-1})."""
    k = n - 1
    dim = 2 * n
    matrix = [[Q(0) for _ in range(dim)] for _ in range(dim)]
    for i in range(n):
        matrix[i][i] = (Q(1) if i < k else Q(k - 1)) / rho
        matrix[n + i][n + i] = 2 - lam if i < k else -k * (2 + k * lam)

    def sym_add(left: dict[int, Q], right: dict[int, Q], weight: Q) -> None:
        for h, a in left.items():
            for j, b in right.items():
                term = weight * a * b / 2
                matrix[h][j] += term
                matrix[j][h] += term

    for i in range(k):
        p = {n + j: lam for j in range(i, k)}
        p.update({i: Q(-1), k: Q(1)})
        ydiff = dict(p)
        ydiff[n + i] -= 1
        ydiff[n + k] = Q(1)
        back_f = Q(2 * i, k - i)
        back_g = back_f + 2 / ((k - i) * lam)
        forward_f, forward_g = 2 + back_f, 2 + back_g
        sym_add({k: forward_f, i: -back_f}, p, Q(1))
        sym_add({n + k: forward_g, k: -forward_g, n + i: -back_g, i: back_g}, ydiff, Q(1))
        sym_add({i: Q(1), k: Q(-1)}, {i: Q(1), k: Q(-1)}, (forward_f + back_f) / (2 * rho))

    require(all(sum(row[n:]) == 0 for row in matrix), f"Star startup n={n}: expected translation null vector")
    return [[lam * x for x in row[:-1]] for row in matrix[:-1]]


def _check_star_expansion(n: int, lam: Q, matrix: list[list[Q]], rho: Q) -> None:
    k = n - 1
    a = [Q((-1) ** i * (i + 2), 3) for i in range(n)]
    d = [Q(1 - i * i, 5) for i in range(n)]
    f = [Q(i + 7, 4) for i in range(n)]
    g = [Q(3 * i - 2, 7) for i in range(n)]
    w = Q(7, 3)
    x, y = [], []
    for ai, di in zip(a, d, strict=True):
        x.append(w - ai)
        y.append(w - ai - di)
        w -= lam * di
    b = [di - ai for ai, di in zip(a, d, strict=True)]
    t = k * lam
    potential = (x[k] + a[k]) ** 2 + 2 * t * (f[k] + g[k]) + t * (t + 2) * d[k] ** 2 - (k - 1) * lam * a[k] ** 2 / rho
    remainder = Q(7, 3) ** 2 - potential
    for i in range(k):
        anchor = a[i] * x[i] - f[i] - a[i] ** 2 / (2 * rho) + b[i] * y[i] - g[i]
        remainder -= 2 * lam * anchor
        back = Q(2 * i, k - i)
        for values, positions, slopes, penalty, weight in (
            (f, x, a, (a[i] - a[k]) ** 2 / (2 * rho), back),
            (g, y, b, Q(0), back + 2 / ((k - i) * lam)),
        ):
            for h, j, mult in ((i, k, weight + 2), (k, i, weight)):
                row = values[h] - values[j] - slopes[j] * (positions[h] - positions[j]) - penalty
                remainder -= lam * mult * row
    z = a + [di - d[k] for di in d[:k]]
    quad = sum(z[i] * sum(v * s for v, s in zip(row, z, strict=True)) for i, row in enumerate(matrix))
    require(remainder == quad, f"Star startup n={n}: reduced matrix mismatch against explicit potential")


def verify_shifted_tail():
    # v=1/i <= lambda/3 once i*lambda >= 3. After cancelling lambda,
    # the determinant and both diagonals are polynomials on a single square.
    x, y = mv_vars(2)
    lam, v = x/3, x*y/9
    p = 2-lam+2*(1-lam)*y/3
    b = 2/RHO-2*y/3-v**2/RHO
    det = 2*p*b/RHO-b-p*(1-v)**2/RHO**2
    minima = [controls_minimum(poly, (3, 3)) for poly in (p, b, det)]
    require(min(minima) > 0, "shifted tail diagonals or determinant")
    return list(map(str, minima))


def bernstein_minimum(poly):
    degrees = tuple(max(index[j] for index in poly.terms) for j in range(3))
    controls = []
    for i in product(*(range(d + 1) for d in degrees)):
        total = Q(0)
        for monomial, coefficient in poly.terms.items():
            for a, b, d in zip(monomial, i, degrees, strict=True):
                coefficient *= Q(comb(b, a), comb(d, a))
                if not coefficient:
                    break
            total += coefficient
        controls.append(total)
    return min(controls)


def scalar_polynomials(x, w, t):
    # L = k*lambda = V/U, D = 1-rho/L = d/V, a = A/(4*rho*d).
    r, c = RHO, Q(3, 4)
    U, V = 1 + x, 3 * (1 + x*t)
    d, G = V - r*U, V + U
    A = 4*(2-x)*d - (1+x)*V
    q = 1 + x - w
    mu = (1+w)/2
    mu2 = (1+w+w*w)/3 + x*(1-w)/6
    h = (w+x)/2 - c*(w+x)*(2*w+x)/6
    havg = (mu+x)/2 - c*(2*mu2 + 3*x*mu + x*x)/6
    m1, m2, m3 = (1+x)/2, (1+x)*(2+x)/6, (1+x)**2/4
    K = (2*d-(1+x)*V)*(m1-c*m2) + V*(m2-c*m3)
    # Positive scaling factors for the off-diagonal test and (S v)_i
    # are 4*r*d^2 and 2*V*U*d*A, respectively.
    off = A*d - r*(2*d-x*V)*(V-2*d)
    action = (2*G*U - V*V*x*w)*(1-c*w)*2*d*A
    action -= 2*V*d*A*((G-V*w)*h + q*(G-(G*c+V)*mu+c*V*mu2))
    action -= r*q*havg*V*V*U*A + 2*V*U*r*(2*d-q*V)*K
    return d, A, off, action


def verify_star():
    report = {}
    u, y, t = mv_vars(3)
    # k>=9: x=1/k <= 1/9. k=8 is possible only at lambda=1/3.
    for label, x, param in (("k>=9", u/9, t), ("k=8", 0*u + Q(1, 8), 0*t)):
        w = x + (1-x)*y
        polys = scalar_polynomials(x, w, param)
        minima = [bernstein_minimum(p) for p in polys]
        require(min(minima) > 0, f"star sign check failed for {label}: {minima}")
        report[label] = list(map(str, minima))
    return report


def discrete_sum(poly, t, lam, *, weighted=False):
    """Antidifference in t, divided by t*(t+lambda) for the weighted mean."""
    if weighted:
        moments = [Q(1, 2), (t-lam)/3, (3*t-2*lam)*(t-lam)/12,
                   (t-lam)*(12*t*t-15*lam*t+2*lam*lam)/60]
    else:
        moments = [t, t*(t-lam)/2, t*(t-lam)*(2*t-lam)/6, t**2*(t-lam)**2/4,
                   t*(t-lam)*(2*t-lam)*(3*t*t-3*lam*t-lam*lam)/30]
    require(all(m[2] < len(moments) for m in poly.terms), "missing discrete moment")
    result = sum(poly.coeff_var(2, j)*value for j, value in enumerate(moments))
    primitive = t*(t+lam)*result if weighted else result
    increment = lam*(t+lam)*poly if weighted else lam*poly
    require(primitive.subs({2: 0}).is_zero(), "incorrect initial sum")
    require((primitive.subs({2: t+lam})-primitive-increment).is_zero(), "incorrect discrete sum")
    return result


def row_polynomials(T, lam, t):
    s = t/3
    b = (64-103*s+41*s**2)/64
    d = (45-82*s+45*s**2)/64
    q = (97-89*T/3)/64
    u, H = t+lam, 2+2*T-t
    S, n = (2+2*T)*(6+T), Q(12, 5)*(6+T-3*t)
    # beta*S and p*(2*S-n), with theta=n/S and w=H*theta.
    beta = (2*t/RHO-2)*S + (1+1/RHO)*n*H + (2*S-n)*lam/(2*RHO)
    p = (2-2*lam+(2-lam)*u)*(2*S-n)-2*RHO*S*u

    mean = discrete_sum(n*b, t, lam, weighted=True)
    tail = discrete_sum(b+(H-lam)*(u+lam)*d, t, lam)
    b_row = 2*beta*b - n*(tail.subs({2: T})-tail+(T+lam)*q) - (u+lam)*mean.subs({2: u})
    d_row = 2*p*d*S - (H-lam)*mean.subs({2: u})*(2*S-n)
    q_row = 4*S*q - 5*(2+T)*mean.subs({2: T})
    return b, d, q, b_row, d_row, q_row


def controls_minimum(poly, degrees):
    # Change one monomial axis at a time to the Bernstein basis on the unit cube.
    controls = poly.terms
    for axis, degree in enumerate(degrees):
        slices = {}
        for index, value in controls.items():
            key = index[:axis] + index[axis+1:]
            coeffs = slices.setdefault(key, [Q(0)]*(degree+1))
            coeffs[index[axis]] = value
        controls = {
            key[:axis] + (j,) + key[axis:]: value
            for key, coeffs in slices.items()
            for j, value in enumerate(p_bernstein_unit(coeffs, degree))
        }
    return min(controls.values())


def verify_prefix():
    report = {}
    _verify_kappa_exact_r_star_and_dr()
    require((1+RHO)**2 >= 8, "smoothness cap")
    T, lam, t = mv_vars(3)
    polynomials = row_polynomials(T, lam, t)
    x, y, z = mv_vars(3)
    step = x/3
    span = (3-2*step)*y
    cube = {0: step+span, 1: step, 2: span*z}
    degrees = [(2, 2, 2), (2, 2, 2), (1, 1, 0), (6, 12, 23), (8, 18, 19), (4, 4, 0)]
    for label, poly, degree in zip(("b", "d", "q", "B row", "D row", "terminal row"),
                                   polynomials, degrees, strict=True):
        minimum = controls_minimum(poly.subs(cube), degree)
        require(minimum > 0, f"{label}: nonpositive Bernstein coefficient")
        report[label] = str(minimum)
    return report


def check_star_rows(k, lam):
    """Eliminate the original gradient coordinates and compare the scalar certificate."""
    matrix = _star_scaled_residual(k+1, lam, RHO)
    _check_star_expansion(k+1, lam, matrix, RHO)
    matrix = [[entry / lam for entry in row] for row in matrix]
    C = k/RHO - 1/lam
    for i in range(k):
        require(matrix[i][:k] == [2*C/(k-i) if i == j else 0 for j in range(k)],
                "star: unexpected gradient block")
    # First eliminate the diagonal gradient block, then the last smooth gradient.
    reduced = [[matrix[i][j] - sum(matrix[i][h]*matrix[h][j]/matrix[h][h] for h in range(k))
                for j in range(k, 2*k+1)] for i in range(k, 2*k+1)]
    pivot = reduced[0][0]
    require(pivot == (2*k-1)/RHO-k*(k+1)/(4*C*RHO**2) > 0, "star: scalar pivot")
    schur = [[reduced[i][j]-reduced[i][0]*reduced[0][j]/pivot for j in range(1, k+1)]
             for i in range(1, k+1)]
    x = Q(1, k)
    U, V = 1+x, k*lam*(1+x)
    t = (V/3-1)/x
    D = 1-RHO/(k*lam)
    weights = [(k-i)*x for i in range(k)]
    witness = [w*(1-3*w/4) for w in weights]
    for i, w in enumerate(weights):
        d, P, off, action = scalar_polynomials(x, w, t)
        require(d == V*D and P == 4*RHO*d*pivot/k, "star: cleared pivots")
        gap = pivot/k - (1-x/(2*D))*(1/(2*D)-1)
        require(off == 4*RHO*d*d*gap, "star: off-diagonal bound")
        for j in range(i+1, k):
            pi, pj = 1-(i+1)/(2*C*RHO), 1-(j+1)/(2*C*RHO)
            entry = -(1+i*lam)/(k-i)-sum(Q(1,k-h) for h in range(i+1))/(2*C)-pi*pj/pivot
            require(schur[i][j] == entry < 0, "star: Schur off-diagonal mismatch")
        row_action = sum(a*b for a, b in zip(schur[i], witness, strict=True))
        require(action == 2*V*U*d*P*row_action, f"star: row {i} mismatch at k={k}, lambda={lam}")


def check_prefix_matrix(K, lam, polys):
    """Build the triangular energy matrix in B, D, negative-anchor order."""
    T = K*lam
    size = 2*K+1
    matrix = [[Q(0) for _ in range(size)] for _ in range(size)]
    matrix[-1][-1] = 2*T/(5*(2+T))
    S = (2+2*T)*(6+T)
    times = [j*lam for j in range(K)]
    witness_b, witness_d, angles = [], [], []
    for j, t in enumerate(times):
        i, u, H = j+1, t+lam, 2+2*T-t
        theta = Q(12,5)/(2+2*T)*(1-3*t/(6+T))
        angles.append(theta)
        beta = 2*t/RHO-2+(1+1/RHO)*theta*H+(2-theta)*lam/(2*RHO)
        p = 2*(1+t)-(lam+2*RHO/(2-theta))*u
        matrix[j][j] += i*beta
        matrix[K+j][K+j] = i*p
        z = u*theta
        for h in range(j, K):
            matrix[j][h] -= z/2
            matrix[h][j] -= z/2
            cross = z*(2+2*T-(h+1)*lam)/2
            matrix[j][K+h] -= cross
            matrix[K+h][j] -= cross
        matrix[j][-1] = matrix[-1][j] = -z/2
        witness_b.append((64-103*t/3+41*(t/3)**2)/64)
        witness_d.append((u+lam)*(45-82*t/3+45*(t/3)**2)/64)
    witness = witness_b + witness_d + [(K+1)*(97-89*T/3)/64]
    twice = [2*sum(a*b for a, b in zip(row, witness, strict=True)) for row in matrix]
    for j, t in enumerate(times):
        scales = (S/(j+1), S**2*(2-angles[j])/((j+1)*(t+2*lam)),
                  5*(2+T)*S*lam/(T*(T+lam)))
        for poly, value, scale in zip(polys, (twice[j], twice[K+j], twice[-1]), scales, strict=True):
            expected = sum(c*T**a*lam**b*t**h for (a,b,h), c in poly.terms.items())
            require(scale*value == expected, f"prefix: row {j} mismatch at K={K}, lambda={lam}")


def verify_all_small_relaxation() -> dict:
    verify_three_point_terminal_and_local_energy()
    tail = verify_shifted_tail()
    prefix, star = verify_prefix(), verify_star()
    star_cases, prefix_cases = [], []
    for k in (8, 9, 10, 15):
        lo, hi = Q(3,k+1), min(Q(1,3), Q(3,k))
        for lam in sorted({lo, (lo+hi)/2, hi}):
            check_star_rows(k, lam)
            star_cases.append([k, str(lam)])
    polys = row_polynomials(*mv_vars(3))[3:]
    for K in (1, 2, 8, 9, 14):
        top = min(Q(1,3), Q(3,K+1))
        for lam in (top/2, top):
            check_prefix_matrix(K, lam, polys)
            prefix_cases.append([K, str(lam)])
    return {"interval": "(0,1/3]", "rho": str(RHO), "time_cells": 0,
            "prefix_bernstein_minima": prefix, "star_bernstein_minima": star,
            "prefix_matrix_cases_K_lambda": prefix_cases, "star_matrix_cases_k_lambda": star_cases,
            "shifted_descent_bernstein_minima": tail, "shifted_terminal": "verified"}
