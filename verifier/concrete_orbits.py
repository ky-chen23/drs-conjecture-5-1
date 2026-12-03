"""Independent concrete rational trajectory, counterexample, and fault-injection self-test suite.

Uses ONLY Python standard library exact arithmetic (fractions.Fraction).
"""
from __future__ import annotations

from fractions import Fraction as Q

from verifier.pure_poly import mv_vars
from verifier.rational_core import VerificationError, pivoted_ldlt_psd, require


def verify_sharpness_equality_fixtures() -> dict:
    """Verify exact worst-case equality 4*gamma*(1+(N-1)*lambda)*(F(y_N)-F(s)) == ||w_1-w*||^2."""
    lambdas = [
        Q(1, 128),
        Q(1, 64),
        Q(1, 32),
        Q(1, 16),
        Q(1, 6),
        Q(1, 2),
        Q(3, 4),
        Q(5, 6),
        Q(15, 16),
        Q(1),
        Q(11, 10),
        Q(4, 3),
        Q(3, 2),
        Q(8, 5),
    ]
    gamma = Q(3, 7)
    w_init = Q(5, 3)
    R2 = w_init * w_init
    checks = 0
    for lam in lambdas:
        for N in range(1, 26):
            A_N = 1 + (N - 1) * lam
            tau = w_init / (2 * gamma * A_N)
            w = w_init
            for _ in range(N):
                x = w
                y = w - gamma * tau
                require(y > 0, f"Sharpness fixture left positive ray at lam={lam}, N={N}")
                w = w + lam * (y - x)
            gap = tau * y
            require(4 * gamma * A_N * gap == R2, f"Sharpness equality failed at lam={lam}, N={N}")
            checks += 1
    return {"exact_equality_checks": checks}


def verify_structural_counterexamples() -> dict:
    """Verify exact counterexamples for non-monotonicity, ADMM non-domination, and ||x_1-s|| failure."""
    # 1. 2D non-monotonicity of F(y_k): F(y_1) = 0 = F*, F(y_2) = 1/72 > 0 at gamma = 1/2, lambda = 1.
    def mat_vec(M: list[list[Q]], v: list[Q]) -> list[Q]:
        return [sum((m * x for m, x in zip(row, v, strict=True)), Q(0)) for row in M]

    P = [[Q(1, 2), Q(1, 2)], [Q(1, 2), Q(1, 2)]]
    A = [[Q(2, 3), Q(0)], [Q(0), Q(1)]]
    state = [Q(3), Q(-1)]
    outputs = []
    for _ in range(2):
        xx = mat_vec(A, state)
        refl = [2 * xi - si for xi, si in zip(xx, state, strict=True)]
        yy = mat_vec(P, refl)
        outputs.append(yy)
        state = [si + yi - xi for si, yi, xi in zip(state, yy, xx, strict=True)]
    require(outputs[0] == [Q(0), Q(0)], "Non-monotonicity example y_1 != 0")
    require(outputs[1] == [Q(1, 6), Q(1, 6)], "Non-monotonicity example y_2 mismatch")
    require(outputs[1][0] ** 2 / 2 == Q(1, 72), "Non-monotonicity F(y_2) != 1/72")

    # 2. Conjugate-ADMM objective non-domination: F(y_2^DRS) - F(-eta_2^ADMM) = 1/9 > 0.
    gamma = Q(1, 2)
    prox_f = lambda z: z if z <= Q(1, 2) else (z + gamma / 2) / (1 + gamma)

    def prox_g(z: Q) -> Q:
        if z > Q(1, 3):
            return z - Q(1, 3)
        if z < Q(-1, 3):
            return z + Q(1, 3)
        return Q(0)

    obj = lambda z: max(z - Q(1, 2), Q(0)) ** 2 / 2 + Q(2, 3) * abs(z)
    w1 = Q(1)
    x1 = prox_f(w1)
    y1 = prox_g(2 * x1 - w1)
    w2 = w1 + y1 - x1
    x2 = prox_f(w2)
    y2 = prox_g(2 * x2 - w2)
    q1 = 2 * x1 - w1
    v1 = prox_g(q1)
    u1 = prox_f(2 * v1 - q1)
    q2 = q1 + u1 - v1
    v2 = prox_g(q2)
    require(obj(y2) - obj(v2) == Q(1, 9), "Conjugate-ADMM non-domination gap != 1/9")

    # 3. Replacement of ||w_1 - w*||^2 by ||x_1 - s||^2 fails at N = 1 even for gamma*L = 7/4 < r_*.
    r_ex = Q(7, 4)
    require((1 + r_ex) ** 2 < 8, "Counterexample r_ex must satisfy r_ex < 2*sqrt(2) - 1")
    w1_ex = 1 + r_ex
    x1_ex = w1_ex / (1 + r_ex)
    y1_ex = 2 * x1_ex - w1_ex
    lhs_x1 = 4 * (r_ex * y1_ex * y1_ex / 2)
    require(x1_ex == 1 and lhs_x1 == Q(63, 32) > 1, "||x_1 - s||^2 replacement counterexample check failed")

    return {
        "non_monotone_2d_F_y1_to_y2": "0 -> 1/72",
        "admm_gap_N2": "1/9",
        "x1_norm_counterexample_ratio": "63/32 > 1 at gamma*L = 7/4 < 2*sqrt(2)-1",
    }


def verify_huber_kink_trajectories_and_fault_injection() -> dict:
    """Simulate 15 exact 1D Huber + |z| kink trajectories across [7/9, 1] at r = 373/204 + fault tests."""
    r = Q(373, 204)
    lambdas = [Q(7, 9), Q(5, 6), Q(8, 9), Q(17, 18), Q(1)]
    trajectories = 0
    bound_checks = 0
    for lam in lambdas:
        for c, tau, w1 in [
            (Q(1, 10), Q(1, 5), Q(2)),
            (Q(1, 8), Q(1, 16), Q(3, 2)),
            (Q(1, 6), Q(1, 4), Q(-5, 2)),
        ]:
            w = w1
            R2 = w1 * w1
            trajectories += 1
            for k in range(1, 26):
                thresh = c * (1 + 1 / r)
                if abs(w) <= thresh:
                    x = w / (1 + r)
                else:
                    x = w - (c if w > 0 else -c)
                refl = 2 * x - w
                if refl > tau:
                    y = refl - tau
                elif refl < -tau:
                    y = refl + tau
                else:
                    y = Q(0)
                fy = (r * y * y / 2) if abs(y) <= c / r else (c * abs(y) - c * c / (2 * r))
                gy = tau * abs(y)
                A_k = 1 + (k - 1) * lam
                require(4 * A_k * (fy + gy) <= R2, f"Huber+|z| trajectory violated bound at lam={lam}, k={k}")
                bound_checks += 1
                w = w + lam * (y - x)

    rejected = 0
    for bad_mat in ([[Q(1), Q(2)], [Q(0), Q(1)]], [[Q(1), Q(2)], [Q(2), Q(1)]], [[Q(0), Q(1)], [Q(1), Q(0)]]):
        try:
            pivoted_ldlt_psd(bad_mat, "fault_test")
        except VerificationError:
            rejected += 1
    require(rejected == 3, "Fault-injection self-test failed to reject invalid matrices")

    return {
        "huber_kink_trajectories": trajectories,
        "huber_kink_iterate_checks": bound_checks,
        "fault_injection_rejected": rejected,
    }


def verify_plane_gains():
    # Enclose phi with rationals; this smoothness value lies below the sharp cap.
    lo, hi = Q("1.6180339887498948"), Q("1.6180339887498950")
    rho = Q("1.8284271247461900")
    require((2*lo-1)**2 < 5 < (2*hi-1)**2 and (1+rho)**2 < 8, "plane enclosure")
    alpha, beta = Q(40, 401), Q(399, 401)
    require(alpha**2 + beta**2 == 1, "Huber direction")
    gains = []
    for k, e in [(6, Q(-1, 4)), (10, Q(-1, 9)), (20, Q(-1, 21))]:
        # For these three steps x = w - a and y = projection(w - 2a).
        # |e_j| <= |e| and 0 <= j <= 2 even after the normal component flips.
        tangent = 32 - 2*hi*alpha
        require(alpha*tangent + beta*(beta-abs(e)) - 1 > 1/rho, "smooth prox branch")
        require(alpha*(tangent-2*alpha) > 1/rho, "objective branch")
        t_upper = k*hi*(2-lo)-2*(lo-1)
        gain = -Q(3, 8)-hi/rho-lo*(4*k*lo+7)*beta*e/4-k*hi**2*t_upper*e**2
        require(gain > 0, "explicit plane gain")
        gains.append({"k": k, "lower_bound": str(gain)})
    return gains


def verify_plane_formula():
    lam, k, e, alpha, beta, z, inv_r = mv_vars(7)

    def energy(j, tangent, normal_residual):
        next_t = tangent-lam*alpha
        next_n = beta+(1-lam)*normal_residual
        value = alpha*(tangent-2*alpha)-inv_r/2
        return (next_t**2+next_n**2+2*j*lam*value
                + j*lam*(j*lam+2*(1-lam))*(alpha**2+normal_residual**2)
                - next_t*alpha-next_n*beta
                + (Q(7, 4)+j*lam)*(alpha**2+beta*normal_residual)
                + (2-Q(3, 8)*j)*(alpha**2+beta**2))

    jump = energy(k+1, z-lam*alpha, (1-lam)*e)-energy(k, z, e)
    expected = (-Q(3, 8)*(alpha**2+beta**2)-lam*inv_r
                -lam*(4*k*lam+7)*beta*e/4
                -k*lam**2*(k*lam*(2-lam)-2*(lam-1))*e**2)
    require((jump-expected).is_zero(), "Huber/subspace jump identity")


def verify_golden_counterexample():
    # g(x) = max(x, -b*x), f=0, w1=gamma=1, b=(lambda-1)/2.
    # Above phi, b>0. At y1=0 the prox residual 1 is in [-b,1].
    # At y2=-b, w2-y2=-b is the slope of g on its negative ray.
    lam, = mv_vars(1)
    b = (lam-1)/2
    w2 = 1-lam
    y2 = w2+b
    require((y2+b).is_zero(), "two-step negative-ray prox")
    excess = 4*(1+lam)*(-b*y2)-1
    D = 1+lam-lam**2
    require((excess+lam*D).is_zero() and (4*D-5+(2*lam-1)**2).is_zero(),
            "two-step sharp relaxation threshold")
    sample = Q(81, 50)
    require((2*sample-1)**2 > 5, "counterexample must exceed phi")
    ratio = (1+sample)*(sample-1)**2
    require(ratio > 1, "one-dimensional counterexample")
    return {"excess": "-lambda*(1+lambda-lambda^2)", "lambda": str(sample), "ratio": str(ratio)}


def verify_all_concrete_orbits_and_faults() -> dict:
    verify_plane_formula()
    return {
        "sharpness_fixtures": verify_sharpness_equality_fixtures(),
        "constant_gradient_plane": verify_plane_gains(),
        "beyond_phi": verify_golden_counterexample(),
        "counterexamples": verify_structural_counterexamples(),
        "trajectories_and_faults": verify_huber_kink_trajectories_and_fault_injection(),
    }
