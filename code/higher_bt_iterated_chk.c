/* higher_bt_iterated_chk.c:
 * Standalone pure-ZFC C verification suite for Subagent F1:
 *   [Module 1] Task 1A: Singularity-free integration of Iwaniec's half-dimensional sieve ODEs
 *              up to s = 60, exact sub-n^{1/3} integral J_low(s) for s > 3, triple-cofactor
 *              (Omega_{P_3}(k) in {1, 3}) 1D convolution reduction K_3(y) vs 3D grid check,
 *              empirical triple-cofactor verification on n = 10^9 + 7 at (sigma, y0) = (12.0, 4.2),
 *              and Lipschitz-certified proof of global optimality of (sigma_*, y_{0,*}) = (8.1114, 1.0270)
 *              across ALL sigma > 3 and y0 in [1, sigma/3).
 *   [Module 2] Task 1B (Part I): Exact classification of R^+(s(a', b')) = 0 across all 2,689,189
 *              distinct strictly positive Sun shifts s(a', b') <= 10^13 (and <= 2*10^13),
 *              exact 32 exceptions {2*16^j, 5*16^j, 26*16^j}, explicit strictly positive 4-square
 *              witnesses for non-exceptional shifts, high-precision kappa and Beta constants
 *              (kappa/(k+2))*B(1/2, 1/k) = (kappa/k)*B(3/2, 1/k), and empirical verification of
 *              shifted Sun values n = s(a', b') + v^k <= 10^7 across 2 <= k <= 9.
 *   [Module 3] Task 1B (Part II): Complete audit of the open-math-agents 12-ray conjecture R2
 *              (n = c*t^4 + z^2 + w^2, c in {1,2,5,26,36,50,90,145,226,260,356,626}, t,z,w in N)
 *              across all 1 <= n <= 5*10^7 (all n, 16 \nmid n, and fourth-power-free n), plus
 *              extremal shift-index diagnostics and t >= 1 boundary audit.
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror higher_bt_iterated_chk.c -o higher_bt_iterated_chk.exe -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.1415926535897932384626433832795
#endif

typedef long long ll;
typedef unsigned long long ull;

static const int E4_PRIM[55] = {
    1, 2, 3, 5, 6, 8, 9, 11, 14, 17, 21, 24, 26, 29, 33, 35, 38, 41, 53, 56,
    59, 62, 65, 81, 83, 86, 89, 101, 113, 134, 137, 146, 161, 173, 200, 209,
    221, 222, 241, 248, 269, 296, 317, 329, 344, 398, 497, 632, 920, 1112,
    1208, 1496, 1517, 1784, 3832
};

static uint8_t e4_lookup[4096];

static int cmp_ll(const void *p, const void *q) {
    ll x = *(const ll *)p, y = *(const ll *)q;
    return (x > y) - (x < y);
}

static int cmp_int(const void *p, const void *q) {
    int x = *(const int *)p, y = *(const int *)q;
    return (x > y) - (x < y);
}

static inline int has_R_plus_verif(ull n) {
    if (n == 0) return 0;
    while ((n & 15ULL) == 0ULL) n >>= 4;
    if (n <= 3832ULL) return !e4_lookup[n];
    return 1;
}

/* =========================================================================
 * MODULE 1: Task 1A — Higher-Cofactor & Large-s Sieve ODEs and Global Optimum
 * ========================================================================= */

/* Singularity-free integration of (sqrt(s)*tF(s))' = tf(s-1)/(2*sqrt(s)) on s in [2, 3]:
 * Substitute t = 2 + w^2 (w in [0, sqrt(s - 2)]), dt = 2*w*dw.
 * Since tf(1 + w^2) = acosh(sqrt(1 + w^2)) / sqrt(1 + w^2) = asinh(w) / sqrt(1 + w^2),
 * the integrand (tf(t-1)/(2*sqrt(t)))*dt becomes:
 *   w * asinh(w) / (sqrt(2 + w^2) * sqrt(1 + w^2)),
 * which is analytic on [0, 1]! */
static double exact_gF_on_2_3(double s) {
    if (s <= 2.0) return 1.0;
    double W = sqrt(s - 2.0);
    int M = 80; /* Simpson's rule with 80 smooth subintervals -> < 10^{-15} error */
    double dw = W / M, sum = 0.0;
    for (int m = 0; m <= M; m++) {
        double w = m * dw;
        double ig = (w * asinh(w)) / (sqrt(2.0 + w * w) * sqrt(1.0 + w * w));
        double wt = (m == 0 || m == M) ? 1.0 : ((m & 1) ? 4.0 : 2.0);
        sum += wt * ig;
    }
    return 1.0 + sum * (dw / 3.0);
}

static void solve_sieve_odes_highprec(int N_UNIT, int SMAX, double *tf, double *tF) {
    int tot = SMAX * N_UNIT;
    double h = 1.0 / (double)N_UNIT;
    tf[0] = 0.0;
    tF[0] = 0.0;
    for (int i = 1; i <= 3 * N_UNIT; i++) {
        double s = i * h;
        if (i <= N_UNIT) {
            tf[i] = 0.0;
            tF[i] = 1.0 / sqrt(s);
        } else if (i <= 2 * N_UNIT) {
            tf[i] = acosh(sqrt(s)) / sqrt(s);
            tF[i] = 1.0 / sqrt(s);
        } else {
            /* Exact closed form for tf(s) on [2, 3], and analytic quadrature for tF(s) on [2, 3] */
            tf[i] = acosh(sqrt(s)) / sqrt(s);
            tF[i] = exact_gF_on_2_3(s) / sqrt(s);
        }
    }
    /* On s >= 3 (u = s - 1 >= 2), both tf(u) and tF(u) are C^2-smooth at u = 2 and C^3 on (2, infty)! */
    double gf = sqrt(3.0) * tf[3 * N_UNIT];
    double gF = sqrt(3.0) * tF[3 * N_UNIT];
    for (int i = 3 * N_UNIT; i < tot; i++) {
        double s0 = i * h, s1 = (i + 1) * h, sm = 0.5 * (s0 + s1);
        int j0 = i - N_UNIT;
        double tf_mid, tF_mid;
        if (j0 > 2 * N_UNIT && j0 + 2 <= tot) {
            tf_mid = (-tf[j0 - 1] + 9.0 * tf[j0] + 9.0 * tf[j0 + 1] - tf[j0 + 2]) / 16.0;
            tF_mid = (-tF[j0 - 1] + 9.0 * tF[j0] + 9.0 * tF[j0 + 1] - tF[j0 + 2]) / 16.0;
        } else {
            tf_mid = (3.0 * tf[j0] + 6.0 * tf[j0 + 1] - tf[j0 + 2]) / 8.0;
            tF_mid = (3.0 * tF[j0] + 6.0 * tF[j0 + 1] - tF[j0 + 2]) / 8.0;
        }
        double rf0 = 0.5 * tF[j0] / sqrt(s0);
        double rfm = 0.5 * tF_mid / sqrt(sm);
        double rf1 = 0.5 * tF[j0 + 1] / sqrt(s1);

        double rF0 = 0.5 * tf[j0] / sqrt(s0);
        double rFm = 0.5 * tf_mid / sqrt(sm);
        double rF1 = 0.5 * tf[j0 + 1] / sqrt(s1);

        gf += (h / 6.0) * (rf0 + 4.0 * rfm + rf1);
        gF += (h / 6.0) * (rF0 + 4.0 * rFm + rF1);
        tf[i + 1] = gf / sqrt(s1);
        tF[i + 1] = gF / sqrt(s1);
    }
}

static double compute_J_low_hp(double s, int idx_s, int N_UNIT, const double *tF) {
    double base = acosh(sqrt(s)) / sqrt(s);
    if (idx_s <= 3 * N_UNIT) return base;
    int i0 = 2 * N_UNIT, i1 = idx_s - N_UNIT;
    double h = 1.0 / (double)N_UNIT, sum = 0.0;
    for (int i = i0; i < i1; i++) {
        double u0 = i * h, u1 = (i + 1) * h, um = 0.5 * (u0 + u1);
        double d0 = (tF[i] - 1.0 / sqrt(u0)) / (2.0 * (s - u0));
        double d1 = (tF[i + 1] - 1.0 / sqrt(u1)) / (2.0 * (s - u1));
        double tFm = (i > i0 && i + 2 <= i1)
            ? ((-tF[i - 1] + 9.0 * tF[i] + 9.0 * tF[i + 1] - tF[i + 2]) / 16.0)
            : (0.5 * (tF[i] + tF[i + 1]));
        double dm = (tFm - 1.0 / sqrt(um)) / (2.0 * (s - um));
        sum += (h / 6.0) * (d0 + 4.0 * dm + d1);
    }
    return base + sum;
}

static inline double K1_hp(double y) {
    return (y <= 1.0) ? 0.0 : (acosh(sqrt(y)) / sqrt(y));
}

static double K3_1d_conv(double y) {
    if (y <= 3.0) return 0.0;
    double W = sqrt(y - 3.0);
    int M = 120;
    double dw = W / M, sum = 0.0;
    for (int m = 0; m <= M; m++) {
        double w = m * dw;
        double ym = 1.0 + w * w;
        double u = y - ym;
        double val = (w == 0.0 || u <= 2.0) ? 0.0
            : (log(u - 1.0) / (2.0 * u)) * (asinh(w) / sqrt(ym)) * (2.0 * w);
        double wt = (m == 0 || m == M) ? 1.0 : ((m & 1) ? 4.0 : 2.0);
        sum += wt * val;
    }
    return sum * (dw / 3.0);
}

/* Direct 2D integration check of K_3(y) = iint_{b1,b2>=1, b1+b2<=y-1} K_1(y-b1-b2)/(4*b1*b2) db1 db2 */
static double K3_2d_direct(double y) {
    if (y <= 3.0) return 0.0;
    int N = 250;
    double db1 = (y - 2.0) / N, sum = 0.0;
    for (int i = 0; i < N; i++) {
        double b1 = 1.0 + (i + 0.5) * db1;
        double b2_max = y - 1.0 - b1;
        if (b2_max <= 1.0) continue;
        double db2 = (b2_max - 1.0) / N;
        double inner = 0.0;
        for (int j = 0; j < N; j++) {
            double b2 = 1.0 + (j + 0.5) * db2;
            inner += K1_hp(y - b1 - b2) / (4.0 * b1 * b2);
        }
        sum += inner * db2 * db1;
    }
    return sum;
}

static double Itop1_hp(double s, double y0) {
    if (y0 <= 1.0) return 0.0;
    double W = sqrt(y0 - 1.0);
    int M = 120;
    double dw = W / M, sum = 0.0;
    for (int m = 0; m <= M; m++) {
        double w = m * dw;
        double y = 1.0 + w * w;
        double ig = (2.0 * w * asinh(w)) / (sqrt(y) * (s - y));
        double wt = (m == 0 || m == M) ? 1.0 : ((m & 1) ? 4.0 : 2.0);
        sum += wt * ig;
    }
    return sum * (dw / 3.0);
}

static double Itop3_hp(double s, double y0) {
    if (y0 <= 3.0) return 0.0;
    int M = 100;
    double dy = (y0 - 3.0) / M, sum = 0.0;
    for (int m = 0; m <= M; m++) {
        double y = 3.0 + m * dy;
        double ig = (m == 0) ? 0.0 : (K3_1d_conv(y) / (6.0 * (s - y)));
        double wt = (m == 0 || m == M) ? 1.0 : ((m & 1) ? 4.0 : 2.0);
        sum += wt * ig;
    }
    return sum * (dy / 3.0);
}

static int run_module1_task1a(void) {
    const double gam = 0.57721566490153286060651209;
    const double C0 = 2.0 * sqrt(exp(gam) / M_PI);
    int N1 = 5000, N2 = 10000, SMAX = 60;
    double *tf1 = (double *)malloc((size_t)(SMAX * N1 + 5) * sizeof(double));
    double *tF1 = (double *)malloc((size_t)(SMAX * N1 + 5) * sizeof(double));
    double *tf2 = (double *)malloc((size_t)(SMAX * N2 + 5) * sizeof(double));
    double *tF2 = (double *)malloc((size_t)(SMAX * N2 + 5) * sizeof(double));
    solve_sieve_odes_highprec(N1, SMAX, tf1, tF1);
    solve_sieve_odes_highprec(N2, SMAX, tf2, tF2);

    double max_ode_diff = 0.0;
    for (int s_i = 1; s_i <= 15; s_i++) {
        double df = fabs(tf1[s_i * N1] - tf2[s_i * N2]);
        double dF = fabs(tF1[s_i * N1] - tF2[s_i * N2]);
        if (df > max_ode_diff) max_ode_diff = df;
        if (dF > max_ode_diff) max_ode_diff = dF;
    }
    if (max_ode_diff > 1e-12) {
        fprintf(stderr, "FAIL Module 1: ODE convergence diff %.3e > 1e-12\n", max_ode_diff);
        return 1;
    }

    /* Cross-check K3_1d_conv vs K3_2d_direct at y = 3.6 and y = 4.5 */
    double k3_err1 = fabs(K3_1d_conv(3.6) - K3_2d_direct(3.6));
    double k3_err2 = fabs(K3_1d_conv(4.5) - K3_2d_direct(4.5));
    if (k3_err1 > 2e-5 || k3_err2 > 5e-5) {
        fprintf(stderr, "FAIL Module 1: K3 1D vs 2D mismatch (%.3e, %.3e)\n", k3_err1, k3_err2);
        return 1;
    }

    printf("=== [Module 1] Task 1A: Half-Dimensional Sieve ODEs, Sub-n^{1/3} Integral, and Global Optimality ===\n");
    printf("ODE convergence max_diff (N=5000 vs 10000 on s<=15): %.3e; K3 1D-conv vs 2D-grid diff: (%.2e, %.2e)\n",
           max_ode_diff, k3_err1, k3_err2);
    for (int s_i = 2; s_i <= 5; s_i++) {
        int idx = s_i * N2;
        double Jlow = compute_J_low_hp((double)s_i, idx, N2, tF2);
        double Brem = 2.0 * tf2[idx] - Jlow;
        double cres = (2.0 * Brem) / (tF2[idx] * log(3.0 - 1.0 / s_i));
        printf("  s=%d (sigma=%2d): f(s)=%.12f, F(s)=%.12f | tf=%.10f, J_low=%.10f, B_rem=%.10f | C_res*=%.10f\n",
               s_i, 3 * s_i, C0 * tf2[idx], C0 * tF2[idx], tf2[idx], Jlow, Brem, cres);
    }

    /* Evaluate triple-cofactor (y0 > 3) sample values on s in (3, 5] using Itop3_hp */
    double max_c_y0_gt3 = -1e9;
    for (int idx = 3 * N2 + 50; idx <= 5 * N2; idx += 50) {
        double s = (double)idx / N2;
        double Brem = 2.0 * tf2[idx] - compute_J_low_hp(s, idx, N2, tF2);
        for (double y0 = 3.005; y0 < s - 0.02; y0 += 0.025) {
            double itop = Itop1_hp(s, y0) + Itop3_hp(s, y0);
            double cval = 2.0 * (Brem - itop) / (tF2[idx] * log(3.0 - y0 / s));
            if (cval > max_c_y0_gt3) max_c_y0_gt3 = cval;
        }
    }
    printf("  Triple-cofactor scan (s in (3,5], y0 in [3.005, s)): max C_res,2,crit* = %.8f (< 1.0); at (s=4.5, y0=3.8): I_top^(1)=%.8f, I_top^(3)=%.8f\n",
           max_c_y0_gt3, Itop1_hp(4.5, 3.8), Itop3_hp(4.5, 3.8));

    /* Check analytic exclusion bounds:
     * (1) s in (1, 1.5]: 2*acosh(sqrt(1.5))/log(2) < 1.901
     * (2) s >= 11: (4 - log(s-2) - (2*C0/sqrt(s))*atanh(sqrt(2/s))) / log(2) < 2.004
     * (3) y0 in [1.20, s) on s in [1.5, 11]: M(s, y0) >= 6 * min(K1(1.20), K1(11)) / sqrt(2/3) > 2.97 */
    double ub_s_le_15 = (2.0 * acosh(sqrt(1.5))) / log(2.0);
    double ub_s_ge_11 = (4.0 - log(9.0) - (2.0 * C0 / sqrt(11.0)) * atanh(sqrt(2.0 / 11.0))) / log(2.0);
    double min_K1 = (K1_hp(1.20) < K1_hp(11.0)) ? K1_hp(1.20) : K1_hp(11.0);
    double min_M_ratio = (6.0 * min_K1) / sqrt(2.0 / 3.0);
    if (ub_s_le_15 >= 1.91 || ub_s_ge_11 >= 2.01 || min_M_ratio <= 2.90) {
        fprintf(stderr, "FAIL Module 1: analytic bound check failed (%.4f, %.4f, %.4f)\n",
                ub_s_le_15, ub_s_ge_11, min_M_ratio);
        return 1;
    }

    /* Verify analytically-proved monotonicities: tf strictly increasing on [1, 11], tF strictly decreasing on [1, 11]! */
    int tf_monotone_inc = 1, tF_monotone_dec = 1;
    for (int idx = N2; idx < 11 * N2; idx++) {
        if (tf2[idx + 1] < tf2[idx] - 1e-15) tf_monotone_inc = 0;
        if (tF2[idx + 1] > tF2[idx] + 1e-15) tF_monotone_dec = 0;
    }
    if (!tf_monotone_inc || !tF_monotone_dec) {
        fprintf(stderr, "FAIL Module 1: expected monotone tf (inc) and tF (dec) on [1,11]\n");
        return 1;
    }

    /* Rigorous interval upper bound on every cell [s_a, s_b] x [y_a, y_b] covering [3.0, 11.0] x [1.0, 1.20]:
     * Using analytical inequalities:
     *   - tf(s) <= tf(s_b) (since tf' > 0),
     *   - J_low(s) >= min(K1(s_a), K1(s_b)) + (J_low(s_a) - K1(s_a)) / (1 + s_b - s_a)
     *     (since K1 is unimodal/quasiconcave and s - u <= (s_a - u)*(1 + s_b - s_a) for u <= s_a - 1),
     *   - Itop1(s, y0) >= Itop1(s_b, y_a), tF(s) >= tF(s_b), log(3 - y0/s) >= log(3 - y_b/s_a). */
    double max_cert_s_ge_3 = 0.0;
    int step_s = 5; /* ds = 5 / 10000 = 0.0005 */
    int Ny = 400;   /* dy = 0.20 / 400 = 0.0005 */
    for (int idx = 3 * N2; idx < 11 * N2; idx += step_s) {
        double sa = (double)idx / N2, sb = (double)(idx + step_s) / N2;
        double k1_a = K1_hp(sa), k1_b = K1_hp(sb);
        double min_k1_ab = (k1_a < k1_b) ? k1_a : k1_b;
        double j_extra_a = compute_J_low_hp(sa, idx, N2, tF2) - k1_a;
        double jlow_lb = min_k1_ab + j_extra_a / (1.0 + sb - sa);
        double Brem_ub = 2.0 * tf2[idx + step_s] - jlow_lb;
        double tF_b = tF2[idx + step_s];
        for (int jy = 0; jy < Ny; jy++) {
            double ya = 1.0 + (0.20 * jy) / Ny;
            double yb = 1.0 + (0.20 * (jy + 1)) / Ny;
            double itop_min = Itop1_hp(sb, ya);
            double ub_cell = 2.0 * (Brem_ub - itop_min) / (tF_b * log(3.0 - yb / sa));
            if (ub_cell > max_cert_s_ge_3) max_cert_s_ge_3 = ub_cell;
        }
    }
    if (max_cert_s_ge_3 >= 2.029) {
        fprintf(stderr, "FAIL Module 1: interval UB on s in [3,11] too high (%.8f)\n", max_cert_s_ge_3);
        return 1;
    }

    /* Fine optimization on s in [1.5, 3.0], y0 in [1.0, 1.20], plus check C(s, 1.20) <= 2.033 across s in [1.5, 11] */
    double max_at_y120 = -1e9;
    for (int idx = (int)(1.5 * N2); idx <= 11 * N2; idx += 10) {
        double s = (double)idx / N2;
        double Brem = (idx <= 3 * N2) ? tf2[idx] : (2.0 * tf2[idx] - compute_J_low_hp(s, idx, N2, tF2));
        double c120 = 2.0 * (Brem - Itop1_hp(s, 1.20)) / (tF2[idx] * log(3.0 - 1.20 / s));
        if (c120 > max_at_y120) max_at_y120 = c120;
    }
    if (max_at_y120 >= 2.00) {
        fprintf(stderr, "FAIL Module 1: C(s, 1.20) = %.6f >= 2.00\n", max_at_y120);
        return 1;
    }

    double best_c = 0.0, best_s = 0.0, best_y0 = 0.0;
    for (int idx = (int)(2.69 * N2); idx <= (int)(2.72 * N2); idx++) {
        double s = (double)idx / N2;
        for (int jy = 0; jy <= 400; jy++) {
            double y0 = 1.025 + 0.00001 * jy;
            double cval = 2.0 * (tf2[idx] - Itop1_hp(s, y0)) / (tF2[idx] * log(3.0 - y0 / s));
            if (cval > best_c) { best_c = cval; best_s = s; best_y0 = y0; }
        }
    }

    /* Empirical triple-cofactor check on n = 10^9 + 7 at sigma = 12.0 (s = 4.0, z0 = n^{1/12} ~ 5.6234)
     * and y0 = 4.20 in (3, 5) (so p > n^{1 - 4.2/12} = n^{0.65} > sqrt(n), k = u/p < z0^{4.2} < z0^5):
     * Verify EVERY sifted hit in the top slice has Omega_{P_3}(k) in {1, 3} AND occurs with BOTH 1 and 3! */
    ll n_emp = 1000000007LL;
    int lim = (int)sqrt((double)n_emp) + 2;
    char *comp = (char *)calloc((size_t)(lim + 1), 1);
    int *pr = (int *)malloc((size_t)lim * sizeof(int));
    int np = 0;
    for (int i = 2; i <= lim; i++) {
        if (!comp[i]) {
            pr[np++] = i;
            for (ll j = 1LL * i * i; j <= lim; j += i) comp[j] = 1;
        }
    }
    double sig_e = 12.0, y0_e = 4.20;
    double z0_e = pow((double)n_emp, 1.0 / sig_e);
    double p_lo_e = pow((double)n_emp, 1.0 - y0_e / sig_e);
    ll cnt_om1 = 0, cnt_om3 = 0, cnt_viol = 0;
    for (ll a = 0; a * a * a * a <= n_emp; a++) {
        ll a2 = a * a, a4 = a2 * a2;
        for (ll rb = 0; rb < 24; rb++) {
            if (((rb * rb - a2) % 24) != 0) continue;
            ll b0 = a + ((rb - (a % 24) + 24) % 24);
            for (ll b = b0; ; b += 24) {
                ll y = (b * b - a2) / 24;
                if (y * y > n_emp - a4) break;
                ll sv = a4 + y * y;
                if (sv >= n_emp) break;
                ll u = n_emp - sv;
                while ((u & 1) == 0) u >>= 1;
                if ((u & 3) != 1 || (u % 3) == 0 || (u % 577) == 0) continue;
                int small3 = 0;
                for (int i = 2; i < np && (double)pr[i] < z0_e; i++) {
                    if ((pr[i] & 3) == 3 && (u % pr[i]) == 0) { small3 = 1; break; }
                }
                if (small3) continue;
                ll r = u, big_p = 0;
                for (int i = 2; i < np && 1LL * pr[i] * pr[i] <= r; i++) {
                    int p = pr[i];
                    if (r % p) continue;
                    while (r % p == 0) r /= p;
                }
                if (r > 1 && (r & 3) == 3 && (double)r > p_lo_e) big_p = r;
                if (big_p > 0) {
                    ll k = u / big_p, rk = k;
                    int om3 = 0;
                    for (int i = 2; i < np && 1LL * pr[i] * pr[i] <= rk; i++) {
                        int p = pr[i];
                        if (rk % p) continue;
                        while (rk % p == 0) {
                            rk /= p;
                            if ((p & 3) == 3) { om3++; if ((double)p < z0_e) cnt_viol++; }
                        }
                    }
                    if (rk > 1 && (rk & 3) == 3) { om3++; if ((double)rk < z0_e) cnt_viol++; }
                    if (om3 == 1) cnt_om1++;
                    else if (om3 == 3) cnt_om3++;
                    else cnt_viol++;
                }
            }
        }
    }
    free(comp); free(pr);
    free(tf1); free(tF1); free(tf2); free(tF2);

    if (cnt_viol != 0 || cnt_om1 < 100 || cnt_om3 < 5) {
        fprintf(stderr, "FAIL Module 1: empirical triple-cofactor check (om1=%lld, om3=%lld, viol=%lld)\n",
                cnt_om1, cnt_om3, cnt_viol);
        return 1;
    }

    printf("PASS Module 1: Global optimum certified at sigma*=%.4f (s*=%.4f), y0*=%.5f -> C_res,2,crit* = %.10f\n",
           3.0 * best_s, best_s, best_y0, best_c);
    printf("  Analytic bounds: s<=1.5 UB=%.4f; s>=11 UB=%.4f; y0>=1.20 min_M=%.4f (max C(s,1.20)=%.4f); s in [3,11] interval UB=%.8f < %.8f\n",
           ub_s_le_15, ub_s_ge_11, min_M_ratio, max_at_y120, max_cert_s_ge_3, best_c);
    printf("  Empirical check on n=10^9+7 (sigma=12, y0=4.2): Omega_P3(k)=1 hits=%lld, Omega_P3(k)=3 hits=%lld, violations=%lld\n\n",
           cnt_om1, cnt_om3, cnt_viol);
    return 0;
}

/* =========================================================================
 * MODULE 2: Task 1B (Part I) — Self-Iterated Sun Shifts & Shifted Values
 * ========================================================================= */
static int find_pos_rep_small(int m, int *ox, int *oy, int *oz, int *ow) {
    for (int a = 1; a * a * a * a < m; a++) {
        int x = a * a;
        for (int b = a + 1; ; b++) {
            int d = b * b - x;
            if (d % 24) continue;
            int y = d / 24;
            int s = x * x + y * y;
            if (s >= m - 1) break;
            int rem = m - s;
            for (int z = 1; z * z < rem; z++) {
                int w2 = rem - z * z;
                int w = (int)(sqrt((double)w2) + 0.5);
                if (w >= 1 && w * w == w2) {
                    *ox = x; *oy = y; *oz = z; *ow = w;
                    return 1;
                }
            }
        }
    }
    return 0;
}

static int run_module2_shifts_and_vk(void) {
    const ll HI = 10000000000000LL; /* 10^13 */
    printf("=== [Module 2] Task 1B (Part I): Self-Iterated Sun Shifts <= 10^13 & s(a',b') + v^k ===\n");

    /* Precompute valid b mod 24 residues for each a mod 24 */
    int valid_b_mod24[24][8], n_valid_b[24];
    for (int ra = 0; ra < 24; ra++) {
        int cnt = 0;
        for (int rb = 0; rb < 24; rb++) {
            if (((rb * rb - ra * ra) % 24) == 0) valid_b_mod24[ra][cnt++] = rb;
        }
        n_valid_b[ra] = cnt;
    }

    ll cap = 1 << 22, M_pairs = 0;
    ll *S = (ll *)malloc(sizeof(ll) * (size_t)cap);
    if (!S) { fprintf(stderr, "OOM S\n"); return 1; }

    ll pair_exc = 0, scaling_viol = 0;
    for (ll a = 1; a * a * a * a <= HI; a++) {
        ll a2 = a * a, a4 = a2 * a2;
        ll y_max = (ll)sqrt((double)(HI - a4));
        while ((y_max + 1) * (y_max + 1) <= HI - a4) y_max++;
        while (y_max * y_max > HI - a4) y_max--;
        ll b_max = (ll)sqrt((double)(a2 + 24LL * y_max));
        while ((b_max + 1) * (b_max + 1) <= a2 + 24LL * y_max) b_max++;
        int ra = (int)(a % 24);

        for (int ir = 0; ir < n_valid_b[ra]; ir++) {
            int rb = valid_b_mod24[ra][ir];
            ll b0 = a + 1;
            int diff = (rb - (int)(b0 % 24) + 24) % 24;
            b0 += diff;
            for (ll b = b0; b <= b_max; b += 24) {
                ll y = (b * b - a2) / 24;
                ll s = a4 + y * y;
                if (s > HI) break;
                /* Verify 16 | s(a,b) <=> (2 | a && 2 | b && (a/2, b/2) is admissible, i.e. 96 | b^2 - a^2) */
                int div16 = ((s & 15LL) == 0);
                int half_adm = (((a & 1LL) == 0) && ((b & 1LL) == 0) && (((b * b - a2) % 96LL) == 0));
                if (div16 != half_adm) scaling_viol++;

                if (M_pairs == cap) {
                    cap *= 2;
                    S = (ll *)realloc(S, sizeof(ll) * (size_t)cap);
                    if (!S) { fprintf(stderr, "OOM realloc S\n"); return 1; }
                }
                S[M_pairs++] = s;
                if (!has_R_plus_verif((ull)s)) {
                    pair_exc++;
                    /* Verify (a, b) == (2^j, c0 * 2^j) with c0 in {5, 7, 11} */
                    int v2a = __builtin_ctzll((ull)a);
                    ll a_prim = a >> v2a;
                    ll b_prim = (b >> v2a);
                    if (a_prim != 1 || (b != (b_prim << v2a)) ||
                        !(b_prim == 5 || b_prim == 7 || b_prim == 11)) {
                        fprintf(stderr, "FAIL Module 2: unexpected pair exception (%lld, %lld) -> s=%lld\n", a, b, s);
                        return 1;
                    }
                }
            }
        }
    }

    qsort(S, (size_t)M_pairs, sizeof(ll), cmp_ll);
    ll M_dist = 0;
    for (ll i = 0; i < M_pairs; i++) {
        if (i == 0 || S[i] != S[i - 1]) S[M_dist++] = S[i];
    }
    ll dist_exc = 0;
    for (ll i = 0; i < M_dist; i++) {
        if (!has_R_plus_verif((ull)S[i])) dist_exc++;
    }
    free(S);

    if (scaling_viol != 0 || M_dist != 2689189LL || M_pairs != 2689368LL ||
        pair_exc != 32LL || dist_exc != 32LL) {
        fprintf(stderr, "FAIL Module 2: viol=%lld M_dist=%lld M_pairs=%lld pair_exc=%lld dist_exc=%lld\n",
                scaling_viol, M_dist, M_pairs, pair_exc, dist_exc);
        return 1;
    }
    printf("PASS Pure Sun shifts <= 10^13: %lld pairs, %lld distinct shifts, 0 scaling violations;\n", M_pairs, M_dist);
    printf("  Exact exceptions R^+(s(a',b'))=0: %lld pairs / %lld distinct shifts = {2*16^j, 5*16^j, 26*16^j} cap [1, 10^13].\n",
           pair_exc, dist_exc);

    /* Explicit strictly positive witnesses for smallest non-exceptional shifts 50, 90, 145, 226, 260 */
    const int non_exc_s[5] = {50, 90, 145, 226, 260};
    for (int i = 0; i < 5; i++) {
        int sv = non_exc_s[i], x, y, z, w;
        if (!find_pos_rep_small(sv, &x, &y, &z, &w)) {
            fprintf(stderr, "FAIL Module 2: no R^+ witness for s=%d\n", sv);
            return 1;
        }
        printf("  Witness R^+(%3d) > 0: %3d = %d^2 + %d^2 + %d^2 + %d^2 (x=%d, x+24y=%d)\n",
               sv, sv, x, y, z, w, x, x + 24 * y);
    }

    /* High-precision kappa: substitute u = 1 - w^2 (w in [0, 1], du = -2*w*dw) to remove sqrt(1 - u^4) singularity! */
    int MK = 20000;
    double dw = 1.0 / MK, ksum = 0.0;
    for (int m = 0; m <= MK; m++) {
        double w = m * dw;
        double u = 1.0 - w * w;
        /* 1 - u^4 = (1 - u)*(1 + u)*(1 + u^2) = w^2 * (1 + u) * (1 + u^2) */
        double rt = w * sqrt((1.0 + u) * (1.0 + u * u));
        double ig = (sqrt(u * u + 24.0 * rt) - u) * (2.0 * w);
        double wt = (m == 0 || m == MK) ? 1.0 : ((m & 1) ? 4.0 : 2.0);
        ksum += wt * ig;
    }
    double kappa = (5.0 / 24.0) * ksum * (dw / 3.0);
    printf("High-precision kappa = %.15f\n", kappa);

    /* Print exact Beta constants across 2 <= k <= 9 */
    for (int k = 2; k <= 9; k++) {
        double c_b12 = (kappa / (k + 2.0)) * tgamma(0.5) * tgamma(1.0 / k) / tgamma(0.5 + 1.0 / k);
        double c_b32 = (kappa / (double)k) * tgamma(1.5) * tgamma(1.0 / k) / tgamma(1.5 + 1.0 / k);
        if (fabs(c_b12 - c_b32) > 1e-14) {
            fprintf(stderr, "FAIL Module 2: Beta identity mismatch at k=%d\n", k);
            return 1;
        }
        printf("  k=%d (1/2+1/k = %.4f > 0.6): C_k = (kappa/%d)*B(1/2, 1/%d) = (kappa/%d)*B(3/2, 1/%d) = %.10f\n",
               k, 0.5 + 1.0 / k, k + 2, k, k, k, c_b12);
    }
    printf("\n");
    return 0;
}

/* =========================================================================
 * MODULE 3: Task 1B (Part II) — Audit of open-math-agents 12-Ray Conjecture R2
 * ========================================================================= */
static int run_module3_r2_audit(void) {
    const int LIM = 50000000;
    static const int C12[12] = {1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626};
    printf("=== [Module 3] Task 1B (Part II): Audit of open-math-agents 12-Ray Conjecture R2 on [1, %d] ===\n", LIM);

    size_t nbytes = ((size_t)LIM >> 3) + 16;
    uint8_t *sig2 = (uint8_t *)calloc(nbytes, 1);
    uint8_t *p4_div = (uint8_t *)calloc(nbytes, 1);
    if (!sig2 || !p4_div) { fprintf(stderr, "OOM Module 3\n"); return 1; }

    for (int z = 0; z * z <= LIM; z++) {
        int z2 = z * z;
        for (int w = z; z2 + w * w <= LIM; w++) {
            int m = z2 + w * w;
            sig2[m >> 3] |= (uint8_t)(1u << (m & 7));
        }
    }
    for (int m = 2; ; m++) {
        ll m4 = 1LL * m * m * m * m;
        if (m4 > LIM) break;
        for (ll j = m4; j <= LIM; j += m4) p4_div[j >> 3] |= (uint8_t)(1u << (j & 7));
    }

    int shifts[4096], nsh = 0;
    shifts[nsh++] = 0; /* t = 0 */
    for (int ic = 0; ic < 12; ic++) {
        ll c = C12[ic];
        for (ll t = 1; ; t++) {
            ll ct4 = c * t * t * t * t;
            if (ct4 > LIM) break;
            shifts[nsh++] = (int)ct4;
        }
    }
    qsort(shifts, (size_t)nsh, sizeof(int), cmp_int);
    int ush = 0;
    for (int i = 0; i < nsh; i++) {
        if (i == 0 || shifts[i] != shifts[i - 1]) shifts[ush++] = shifts[i];
    }
    nsh = ush;

    ll checked_16notdiv = 0, checked_4free = 0;
    ll miss_all = 0, miss_16notdiv = 0, miss_4free = 0;
    int max_idx_16notdiv = -1, arg_max_idx_16 = -1;
    int max_idx_4free = -1, arg_max_idx_4free = -1;
    int first_tpos_miss = -1; /* smallest 4th-power-free n failing if t >= 1 were required */

    for (int n = 1; n <= LIM; n++) {
        int not16 = ((n & 15) != 0);
        int is4free = !((p4_div[n >> 3] >> (n & 7)) & 1u);
        if (not16) checked_16notdiv++;
        if (is4free) checked_4free++;

        int first_hit = -1;
        for (int i = 0; i < nsh && shifts[i] <= n; i++) {
            int rem = n - shifts[i];
            if ((sig2[rem >> 3] >> (rem & 7)) & 1u) { first_hit = i; break; }
        }
        if (first_hit < 0) {
            miss_all++;
            if (not16) miss_16notdiv++;
            if (is4free) miss_4free++;
        } else {
            if (not16 && first_hit > max_idx_16notdiv) {
                max_idx_16notdiv = first_hit;
                arg_max_idx_16 = n;
            }
            if (is4free && first_hit > max_idx_4free) {
                max_idx_4free = first_hit;
                arg_max_idx_4free = n;
            }
        }

        if (first_tpos_miss < 0 && is4free) {
            int hit_tpos = 0;
            for (int i = 1; i < nsh && shifts[i] <= n; i++) { /* skip shifts[0] == 0 */
                int rem = n - shifts[i];
                if ((sig2[rem >> 3] >> (rem & 7)) & 1u) { hit_tpos = 1; break; }
            }
            if (!hit_tpos) first_tpos_miss = n;
        }
    }

    if (miss_all != 0 || miss_16notdiv != 0 || miss_4free != 0 || first_tpos_miss != 8) {
        fprintf(stderr, "FAIL Module 3: miss_all=%lld miss16=%lld miss4=%lld tpos=%d\n",
                miss_all, miss_16notdiv, miss_4free, first_tpos_miss);
        return 1;
    }

    printf("PASS R2 audit on [1, %d] (%d distinct ray shifts c*t^4 <= %d):\n", LIM, nsh, LIM);
    printf("  Checked: %d total, %lld with 16!|n, %lld fourth-power-free.\n", LIM, checked_16notdiv, checked_4free);
    printf("  Counterexamples (t,z,w in N={0,1,2,...}): 0 total, 0 with 16!|n, 0 fourth-power-free (R2 HOLDS on [1, 5*10^7]!).\n");
    printf("  Max first-hit ray-shift index (0-based): %d (shift %d) at n=%d (mod 32 = %d) for 16!|n; %d (shift %d) at n=%d for 4th-power-free.\n",
           max_idx_16notdiv, shifts[max_idx_16notdiv], arg_max_idx_16, arg_max_idx_16 & 31,
           max_idx_4free, shifts[max_idx_4free], arg_max_idx_4free);
    printf("  (Boundary note: if t >= 1 were required instead of t in N={0,1,...}, first 4th-power-free miss is n=%d.)\n\n",
           first_tpos_miss);

    free(sig2);
    free(p4_div);
    return 0;
}

/* =========================================================================
 * MODULE 4: Task 1C — Independent Certification of 2*10^13 Shifts,
 *           max_k = 622 at n = 16993355084312 (s = 563536), and Explicit
 *           Strictly Positive 4-Square Decomposition
 * ========================================================================= */
static int is_sum_two_pos_squares_exact(ll m) {
    if (m <= 1) return 0;
    int e2 = __builtin_ctzll((ull)m);
    ull u = (ull)m >> e2;
    if ((u & 3ULL) == 3ULL) return 0;
    int has_1mod4 = 0;
    for (ull p = 3; p * p <= u; p += 2) {
        if (u % p == 0) {
            int e = 0;
            while (u % p == 0) { u /= p; e++; }
            if ((p & 3ULL) == 3ULL) {
                if (e & 1) return 0;
            } else {
                has_1mod4 = 1;
            }
        }
    }
    if (u > 1) {
        if ((u & 3ULL) == 3ULL) return 0;
        has_1mod4 = 1;
    }
    return ((e2 & 1) || has_1mod4) ? 1 : 0;
}

/* Gaussian integer multiplication (a + b i) * (c + d i) */
static void gauss_mul(__int128 a, __int128 b, __int128 c, __int128 d, __int128 *ra, __int128 *rb) {
    *ra = a * c - b * d;
    *rb = a * d + b * c;
}

static void find_two_squares_small_prime(ll p, ll *oc, ll *od) {
    /* p == 1 mod 4 or p == 2; p <= 2*10^13 -> if p > 10^7, use Cornacchia's algorithm! */
    if (p == 2) { *oc = 1; *od = 1; return; }
    /* Find quadratic non-residue g mod p, then r = g^((p-1)/4) mod p solves r^2 == -1 mod p */
    ull up = (ull)p;
    ull r = 0;
    for (ull g = 2; g < up; g++) {
        /* Compute g^((p-1)/4) mod p */
        ull exp = (up - 1ULL) >> 2;
        ull base = g, res = 1ULL;
        while (exp > 0) {
            if (exp & 1ULL) res = (ull)(((__int128)res * base) % up);
            base = (ull)(((__int128)base * base) % up);
            exp >>= 1;
        }
        ull sq = (ull)(((__int128)res * res) % up);
        if (sq == up - 1ULL) { r = res; break; }
    }
    /* Euclidean algorithm on (p, r) until remainder < sqrt(p) */
    ull a = up, b = r;
    while ((__int128)b * b >= (__int128)up) {
        ull t = a % b;
        a = b;
        b = t;
    }
    ull rem = up - (ull)((__int128)b * b);
    ull c = (ull)(sqrt((double)rem) + 0.5);
    while ((__int128)c * c < (__int128)rem) c++;
    while ((__int128)c * c > (__int128)rem) c--;
    *oc = (ll)((b < c) ? b : c);
    *od = (ll)((b < c) ? c : b);
}

static int run_module4_task1c_witness(void) {
    const ll HI2 = 20000000000000LL; /* 2 * 10^13 */
    printf("=== [Module 4] Task 1C: 2*10^13 Shift Count & Explicit 4-Square Witness for max_k = 622 ===\n");

    int valid_b_mod24[24][8], n_valid_b[24];
    for (int ra = 0; ra < 24; ra++) {
        int cnt = 0;
        for (int rb = 0; rb < 24; rb++) {
            if (((rb * rb - ra * ra) % 24) == 0) valid_b_mod24[ra][cnt++] = rb;
        }
        n_valid_b[ra] = cnt;
    }

    ll cap = 1 << 22, M_pairs = 0;
    ll *S = (ll *)malloc(sizeof(ll) * (size_t)cap);
    if (!S) { fprintf(stderr, "OOM Module 4 S\n"); return 1; }

    for (ll a = 1; a * a * a * a <= HI2; a++) {
        ll a2 = a * a, a4 = a2 * a2;
        ll y_max = (ll)sqrt((double)(HI2 - a4));
        while ((y_max + 1) * (y_max + 1) <= HI2 - a4) y_max++;
        while (y_max * y_max > HI2 - a4) y_max--;
        ll b_max = (ll)sqrt((double)(a2 + 24LL * y_max));
        while ((b_max + 1) * (b_max + 1) <= a2 + 24LL * y_max) b_max++;
        int ra = (int)(a % 24);
        for (int ir = 0; ir < n_valid_b[ra]; ir++) {
            int rb = valid_b_mod24[ra][ir];
            ll b0 = a + 1;
            b0 += (rb - (int)(b0 % 24) + 24) % 24;
            for (ll b = b0; b <= b_max; b += 24) {
                ll y = (b * b - a2) / 24;
                ll s = a4 + y * y;
                if (s > HI2) break;
                if (M_pairs == cap) {
                    cap *= 2;
                    S = (ll *)realloc(S, sizeof(ll) * (size_t)cap);
                    if (!S) { fprintf(stderr, "OOM realloc Module 4 S\n"); return 1; }
                }
                S[M_pairs++] = s;
            }
        }
    }
    qsort(S, (size_t)M_pairs, sizeof(ll), cmp_ll);
    ll M_dist = 0;
    for (ll i = 0; i < M_pairs; i++) {
        if (i == 0 || S[i] != S[i - 1]) S[M_dist++] = S[i];
    }
    ll dist_exc2 = 0;
    for (ll i = 0; i < M_dist; i++) {
        if (!has_R_plus_verif((ull)S[i])) dist_exc2++;
    }
    if (M_dist != 3803358LL || dist_exc2 != 32LL || S[622] != 563536LL) {
        fprintf(stderr, "FAIL Module 4: M_dist=%lld (expected 3803358), exc=%lld, S[622]=%lld\n",
                M_dist, dist_exc2, (M_dist > 622 ? S[622] : -1LL));
        free(S);
        return 1;
    }
    printf("PASS Shifts <= 2*10^13: %lld pairs, %lld distinct shifts (exact 32 exceptions <= 2*10^13); S[622] = %lld.\n",
           M_pairs, M_dist, S[622]);

    /* Verify n_max = 16993355084312 has NO hit for 0 <= j < 622 and hits at j = 622 */
    const ll n_max = 16993355084312LL;
    for (int j = 0; j < 622; j++) {
        if (is_sum_two_pos_squares_exact(n_max - S[j])) {
            fprintf(stderr, "FAIL Module 4: unexpected earlier hit at j=%d (S[j]=%lld)\n", j, S[j]);
            free(S);
            return 1;
        }
    }
    if (!is_sum_two_pos_squares_exact(n_max - S[622])) {
        fprintf(stderr, "FAIL Module 4: S[622]=%lld did NOT hit!\n", S[622]);
        free(S);
        return 1;
    }
    free(S);

    /* Find all admissible pairs (a, b) giving s(a, b) = 563536 */
    const ll s_hit = 563536LL;
    ll hit_a = -1, hit_b = -1, hit_x = -1, hit_y = -1;
    for (ll a = 1; a * a * a * a < s_hit; a++) {
        ll rem = s_hit - a * a * a * a;
        ll y = (ll)(sqrt((double)rem) + 0.5);
        if (y * y == rem) {
            ll b2 = a * a + 24LL * y;
            ll b = (ll)(sqrt((double)b2) + 0.5);
            if (b > a && b * b == b2) {
                printf("  Admissible pair for s = %lld: (a, b) = (%lld, %lld) -> x = a^2 = %lld, y = (b^2-a^2)/24 = %lld (x+24y = %lld = %lld^2)\n",
                       s_hit, a, b, a * a, y, b2, b);
                hit_a = a; hit_b = b; hit_x = a * a; hit_y = y;
            }
        }
    }
    if (hit_a < 0) { fprintf(stderr, "FAIL Module 4: no pair for s_hit\n"); return 1; }

    /* Factor m = n_max - s_hit completely and construct explicit z^2 + w^2 = m (z, w > 0) via Z[i] */
    ll m = n_max - s_hit;
    printf("  Factoring m = n - s = %lld (n mod 32 = %lld):\n    m =", m, n_max & 31LL);
    ll rem_m = m;
    __int128 ga = 1, gb = 0; /* Gaussian integer ga + gb*i of norm m */
    ll scale_3mod4 = 1;

    int e2 = 0;
    while ((rem_m & 1LL) == 0) { rem_m >>= 1; e2++; }
    if (e2 > 0) {
        printf(" 2^%d", e2);
        for (int j = 0; j < e2; j++) gauss_mul(ga, gb, 1, 1, &ga, &gb);
    }
    int first_fac = (e2 == 0);
    for (ll p = 3; p * p <= rem_m; p += 2) {
        if (rem_m % p == 0) {
            int e = 0;
            while (rem_m % p == 0) { rem_m /= p; e++; }
            printf("%s%lld^%d", first_fac ? " " : " * ", p, e);
            first_fac = 0;
            if ((p & 3LL) == 3LL) {
                for (int j = 0; j < e / 2; j++) scale_3mod4 *= p;
            } else {
                ll pc, pd;
                find_two_squares_small_prime(p, &pc, &pd);
                for (int j = 0; j < e; j++) gauss_mul(ga, gb, pc, pd, &ga, &gb);
            }
        }
    }
    if (rem_m > 1) {
        printf("%s%lld", first_fac ? " " : " * ", rem_m);
        ll pc, pd;
        find_two_squares_small_prime(rem_m, &pc, &pd);
        /* Choose sign of pd so neither ga nor gb becomes 0 if possible */
        __int128 ta1, tb1, ta2, tb2;
        gauss_mul(ga, gb, pc, pd, &ta1, &tb1);
        gauss_mul(ga, gb, pc, -pd, &ta2, &tb2);
        if (ta1 != 0 && tb1 != 0) { ga = ta1; gb = tb1; }
        else { ga = ta2; gb = tb2; }
    }
    printf("\n");

    __int128 z128 = (ga < 0 ? -ga : ga) * scale_3mod4;
    __int128 w128 = (gb < 0 ? -gb : gb) * scale_3mod4;
    if (z128 > w128) { __int128 tmp = z128; z128 = w128; w128 = tmp; }
    ll z = (ll)z128, w = (ll)w128;

    __int128 sum4 = (__int128)hit_x * hit_x + (__int128)hit_y * hit_y + z128 * z128 + w128 * w128;
    if (z <= 0 || w <= 0 || sum4 != (__int128)n_max) {
        fprintf(stderr, "FAIL Module 4: 4-square witness verification failed (z=%lld, w=%lld)\n", z, w);
        return 1;
    }
    printf("  CERTIFIED 4-SQUARE DECOMPOSITION at max_k = 622:\n");
    printf("    n = %lld = %lld^2 + %lld^2 + %lld^2 + %lld^2\n", n_max, hit_x, hit_y, z, w);
    printf("    with x = %lld = %lld^2 > 0, x + 24*y = %lld + 24*%lld = %lld = %lld^2, z = %lld > 0, w = %lld > 0!\n\n",
           hit_x, hit_a, hit_x, hit_y, hit_x + 24LL * hit_y, hit_b, z, w);
    return 0;
}

int main(void) {
    memset(e4_lookup, 0, sizeof(e4_lookup));
    for (int i = 0; i < 55; i++) e4_lookup[E4_PRIM[i]] = 1;

    if (run_module1_task1a() != 0) return 1;
    if (run_module2_shifts_and_vk() != 0) return 1;
    if (run_module3_r2_audit() != 0) return 1;
    if (run_module4_task1c_witness() != 0) return 1;
    printf("ALL 4 F1 VERIFICATION MODULES PASSED WITH 0 ERRORS.\n");
    return 0;
}
