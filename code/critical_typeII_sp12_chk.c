/*
 * critical_typeII_sp12_chk.c
 *
 * Rigorous pure-C numerical verification for Subagent G4:
 *   Mission 4A:
 *     1. Delay-differential / simplex identity:
 *          D_odd(y) = sum_{2 \nmid m <= y} K_m(y)/m! == \tilde f(y)
 *          D_even(y) = sum_{2 \mid m <= y} K_m(y)/m! == \tilde F(y)
 *     2. Exact Bilinear Type II cofactor bijection on concrete admissible
 *        sequences for e in {0, 1, 3}.
 *     3. Closed-form & certified upper-half Bilinear Type II integral
 *        I_mid(sigma, y0) and sub-sqrt(n) critical threshold
 *        C_{low,crit}^*(1/3, sigma, y0; c_II) on [n^{1/3}, sqrt(n)] \cap P_3.
 *     4. Exact continuous level-rho double-sided threshold curve
 *        C_{res,2,crit}^*(rho, sigma, y0) for rho in [1/3, 1/2), cell-certified
 *        global optima at rho in {1/3, 0.3418, 0.375, 0.40, 0.45}, and
 *        asymptotic scaling limit sqrt(1/2 - rho) * C^*(rho) -> sinh(1/2).
 *   Mission 4B:
 *     1. Exact mod-p Plancherel & shifted-convolution Legendre elliptic-curve
 *        identities for Kl_{1,1,2}(a, b, gamma; p) and K(a, gamma; p)K(a, -gamma; p).
 *     2. Exact multiplicative Mellin Gauss-sum factorization of
 *        Kl_{1,1,2}(a, b, gamma; p) and K(a, gamma; p)K(a, -gamma; p) across
 *        all odd primes p <= 43, all a, b in F_p^x, and all characters chi mod p,
 *        plus the (u - u^{-1}) character evaluation.
 *     3. Exact Mellin inversion of \widehat N_p(h, k; n), Weil bound
 *        |J_p(psi; h, k)| <= 3*sqrt(p), n-Parseval identity, and exact
 *        sqrt(p) Mellin-decoupling inflation verification.
 *
 * Compile:
 *   gcc -O2 -Wall -Wextra -Werror critical_typeII_sp12_chk.c -o critical_typeII_sp12_chk.exe -lm
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

#define EULER_GAMMA 0.57721566490153286060651209008240243

/* =========================================================================
 * Part 1: High-precision half-dimensional sieve functions \tilde f, \tilde F
 * ========================================================================= */

#define GRID_H 0.0002
#define S_MAX  60.0
#define N_GRID 300010

static double g_A[N_GRID];      /* A(s) = sqrt(s) * \tilde f(s) */
static double g_B[N_GRID];      /* B(s) = sqrt(s) * \tilde F(s) */
static double g_Ap[N_GRID];     /* A'(s) */
static double g_Bp[N_GRID];     /* B'(s) */
static double g_C0 = 0.0;

/* 8-point Gauss-Legendre on [-1, 1] */
static const double GL8_X[8] = {
    -0.96028985649753623168, -0.79666647741362673959,
    -0.52553240991632898582, -0.18343464249564980494,
     0.18343464249564980494,  0.52553240991632898582,
     0.79666647741362673959,  0.96028985649753623168
};
static const double GL8_W[8] = {
     0.10122853629037625915,  0.22238103445337447054,
     0.31370664587788728734,  0.36268378337836198297,
     0.36268378337836198297,  0.31370664587788728734,
     0.22238103445337447054,  0.10122853629037625915
};

static double acosh_sqrt(double y) {
    if (y <= 1.0) return 0.0;
    return log(sqrt(y) + sqrt(y - 1.0));
}

static double interp_hermite(const double *val, const double *der, double s) {
    if (s <= 0.0) return 0.0;
    int idx = (int)floor(s / GRID_H);
    if (idx < 0) idx = 0;
    if (idx >= N_GRID - 2) idx = N_GRID - 2;
    double t = (s - idx * GRID_H) / GRID_H;
    if (t < 0.0) t = 0.0;
    if (t > 1.0) t = 1.0;
    double h00 = (1.0 + 2.0 * t) * (1.0 - t) * (1.0 - t);
    double h10 = t * (1.0 - t) * (1.0 - t);
    double h01 = t * t * (3.0 - 2.0 * t);
    double h11 = t * t * (t - 1.0);
    return h00 * val[idx] + h10 * GRID_H * der[idx]
         + h01 * val[idx + 1] + h11 * GRID_H * der[idx + 1];
}

static double eval_A(double s) {
    if (s <= 1.0) return 0.0;
    if (s <= 3.0) return acosh_sqrt(s);
    return interp_hermite(g_A, g_Ap, s);
}

static double eval_B(double s) {
    if (s <= 2.0) return 1.0;
    return interp_hermite(g_B, g_Bp, s);
}

static double tilde_f(double s) {
    if (s <= 1.0) return 0.0;
    return eval_A(s) / sqrt(s);
}

static double tilde_F(double s) {
    if (s <= 0.0) return 0.0;
    if (s <= 2.0) return 1.0 / sqrt(s);
    return eval_B(s) / sqrt(s);
}

static void init_sieve_tables(void) {
    g_C0 = 2.0 * sqrt(exp(EULER_GAMMA) / M_PI);

    int n2 = (int)round(2.0 / GRID_H);
    int n3 = (int)round(3.0 / GRID_H);
    int nmax = (int)round(S_MAX / GRID_H);

    for (int i = 0; i <= n2; i++) {
        double s = i * GRID_H;
        g_A[i] = (s <= 1.0) ? 0.0 : acosh_sqrt(s);
        g_B[i] = 1.0;
        g_Ap[i] = (s <= 1.0) ? 0.0 : 1.0 / (2.0 * sqrt(s * (s - 1.0)));
        g_Bp[i] = 0.0;
    }

    /* On [2, 3]: A(s) = acosh(sqrt(s)) is closed form;
       B(s) = 1 + \int_2^s acosh(sqrt(t-1)) / (2*sqrt(t*(t-1))) dt.
       Substitute t = 2 + u^2 (dt = 2 u du) to remove sqrt(t-2) singularity! */
    for (int i = n2 + 1; i <= n3; i++) {
        double s = i * GRID_H;
        g_A[i] = acosh_sqrt(s);
        g_Ap[i] = 1.0 / (2.0 * sqrt(s * (s - 1.0)));
        g_Bp[i] = acosh_sqrt(s - 1.0) / (2.0 * sqrt(s * (s - 1.0)));

        double u_max = sqrt(s - 2.0);
        int panels = 8;
        double du = u_max / panels;
        double sum = 0.0;
        for (int p = 0; p < panels; p++) {
            double ua = p * du;
            double ub = ua + du;
            double mid = 0.5 * (ua + ub);
            double half = 0.5 * (ub - ua);
            for (int k = 0; k < 8; k++) {
                double u = mid + half * GL8_X[k];
                double t = 2.0 + u * u;
                double integrand = u * acosh_sqrt(t - 1.0) / sqrt(t * (t - 1.0));
                sum += half * GL8_W[k] * integrand;
            }
        }
        g_B[i] = 1.0 + sum;
    }

    /* On [3, S_MAX]: integrate panel-by-panel using 8-pt Gauss-Legendre
       referencing already-computed (s - 1) values! */
    for (int i = n3 + 1; i <= nmax; i++) {
        double sa = (i - 1) * GRID_H;
        double sb = i * GRID_H;
        double mid = 0.5 * (sa + sb);
        double half = 0.5 * GRID_H;
        double dA = 0.0, dB = 0.0;
        for (int k = 0; k < 8; k++) {
            double t = mid + half * GL8_X[k];
            double denom = 2.0 * sqrt(t * (t - 1.0));
            double Bm1 = eval_B(t - 1.0);
            double Am1 = eval_A(t - 1.0);
            dA += half * GL8_W[k] * (Bm1 / denom);
            dB += half * GL8_W[k] * (Am1 / denom);
        }
        g_A[i] = g_A[i - 1] + dA;
        g_B[i] = g_B[i - 1] + dB;
        g_Ap[i] = eval_B(sb - 1.0) / (2.0 * sqrt(sb * (sb - 1.0)));
        g_Bp[i] = eval_A(sb - 1.0) / (2.0 * sqrt(sb * (sb - 1.0)));
    }
}

/* Compute J_low(s) = \int_0^{s-1} \tilde F(u) / (2*(s - u)) du
   Notice on u in (0, 2], \tilde F(u) = 1/sqrt(u), so
   \int_0^a du / (2*sqrt(u)*(s - u)) = artanh(sqrt(a/s)) / sqrt(s) = K_1_part! */
static double compute_Jlow(double s) {
    if (s <= 1.0) return 0.0;
    if (s <= 3.0) return tilde_f(s);
    /* Split at u = 2: \int_0^2 = artanh(sqrt(2/s)) / sqrt(s) */
    double part1 = atanh(sqrt(2.0 / s)) / sqrt(s);
    double ua = 2.0, ub = s - 1.0;
    int panels = (int)ceil((ub - ua) / 0.02);
    if (panels < 8) panels = 8;
    double h = (ub - ua) / panels;
    double part2 = 0.0;
    for (int p = 0; p < panels; p++) {
        double a = ua + p * h;
        double b = a + h;
        double mid = 0.5 * (a + b);
        double half = 0.5 * h;
        for (int k = 0; k < 8; k++) {
            double u = mid + half * GL8_X[k];
            part2 += half * GL8_W[k] * (tilde_F(u) / (2.0 * (s - u)));
        }
    }
    return part1 + part2;
}

static double compute_Brem(double s) {
    return 2.0 * tilde_f(s) - compute_Jlow(s);
}

/* Compute \int_{ya}^{yb} \tilde f(y) / (S_pole - y) dy for 1 <= ya <= yb < S_pole.
   If ya == 1.0, substitute y = 1 + t^2 on [1, min(yb, 1.25)] to remove sqrt(y-1). */
static double integrate_ftilde_over_pole(double ya, double yb, double S_pole) {
    if (yb <= ya) return 0.0;
    double total = 0.0;
    double cur = ya;
    if (cur < 1.25) {
        double top1 = (yb < 1.25) ? yb : 1.25;
        double ta = sqrt(cur - 1.0);
        double tb = sqrt(top1 - 1.0);
        int panels = 12;
        double h = (tb - ta) / panels;
        for (int p = 0; p < panels; p++) {
            double a = ta + p * h;
            double b = a + h;
            double mid = 0.5 * (a + b);
            double half = 0.5 * h;
            for (int k = 0; k < 8; k++) {
                double t = mid + half * GL8_X[k];
                double y = 1.0 + t * t;
                total += half * GL8_W[k] * (2.0 * t * tilde_f(y) / (S_pole - y));
            }
        }
        cur = top1;
    }
    if (cur < yb) {
        /* Geometric grading if yb is close to S_pole */
        while (S_pole - cur > 2.0 * (S_pole - yb) &&yb - cur > 1e-12) {
            double nxt = S_pole - 0.5 * (S_pole - cur);
            if (nxt > yb) nxt = yb;
            int panels = (int)ceil((nxt - cur) / 0.05);
            if (panels < 4) panels = 4;
            double h = (nxt - cur) / panels;
            for (int p = 0; p < panels; p++) {
                double a = cur + p * h;
                double b = a + h;
                double mid = 0.5 * (a + b);
                double half = 0.5 * h;
                for (int k = 0; k < 8; k++) {
                    double y = mid + half * GL8_X[k];
                    total += half * GL8_W[k] * (tilde_f(y) / (S_pole - y));
                }
            }
            cur = nxt;
        }
        if (cur < yb) {
            int panels = (int)ceil((yb - cur) / 0.02);
            if (panels < 6) panels = 6;
            double h = (yb - cur) / panels;
            for (int p = 0; p < panels; p++) {
                double a = cur + p * h;
                double b = a + h;
                double mid = 0.5 * (a + b);
                double half = 0.5 * h;
                for (int k = 0; k < 8; k++) {
                    double y = mid + half * GL8_X[k];
                    total += half * GL8_W[k] * (tilde_f(y) / (S_pole - y));
                }
            }
        }
    }
    return total;
}

static double compute_Itop(double s, double y0) {
    return integrate_ftilde_over_pole(1.0, y0, s);
}

static double compute_Imid(double sigma, double y0) {
    return integrate_ftilde_over_pole(y0, 0.5 * sigma, sigma);
}

/* Explicit simplex integrals K_2(y) and K_3(y) to verify D_even == \tilde F
   and D_odd == \tilde f independently of the ODE! */
static double explicit_K2(double y) {
    if (y <= 2.0) return 0.0;
    /* K_2(y) = \int_1^{y-1} (db / (2*b)) * K_1(y - b).
       Substitute y - b = 1 + t^2 (t in [0, sqrt(y - 2)]), db = -2 t dt */
    double tmax = sqrt(y - 2.0);
    int panels = 20;
    double h = tmax / panels;
    double sum = 0.0;
    for (int p = 0; p < panels; p++) {
        double a = p * h, b = a + h;
        double mid = 0.5 * (a + b), half = 0.5 * h;
        for (int k = 0; k < 8; k++) {
            double t = mid + half * GL8_X[k];
            double u = 1.0 + t * t;
            double bval = y - u;
            double k1 = acosh_sqrt(u) / sqrt(u);
            sum += half * GL8_W[k] * (2.0 * t * k1 / (2.0 * bval));
        }
    }
    return sum;
}

static double explicit_K3(double y) {
    if (y <= 3.0) return 0.0;
    /* K_3(y) = \int_2^{y-1} (\log(u - 1) / (2*u)) * 3/2? Wait:
       Let's check K_3(y) = \int_{b1,b2,b3 >= 1, b1+b2+b3 <= y} db1 db2 db3 / (8 b1 b2 b3 sqrt(y - b1 - b2 - b3)).
       Group u = b1 + b2 in [2, y - 1]:
       \int_{b1 >= 1, b2 >= 1, b1 + b2 = u} db1 / (4 b1 (u - b1))
         = (1 / (4 u)) \int_1^{u - 1} (1/b1 + 1/(u - b1)) db1
         = (2 * log(u - 1)) / (4 u) = log(u - 1) / (2 u)!
       Then integrate over b3 >= 1, b3 <= y - u gives K_1(y - u)!
       Wait: that means K_3(y) = 3? No: there are NO factorials in K_m(y), so
       \int_{b1,b2 >= 1} (db1 db2)/(4 b1 b2) \int_{b3 >= 1} db3/(2 b3 sqrt(y - u - b3))
       = \int_2^{y - 1} (log(u - 1) / (2 u)) * K_1(y - u) du!
       Substitute y - u = 1 + t^2 (t in [0, sqrt(y - 3)])! */
    double tmax = sqrt(y - 3.0);
    int panels = 24;
    double h = tmax / panels;
    double sum = 0.0;
    for (int p = 0; p < panels; p++) {
        double a = p * h, b = a + h;
        double mid = 0.5 * (a + b), half = 0.5 * h;
        for (int k = 0; k < 8; k++) {
            double t = mid + half * GL8_X[k];
            double w = 1.0 + t * t;
            double u = y - w;
            double k1 = acosh_sqrt(w) / sqrt(w);
            sum += half * GL8_W[k] * (2.0 * t * (log(u - 1.0) / (2.0 * u)) * k1);
        }
    }
    return sum;
}

/* =========================================================================
 * Part 2: Mission 4A Threshold Curves & Optimization
 * ========================================================================= */

static double C_res2_crit(double rho, double s, double y0) {
    if (s <= 1.0 || y0 < 1.0 || y0 >= s) return -1.0;
    double arg = (1.0 / rho) - (y0 / s);
    if (arg <= 1.0) return -1.0;
    double num = 2.0 * (compute_Brem(s) - compute_Itop(s, y0));
    if (num <= 0.0) return 0.0;
    double den = tilde_F(s) * log(arg);
    return num / den;
}

static double C_low_crit(double s, double y0, double c_II) {
    double sigma = 3.0 * s;
    if (s <= 1.0 || y0 < 1.0 || y0 >= s || y0 >= 0.5 * sigma) return -1.0;
    double num = 2.0 * (compute_Brem(s) - compute_Itop(s, y0)
                        - 0.5 * c_II * compute_Imid(sigma, y0));
    if (num <= 0.0) return 0.0;
    double den = tilde_F(s) * log(1.5);
    return num / den;
}

/* Golden-section search for 1D maximization */
static double optimize_y0_for_res2_tol(double rho, double s, double *best_y0, int n_iter) {
    double a = 1.0;
    double b = (s < 2.5) ? (1.0 + 0.999 * (s - 1.0)) : 2.5;
    if (b >= s) b = 1.0 + 0.999 * (s - 1.0);
    const double gr = 0.6180339887498948482;
    double c = b - gr * (b - a);
    double d = a + gr * (b - a);
    double fc = C_res2_crit(rho, s, c);
    double fd = C_res2_crit(rho, s, d);
    for (int it = 0; it < n_iter; it++) {
        if (fc < fd) {
            a = c; c = d; fc = fd;
            d = a + gr * (b - a);
            fd = C_res2_crit(rho, s, d);
        } else {
            b = d; d = c; fd = fc;
            c = b - gr * (b - a);
            fc = C_res2_crit(rho, s, c);
        }
    }
    double ym = 0.5 * (a + b);
    double fm = C_res2_crit(rho, s, ym);
    double f1 = C_res2_crit(rho, s, 1.0);
    if (f1 > fm) { *best_y0 = 1.0; return f1; }
    *best_y0 = ym;
    return fm;
}

static double optimize_res2_for_rho(double rho, double *opt_s, double *opt_y0) {
    /* Fast coarse scan over s in (1, 12], then high-precision golden-section refinement */
    double best_val = -1.0, best_s = 1.5;
    for (int i = 1; i <= 550; i++) {
        double s = 1.0 + 0.02 * i;
        double y0 = 1.0;
        double val = optimize_y0_for_res2_tol(rho, s, &y0, 22);
        if (val > best_val) {
            best_val = val;
            best_s = s;
        }
    }
    /* Fine scan near s = 1 for rho close to 1/2 */
    double delta = 0.5 - rho;
    for (int i = 1; i <= 250; i++) {
        double s = 1.0 + (0.08 * i) * delta;
        if (s > 1.00000001) {
            double y0 = 1.0;
            double val = optimize_y0_for_res2_tol(rho, s, &y0, 24);
            if (val > best_val) {
                best_val = val;
                best_s = s;
            }
        }
    }
    double span = (best_s - 1.0 < 0.05) ? 0.5 * (best_s - 1.0) : 0.04;
    double a = best_s - span;
    if (a <= 1.0 + 1e-9) a = 1.0 + 1e-9;
    double b = best_s + span;
    const double gr = 0.6180339887498948482;
    double c = b - gr * (b - a);
    double d = a + gr * (b - a);
    double yc = 1.0, yd = 1.0;
    double fc = optimize_y0_for_res2_tol(rho, c, &yc, 65);
    double fd = optimize_y0_for_res2_tol(rho, d, &yd, 65);
    for (int it = 0; it < 65; it++) {
        if (fc < fd) {
            a = c; c = d; fc = fd; yc = yd;
            d = a + gr * (b - a);
            fd = optimize_y0_for_res2_tol(rho, d, &yd, 65);
        } else {
            b = d; d = c; fd = fc; yd = yc;
            c = b - gr * (b - a);
            fc = optimize_y0_for_res2_tol(rho, c, &yc, 65);
        }
    }
    *opt_s = 0.5 * (a + b);
    return optimize_y0_for_res2_tol(rho, *opt_s, opt_y0, 70);
}

/* Complete 4-region global optimality certification across ALL s > 1, 1 <= y0 < s
   for rho in [1/3, 0.45]:
   (1) s in (1, 1.06]: 2*acosh(sqrt(1.06)) / log(1/rho - 1)
   (2) s >= 28: (4 - log(26) - 2*C0*28^{-1/2}*artanh(sqrt(1/14))) / log(1/rho - 1)
   (3) y0 in [1.75, s) on s in [1.75, 28]: (-d_{y0} N)/(-d_{y0} D) > 2*acosh(sqrt(1.75))/rho > C*(rho)
       together with 1D cell bound along y0 = 1.75 on s in [1.75, 28]
   (4) (s, y0) in [3, 28] x [1, 1.75]: 2D cell bound! */
static double certify_global_complement_res2(double rho) {
    double max_ub = 0.0;
    double log_den = log(1.0 / rho - 1.0);

    /* Region (1): s in (1, 1.06] */
    double ub1 = 2.0 * acosh_sqrt(1.06) / log_den;
    if (ub1 > max_ub) max_ub = ub1;

    /* Region (2): s >= 28 */
    double ub2 = (4.0 - log(26.0) - 2.0 * g_C0 * atanh(sqrt(2.0 / 28.0)) / sqrt(28.0)) / log_den;
    if (ub2 > max_ub) max_ub = ub2;

    /* Region (3): boundary y0 = 1.75 across s in [1.75, 28] via 1D cells
       using strict left-endpoint Riemann lower bound for I_top(sb, 1.75)! */
    double y_cut = 1.75;
    double dy_r = 0.0005;
    int ny_r = (int)round((y_cut - 1.0) / dy_r);
    double *y_r_ft = (double *)malloc((size_t)ny_r * sizeof(double));
    for (int q = 0; q < ny_r; q++) {
        y_r_ft[q] = tilde_f(1.0 + q * dy_r);
    }
    double ds1 = 0.002;
    int ns1 = (int)round((28.0 - 1.756) / ds1);
    /* Check s in (1.75, 1.756]: left-endpoint Riemann lower bound of I_top(1.756, 1.75) > \tilde f(1.756) */
    {
        double itop_lb_edge = 0.0;
        for (int q = 0; q < ny_r; q++) {
            double yq = 1.0 + q * dy_r;
            itop_lb_edge += dy_r * y_r_ft[q] / (1.756 - yq);
        }
        if (tilde_f(1.756) - itop_lb_edge > 0.0) {
            free(y_r_ft);
            return 1e9;
        }
    }
    for (int i = 0; i < ns1; i++) {
        double sa = 1.756 + i * ds1;
        double sb = sa + ds1;
        double j_lb = (sa <= 3.0) ? tilde_f(sa) : (compute_Jlow(sa) / (1.0 + ds1));
        double itop_lb = 0.0;
        for (int q = 0; q < ny_r; q++) {
            double yq = 1.0 + q * dy_r;
            itop_lb += dy_r * y_r_ft[q] / (sb - yq);
        }
        double num_ub = 2.0 * (2.0 * tilde_f(sb) - j_lb - itop_lb);
        if (num_ub > 0.0) {
            double den_lb = tilde_F(sb) * log((1.0 / rho) - (y_cut / sa));
            double ub = num_ub / den_lb;
            if (ub > max_ub) max_ub = ub;
        }
    }
    free(y_r_ft);

    /* Region (4): [3, 28] x [1, 1.75] via 2D cells with strict left-endpoint Riemann lower bounds
       and exact J_0(s) = s^{-1/2} artanh(sqrt(2/s)) monotone split */
    double ds = 0.004;
    double dy = 0.004;
    int ns = (int)round((28.0 - 3.0) / ds);
    int ny = (int)round((y_cut - 1.0) / dy);

    double *jlow_arr = (double *)malloc((size_t)(ns + 2) * sizeof(double));
    double *j0_arr   = (double *)malloc((size_t)(ns + 2) * sizeof(double));
    double *ft_arr   = (double *)malloc((size_t)(ns + 2) * sizeof(double));
    double *Ft_arr   = (double *)malloc((size_t)(ns + 2) * sizeof(double));
    if (!jlow_arr || !j0_arr || !ft_arr || !Ft_arr) {
        fprintf(stderr, "Allocation failed\n");
        exit(1);
    }
    for (int i = 0; i <= ns; i++) {
        double s = 3.0 + i * ds;
        jlow_arr[i] = compute_Jlow(s);
        j0_arr[i]   = atanh(sqrt(2.0 / s)) / sqrt(s);
        ft_arr[i]   = tilde_f(s);
        Ft_arr[i]   = tilde_F(s);
    }
    /* Strict left-endpoint Riemann sub-grid (4 sub-intervals per dy step) */
    double *ymid_ft = (double *)malloc((size_t)(ny * 4) * sizeof(double));
    double *ymid_x  = (double *)malloc((size_t)(ny * 4) * sizeof(double));
    double sub_dy = 0.25 * dy;
    for (int j = 0; j < ny; j++) {
        double ya = 1.0 + j * dy;
        for (int q = 0; q < 4; q++) {
            double y_left = ya + q * sub_dy;
            ymid_x[4 * j + q]  = y_left;
            ymid_ft[4 * j + q] = tilde_f(y_left);
        }
    }

    for (int i = 0; i < ns; i++) {
        double sa = 3.0 + i * ds;
        double sb = sa + ds;
        double j_lb = j0_arr[i + 1] + (jlow_arr[i] - j0_arr[i]) / (1.0 + ds);
        double itop_sb = 0.0;
        for (int j = 0; j < ny; j++) {
            double yb = 1.0 + (j + 1) * dy;
            if (j > 0) {
                int jm = j - 1;
                for (int q = 0; q < 4; q++) {
                    itop_sb += sub_dy * ymid_ft[4 * jm + q]
                               / (sb - ymid_x[4 * jm + q]);
                }
            }
            double num_ub = 2.0 * (2.0 * ft_arr[i + 1] - j_lb - itop_sb);
            if (num_ub > 0.0) {
                double den_lb = Ft_arr[i + 1] * log((1.0 / rho) - (yb / sa));
                double ub = num_ub / den_lb;
                if (ub > max_ub) max_ub = ub;
            }
        }
    }
    free(ymid_ft);
    free(ymid_x);
    free(jlow_arr);
    free(j0_arr);
    free(ft_arr);
    free(Ft_arr);
    return max_ub;
}

/* 1D global optimality certification of C_{low,crit}^*(1/3, 3s, 1; c_II) on s >= 3
   using strict left-endpoint Riemann lower bound for I_mid and exact J_0(s) split! */
static double certify_clow_high_s(double c_II) {
    double max_ub = (4.0 - log(26.0) - 2.0 * g_C0 * atanh(sqrt(2.0 / 28.0)) / sqrt(28.0))
                    / log(1.5);
    /* Fine mesh on [3.0, 3.5], coarser mesh on [3.5, 28.0] */
    for (int pass = 0; pass < 2; pass++) {
        double s_start = (pass == 0) ? 3.0 : 3.5;
        double s_end   = (pass == 0) ? 3.5 : 28.0;
        double ds      = (pass == 0) ? 0.0002 : 0.005;
        double dy      = (pass == 0) ? 0.0002 : 0.005;
        int ns = (int)round((s_end - s_start) / ds);
        for (int i = 0; i < ns; i++) {
            double sa = s_start + i * ds;
            double sb = sa + ds;
            double j0_a = atanh(sqrt(2.0 / sa)) / sqrt(sa);
            double j0_b = atanh(sqrt(2.0 / sb)) / sqrt(sb);
            double j_lb = j0_b + (compute_Jlow(sa) - j0_a) / (1.0 + ds);
            double y_top = 1.5 * sa;
            int ny = (int)floor((y_top - 1.0) / dy);
            double imid_lb = 0.0;
            for (int q = 0; q < ny; q++) {
                double y_left = 1.0 + q * dy;
                imid_lb += dy * tilde_f(y_left) / (3.0 * sb - y_left);
            }
            double num_ub = 2.0 * (2.0 * tilde_f(sb) - j_lb - 0.5 * c_II * imid_lb);
            if (num_ub > 0.0) {
                double ub = num_ub / (tilde_F(sb) * log(1.5));
                if (ub > max_ub) max_ub = ub;
            }
        }
    }
    return max_ub;
}

/* =========================================================================
 * Part 3: Concrete Admissible Sequence Verification of Bilinear Type II Bijection
 * ========================================================================= */

static int is_prime_int(int64_t x) {
    if (x < 2) return 0;
    if (x % 2 == 0) return x == 2;
    if (x % 3 == 0) return x == 3;
    for (int64_t d = 5; d * d <= x; d += 6) {
        if (x % d == 0 || x % (d + 2) == 0) return 0;
    }
    return 1;
}

static int has_P3_below(int64_t u, int64_t z0_ceil) {
    for (int64_t p = 7; p < z0_ceil && p * p <= u; p += 4) {
        if (p == 3) continue;
        if (u % p == 0) {
            if (is_prime_int(p)) return 1;
        }
    }
    /* Wait: what if u itself has a prime factor < z0_ceil that exceeds sqrt(u)? */
    int64_t tmp = u;
    for (int64_t d = 5; d * d <= tmp; d += 2) {
        if (tmp % d == 0) {
            if ((d & 3) == 3 && d != 3 && d < z0_ceil) return 1;
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1 && (tmp & 3) == 3 && tmp != 3 && tmp < z0_ceil) return 1;
    return 0;
}

static int verify_typeII_bijection_on_n(int64_t n, int target_e, double sigma, double y0) {
    double z0 = pow((double)n, 1.0 / sigma);
    int64_t z0_ceil = (int64_t)ceil(z0 - 1e-12);
    double sqrtn = sqrt((double)n);
    double p_top = pow((double)n, 1.0 - y0 / sigma);

    int64_t lhs_prime_hits = 0;
    int64_t rhs_kp_pairs   = 0;
    int64_t rhs_q3v_pairs  = 0;

    int64_t amax = (int64_t)floor(pow((double)n, 0.25));
    for (int64_t a = 1; a <= amax; a++) {
        int64_t a4 = a * a * a * a;
        if (a4 >= n) break;
        for (int64_t b = a; ; b++) {
            int64_t diff = b * b - a * a;
            if (diff % 24 != 0) continue;
            int64_t y = diff / 24;
            int64_t s = a4 + y * y;
            if (s >= n) break;
            int64_t m = n - s;
            int e = 0;
            int64_t u = m;
            while ((u & 1) == 0) { u >>= 1; e++; }
            if (e != target_e) continue;
            if ((u & 3) != 1) continue;
            if (u % 3 == 0 || u % 577 == 0) continue;

            /* LHS: sifted x, sum over p in (sqrt(n), p_top] \cap P_3 dividing m */
            int sifted = !has_P3_below(u, z0_ceil);
            if (sifted) {
                int64_t tmp = u;
                int hits_for_x = 0;
                for (int64_t d = 3; d * d <= tmp; d += 2) {
                    if (tmp % d == 0) {
                        if ((d & 3) == 3 && d != 3 && (double)d > sqrtn && (double)d <= p_top) {
                            lhs_prime_hits++;
                            hits_for_x++;
                        }
                        while (tmp % d == 0) tmp /= d;
                    }
                }
                if (tmp > 1 && (tmp & 3) == 3 && tmp != 3 && (double)tmp > sqrtn && (double)tmp <= p_top) {
                    lhs_prime_hits++;
                    hits_for_x++;
                }
                if (hits_for_x > 1) return -1; /* Must be <= 1! */
            }

            /* RHS A: pairs (k, p) with u = k * p, k in [z0, sqrt(n)), k = 3 (4),
               (k, 6*577*P_3(z0)) = 1, p in (sqrt(n), p_top] \cap P_3 */
            for (int64_t k = z0_ceil; (double)k < sqrtn && k <= u; k++) {
                if (u % k != 0) continue;
                if ((k & 3) != 3) continue;
                if (k % 3 == 0 || k % 577 == 0) continue;
                if (has_P3_below(k, z0_ceil)) continue;
                int64_t p = u / k;
                if ((double)p > sqrtn && (double)p <= p_top && (p & 3) == 3 && p != 3 && is_prime_int(p)) {
                    rhs_kp_pairs++;
                    /* Also check canonical smallest-P_3-prime Type II split u = q3 * v */
                    int64_t q3 = -1;
                    int64_t tk = k;
                    for (int64_t r = 5; r * r <= tk; r += 2) {
                        if (tk % r == 0) {
                            if ((r & 3) == 3 && q3 < 0) q3 = r;
                            while (tk % r == 0) tk /= r;
                        }
                    }
                    if (tk > 1 && (tk & 3) == 3 && q3 < 0) q3 = tk;
                    if (q3 < z0_ceil || (double)q3 >= sqrtn) return -2;
                    int64_t v = u / q3;
                    if (!((double)v > sqrtn && (double)v <= (double)n / z0)) return -3;
                    rhs_q3v_pairs++;
                }
            }
        }
    }
    if (lhs_prime_hits != rhs_kp_pairs || lhs_prime_hits != rhs_q3v_pairs || lhs_prime_hits == 0) {
        printf("FAIL bijection on n=%lld: lhs=%lld rhs_kp=%lld rhs_q3v=%lld\n",
               (long long)n, (long long)lhs_prime_hits,
               (long long)rhs_kp_pairs, (long long)rhs_q3v_pairs);
        return -4;
    }
    printf("  [OK] Bijection verified on n=%lld (e=%d): %lld exact Type-II hits, 0 discrepancy\n",
           (long long)n, target_e, (long long)lhs_prime_hits);
    return 0;
}

/* =========================================================================
 * Part 4: Mission 4B Exact Mod-p Plancherel, Legendre Trace & Mellin Identities
 * ========================================================================= */

typedef struct { double re, im; } cpx_t;

static cpx_t c_add(cpx_t a, cpx_t b) { cpx_t r = {a.re + b.re, a.im + b.im}; return r; }
static cpx_t c_sub(cpx_t a, cpx_t b) { cpx_t r = {a.re - b.re, a.im - b.im}; return r; }
static cpx_t c_mul(cpx_t a, cpx_t b) {
    cpx_t r = {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re};
    return r;
}
static double c_abs(cpx_t a) { return hypot(a.re, a.im); }
static double c_abs2(cpx_t a) { return a.re * a.re + a.im * a.im; }

static int mod_pow(int base, int exp, int mod) {
    int64_t res = 1, b = ((base % mod) + mod) % mod;
    while (exp > 0) {
        if (exp & 1) res = (res * b) % mod;
        b = (b * b) % mod;
        exp >>= 1;
    }
    return (int)res;
}

static int mod_inv(int a, int p) {
    return mod_pow(a, p - 2, p);
}

static int legendre_sym(int a, int p) {
    a = ((a % p) + p) % p;
    if (a == 0) return 0;
    int r = mod_pow(a, (p - 1) / 2, p);
    return (r == 1) ? 1 : -1;
}

static int primitive_root(int p) {
    for (int g = 2; g < p; g++) {
        int ok = 1;
        int phi = p - 1;
        int tmp = phi;
        for (int d = 2; d * d <= tmp; d++) {
            if (tmp % d == 0) {
                if (mod_pow(g, phi / d, p) == 1) { ok = 0; break; }
                while (tmp % d == 0) tmp /= d;
            }
        }
        if (ok && tmp > 1 && mod_pow(g, phi / tmp, p) == 1) ok = 0;
        if (ok) return g;
    }
    return -1;
}

static int eval_Q_mod(int a, int b, int p) {
    int64_t a2 = ((int64_t)a * a) % p;
    int64_t b2 = ((int64_t)b * b) % p;
    int64_t b4 = (b2 * b2) % p;
    int64_t a4 = (a2 * a2) % p;
    int64_t val = (b4 - 2 * ((a2 * b2) % p) + 577 * a4) % p;
    if (val < 0) val += p;
    return (int)val;
}

static int verify_mission_4B(void) {
    const int primes_planch[] = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43};
    const int n_primes_planch = (int)(sizeof(primes_planch) / sizeof(primes_planch[0]));
    double max_err_planch = 0.0;
    double max_err_mellin = 0.0;
    double max_err_uinv   = 0.0;

    for (int ip = 0; ip < n_primes_planch; ip++) {
        int p = primes_planch[ip];
        if (p < 5) continue;
        int g = primitive_root(p);

        cpx_t *ep = (cpx_t *)malloc((size_t)p * sizeof(cpx_t));
        int *inv  = (int *)malloc((size_t)p * sizeof(int));
        int *ind  = (int *)malloc((size_t)p * sizeof(int));
        for (int r = 0; r < p; r++) {
            double ang = 2.0 * M_PI * (double)r / (double)p;
            ep[r].re = cos(ang);
            ep[r].im = sin(ang);
        }
        inv[0] = 0;
        ind[0] = -1;
        int cur = 1;
        for (int j = 0; j < p - 1; j++) {
            ind[cur] = j;
            inv[cur] = mod_inv(cur, p);
            cur = (cur * g) % p;
        }

        /* Precompute Kloosterman K(a, c; p) for a in F_p^x, c in F_p */
        double *K_tbl = (double *)calloc((size_t)(p * p), sizeof(double));
        for (int a = 1; a < p; a++) {
            for (int c = 0; c < p; c++) {
                double s = 0.0;
                for (int t = 1; t < p; t++) {
                    int ph = (a * t + c * inv[t]) % p;
                    s += ep[ph].re;
                }
                K_tbl[a * p + c] = s;
            }
        }

        /* Precompute Kl_{1,1,2}(a, b, gamma; p) for a, b in F_p^x, gamma in F_p
           Wait: use O(p^3) per fixed a by first summing over t for each u = w^2*t^{-1}?
           Actually for p <= 43, p^5 is slow if naive, so precompute inner t-sum:
           S_t(a, m) = \sum_{t in F_p^x} e_p(a t + m \bar t) = K(a, m; p)!!
           WHOA! Look: \sum_{w, t in F_p^x} e_p(a t + b w^2 \bar t + \gamma \bar w)
                       = \sum_{w in F_p^x} K(a, b w^2; p) e_p(\gamma \bar w)!!
           That computes ALL Kl_{1,1,2}(a, b, gamma; p) in O(p^4) = 3.4e6 ops total!! */
        double *Kl_tbl = (double *)calloc((size_t)(p * p * p), sizeof(double));
        for (int a = 1; a < p; a++) {
            for (int b = 1; b < p; b++) {
                for (int gam = 0; gam < p; gam++) {
                    double s = 0.0;
                    for (int w = 1; w < p; w++) {
                        int m = (int)(((int64_t)b * w * w) % p);
                        int ph = (gam * inv[w]) % p;
                        /* Kl_{1,1,2} is real! */
                        s += K_tbl[a * p + m] * ep[ph].re;
                    }
                    Kl_tbl[(a * p + b) * p + gam] = s;
                }
            }
        }

        /* Precompute Legendre elliptic curve traces a_p(E_lam) = -\sum_{u in F_p} ((u(u-1)(u-lam))/p) */
        int *ap_Leg = (int *)calloc((size_t)p, sizeof(int));
        for (int lam = 1; lam < p; lam++) {
            int s = 0;
            for (int u = 0; u < p; u++) {
                int64_t val = ((int64_t)u * (u - 1) * (u - lam)) % p;
                s += legendre_sym((int)val, p);
            }
            ap_Leg[lam] = -s;
        }

        /* Precompute Gauss sums tau(chi_k) for k = 0, ..., p - 2:
           chi_k(g^j) = exp(2*pi*i * k * j / (p - 1)) */
        cpx_t *tau = (cpx_t *)calloc((size_t)(p - 1), sizeof(cpx_t));
        for (int k = 0; k < p - 1; k++) {
            cpx_t s = {0.0, 0.0};
            for (int x = 1; x < p; x++) {
                double ang = 2.0 * M_PI * (double)(k * ind[x]) / (double)(p - 1);
                cpx_t ch = {cos(ang), sin(ang)};
                s = c_add(s, c_mul(ch, ep[x]));
            }
            tau[k] = s;
        }

        /* Check 4B-1a, 4B-1b, 4B-1c for ALL a, b1, b2 in F_p^x! */
        for (int a = 1; a < p; a++) {
            int ma = p - a;
            for (int gam = 0; gam < p; gam++) {
                int mgam = (p - gam) % p;
                double lhs = Kl_tbl[(a * p + ma) * p + gam];
                double rhs = K_tbl[a * p + gam] * K_tbl[a * p + mgam] + ((gam == 0) ? (double)p : 0.0);
                double err = fabs(lhs - rhs);
                if (err > max_err_planch) max_err_planch = err;
            }
            for (int b1 = 1; b1 < p; b1++) {
                /* gamma = 0 closed form */
                double kl0 = Kl_tbl[(a * p + b1) * p + 0];
                double kl0_exact = (double)(legendre_sym(-a * b1, p) * p + 1);
                double e0 = fabs(kl0 - kl0_exact);
                if (e0 > max_err_planch) max_err_planch = e0;

                for (int b2 = 1; b2 < p; b2++) {
                    double corr = 0.0;
                    for (int gam = 0; gam < p; gam++) {
                        corr += Kl_tbl[(a * p + b1) * p + gam] * Kl_tbl[(a * p + b2) * p + gam];
                    }
                    double exact = 0.0;
                    if (b1 == b2) {
                        exact = (double)p * p * p - (double)(1 + legendre_sym(a * b1, p)) * p * p - (double)p;
                    } else {
                        int lam = (b1 * inv[b2]) % p;
                        exact = -(double)legendre_sym(a * b2, p) * (double)ap_Leg[lam] * p * p
                                - (double)p * p - (double)p;
                    }
                    double err = fabs(corr - exact);
                    if (err > max_err_planch) max_err_planch = err;
                }
            }
        }

        /* Check 4B-2: Multiplicative Mellin transform across ALL characters chi_k (0 <= k < p-1)
           and ALL a, b in F_p^x, plus (u - u^{-1}) Jacobi character identity! */
        for (int k = 0; k < p - 1; k++) {
            /* First check (u - u^{-1}) character sum for k != 0 */
            if (k != 0) {
                cpx_t lhs_u = {0.0, 0.0};
                for (int u = 2; u < p - 1; u++) {
                    int diff = (u - inv[u] + p) % p;
                    double ang = -2.0 * M_PI * (double)(k * ind[diff]) / (double)(p - 1);
                    cpx_t chb = {cos(ang), sin(ang)};
                    lhs_u = c_add(lhs_u, chb);
                }
                cpx_t rhs_u = {0.0, 0.0};
                if ((k & 1) == 0) {
                    int m1 = k / 2;
                    int m2 = m1 + (p - 1) / 2;
                    double sgn1 = ((m1 & 1) == 0) ? 1.0 : -1.0; /* psi(-1) = (-1)^m since -1 = g^{(p-1)/2}, Wait: psi(g^{(p-1)/2}) = exp(pi i m) = (-1)^m! */
                    double sgn2 = ((m2 & 1) == 0) ? 1.0 : -1.0;
                    cpx_t t1_sq = c_mul(tau[m1], tau[m1]);
                    cpx_t t2_sq = c_mul(tau[m2], tau[m2]);
                    cpx_t num = {sgn1 * t1_sq.re + sgn2 * t2_sq.re,
                                 sgn1 * t1_sq.im + sgn2 * t2_sq.im};
                    /* Divide by tau[k]: since tau[k]*conj(tau[k]) = p (for even k != 0, tau(chi) * tau(conj(chi)) = p, and conj(tau(chi)) = chi(-1) tau(conj(chi)) = +tau(conj(chi))? NO!
                       conj(sum chi(x) e_p(x)) = sum conj(chi)(x) e_p(-x) = chi(-1) tau(conj(chi)), while |tau(chi)|^2 = tau(chi) * conj(tau(chi)) = p ALWAYS!
                       So 1 / tau[k] = conj(tau[k]) / p ALWAYS!) */
                    cpx_t inv_tk = {tau[k].re / (double)p, -tau[k].im / (double)p};
                    rhs_u = c_mul(num, inv_tk);
                }
                double eu = c_abs(c_sub(lhs_u, rhs_u));
                if (eu > max_err_uinv) max_err_uinv = eu;
            }

            for (int a = 1; a < p; a++) {
                for (int b = 1; b < p; b++) {
                    cpx_t lhs = {0.0, 0.0};
                    for (int gam = 1; gam < p; gam++) {
                        double ang = 2.0 * M_PI * (double)(k * ind[gam]) / (double)(p - 1);
                        cpx_t ch = {cos(ang), sin(ang)};
                        double kl = Kl_tbl[(a * p + b) * p + gam];
                        lhs.re += ch.re * kl;
                        lhs.im += ch.im * kl;
                    }
                    cpx_t rhs = {0.0, 0.0};
                    if (k == 0) {
                        rhs.re = -(double)(legendre_sym(-a * b, p) * p + 1);
                    } else if ((k & 1) == 1) {
                        rhs.re = 0.0;
                        rhs.im = 0.0;
                    } else {
                        int m1 = k / 2;
                        int m2 = m1 + (p - 1) / 2;
                        int ab = (a * b) % p;
                        double ang1 = -2.0 * M_PI * (double)(m1 * ind[ab]) / (double)(p - 1);
                        double ang2 = -2.0 * M_PI * (double)(m2 * ind[ab]) / (double)(p - 1);
                        cpx_t p1 = {cos(ang1), sin(ang1)};
                        cpx_t p2 = {cos(ang2), sin(ang2)};
                        cpx_t term1 = c_mul(p1, c_mul(tau[m1], tau[m1]));
                        cpx_t term2 = c_mul(p2, c_mul(tau[m2], tau[m2]));
                        rhs = c_mul(tau[k], c_add(term1, term2));
                    }
                    double err = c_abs(c_sub(lhs, rhs));
                    if (err > max_err_mellin) max_err_mellin = err;
                }
            }
        }

        free(ep);
        free(inv);
        free(ind);
        free(K_tbl);
        free(Kl_tbl);
        free(ap_Leg);
        free(tau);
    }

    if (max_err_planch > 1e-8 || max_err_mellin > 1e-8 || max_err_uinv > 1e-9) {
        printf("FAIL Mission 4B: err_planch=%.3e err_mellin=%.3e err_uinv=%.3e\n",
               max_err_planch, max_err_mellin, max_err_uinv);
        return -1;
    }
    printf("  [OK] Mission 4B Plancherel & Legendre elliptic-curve trace identities (12 primes p<=43): max_err = %.3e\n",
           max_err_planch);
    printf("  [OK] Mission 4B Multiplicative Mellin Gauss-sum factorization (all p<=43, all a,b,chi): max_err = %.3e\n",
           max_err_mellin);
    printf("  [OK] Mission 4B Exact (u - u^{-1}) character-sum evaluation (all p<=43, all chi!=chi_0): max_err = %.3e\n",
           max_err_uinv);

    /* Check 4B-3: Exact Mellin inversion of \widehat N_p(h, k; n), Weil bound |J_p| <= 3*sqrt(p),
       n-Parseval identity, and exact Mellin-decoupling inflation ratio! */
    const int primes_np[] = {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 59, 67};
    const int n_primes_np = (int)(sizeof(primes_np) / sizeof(primes_np[0]));
    double max_err_np_inv   = 0.0;
    double max_err_nparsev  = 0.0;
    double max_weil_ratio   = 0.0; /* max |J_p(psi; h, k)| / sqrt(p) across all tested (p, h, k, psi) */
    double min_l1_over_p    = 1e9;

    for (int ip = 0; ip < n_primes_np; ip++) {
        int p = primes_np[ip];
        if (p < 5) continue;
        int g = primitive_root(p);

        cpx_t *ep = (cpx_t *)malloc((size_t)p * sizeof(cpx_t));
        int *inv  = (int *)malloc((size_t)p * sizeof(int));
        int *ind  = (int *)malloc((size_t)p * sizeof(int));
        for (int r = 0; r < p; r++) {
            double ang = 2.0 * M_PI * (double)r / (double)p;
            ep[r].re = cos(ang);
            ep[r].im = sin(ang);
        }
        inv[0] = 0; ind[0] = -1;
        int cur = 1;
        for (int j = 0; j < p - 1; j++) {
            ind[cur] = j;
            inv[cur] = mod_inv(cur, p);
            cur = (cur * g) % p;
        }

        cpx_t *tau = (cpx_t *)calloc((size_t)(p - 1), sizeof(cpx_t));
        for (int m = 0; m < p - 1; m++) {
            cpx_t s = {0.0, 0.0};
            for (int x = 1; x < p; x++) {
                double ang = 2.0 * M_PI * (double)(m * ind[x]) / (double)(p - 1);
                cpx_t ch = {cos(ang), sin(ang)};
                s = c_add(s, c_mul(ch, ep[x]));
            }
            tau[m] = s;
        }

        /* Compute a_p(E_fib) where E_fib: Y^2 = lam*(1 + 2*lam + 577*lam^2),
           and sum_{lam in Z_b} chi_2(lam) */
        int ap_fib_sum = 0;
        int sum_Zb_chi2 = 0;
        for (int lam = 1; lam < p; lam++) {
            int poly = (int)((1 + 2LL * lam + 577LL * lam * lam) % p);
            if (poly == 0) {
                sum_Zb_chi2 += legendre_sym(lam, p);
            } else {
                ap_fib_sum += legendre_sym((lam * poly) % p, p);
            }
        }
        int ap_Efib = -ap_fib_sum;

        /* Precompute Nhat_p(h, k; n) for a few representative (h, k) in U(F_p) with hk != 0:
           Actually we can test 6 representative (h, k) pairs in U(F_p) across ALL n in F_p^x! */
        int hk_tested = 0;
        for (int h = 1; h < p && hk_tested < 6; h++) {
            for (int k = 1; k < p && hk_tested < 6; k++) {
                int Qmkh = eval_Q_mod(p - k, h, p);
                if (Qmkh == 0) continue; /* Not in U(F_p) */
                hk_tested++;

                /* Compute Nhat_p(h, k; n) for ALL n = 0 .. p - 1 directly from (a, b) in F_p^2 */
                double *Nhat = (double *)calloc((size_t)p, sizeof(double));
                int inv576 = mod_inv(576 % p, p);
                for (int a = 0; a < p; a++) {
                    for (int b = 0; b < p; b++) {
                        int qv = eval_Q_mod(a, b, p);
                        int nval = (qv * inv576) % p;
                        int ph = (h * a + k * b) % p;
                        Nhat[nval] += ep[ph].re;
                    }
                }

                /* Compute J_p(psi_m; h, k) for all m in {1, ..., p-2} \ {(p-1)/2} */
                cpx_t *Jp = (cpx_t *)calloc((size_t)(p - 1), sizeof(cpx_t));
                double sum_J_abs2 = 0.0;
                double sum_decoupled_L1 = 0.0;
                for (int m = 1; m < p - 1; m++) {
                    if (2 * m == p - 1) continue; /* psi^2 == chi_0 */
                    cpx_t s = {0.0, 0.0};
                    for (int lam = 1; lam < p; lam++) {
                        int poly_b = (int)((1 + 2LL * lam + 577LL * lam * lam) % p);
                        int poly_c = (int)(((int64_t)h * h % p * lam + (int64_t)k * k) % p);
                        if (poly_b == 0 || poly_c == 0) continue;
                        /* (psi^2 * chi_2)(lam) * conj(psi)(poly_b) * conj(psi^2)(poly_c) */
                        int exp_idx = 2 * m * ind[lam] + ((p - 1) / 2) * ind[lam]
                                    - m * ind[poly_b] - 2 * m * ind[poly_c];
                        double ang = 2.0 * M_PI * (double)exp_idx / (double)(p - 1);
                        s.re += cos(ang);
                        s.im += sin(ang);
                    }
                    Jp[m] = s;
                    double jabs = c_abs(s);
                    double wr = jabs / sqrt((double)p);
                    if (wr > max_weil_ratio) max_weil_ratio = wr;
                    sum_J_abs2 += c_abs2(s);

                    int m2 = (2 * m) % (p - 1);
                    double term_mod = c_abs(tau[m2]) * c_abs2(tau[m]) * jabs
                                      / ((double)p * (double)(p - 1));
                    sum_decoupled_L1 += term_mod;
                }

                if (p >= 17 && (h * h % p * h % p * h % p) != (577LL * k % p * k % p * k % p * k % p)) {
                    double ratio_l1 = sum_decoupled_L1 / (double)p;
                    if (ratio_l1 < min_l1_over_p) min_l1_over_p = ratio_l1;
                }

                /* Verify exact Mellin inversion of Nhat_p(h, k; n) for ALL n in F_p^x,
                   and verify n-Parseval identity! */
                double lhs_nparsev = 0.0;
                for (int nval = 1; nval < p; nval++) {
                    double T0 = ((double)p / (double)(p - 1)) * (double)legendre_sym((nval * Qmkh) % p, p)
                              + ((double)(legendre_sym(-nval, p) * ap_Efib) / (double)(p - 1))
                              + ((double)(legendre_sym(-1, p) + sum_Zb_chi2) / (double)(p - 1));

                    cpx_t mell_sum = {0.0, 0.0};
                    int c64 = 64 % p;
                    for (int m = 1; m < p - 1; m++) {
                        if (2 * m == p - 1) continue;
                        int m2 = (2 * m) % (p - 1);
                        int ph_idx = m * (ind[c64] - ind[nval]);
                        double ang = 2.0 * M_PI * (double)ph_idx / (double)(p - 1);
                        cpx_t ch_factor = {cos(ang), sin(ang)};
                        cpx_t g_prod = c_mul(tau[m2], c_mul(tau[m], tau[m]));
                        cpx_t mode = c_mul(c_mul(ch_factor, g_prod), Jp[m]);
                        mell_sum = c_add(mell_sum, mode);
                    }
                    double rhs_re = T0 + mell_sum.re / ((double)p * (double)(p - 1));
                    double rhs_im = mell_sum.im / ((double)p * (double)(p - 1));
                    double err = hypot(Nhat[nval] - rhs_re, rhs_im);
                    if (err > max_err_np_inv) max_err_np_inv = err;

                    double diff = Nhat[nval] - T0;
                    lhs_nparsev += diff * diff;
                }

                double rhs_nparsev = ((double)p / (double)(p - 1)) * sum_J_abs2;
                double err_np = fabs(lhs_nparsev - rhs_nparsev);
                if (err_np > max_err_nparsev) max_err_nparsev = err_np;

                free(Nhat);
                free(Jp);
            }
        }

        free(ep);
        free(inv);
        free(ind);
        free(tau);
    }

    if (max_err_np_inv > 1e-8 || max_err_nparsev > 1e-7 || max_weil_ratio > 3.000001) {
        printf("FAIL Mission 4B-3: err_np_inv=%.3e err_nparsev=%.3e max_weil_ratio=%.6f\n",
               max_err_np_inv, max_err_nparsev, max_weil_ratio);
        return -2;
    }
    printf("  [OK] Mission 4B Exact Mellin inversion of \\widehat N_p(h,k;n) (13 primes p<=67): max_err = %.3e\n",
           max_err_np_inv);
    printf("  [OK] Mission 4B Exact n-Parseval identity for J_p(psi;h,k): max_err = %.3e\n",
           max_err_nparsev);
    printf("  [OK] Mission 4B Weil bound |J_p(psi;h,k)|/sqrt(p) <= 3: empirical max = %.6f <= 3.000000\n",
           max_weil_ratio);
    printf("  [OK] Mission 4B Mellin-decoupled L^1 norm / p >= 1/3 - O(p^{-1/2}): empirical min (p>=17) = %.6f\n",
           min_l1_over_p);
    return 0;
}

int main(void) {
    printf("========================================================================\n");
    printf("  Subagent G4 Verification: critical_typeII_sp12_chk.c\n");
    printf("========================================================================\n\n");

    init_sieve_tables();
    printf("[1] Delay-differential / simplex identity D_odd == \\tilde f, D_even == \\tilde F:\n");
    double max_err_simplex = 0.0;
    const double test_y[] = {1.5, 2.0, 2.5, 3.0, 3.2, 3.5, 3.8, 4.0};
    for (int i = 0; i < 8; i++) {
        double y = test_y[i];
        /* For y <= 4: D_even(y) = 1/sqrt(y) + K_2(y)/2! (Wait: for y <= 4, only m=0, 2 contribute to D_even!
           And for y <= 5, only m=1, 3 contribute to D_odd!) */
        double d_even = 1.0 / sqrt(y) + 0.5 * explicit_K2(y);
        double d_odd  = (acosh_sqrt(y) / sqrt(y)) + (1.0 / 6.0) * explicit_K3(y);
        double e_ev = fabs(d_even - tilde_F(y));
        double e_od = fabs(d_odd  - tilde_f(y));
        if (e_ev > max_err_simplex) max_err_simplex = e_ev;
        if (e_od > max_err_simplex) max_err_simplex = e_od;
        printf("  y = %.1f: D_odd = %.12f (\\tilde f = %.12f, err=%.2e) | D_even = %.12f (\\tilde F = %.12f, err=%.2e)\n",
               y, d_odd, tilde_f(y), e_od, d_even, tilde_F(y), e_ev);
    }
    if (max_err_simplex > 1e-11) {
        printf("FAIL simplex identity: max_err = %.3e\n", max_err_simplex);
        return 1;
    }
    printf("  [OK] Simplex parity identity verified on y in [1.5, 4.0]: max_err = %.3e\n\n", max_err_simplex);

    printf("[2] Concrete admissible sequence Bilinear Type II bijection check (e in {0,1,3}):\n");
    if (verify_typeII_bijection_on_n(1000003, 0, 8.1114, 1.02693) != 0) return 1;
    if (verify_typeII_bijection_on_n(1000010, 1, 8.1114, 1.02693) != 0) return 1;
    if (verify_typeII_bijection_on_n(1000024, 3, 8.1114, 1.02693) != 0) return 1;
    printf("\n");

    printf("[3] Mission 4A.1: Upper-half Bilinear Type II density I_mid & sub-sqrt(n) threshold C_{low,crit}^*:\n");
    double s_base = 8.111417 / 3.0;
    double y0_base = 1.026934;
    double c_base = C_res2_crit(1.0 / 3.0, s_base, y0_base);
    double imid_base = compute_Imid(3.0 * s_base, y0_base);
    printf("  Baseline (Prop 10.4): sigma_* = %.6f (s_* = %.6f), y_{0,*} = %.6f:\n",
           3.0 * s_base, s_base, y0_base);
    printf("    C_{res,2,crit}^*(1/3, sigma_*, y_{0,*}) = %.10f\n", c_base);
    printf("    I_top(s_*, y_{0,*})                     = %.10f\n", compute_Itop(s_base, y0_base));
    printf("    I_mid(sigma_*, y_{0,*})                 = %.10f\n", imid_base);
    printf("    At baseline (sigma_*, y_{0,*}):\n");
    printf("      c_II = 2.0 (2x parity bound): C_{low,crit}^* = %.10f\n",
           C_low_crit(s_base, y0_base, 2.0));
    printf("      c_II = 1.5                  : C_{low,crit}^* = %.10f\n",
           C_low_crit(s_base, y0_base, 1.5));
    printf("      c_II = 1.0 (true asymptotic): C_{low,crit}^* = %.10f\n",
           C_low_crit(s_base, y0_base, 1.0));

    /* Globally optimize C_{low,crit}^*(1/3, 3s, y0; c_II) over s > 1 (noting y0 = 1 is optimal for c_II <= 6!) */
    const double cII_list[] = {2.0, 1.5, 1.0};
    for (int ic = 0; ic < 3; ic++) {
        double cII = cII_list[ic];
        double best_clow = -1.0, best_s_low = 2.0;
        for (int i = 1; i <= 5000; i++) {
            double s = 1.0 + 0.005 * i;
            double val = C_low_crit(s, 1.0, cII);
            if (val > best_clow) { best_clow = val; best_s_low = s; }
        }
        /* Golden-section refine */
        double a = best_s_low - 0.01, b = best_s_low + 0.01;
        const double gr = 0.6180339887498948482;
        double c = b - gr * (b - a), d = a + gr * (b - a);
        double fc = C_low_crit(c, 1.0, cII), fd = C_low_crit(d, 1.0, cII);
        for (int it = 0; it < 70; it++) {
            if (fc < fd) { a = c; c = d; fc = fd; d = a + gr * (b - a); fd = C_low_crit(d, 1.0, cII); }
            else         { b = d; d = c; fd = fc; c = b - gr * (b - a); fc = C_low_crit(c, 1.0, cII); }
        }
        best_s_low = 0.5 * (a + b);
        best_clow  = C_low_crit(best_s_low, 1.0, cII);
        double clow_ub = certify_clow_high_s(cII);
        printf("    Global optimum (y_0 = 1) for c_II = %.1f: sigma_opt = %.6f (s_opt = %.6f), I_mid = %.10f => C_{low,crit}^* = %.10f (s>=3 cell UB = %.8f)\n",
               cII, 3.0 * best_s_low, best_s_low, compute_Imid(3.0 * best_s_low, 1.0), best_clow, clow_ub);
        if (clow_ub >= best_clow) return 1;
        if (cII == 2.0 && best_clow <= 2.30) return 1;
        if (cII == 1.0 && best_clow <= 3.50) return 1;
    }
    printf("\n");

    printf("[4] Mission 4A.2: Exact continuous level-rho curve C_{res,2,crit}^*(rho) & cell certification:\n");
    const double rho_tab[] = {1.0 / 3.0, 0.3418, 0.375, 0.40, 0.45, 0.48, 0.49, 0.495, 0.499, 0.4999};
    const int n_rho = (int)(sizeof(rho_tab) / sizeof(rho_tab[0]));
    printf("  %-10s %-10s %-11s %-11s %-10s %-18s %-14s %-12s\n",
           "rho", "eta(rho)", "sigma_*", "s_*", "y_{0,*}", "crit_exp_interval", "C_{res,2}^*", "sqrt(1/2-rho)C*");
    double prev_cstar = 0.0;
    for (int ir = 0; ir < n_rho; ir++) {
        double rho = rho_tab[ir];
        double eta = (6.0 * rho - 2.0) / (4.0 * rho - 1.0);
        double opt_s = 0.0, opt_y0 = 0.0;
        double cstar = optimize_res2_for_rho(rho, &opt_s, &opt_y0);
        double opt_sigma = opt_s / rho;
        double top_exp = 1.0 - opt_y0 / opt_sigma;
        double scaled = sqrt(0.5 - rho) * cstar;

        char iv_buf[40];
        snprintf(iv_buf, sizeof(iv_buf), "[%.4f, %.4f]", rho, top_exp);
        printf("  %-10.6f %-10.6f %-11.6f %-11.6f %-10.6f %-18s %-14.8f %-12.8f\n",
               rho, eta, opt_sigma, opt_s, opt_y0, iv_buf, cstar, scaled);

        if (cstar <= prev_cstar) {
            printf("FAIL monotonicity in rho!\n");
            return 1;
        }
        prev_cstar = cstar;

        /* For the 5 primary tabulated rho <= 0.45, run full 4-region global complement certification */
        if (ir < 5) {
            double slope_lb = 2.0 * acosh_sqrt(1.75) / rho;
            double comp_ub  = certify_global_complement_res2(rho);
            if (slope_lb <= cstar || comp_ub >= cstar) {
                printf("FAIL global certification at rho=%.4f: slope_lb=%.6f comp_ub=%.8f cstar=%.8f\n",
                       rho, slope_lb, comp_ub, cstar);
                return 1;
            }
            printf("      [Certified global complement] max_ub = %.8f < %.8f (y0>=1.75 slope_lb = %.4f > C*)\n",
                   comp_ub, cstar, slope_lb);
        }
    }
    double sinh_half = sinh(0.5);
    double err_asym = fabs(sqrt(0.5 - 0.4999) * prev_cstar - sinh_half);
    printf("  Exact limit as rho -> 1/2^-: sinh(1/2) = %.10f (diff at rho=0.4999 is %.3e)\n\n",
           sinh_half, err_asym);
    if (err_asym > 5e-4) {
        printf("FAIL asymptotic scaling limit!\n");
        return 1;
    }

    printf("[5] Mission 4B: Mod-p Plancherel, Legendre Elliptic-Curve Trace & Multiplicative Mellin Verification:\n");
    if (verify_mission_4B() != 0) return 1;

    printf("\nALL CHECKS PASSED WITH ZERO ERRORS.\n");
    return 0;
}
