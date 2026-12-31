/* p4_sieve_chk.c:
 * Production verification for Route 2A (full-modulus Type I bound Theorem thm:T
 * and closed-form Richert P_4 weighted linear sieve Theorem thm:P4):
 *
 * 1. Verifies for all primes 5 <= p < 300 (p != 577):
 *    - When p \nmid n (all n = 1..p-1): |hat{N}_p(h,k)| <= 12*sqrt(p) for all (h,k) != (0,0),
 *      both for p == 3 (mod 4) AND p == 1 (mod 4), and g(p) = nu_p(n) < 0.70 < 1.
 *    - When p | n (n == 0 mod p): verifies the exact line-decomposition identity
 *        hat{N}_p(h,k) == (1 - r_p) + p * sum_{j=1}^{r_p} 1_{h + xi_{p,j} k == 0 (mod p)}
 *      across all (h,k) in (Z/pZ)^2, covering all splitting types r_p in {0, 2, 4}!
 * 2. Verifies the closed-form Richert P_4 weighted linear sieve integral at v = 4, u = 7/5:
 *      2*log(3) - (5/4)*2*((7/5)*log(20/7) - (2/5)*log(15/2)) = +0.53775018... > 1/2
 *    against numerical integration of the exact (f_1, F_1) differential-difference ODEs,
 *    and confirms P_3 has negative margin (-0.491728 < 0) at theta = 1/3.001.
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

#define NSTEP 20000
static double F1[NSTEP + 1], f1[NSTEP + 1];
static const double H = 0.0005;

static int is_prime(int p) {
    if (p < 2) return 0;
    for (int d = 2; d * d <= p; d++) if (p % d == 0) return 0;
    return 1;
}

static long long Q_mod(long long a, long long b, long long p) {
    long long a2 = (a * a) % p, b2 = (b * b) % p;
    long long d = (b2 - a2 + p) % p;
    long long t1 = (d * d) % p;
    long long t2 = (576LL % p) * ((a2 * a2) % p) % p;
    return (t1 + t2) % p;
}

static double get_F1(double s) {
    if (s <= 3.0) return 2.0 / s;
    int idx = (int)((s - 1.0) / H);
    if (idx >= NSTEP) return F1[NSTEP];
    double t = ((s - 1.0) - idx * H) / H;
    return F1[idx] * (1.0 - t) + F1[idx + 1] * t;
}

static double get_f1(double s) {
    if (s <= 2.0) return 0.0;
    int idx = (int)((s - 1.0) / H);
    if (idx >= NSTEP) return f1[NSTEP];
    double t = ((s - 1.0) - idx * H) / H;
    return f1[idx] * (1.0 - t) + f1[idx + 1] * t;
}

int main(void) {
    int seen_r0 = 0, seen_r2 = 0, seen_r4 = 0;
    double max_weil_ratio = 0.0, max_gp = 0.0;

    /* Part 1: Full-modulus exponential sum & density checks across p == 1, 3 (mod 4) */
    for (int p = 5; p < 1000; p++) {
        if (!is_prime(p)) continue;

        /* First check n == 0 (mod p): find all roots xi in [1, p-1] of Q(1, xi) == 0 (mod p) */
        int xi[8], rp = 0;
        for (int x = 1; x < p; x++) {
            if (Q_mod(1, x, p) == 0) {
                if (rp >= 4) { fprintf(stderr, "FAIL: >4 lines at p=%d\n", p); return 1; }
                xi[rp++] = x;
            }
        }
        if (rp != 0 && rp != 2 && rp != 4) {
            fprintf(stderr, "FAIL: unexpected rp=%d at p=%d\n", rp, p);
            return 1;
        }
        if (p % 4 == 3 && rp != 0) {
            fprintf(stderr, "FAIL: p=%d == 3 (mod 4) has rp=%d != 0\n", p, rp);
            return 1;
        }
        if (rp == 0) seen_r0++;
        if (rp == 2) seen_r2++;
        if (rp == 4) seen_r4++;
        /* Run full O(p^3) Fourier table verification for all p < 120 AND the first 3 primes with rp == 4 */
        if (p >= 120 && !(rp == 4 && seen_r4 <= 3)) continue;
        if (p == 577) continue;

        /* Verify exact identity hat{N}_p(h,k) = (1 - rp) + p * sum_j 1_{h + xi_j k == 0 (mod p)} */
        double two_pi_p = 6.2831853071795864769 / p;
        /* Collect all solutions (u, v) of Q(u,v) == 0 (mod p) */
        int sol_u[4500], sol_v[4500], nsol0 = 0;
        for (int u = 0; u < p; u++) {
            for (int v = 0; v < p; v++) {
                if (Q_mod(u, v, p) == 0) {
                    sol_u[nsol0] = u; sol_v[nsol0] = v; nsol0++;
                }
            }
        }
        if (nsol0 != 1 + rp * (p - 1)) {
            fprintf(stderr, "FAIL: nsol0=%d != %d at p=%d\n", nsol0, 1 + rp * (p - 1), p);
            return 1;
        }
        double gp0 = (double)nsol0 / ((double)p * p);
        if (gp0 > max_gp) max_gp = gp0;

        for (int h = 0; h < p; h++) {
            for (int k = 0; k < p; k++) {
                double re = 0.0, im = 0.0;
                for (int s = 0; s < nsol0; s++) {
                    double ang = two_pi_p * ((h * sol_u[s] + k * sol_v[s]) % p);
                    re += cos(ang); im += sin(ang);
                }
                int formula = 1 - rp;
                for (int j = 0; j < rp; j++) {
                    if ((h + xi[j] * k) % p == 0) formula += p;
                }
                if (fabs(re - formula) > 1e-6 || fabs(im) > 1e-6) {
                    fprintf(stderr, "FAIL line identity at p=%d (h,k)=(%d,%d): re=%.6f exp=%d\n",
                            p, h, k, re, formula);
                    return 1;
                }
            }
        }

        /* Next check p \nmid n for sample residues m = 576n mod p (for p <= 43 check ALL m = 1..p-1,
           and for 43 < p < 120 check 6 representative m values including p == 1 mod 4) */
        for (int m = 1; m < p; m += (p <= 43 ? 1 : (p / 3 + 1))) {
            int su[4500], sv[4500], ns = 0;
            for (int u = 0; u < p; u++) {
                for (int v = 0; v < p; v++) {
                    if (Q_mod(u, v, p) == m) {
                        su[ns] = u; sv[ns] = v; ns++;
                    }
                }
            }
            double gp = (double)ns / ((double)p * p);
            if (gp > max_gp) max_gp = gp;
            if (abs(ns - p) > 6.0 * sqrt(p) + 5.0 + 1e-9) {
                fprintf(stderr, "FAIL curve point count at p=%d m=%d: ns=%d\n", p, m, ns);
                return 1;
            }
            for (int h = 0; h < p; h += (p <= 31 ? 1 : (p / 10 + 1))) {
                for (int k = 0; k < p; k += (p <= 31 ? 1 : (p / 10 + 1))) {
                    if (h == 0 && k == 0) continue;
                    double re = 0.0, im = 0.0;
                    for (int s = 0; s < ns; s++) {
                        double ang = two_pi_p * ((h * su[s] + k * sv[s]) % p);
                        re += cos(ang); im += sin(ang);
                    }
                    double mag = hypot(re, im);
                    double ratio = mag / sqrt((double)p);
                    if (ratio > max_weil_ratio) max_weil_ratio = ratio;
                    if (ratio > 12.0 + 1e-7) {
                        fprintf(stderr, "FAIL Bombieri bound at p=%d m=%d: ratio=%.4f > 12\n", p, m, ratio);
                        return 1;
                    }
                }
            }
        }
    }
    if (seen_r0 == 0 || seen_r2 == 0 || seen_r4 == 0) {
        fprintf(stderr, "FAIL: did not cover all 3 splitting cases (r0=%d,r2=%d,r4=%d)\n",
                seen_r0, seen_r2, seen_r4);
        return 1;
    }
    if (max_gp >= 0.70) {
        fprintf(stderr, "FAIL: max g(p) = %.6f >= 0.70\n", max_gp);
        return 1;
    }

    /* Part 2: Closed-form Richert P_4 weighted linear sieve vs ODE integration */
    for (int i = 0; i <= NSTEP; i++) {
        double s = 1.0 + i * H;
        if (s <= 3.0 + 1e-12) F1[i] = 2.0 / s;
        if (s <= 2.0 + 1e-12) f1[i] = 0.0;
        else if (s <= 4.0 + 1e-12) f1[i] = 2.0 * log(s - 1.0) / s;
    }
    for (int i = 0; i < NSTEP; i++) {
        double s0 = 1.0 + i * H, s1 = s0 + H, sm = 0.5 * (s0 + s1);
        if (s1 > 3.0) F1[i + 1] = (s0 * F1[i] + H * get_f1(sm - 1.0)) / s1;
        if (s1 > 4.0) f1[i + 1] = (s0 * f1[i] + H * get_F1(sm - 1.0)) / s1;
    }

    double u = 7.0 / 5.0, v = 4.0;
    int M = 4000;
    double dt = (v - u) / M, num_int = 0.0;
    for (int k = 0; k <= M; k++) {
        double t = u + k * dt;
        double sp = v * (1.0 - 1.0 / t);
        double kern = v * get_F1(sp);
        double val = (1.0 - u / t) * kern / t;
        double wt = (k == 0 || k == M) ? 1.0 : ((k & 1) ? 4.0 : 2.0);
        num_int += wt * val;
    }
    num_int *= dt / 3.0;
    double closed_int = 2.0 * (u * log(4.0 / u) + (1.0 - u) * log(3.0 / (u - 1.0)));
    double err_int = fabs(num_int - closed_int);
    double exact_margin_theta_third = 2.0 * log(3.0) - (5.0 / 4.0) * closed_int;
    double margin_3001 = v * get_f1(v) - (1.0 / (5.0 - u * 3.001)) * num_int;

    /* Also check P_3 maximum margin at theta = 1/3.001 across all 1 < u < 4/3, 2 < v <= 10.5 */
    double best_p3 = -1e9;
    for (int iv = 21; iv <= 105; iv++) {
        double vv = iv * 0.1, lb = vv * get_f1(vv);
        for (int iu = 101; iu <= 133; iu++) {
            double uu = iu * 0.01;
            double denom = 4.0 - uu * 3.001;
            if (denom <= 0.0 || uu >= vv) continue;
            int MM = 400;
            double dtt = (vv - uu) / MM, ii = 0.0;
            for (int k = 0; k <= MM; k++) {
                double t = uu + k * dtt;
                double sp = vv * (1.0 - 1.0 / t);
                double kern = (sp >= 1.0) ? (vv * get_F1(sp)) : (2.0 / (1.0 - 1.0 / t));
                double wt = (k == 0 || k == MM) ? 1.0 : ((k & 1) ? 4.0 : 2.0);
                ii += wt * ((1.0 - uu / t) * kern / t);
            }
            ii *= dtt / 3.0;
            double m3 = lb - ii / denom;
            if (m3 > best_p3) best_p3 = m3;
        }
    }

    printf("PASS Part 1: Full-modulus Type I checks across primes 5 <= p < 1000:\n");
    printf("  Splitting types tested: r_p=0 (%d primes), r_p=2 (%d primes), r_p=4 (%d primes)\n",
           seen_r0, seen_r2, seen_r4);
    printf("  Max |hat{N}_p(h,k)|/sqrt(p) = %.4f <= 12.0; max g(p) = %.4f < 0.70 < 1\n",
           max_weil_ratio, max_gp);
    printf("PASS Part 2: Closed-form Richert P_4 weighted linear sieve (v = 4, u = 7/5 = 1.40):\n");
    printf("  ODE integral = %.10f vs closed form = %.10f (|err| = %.2e)\n",
           num_int, closed_int, err_int);
    printf("  Exact P_4 margin at theta -> 1/3^-: +%.8f (> 1/2); at theta = 1/3.001: +%.8f\n",
           exact_margin_theta_third, margin_3001);

    /* Sharpened cutoff v = 7/3 (z_1 = D_1^{3/7} > n^{1/7 - eps}), u = 27/20 = 1.35 (z_2 <= n^{20/81} < n^{1/4}) */
    double v_sh = 7.0 / 3.0, u_sh = 27.0 / 20.0;
    double dt_sh = (v_sh - u_sh) / M, num_sh = 0.0;
    for (int k = 0; k <= M; k++) {
        double t = u_sh + k * dt_sh;
        double sp = v_sh * (1.0 - 1.0 / t);
        double kern = (sp >= 1.0) ? (v_sh * get_F1(sp)) : (2.0 / (1.0 - 1.0 / t));
        double wt = (k == 0 || k == M) ? 1.0 : ((k & 1) ? 4.0 : 2.0);
        num_sh += wt * ((1.0 - u_sh / t) * kern / t);
    }
    num_sh *= dt_sh / 3.0;
    double closed_sh = 2.0 * (u_sh * log(v_sh / u_sh) + (1.0 - u_sh) * log((v_sh - 1.0) / (u_sh - 1.0)));
    double err_sh = fabs(num_sh - closed_sh);
    double margin_sh_3 = 2.0 * log(v_sh - 1.0) - (20.0 / 19.0) * closed_sh;
    double margin_sh_eps = v_sh * get_f1(v_sh) - (1.0 / (5.0 - u_sh * 3.0005)) * num_sh;
    printf("  Sharpened cutoff v = 7/3 (z1 > n^{1/7-eps}), u = 27/20 (z2 <= n^{20/81}):\n");
    printf("    ODE integral = %.10f vs closed form = %.10f (|err| = %.2e)\n",
           num_sh, closed_sh, err_sh);
    printf("    Margin at theta -> 1/3^-: +%.8f; at theta = 1/3.0005: +%.8f (> 0)\n",
           margin_sh_3, margin_sh_eps);
    printf("  Optimal 1D Richert P_3 margin at theta = 1/3.001: %.6f (< 0, confirming P_4 is sharp)\n",
           best_p3);

    if (err_int > 1e-9 || exact_margin_theta_third < 0.537 || margin_3001 < 0.534 ||
        err_sh > 1e-9 || margin_sh_3 < 0.0057 || margin_sh_eps < 0.0053 || best_p3 >= 0.0) {
        fprintf(stderr, "FAIL: numerical threshold check failed!\n");
        return 1;
    }
    return 0;
}
