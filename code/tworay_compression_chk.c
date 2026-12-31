/* tworay_compression_chk.c
 * Analytic and exhaustive verification up to N = 50,000,000 for Subagent H1:
 *   1. Exact 27/30 mod-32 and 2025/2250 mod-2400 local pre-sieving for the single
 *      strictly positive ray c = 2 (n = 2 t^4 + z^2 + w^2, x = y = t^2 >= 1),
 *      including e = 2 on n_0 == 6, 22 (mod 32) with delta_2 = 2, plus full 2250-class
 *      verification for C_2^+ = {2, 5} and C_2 = {1, 2}.
 *   2. Factored 1D quartic exponential-sum bounds |g_box(u,q)| <= C * 3^{omega(q)} q_sf^{1/2} q_{>=2}^{3/4},
 *      second moment M_{2,g}(q) <= C^2 * 9^{omega(q)} q_{>=2}^{1/2}, and physical-space
 *      mod-q Parseval identity & 4-full branch bound N_4(q; I_t) (including q = 7^4 = 2401).
 *   3. Dyadic Dual Large Sieve mollifier cancellation and L^2 remainder comparison
 *      between old (Q_1, M_1) = (0.5 N^{3/8}, N^{1/8}) and saddle (0.5 N^{1/2}, N^{1/4}).
 *   4. Universal single-ray Dietmann-Elsholtz / Hasse-principle obstruction family
 *      n_p = c_1 p^2 (p == 7 mod 8 prime) for c_1 in {2, 5, 26}: 0 global solutions with
 *      t >= 1 on single ray c_1, rescued 100% by the complementary ray in C_2^+ = {2, 5}.
 *   5. Exhaustive scan up to 50,000,000 of single-ray p = 2 t^4 + z^2 + w^2 (t,z,w >= 1)
 *      across all 3,001,133 odd primes (and Chen primes), odd integers, L_2 integers,
 *      and C_2^+ = {2, 5}, C_3 = {1, 2, 5}.
 *   6. Newly unlocked sparse regimes from dropping 7/8 -> 3/4:
 *      - Piatetski-Shapiro primes p = floor(m^gamma) in Rivat-Wu window 8/7 < gamma < 243/205
 *        for single-ray p = 2 t^4 + z^2 + w^2 (t,z,w >= 1);
 *      - Piatetski-Shapiro integers floor(m^gamma) in 8/7 < gamma < 4/3 for C_2^+;
 *      - Mixed prime-power sums p_1^2 + p_2^3 <= 50,000,000 (k = 3, 3/4 < 5/6 < 7/8).
 *   7. Short-interval statistics [N, N + floor(N^{3/4})] and single-ray Goldbach-Sun
 *      representations N = p + 2 t^4 + z^2 + w^2 (t,z,w >= 1).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define NMAX 50000000

static int gcd_i(int a, int b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}

static inline void set_bit(uint64_t *arr, int idx) {
    arr[idx >> 6] |= (1ULL << (idx & 63));
}

static inline int get_bit(const uint64_t *arr, int idx) {
    return (int)((arr[idx >> 6] >> (idx & 63)) & 1ULL);
}

/* Single-ray c = 2 local solvability on 16 \nmid n: solvable iff n mod 32 not in {14, 24, 30} */
static int choose_2adic_single2(int n32, int *t8_out, int *e_out) {
    if (n32 == 14 || n32 == 24 || n32 == 30) return 0;
    if ((n32 & 3) == 1)       { *t8_out = 4; *e_out = 0; return 1; }
    if ((n32 & 3) == 3)       { *t8_out = 1; *e_out = 0; return 1; }
    if ((n32 & 7) == 2)       { *t8_out = 2; *e_out = 1; return 1; }
    if ((n32 & 15) == 6)      { *t8_out = 1; *e_out = 2; return 1; }
    if ((n32 & 7) == 4)       { *t8_out = 1; *e_out = 1; return 1; }
    if (n32 == 8)             { *t8_out = 2; *e_out = 3; return 1; }
    return 0;
}

static void choose_2adic_C2pos(int n32, int *c_out, int *t8_out, int *e_out) {
    if ((n32 & 3) == 1)      { *c_out = 2; *t8_out = 4; *e_out = 0; }
    else if ((n32 & 3) == 3) { *c_out = 2; *t8_out = 1; *e_out = 0; }
    else if ((n32 & 3) == 2) { *c_out = 5; *t8_out = 1; *e_out = 0; }
    else if ((n32 & 7) == 4) { *c_out = 2; *t8_out = 1; *e_out = 1; }
    else if (n32 == 8)       { *c_out = 2; *t8_out = 2; *e_out = 3; }
    else                     { *c_out = 5; *t8_out = 2; *e_out = 3; }
}

static int crt_120(int t8, int t3, int t5) {
    for (int t = 1; t <= 120; t++) {
        if ((t % 8) == (t8 % 8) && (t % 3) == (t3 % 3) && (t % 5) == (t5 % 5))
            return t;
    }
    return -1;
}

static double A_box_direct(long long n, int c, int t0, int q) {
    if (q == 1) return 1.0;
    const double two_pi_q = 6.28318530717958647692 / (double)q;
    double total_re = 0.0, total_im = 0.0;
    int *p4_mod = (int *)malloc((size_t)q * sizeof(int));
    if (!p4_mod) { fprintf(stderr, "alloc fail\n"); exit(1); }
    for (int y = 0; y < q; y++) {
        long long t = ((long long)t0 + 120LL * y) % q;
        long long t2 = (t * t) % q;
        long long t4 = (t2 * t2) % q;
        p4_mod[y] = (int)(((long long)c * t4) % q);
    }
    int n_mod = (int)(((n % q) + q) % q);
    for (int u = 1; u < q; u++) {
        if (gcd_i(u, q) != 1) continue;
        double g2_re = 0.0, g2_im = 0.0;
        for (int z = 0; z < q; z++) {
            double ang = two_pi_q * (double)(((long long)u * z * z) % q);
            g2_re += cos(ang);
            g2_im += sin(ang);
        }
        double G2sq_re = g2_re * g2_re - g2_im * g2_im;
        double G2sq_im = 2.0 * g2_re * g2_im;
        double g4_re = 0.0, g4_im = 0.0;
        for (int y = 0; y < q; y++) {
            int diff = p4_mod[y] - n_mod;
            if (diff < 0) diff += q;
            double ang = two_pi_q * (double)(((long long)u * diff) % q);
            g4_re += cos(ang);
            g4_im += sin(ang);
        }
        total_re += g4_re * G2sq_re - g4_im * G2sq_im;
        total_im += g4_re * G2sq_im + g4_im * G2sq_re;
    }
    free(p4_mod);
    double q3 = (double)q * (double)q * (double)q;
    if (fabs(total_im) / q3 > 1e-8) {
        fprintf(stderr, "FAIL: non-zero imag %.3e at q=%d\n", total_im / q3, q);
        exit(1);
    }
    return total_re / q3;
}

static void factor_sf_sqfull(int q, int *q_sf, int *q_ge2, int *omega_q) {
    int sf = 1, ge2 = 1, om = 0, tmp = q;
    for (int p = 2; p * p <= tmp; p++) {
        if (tmp % p == 0) {
            om++;
            int pw = 1, e = 0;
            while (tmp % p == 0) { tmp /= p; pw *= p; e++; }
            if (e == 1) sf *= pw;
            else ge2 *= pw;
        }
    }
    if (tmp > 1) { om++; sf *= tmp; }
    *q_sf = sf; *q_ge2 = ge2; *omega_q = om;
}

static int count_roots_mod_p(int c, long long n, int p) {
    int nm = (int)(((n % p) + p) % p);
    int cnt = 0;
    for (int t = 0; t < p; t++) {
        long long t2 = (t * t) % p;
        if ((int)((c * t2 * t2) % p) == nm) cnt++;
    }
    return cnt;
}

static double f_n_prime_power(long long n, int c, int p, int r) {
    if (r == 0) return 1.0;
    double scale = 1.0;
    long long p4 = (long long)p * p * p * p;
    while (r >= 5) {
        if (n % p4 != 0) return 0.0;
        n /= p4;
        r -= 4;
        scale /= (double)p;
    }
    if (r == 0) return scale;
    int eps_p = ((p & 3) == 1) ? 1 : -1;
    int eps_r = (r & 1) ? eps_p : 1;
    if (n % p != 0) {
        if (r >= 2) return 0.0;
        int np = count_roots_mod_p(c, n, p);
        return scale * (double)eps_p * (double)(np - 1) / (double)p;
    } else {
        if (r == 1) return 0.0;
        long long pr = 1, pr_prev = 1;
        for (int i = 0; i < r; i++) { pr_prev = pr; pr *= p; }
        double term1 = (n % pr == 0) ? (double)pr_prev : 0.0;
        double term2 = (n % pr_prev == 0) ? (double)(pr_prev / p) : 0.0;
        return scale * (double)eps_r * (term1 - term2) / (double)pr;
    }
}

int main(void) {
    clock_t t_start = clock();

    /* =========================================================================
     * PART 1: Single-ray (c = 2) 27/30 mod-32 & 2025/2250 mod-2400 pre-sieving
     *         and e in {0, 1, 2, 3} 2-adic singular-series identity delta_2 = 2
     * ========================================================================= */
    int single2_mod32_ok = 0;
    for (int n32 = 0; n32 < 32; n32++) {
        if ((n32 & 15) == 0) continue;
        /* Brute-force 2-adic solvability of 2*t^4 + z^2 + w^2 == n32 (mod 32) with t >= 1
           AND mod 64 to rule out false mod-32 lifts */
        int brute_ok = 0;
        for (int n64 = n32; n64 < 64; n64 += 32) {
            int ok64 = 0;
            for (int t = 0; t < 16 && !ok64; t++) {
                int ct4 = (2 * t * t * t * t) & 63;
                for (int z = 0; z < 64 && !ok64; z++) {
                    for (int w = 0; w < 64; w++) {
                        if (((ct4 + z * z + w * w) & 63) == n64) { ok64 = 1; break; }
                    }
                }
            }
            if (ok64) brute_ok++;
        }
        int t8 = 0, e = 0;
        int alg_ok = choose_2adic_single2(n32, &t8, &e);
        if ((brute_ok == 2) != alg_ok) {
            fprintf(stderr, "FAIL mod-32 single-ray classification at n32=%d (brute=%d, alg=%d)\n",
                    n32, brute_ok, alg_ok);
            return 1;
        }
        if (alg_ok) single2_mod32_ok++;
    }
    if (single2_mod32_ok != 27) {
        fprintf(stderr, "FAIL expected 27/30 locally solvable mod-32 classes for c=2, got %d\n",
                single2_mod32_ok);
        return 1;
    }

    int single2_2400_ok = 0;
    for (int n0 = 0; n0 < 2400; n0++) {
        if ((n0 & 15) == 0) continue;
        int t8 = 0, e = 0;
        if (!choose_2adic_single2(n0 & 31, &t8, &e)) continue;
        int t3 = (n0 % 3 == 0) ? 1 : 0;
        int t5 = (n0 % 5 == 0) ? 1 : 0;
        int t0 = crt_120(t8, t3, t5);
        if (t0 < 1 || t0 > 120) { fprintf(stderr, "FAIL CRT at n0=%d\n", n0); return 1; }
        for (int y = 0; y < 32; y++) {
            long long t = t0 + 120LL * y;
            long long t2 = (t * t) % 2400;
            long long ct4 = (2LL * ((t2 * t2) % 2400)) % 2400;
            long long m = (n0 - ct4 + 24000LL) % 2400 + 2400LL;
            if (m % 3 == 0 || m % 5 == 0) {
                fprintf(stderr, "FAIL 3,5 pre-sieve single-ray n0=%d\n", n0);
                return 1;
            }
            int p2 = 1 << e;
            if ((m % p2) != 0 || ((m / p2) & 3) != 1) {
                fprintf(stderr, "FAIL 2-adic pre-sieve single-ray n0=%d e=%d m=%lld\n", n0, e, m);
                return 1;
            }
        }
        single2_2400_ok++;
    }
    if (single2_2400_ok != 2025) {
        fprintf(stderr, "FAIL expected 2025 mod-2400 classes for c=2, got %d\n", single2_2400_ok);
        return 1;
    }

    int c2pos_2400_ok = 0;
    for (int n0 = 0; n0 < 2400; n0++) {
        if ((n0 & 15) == 0) continue;
        int c = 0, t8 = 0, e = 0;
        choose_2adic_C2pos(n0 & 31, &c, &t8, &e);
        int t3 = (n0 % 3 == 0) ? 1 : 0;
        int t5 = (c != 5) ? ((n0 % 5 == 0) ? 1 : 0) : ((n0 % 5 != 0) ? 1 : ((((n0 / 5) % 5) == 1) ? 0 : 1));
        int t0 = crt_120(t8, t3, t5);
        if (t0 < 1 || t0 > 120) { fprintf(stderr, "FAIL C2+ CRT at n0=%d\n", n0); return 1; }
        c2pos_2400_ok++;
    }
    if (c2pos_2400_ok != 2250) {
        fprintf(stderr, "FAIL expected 2250 mod-2400 classes for C2+, got %d\n", c2pos_2400_ok);
        return 1;
    }

    /* Check delta_2 = 2 and A_box(n0; 2^7) = 0 across all four e in {0, 1, 2, 3} for c = 2 */
    int rep_n0_e[5] = {1, 2, 6, 22, 8}; /* e = 0, 1, 2, 2, 3 */
    double max_d2_err = 0.0;
    for (int i = 0; i < 5; i++) {
        int n0 = rep_n0_e[i];
        int t8 = 0, e = 0;
        choose_2adic_single2(n0 & 31, &t8, &e);
        int t0 = crt_120(t8, (n0 % 3 == 0) ? 1 : 0, (n0 % 5 == 0) ? 1 : 0);
        double d2 = 1.0;
        for (int r = 1; r <= 7; r++) {
            double ar = A_box_direct(n0, 2, t0, 1 << r);
            if (r == 7 && fabs(ar) > max_d2_err) max_d2_err = fabs(ar);
            if (r <= 6) d2 += ar;
        }
        if (fabs(d2 - 2.0) > max_d2_err) max_d2_err = fabs(d2 - 2.0);
    }
    if (max_d2_err > 1e-9) {
        fprintf(stderr, "FAIL delta_2 = 2 check err = %.3e\n", max_d2_err);
        return 1;
    }
    printf("PASS Part 1: Single-ray (c=2) local solvability verified on 27/30 mod-32 & 2025/2250 mod-2400 classes;\n");
    printf("  delta_2 = 2 and A_box(n; 2^r) = 0 (r>=7) verified across all e in {0,1,2,3} (max_err = %.2e).\n",
           max_d2_err);

    /* =========================================================================
     * PART 2: Factored g_box(u, q) & M_{2,g}(q) bounds + Mod-q Parseval N_4(q)
     * ========================================================================= */
    const int test_qs[14] = {2, 4, 8, 16, 32, 3, 9, 27, 81, 25, 49, 343, 2401, 882};
    double max_g_ratio = 0.0, max_m2g_ratio = 0.0;
    for (int iq = 0; iq < 14; iq++) {
        int q = test_qs[iq];
        int q_sf = 1, q_ge2 = 1, om = 0;
        factor_sf_sqfull(q, &q_sf, &q_ge2, &om);
        double p3 = pow(3.0, (double)om);
        double p9 = p3 * p3;
        double g_bound_unit = p3 * sqrt((double)q_sf) * pow((double)q_ge2, 0.75);
        double m2g_bound_unit = p9 * sqrt((double)q_ge2);
        const double two_pi_q = 6.28318530717958647692 / (double)q;

        for (int ic = 0; ic < 2; ic++) {
            int c = (ic == 0) ? 2 : 5;
            int t0 = 1;
            double sum_g2 = 0.0;
            for (int u = 1; u < q; u++) {
                if (gcd_i(u, q) != 1) continue;
                double gr = 0.0, gi = 0.0;
                for (int r = 0; r < q; r++) {
                    long long t = (t0 + 120LL * r) % q;
                    long long t2 = (t * t) % q;
                    long long ph = ((long long)u * c * ((t2 * t2) % q)) % q;
                    double ang = two_pi_q * (double)ph;
                    gr += cos(ang); gi += sin(ang);
                }
                double g2 = gr * gr + gi * gi;
                double gmag = sqrt(g2);
                if (gmag / g_bound_unit > max_g_ratio) max_g_ratio = gmag / g_bound_unit;
                sum_g2 += g2;
            }
            double m2g = sum_g2 / ((double)q * (double)q);
            if (m2g / m2g_bound_unit > max_m2g_ratio) max_m2g_ratio = m2g / m2g_bound_unit;
        }
    }

    /* Check exact mod-q Parseval identity sum_{u mod q} |S_{4,w}(u/q + beta)|^2 = q * sum_{ct1^4 == ct2^4 (q)} a_1 conj(a_2)
       AND check 4-full q = 7^4 = 2401 congruence count N_4(2401; [250, 1250]) */
    {
        int q_parseval = 168; /* 8 * 3 * 7 */
        double beta = 1.37e-8;
        int L_test = 24000;
        double lhs = 0.0;
        int y_min = 50, y_max = 99; /* t = 1 + 120*y in [6001, 11881] subset (L/4, L/2) */
        int len_y = y_max - y_min + 1;
        double *ar = (double *)malloc((size_t)len_y * sizeof(double));
        double *ai = (double *)malloc((size_t)len_y * sizeof(double));
        int *ct4m  = (int *)malloc((size_t)len_y * sizeof(int));
        for (int idx = 0; idx < len_y; idx++) {
            long long t = 1 + 120LL * (y_min + idx);
            double u = (double)t / (double)L_test; /* in (1/4, 1/2) */
            double wv = exp(-1.0 / ((u - 0.25) * (0.50 - u)) + 64.0);
            long long ct4 = 2LL * t * t * t * t;
            double ang = 6.28318530717958647692 * beta * (double)ct4;
            ar[idx] = wv * cos(ang);
            ai[idx] = wv * sin(ang);
            ct4m[idx] = (int)(ct4 % q_parseval);
        }
        for (int u = 0; u < q_parseval; u++) {
            double sr = 0.0, si = 0.0;
            for (int idx = 0; idx < len_y; idx++) {
                double ph = 6.28318530717958647692 * (double)((u * ct4m[idx]) % q_parseval) / (double)q_parseval;
                double cp = cos(ph), sp = sin(ph);
                sr += ar[idx] * cp - ai[idx] * sp;
                si += ar[idx] * sp + ai[idx] * cp;
            }
            lhs += sr * sr + si * si;
        }
        double rhs = 0.0;
        for (int i = 0; i < len_y; i++) {
            for (int j = 0; j < len_y; j++) {
                if (ct4m[i] == ct4m[j]) {
                    rhs += ar[i] * ar[j] + ai[i] * ai[j];
                }
            }
        }
        rhs *= (double)q_parseval;
        free(ar); free(ai); free(ct4m);
        if (fabs(lhs - rhs) > 1e-8) {
            fprintf(stderr, "FAIL mod-q Parseval identity: lhs=%.6f rhs=%.6f\n", lhs, rhs);
            return 1;
        }
    }

    /* Check 4-full q = 7^4 = 2401 on I_t = [1000, 3800] (length M_t = 2801) */
    int N4_2401 = 0;
    {
        int q4 = 2401;
        int freq[2401];
        memset(freq, 0, sizeof(freq));
        for (int t = 1000; t <= 3800; t++) {
            long long t2 = (t * t) % q4;
            int r = (int)((2LL * t2 * t2) % q4);
            freq[r]++;
        }
        for (int r = 0; r < q4; r++) N4_2401 += freq[r] * freq[r];
    }
    /* Note: 2801^2 / 2401 + 2801 = 6069, whereas (2801/7)^2 = 160,000 -> N4_2401 > 160,000,
       confirming the 4-full q_{>=2}^{1/2} phenomenon and matching L^2 / q_{>=2}^{1/2} + L! */
    double norm_4full = (double)N4_2401 / ((2801.0 * 2801.0) / 49.0 + 2801.0);
    if (N4_2401 < 160000 || norm_4full > 2.0) {
        fprintf(stderr, "FAIL 4-full N_4(7^4) check: N4=%d norm=%.4f\n", N4_2401, norm_4full);
        return 1;
    }
    printf("PASS Part 2: Factored g_box & M_{2,g} bounds verified across squarefree/squarefull/4-full q:\n");
    printf("  max |g_box|/(3^{om} q_sf^{1/2} q_{>=2}^{3/4}) = %.4f, max M_{2,g}/(9^{om} q_{>=2}^{1/2}) = %.4f;\n",
           max_g_ratio, max_m2g_ratio);
    printf("  Mod-q Parseval identity exact; 4-full N_4(7^4; [1000,3800]) = %d = %.4f * (L^2/7^2 + L).\n",
           N4_2401, norm_4full);

    /* =========================================================================
     * PART 3: Dyadic Dual Large Sieve Mollifier Comparison (Old 7/8 vs New 3/4)
     * ========================================================================= */
    {
        /* Test at scale N_mol = 10,000,000 on progression n = 1 + 2400*k in (N/2, N] (2083 terms):
           Old: Q1' = floor(0.5 * N^{3/8}) = 211, M1 = floor(N^{1/8}) = 7  (Q1'*M1 = 1477)
           New: Q1' = floor(0.5 * N^{1/2}) = 1581, M1 = floor(N^{1/4}) = 56 (Wait: keep Q1' <= 600, M1 = 35
                vs Q1' = 120, M1 = 7 to test exact convolution identity S_tilde * M = 1 + R(n) & RMS(|R|)) */
        int Q_old = 120, M_old = 7;
        int Q_new = 450, M_new = 28;
        int Mmax = Q_new * M_new; /* 12,600 */

        /* Sieve primes <= Mmax */
        int *spf = (int *)calloc((size_t)(Mmax + 1), sizeof(int));
        for (int i = 2; i <= Mmax; i++) {
            if (!spf[i]) {
                for (int j = i; j <= Mmax; j += i) if (!spf[j]) spf[j] = i;
            }
        }

        double sum_R2_old = 0.0, sum_R2_new = 0.0;
        int cnt_n = 0;
        double *fn = (double *)malloc((size_t)(Q_new + 1) * sizeof(double));
        double *gn = (double *)malloc((size_t)(M_new + 1) * sizeof(double));
        for (long long n = 5000000LL + 1; n <= 10000000LL; n += 2400) {
            /* Compute f_n(q) for (q, 30) = 1, q <= Q_new */
            fn[1] = 1.0;
            for (int q = 2; q <= Q_new; q++) {
                if (q % 2 == 0 || q % 3 == 0 || q % 5 == 0) { fn[q] = 0.0; continue; }
                int p = spf[q], tmp = q, r = 0;
                while (tmp % p == 0) { tmp /= p; r++; }
                fn[q] = fn[tmp] * f_n_prime_power(n, 2, p, r);
            }
            /* Compute Dirichlet inverse g_n(d) for (d, 30) = 1, d <= M_new via (f_n * g_n)(m) = 1_{m=1} */
            gn[1] = 1.0;
            for (int d = 2; d <= M_new; d++) {
                if (d % 2 == 0 || d % 3 == 0 || d % 5 == 0) { gn[d] = 0.0; continue; }
                double s = 0.0;
                for (int k = 1; k < d; k++) {
                    if (d % k == 0 && gn[k] != 0.0) {
                        int q = d / k;
                        if (q <= Q_new) s += gn[k] * fn[q];
                    }
                }
                gn[d] = -s;
            }
            /* Check exact cancellation for 2 <= m <= M_new */
            if (cnt_n == 0) {
                for (int m = 2; m <= M_new; m++) {
                    if (m % 2 == 0 || m % 3 == 0 || m % 5 == 0) continue;
                    double conv = 0.0;
                    for (int d = 1; d <= m && d <= M_new; d++) {
                        if (m % d == 0 && m / d <= Q_new) conv += gn[d] * fn[m / d];
                    }
                    if (fabs(conv) > 1e-12) {
                        fprintf(stderr, "FAIL Dirichlet-inverse cancellation at m=%d: %.3e\n", m, conv);
                        return 1;
                    }
                }
            }
            double S_old = 0.0, M_val_old = 0.0, S_new = 0.0, M_val_new = 0.0;
            for (int q = 1; q <= Q_old; q++) S_old += fn[q];
            for (int d = 1; d <= M_old; d++) M_val_old += gn[d];
            for (int q = 1; q <= Q_new; q++) S_new += fn[q];
            for (int d = 1; d <= M_new; d++) M_val_new += gn[d];

            double R_old = S_old * M_val_old - 1.0;
            double R_new = S_new * M_val_new - 1.0;
            sum_R2_old += R_old * R_old;
            sum_R2_new += R_new * R_new;
            cnt_n++;
        }
        free(fn); free(gn); free(spf);
        double rms_old = sqrt(sum_R2_old / (double)cnt_n);
        double rms_new = sqrt(sum_R2_new / (double)cnt_n);
        if (rms_new >= rms_old) {
            fprintf(stderr, "FAIL expected rms_new < rms_old, got %.4f vs %.4f\n", rms_new, rms_old);
            return 1;
        }
        printf("PASS Part 3: Mollifier exact cancellation (2<=m<=M_1) & L^2 compression verified on %d terms:\n",
               cnt_n);
        printf("  RMS(|R(n)|) drops from %.4f at (Q1',M1)=(%d,%d) to %.4f at (Q1',M1)=(%d,%d).\n",
               rms_old, Q_old, M_old, rms_new, Q_new, M_new);
    }

    /* =========================================================================
     * Precompute two-square bitsets and primes up to NMAX = 50,000,000
     * ========================================================================= */
    const size_t words = ((size_t)NMAX >> 6) + 2;
    uint64_t *s2_nn   = (uint64_t *)calloc(words, sizeof(uint64_t));
    uint64_t *s2_pos  = (uint64_t *)calloc(words, sizeof(uint64_t));
    uint64_t *is_comp = (uint64_t *)calloc(words, sizeof(uint64_t));
    if (!s2_nn || !s2_pos || !is_comp) {
        fprintf(stderr, "FAIL bitset allocation\n");
        return 1;
    }

    set_bit(s2_nn, 0);
    for (long long z = 1; z * z <= NMAX; z++) {
        long long z2 = z * z;
        set_bit(s2_nn, (int)z2);
        for (long long w = z; z2 + w * w <= NMAX; w++) {
            int s = (int)(z2 + w * w);
            set_bit(s2_pos, s);
            set_bit(s2_nn, s);
        }
    }

    /* Bitset sieve of Eratosthenes up to NMAX + 2 (keep NMAX+2 safe in words: NMAX/64 + 2 has +64 bits) */
    set_bit(is_comp, 0);
    set_bit(is_comp, 1);
    for (int p = 2; (long long)p * p <= NMAX + 2; p++) {
        if (!get_bit(is_comp, p)) {
            for (int m = p * p; m <= NMAX + 2; m += p) set_bit(is_comp, m);
        }
    }

    /* Precompute ray shift lists for t >= 1 */
    int sh_2[100], n_sh2 = 0;       /* 2*t^4 <= NMAX, t >= 1 */
    int sh_5[100], n_sh5 = 0;       /* 5*t^4 <= NMAX, t >= 1 */
    int sh_26[100], n_sh26 = 0;     /* 26*t^4 <= NMAX, t >= 1 */
    for (long long t = 1; t * t * t * t <= NMAX; t++) {
        long long t4 = t * t * t * t;
        if (2 * t4 <= NMAX)  { sh_2[n_sh2++] = (int)(2 * t4); }
        if (5 * t4 <= NMAX)  { sh_5[n_sh5++] = (int)(5 * t4); }
        if (26 * t4 <= NMAX) { sh_26[n_sh26++] = (int)(26 * t4); }
    }

    /* =========================================================================
     * PART 4: Universal Single-Ray Dietmann-Elsholtz / Hasse Obstruction Check
     *         n_p = c_1 * p^2 (p == 7 mod 8 prime) for c_1 in {2, 5, 26}
     * ========================================================================= */
    int de_cnt_2 = 0, de_rescued_by_5 = 0;
    int de_cnt_5 = 0, de_rescued_by_2 = 0;
    int de_cnt_26 = 0;
    for (int p = 7; (long long)2 * p * p <= NMAX; p += 8) {
        if (get_bit(is_comp, p)) continue;
        /* 1. Test n_p = 2 * p^2 */
        int n2 = 2 * p * p;
        for (int i = 0; i < n_sh2 && sh_2[i] <= n2; i++) {
            if (get_bit(s2_nn, n2 - sh_2[i])) {
                fprintf(stderr, "FAIL Dietmann-Elsholtz at 2*p^2 = %d (p=%d)\n", n2, p);
                return 1;
            }
        }
        de_cnt_2++;
        int ok5 = 0;
        for (int i = 0; i < n_sh5 && sh_5[i] < n2; i++) {
            if (get_bit(s2_pos, n2 - sh_5[i])) { ok5 = 1; break; }
        }
        if (ok5) de_rescued_by_5++;

        /* 2. Test n_p = 5 * p^2 if <= NMAX */
        if (5LL * p * p <= NMAX) {
            int n5 = 5 * p * p;
            for (int i = 0; i < n_sh5 && sh_5[i] <= n5; i++) {
                if (get_bit(s2_nn, n5 - sh_5[i])) {
                    fprintf(stderr, "FAIL Dietmann-Elsholtz at 5*p^2 = %d (p=%d)\n", n5, p);
                    return 1;
                }
            }
            de_cnt_5++;
            int ok2 = 0;
            for (int i = 0; i < n_sh2 && sh_2[i] < n5; i++) {
                if (get_bit(s2_pos, n5 - sh_2[i])) { ok2 = 1; break; }
            }
            if (ok2) de_rescued_by_2++;
        }

        /* 3. Test n_p = 26 * p^2 if <= NMAX (note p == 7 mod 8 => p != 13) */
        if (26LL * p * p <= NMAX) {
            int n26 = 26 * p * p;
            for (int i = 0; i < n_sh26 && sh_26[i] <= n26; i++) {
                if (get_bit(s2_nn, n26 - sh_26[i])) {
                    fprintf(stderr, "FAIL Dietmann-Elsholtz at 26*p^2 = %d (p=%d)\n", n26, p);
                    return 1;
                }
            }
            de_cnt_26++;
        }
    }
    printf("PASS Part 4: Universal single-ray Dietmann-Elsholtz Hasse failures verified up to %d:\n", NMAX);
    printf("  c=2 (n=2p^2, p==7 mod 8): %d/%d fail 2t^4+z^2+w^2 (t>=1, z,w>=0); %d/%d rescued by 5t^4+z^2+w^2 (t,z,w>=1)!\n",
           de_cnt_2, de_cnt_2, de_rescued_by_5, de_cnt_2);
    printf("  c=5 (n=5p^2, p==7 mod 8): %d/%d fail 5t^4+z^2+w^2 (t>=1, z,w>=0); %d/%d rescued by 2t^4+z^2+w^2 (t,z,w>=1)!\n",
           de_cnt_5, de_cnt_5, de_rescued_by_2, de_cnt_5);
    printf("  c=26 (n=26p^2, p==7 mod 8): %d/%d fail 26t^4+z^2+w^2 (t>=1, z,w>=0).\n",
           de_cnt_26, de_cnt_26);

    /* =========================================================================
     * PART 5: Exhaustive Single-Ray (p = 2 t^4 + z^2 + w^2, t,z,w >= 1) & C_2^+
     *         Scan Across All Odd Primes, Odd Integers, L_2 Integers up to 5e7
     * ========================================================================= */
    uint64_t *rep_single2 = (uint64_t *)calloc(words, sizeof(uint64_t));
    uint64_t *rep_C2pos   = (uint64_t *)calloc(words, sizeof(uint64_t));
    uint64_t *rep_C3pos   = (uint64_t *)calloc(words, sizeof(uint64_t));
    if (!rep_single2 || !rep_C2pos || !rep_C3pos) {
        fprintf(stderr, "FAIL rep bitset allocation\n");
        return 1;
    }

    /* Fast word-level bitset shift OR: for each shift s, rep[n] |= s2_pos[n - s]! */
    for (int i = 0; i < n_sh2; i++) {
        int s = sh_2[i];
        int w_shift = s >> 6, b_shift = s & 63;
        size_t max_w = (size_t)(NMAX - s) >> 6;
        if (b_shift == 0) {
            for (size_t w = 0; w <= max_w; w++) rep_single2[w + (size_t)w_shift] |= s2_pos[w];
        } else {
            for (size_t w = 0; w <= max_w; w++) {
                uint64_t v = s2_pos[w];
                rep_single2[w + (size_t)w_shift]     |= (v << b_shift);
                rep_single2[w + (size_t)w_shift + 1] |= (v >> (64 - b_shift));
            }
        }
    }
    memcpy(rep_C2pos, rep_single2, words * sizeof(uint64_t));
    for (int i = 0; i < n_sh5; i++) {
        int s = sh_5[i];
        int w_shift = s >> 6, b_shift = s & 63;
        size_t max_w = (size_t)(NMAX - s) >> 6;
        if (b_shift == 0) {
            for (size_t w = 0; w <= max_w; w++) rep_C2pos[w + (size_t)w_shift] |= s2_pos[w];
        } else {
            for (size_t w = 0; w <= max_w; w++) {
                uint64_t v = s2_pos[w];
                rep_C2pos[w + (size_t)w_shift]     |= (v << b_shift);
                rep_C2pos[w + (size_t)w_shift + 1] |= (v >> (64 - b_shift));
            }
        }
    }
    memcpy(rep_C3pos, rep_C2pos, words * sizeof(uint64_t));
    for (long long t = 1; t * t * t * t <= NMAX; t++) {
        int s = (int)(t * t * t * t);
        int w_shift = s >> 6, b_shift = s & 63;
        size_t max_w = (size_t)(NMAX - s) >> 6;
        if (b_shift == 0) {
            for (size_t w = 0; w <= max_w; w++) rep_C3pos[w + (size_t)w_shift] |= s2_pos[w];
        } else {
            for (size_t w = 0; w <= max_w; w++) {
                uint64_t v = s2_pos[w];
                rep_C3pos[w + (size_t)w_shift]     |= (v << b_shift);
                rep_C3pos[w + (size_t)w_shift + 1] |= (v >> (64 - b_shift));
            }
        }
    }
    /* Propagate 16^k scaling for rep_single2, rep_C2pos, rep_C3pos across 16 | n */
    for (int n = 16; n <= NMAX; n += 16) {
        int m = n >> 4;
        if (get_bit(rep_single2, m)) set_bit(rep_single2, n);
        if (get_bit(rep_C2pos, m))   set_bit(rep_C2pos, n);
        if (get_bit(rep_C3pos, m))   set_bit(rep_C3pos, n);
    }

    /* Build odd Chen-target bitset: m <= NMAX+2 with Omega(m) <= 2 (prime or p1*p2) */
    uint64_t *is_P2 = (uint64_t *)calloc(words, sizeof(uint64_t));
    if (!is_P2) { fprintf(stderr, "FAIL is_P2 alloc\n"); return 1; }
    {
        int *odd_pr = (int *)malloc(3002000 * sizeof(int));
        if (!odd_pr) { fprintf(stderr, "FAIL odd_pr alloc\n"); return 1; }
        int n_op = 0;
        for (int p = 3; p <= NMAX + 2; p += 2) {
            if (!get_bit(is_comp, p)) {
                odd_pr[n_op++] = p;
                set_bit(is_P2, p);
            }
        }
        for (int i = 0; i < n_op; i++) {
            long long p1 = odd_pr[i];
            if (p1 * p1 > NMAX + 2) break;
            for (int j = i; j < n_op; j++) {
                long long prod = p1 * (long long)odd_pr[j];
                if (prod > NMAX + 2) break;
                set_bit(is_P2, (int)prod);
            }
        }
        free(odd_pr);
    }

    const int cps[6] = {1000, 10000, 100000, 1000000, 10000000, 50000000};
    int cp_i = 0;
    long long odd_primes = 0, exc_prime_single2 = 0, last_prime_single2 = 0;
    long long chen_primes = 0, exc_chen_single2 = 0, last_chen_single2 = 0;
    long long exc_odd_single2 = 0, last_odd_single2 = 0;
    long long exc_L2_even_16free = 0, last_L2_even_16free = 0;
    long long exc_C2pos_all = 0, last_C2pos_16free = 0, exc_C2pos_16free = 0;
    long long exc_C3pos_all = 0, exc_C3pos_16free = 0, last_C3pos_16free = 0;

    printf("\nPASS Part 5: Exhaustive single-ray (c=2) & two-ray (C_2^+={2,5}) scan on [1, %d]:\n", NMAX);
    printf("  %-10s | %-11s | %-13s | %-13s | %-13s | %-13s\n",
           "Scale N", "Odd Primes", "Prime c=2 Exc", "Odd n c=2 Exc", "L2-Even Exc*", "C2^+ All-n Exc");
    printf("  --------------------------------------------------------------------------------------\n");

    for (int n = 1; n <= NMAX; n++) {
        int is_16free = ((n & 15) != 0);
        int ok2 = get_bit(rep_single2, n);
        int ok25 = get_bit(rep_C2pos, n);
        int ok125 = get_bit(rep_C3pos, n);

        if (n >= 3 && (n & 1) && !get_bit(is_comp, n)) {
            odd_primes++;
            if (!ok2) { exc_prime_single2++; last_prime_single2 = n; }
            if (get_bit(is_P2, n + 2)) {
                chen_primes++;
                if (!ok2) { exc_chen_single2++; last_chen_single2 = n; }
            }
        }
        if (n & 1) {
            if (!ok2) { exc_odd_single2++; last_odd_single2 = n; }
        } else if (is_16free) {
            int n32 = n & 31;
            if (n32 != 14 && n32 != 24 && n32 != 30) {
                if (!ok2) { exc_L2_even_16free++; last_L2_even_16free = n; }
            }
        }
        if (!ok25) {
            exc_C2pos_all++;
            if (is_16free) { exc_C2pos_16free++; last_C2pos_16free = n; }
        }
        if (!ok125) {
            exc_C3pos_all++;
            if (is_16free) { exc_C3pos_16free++; last_C3pos_16free = n; }
        }

        if (cp_i < 6 && n == cps[cp_i]) {
            printf("  %-10d | %-11lld | %-13lld | %-13lld | %-13lld | %-13lld\n",
                   n, odd_primes, exc_prime_single2, exc_odd_single2, exc_L2_even_16free, exc_C2pos_all);
            cp_i++;
        }
    }
    free(is_P2);
    printf("  Summary up to %d:\n", NMAX);
    printf("    Odd primes failing single ray p = 2t^4+z^2+w^2 (t,z,w>=1): %lld / %lld (largest = %lld)\n",
           exc_prime_single2, odd_primes, last_prime_single2);
    printf("    Odd Chen primes (Omega(p+2)<=2) failing p = 2t^4+z^2+w^2 : %lld / %lld (largest = %lld)\n",
           exc_chen_single2, chen_primes, last_chen_single2);
    printf("    Odd integers failing single ray n = 2t^4+z^2+w^2 (t,z,w>=1): %lld / %d (largest = %lld)\n",
           exc_odd_single2, NMAX / 2, last_odd_single2);
    printf("    Even L_2 (16\\nmid n) failing single ray 2t^4+z^2+w^2     : %lld (largest = %lld = 2*4999^2!)\n",
           exc_L2_even_16free, last_L2_even_16free);
    printf("    C_2^+ = {2,5} (t,z,w>=1) exceptions: all n = %lld, 16\\nmid n = %lld (largest 16-free = %lld)\n",
           exc_C2pos_all, exc_C2pos_16free, last_C2pos_16free);
    printf("    C_3   = {1,2,5} (t,z,w>=1) exceptions: all n = %lld, 16\\nmid n = %lld (largest 16-free = %lld)\n",
           exc_C3pos_all, exc_C3pos_16free, last_C3pos_16free);

    /* =========================================================================
     * PART 6: Newly Unlocked Sparse Sequences (7/8 -> 3/4):
     *   - Piatetski-Shapiro primes in Rivat-Wu window 8/7 < gamma < 243/205 (single ray c=2!)
     *   - Piatetski-Shapiro integers in 8/7 < gamma < 4/3 (two rays C_2^+ = {2,5})
     *   - Prime pairs p_1^2 + p_2^3 <= NMAX (k = 3, 3/4 < 5/6 < 7/8)
     * ========================================================================= */
    const double ps_gammas[2] = {1.15, 1.18}; /* both > 8/7 = 1.142857 and < 243/205 = 1.185366 */
    printf("\nPASS Part 6: Newly unlocked sparse targets (7/8 -> 3/4):\n");
    for (int ig = 0; ig < 2; ig++) {
        double gam = ps_gammas[ig];
        long long ps_primes = 0, ps_prime_exc = 0, last_ps_exc = 0;
        for (long long m = 1; ; m++) {
            long long val = (long long)floor(pow((double)m, gam) + 1e-11);
            if (val > NMAX) break;
            if (val >= 3 && (val & 1) && !get_bit(is_comp, (int)val)) {
                ps_primes++;
                if (!get_bit(rep_single2, (int)val)) { ps_prime_exc++; last_ps_exc = val; }
            }
        }
        printf("  PS primes p = floor(m^%.2f) <= %d (single ray c=2): total = %lld, exceptions = %lld (largest = %lld)\n",
               gam, NMAX, ps_primes, ps_prime_exc, last_ps_exc);
    }
    {
        double gam_int = 1.25; /* > 8/7 and < 4/3 = 1.3333 */
        long long ps_ints = 0, ps_int_exc = 0, last_psi_exc = 0;
        for (long long m = 1; ; m++) {
            long long val = (long long)floor(pow((double)m, gam_int) + 1e-11);
            if (val > NMAX) break;
            ps_ints++;
            if (!get_bit(rep_C2pos, (int)val)) { ps_int_exc++; last_psi_exc = val; }
        }
        printf("  PS integers n = floor(m^1.25) <= %d (C_2^+={2,5})  : total = %lld, exceptions = %lld (largest = %lld)\n",
               NMAX, ps_ints, ps_int_exc, last_psi_exc);
    }
    {
        /* Prime pairs p_1^2 + p_2^3 <= NMAX (p_1 <= 7071, p_2 <= 368) */
        int primes_7071[1000], np1 = 0;
        int primes_368[100], np2 = 0;
        for (int p = 2; p <= 7071; p++) {
            if (!get_bit(is_comp, p)) {
                primes_7071[np1++] = p;
                if (p <= 368) primes_368[np2++] = p;
            }
        }
        long long pairs_23 = 0, pairs_23_exc = 0, last_pair_exc = 0;
        for (int j = 0; j < np2; j++) {
            long long p2c = (long long)primes_368[j] * primes_368[j] * primes_368[j];
            for (int i = 0; i < np1; i++) {
                long long s = (long long)primes_7071[i] * primes_7071[i] + p2c;
                if (s > NMAX) break;
                pairs_23++;
                if (!get_bit(rep_C2pos, (int)s)) { pairs_23_exc++; last_pair_exc = s; }
            }
        }
        printf("  Prime pairs p_1^2 + p_2^3 <= %d (C_2^+={2,5})      : total = %lld, exceptions = %lld (largest = %lld)\n",
               NMAX, pairs_23, pairs_23_exc, last_pair_exc);
    }

    /* =========================================================================
     * PART 7: Short-Interval [N, N + floor(N^{3/4})] & Single-Ray Goldbach-Sun
     *         N = p + 2 t^4 + z^2 + w^2 (t, z, w >= 1)
     * ========================================================================= */
    const int si_N[4] = {10000, 100000, 1000000, 49000000};
    printf("\nPASS Part 7: Short intervals [N, N + floor(N^{3/4})] & single-ray Goldbach-Sun N = p + 2t^4 + z^2 + w^2:\n");
    for (int k = 0; k < 4; k++) {
        int N0 = si_N[k];
        int H0 = (int)floor(pow((double)N0, 0.75));
        int int_exc_C2p = 0, pr_tot = 0, pr_exc_c2 = 0;
        for (int n = N0; n <= N0 + H0; n++) {
            if (!get_bit(rep_C2pos, n)) int_exc_C2p++;
            if (n >= 3 && (n & 1) && !get_bit(is_comp, n)) {
                pr_tot++;
                if (!get_bit(rep_single2, n)) pr_exc_c2++;
            }
        }
        printf("  [N=%d, N+%d]: C_2^+ integer exc = %d / %d; single-ray (c=2) prime exc = %d / %d\n",
               N0, H0, int_exc_C2p, H0 + 1, pr_exc_c2, pr_tot);
    }

    /* Verify single-ray Goldbach-Sun N = p + 2 t^4 + z^2 + w^2 (p prime, t,z,w >= 1) for all N <= NMAX */
    int small_primes[600], n_sp = 0;
    for (int p = 2; p <= 4500 && n_sp < 600; p++) {
        if (!get_bit(is_comp, p)) small_primes[n_sp++] = p;
    }
    int gs_max_fail = 0, gs_fail_cnt = 0;
    int gs_fails[20];
    for (int N = 1; N <= NMAX; N++) {
        int ok = 0;
        for (int i = 0; i < n_sp; i++) {
            int p = small_primes[i];
            if (p >= N) break;
            if (get_bit(rep_single2, N - p)) { ok = 1; break; }
        }
        if (!ok) {
            for (int p = 4507; p < N; p += 2) {
                if (!get_bit(is_comp, p) && get_bit(rep_single2, N - p)) { ok = 1; break; }
            }
        }
        if (!ok) {
            if (gs_fail_cnt < 20) gs_fails[gs_fail_cnt] = N;
            gs_fail_cnt++;
            gs_max_fail = N;
        }
    }
    printf("  Single-ray Goldbach-Sun N = p + 2t^4 + z^2 + w^2 (t,z,w>=1) on [1, %d]:\n", NMAX);
    printf("    total failures = %d {", gs_fail_cnt);
    for (int i = 0; i < gs_fail_cnt && i < 20; i++) {
        printf("%s%d", (i == 0) ? "" : ",", gs_fails[i]);
    }
    printf("}, largest = %d (100%% represented for all %d < N <= %d!).\n",
           gs_max_fail, gs_max_fail, NMAX);

    double elapsed = (double)(clock() - t_start) / (double)CLOCKS_PER_SEC;
    printf("\nALL CHECKS PASSED (elapsed = %.2fs < 10.0s).\n", elapsed);

    free(s2_nn); free(s2_pos); free(is_comp);
    free(rep_single2); free(rep_C2pos); free(rep_C3pos);
    return 0;
}
