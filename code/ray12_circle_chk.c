/* ray12_circle_chk.c:
 * Exhaustive & analytic verification for Mission 3A:
 *   1. Minimal 2-ray local solvability (C_2 = {1, 2} and strictly positive C_2^+ = {2, 5})
 *      and admissibility of C_2, C_2^+, C_3 = {1, 2, 5}, and C_12.
 *   2. Exact mod-2400 pre-sieving table verification across all 2250 residue classes
 *      n_0 mod 2400 with 16 \nmid n_0 for both C_2^+ = {2, 5} and C_2 = {1, 2}.
 *   3. Circle-method & Selberg-mollifier analytic lemmas:
 *      - 2-adic, 3-adic, 5-adic local factors delta_2 = 2, delta_3 = 4/3, delta_5 in {4/5, 8/5};
 *      - Exact prime-power formula A_box(n; p^r) = eps_p^r p^{-r} (N_{p^r}(n) - N_{p^{r-1}}(n))
 *        for p >= 7 and geometric Dirichlet-inverse bound sum_{r>=2} |A_box(n; p^r)| <= 3/p;
 *      - Shifted 1D quartic exponential-sum bound |g_hat(u, h; q)| <= C * 3^{omega(q)} q^{1/2} gcd(|h|, q).
 *   4. Exhaustive scan on [1, 50,000,000] (16 \nmid n) for C_2 = {1, 2}, C_2^+ = {2, 5},
 *      C_3 = {1, 2, 5}, C_10^+ (strictly positive 10-ray subset of C_12), and C_12,
 *      reporting exact exception counts across scales and largest exceptions.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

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

/* Choose (c, t0_mod8, e) for C_2^+ = {2, 5} given n mod 32 (16 \nmid n) */
static void choose_2adic_C2pos(int n32, int *c_out, int *t8_out, int *e_out) {
    if ((n32 & 3) == 1)      { *c_out = 2; *t8_out = 4; *e_out = 0; }
    else if ((n32 & 3) == 3) { *c_out = 2; *t8_out = 1; *e_out = 0; }
    else if ((n32 & 3) == 2) { *c_out = 5; *t8_out = 1; *e_out = 0; }
    else if ((n32 & 7) == 4) { *c_out = 2; *t8_out = 1; *e_out = 1; }
    else if (n32 == 8)       { *c_out = 2; *t8_out = 2; *e_out = 3; }
    else                     { *c_out = 5; *t8_out = 2; *e_out = 3; } /* n32 == 24 */
}

/* Choose (c, t0_mod8, e) for C_2 = {1, 2} given n mod 32 (16 \nmid n) */
static void choose_2adic_C2(int n32, int *c_out, int *t8_out, int *e_out) {
    if ((n32 & 3) == 1)      { *c_out = 2; *t8_out = 4; *e_out = 0; }
    else if ((n32 & 3) == 3) { *c_out = 2; *t8_out = 1; *e_out = 0; }
    else if ((n32 & 3) == 2) { *c_out = 1; *t8_out = 1; *e_out = 0; }
    else if ((n32 & 7) == 4) { *c_out = 2; *t8_out = 1; *e_out = 1; }
    else if (n32 == 8)       { *c_out = 2; *t8_out = 2; *e_out = 3; }
    else                     { *c_out = 1; *t8_out = 2; *e_out = 3; } /* n32 == 24 */
}

/* Build full t0 in [1, 120] via CRT from (t8 mod 8, t3 mod 3, t5 mod 5) */
static int crt_120(int t8, int t3, int t5) {
    for (int t = 1; t <= 120; t++) {
        if ((t % 8) == (t8 % 8) && (t % 3) == (t3 % 3) && (t % 5) == (t5 % 5))
            return t;
    }
    return -1;
}

/* Direct exponential sum evaluation of A_box(n; q) for fixed (c, t0) */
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
    if (fabs(total_im) / q3 > 1e-9) {
        fprintf(stderr, "FAIL: non-zero imaginary part %.3e at q=%d\n", total_im / q3, q);
        exit(1);
    }
    return total_re / q3;
}

static int count_quartic_roots(int c, long long n, int q) {
    if (q == 1) return 1;
    int n_mod = (int)(((n % q) + q) % q);
    int cnt = 0;
    for (long long t = 0; t < q; t++) {
        long long t2 = (t * t) % q;
        long long ct4 = ((long long)c * ((t2 * t2) % q)) % q;
        if ((int)ct4 == n_mod) cnt++;
    }
    return cnt;
}

int main(void) {
    /* =========================================================================
     * PART 1: Verify admissibility of C_12, C_2, C_2^+, and mod-2400 pre-sieving
     * ========================================================================= */
    const int C12[12] = {1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626};
    const int AB12[12][2] = {
        {1, 1}, {1, 5}, {1, 7}, {1, 11}, {0, 12}, {1, 13},
        {3, 9}, {1, 17}, {1, 19}, {4, 8}, {4, 16}, {5, 7}
    };
    int pos_rays_cnt = 0;
    for (int i = 0; i < 12; i++) {
        long long a = AB12[i][0], b = AB12[i][1];
        long long diff = b * b - a * a;
        if (a > b || diff % 24 != 0) {
            fprintf(stderr, "FAIL: (%lld, %lld) not admissible\n", a, b);
            return 1;
        }
        long long y = diff / 24;
        long long s = a * a * a * a + y * y;
        if (s != C12[i]) {
            fprintf(stderr, "FAIL: s(%lld, %lld) = %lld != %d\n", a, b, s, C12[i]);
            return 1;
        }
        if (a >= 1 && b > a) pos_rays_cnt++;
    }
    if (pos_rays_cnt != 10) {
        fprintf(stderr, "FAIL: expected 10 strictly positive rays in C12, got %d\n", pos_rays_cnt);
        return 1;
    }

    /* Exhaustively verify mod-2400 pre-sieving for BOTH C_2^+ = {2, 5} and C_2 = {1, 2} */
    int checked_classes = 0;
    for (int mode = 0; mode < 2; mode++) {
        for (int n0 = 0; n0 < 2400; n0++) {
            if (n0 % 16 == 0) continue;
            int c = 0, t8 = 0, e = 0;
            if (mode == 0) choose_2adic_C2pos(n0 % 32, &c, &t8, &e);
            else           choose_2adic_C2(n0 % 32, &c, &t8, &e);

            /* 3-adic: gcd(c, 3) == 1 for c in {1, 2, 5} */
            int t3 = (n0 % 3 == 0) ? 1 : 0;
            /* 5-adic:
             * if c != 5: gcd(c, 5) == 1 -> t5 = (n0 % 5 == 0) ? 1 : 0 gives 5 \nmid (n - c t^4).
             * if c == 5: if 5 \nmid n0 -> t5 = 1 gives 5 \nmid (n - 5 t^4);
             *            if 5 | n0 -> if (n0 / 5) % 5 != 1 take t5 = 1 else take t5 = 0,
             *                         giving v_5(n - 5 t^4) == 1! */
            int t5 = 1;
            int exp_v5 = 0;
            if (c != 5) {
                t5 = (n0 % 5 == 0) ? 1 : 0;
                exp_v5 = 0;
            } else {
                if (n0 % 5 != 0) {
                    t5 = 1;
                    exp_v5 = 0;
                } else {
                    t5 = (((n0 / 5) % 5) == 1) ? 0 : 1;
                    exp_v5 = 1;
                }
            }
            int t0 = crt_120(t8, t3, t5);
            if (t0 < 1 || t0 > 120) {
                fprintf(stderr, "FAIL CRT_120 at n0=%d\n", n0);
                return 1;
            }
            for (int y = 0; y < 40; y++) {
                long long t = t0 + 120LL * y;
                long long t2 = (t * t) % 2400;
                long long ct4 = ((long long)c * ((t2 * t2) % 2400)) % 2400;
                long long m = (n0 - ct4 + 24000LL) % 2400 + 2400LL;
                if (m % 3 == 0) {
                    fprintf(stderr, "FAIL 3-adic pre-sieve mode=%d n0=%d\n", mode, n0);
                    return 1;
                }
                if (exp_v5 == 0 && (m % 5 == 0)) {
                    fprintf(stderr, "FAIL 5-adic unit pre-sieve mode=%d n0=%d\n", mode, n0);
                    return 1;
                }
                if (exp_v5 == 1 && (m % 5 != 0 || m % 25 == 0)) {
                    fprintf(stderr, "FAIL 5-adic v5=1 pre-sieve mode=%d n0=%d m=%lld\n", mode, n0, m);
                    return 1;
                }
                int two_pow = 1 << e;
                if ((m % two_pow) != 0 || ((m / two_pow) % 4) != 1) {
                    fprintf(stderr, "FAIL 2-adic pre-sieve mode=%d n0=%d e=%d m=%lld\n", mode, n0, e, m);
                    return 1;
                }
            }
            if (mode == 0) checked_classes++;
        }
    }
    printf("PASS Part 1: All 12 rays in C_12 verified admissible (10 strictly positive, including C_2^+ = {2,5});\n");
    printf("  Exhaustive mod-2400 local pre-sieving verified across all %d classes (16 \\nmid n_0) for C_2^+ and C_2.\n",
           checked_classes);

    /* =========================================================================
     * PART 2: Verify singular-series local factors & 1D quartic exponential sums
     * ========================================================================= */
    int sample_n0[6] = {1, 2, 3, 4, 8, 24}; /* covers all 6 mod-32 cases + 5|n at 20->add 10, 25 */
    int extra_n0[8] = {1, 2, 3, 4, 8, 24, 10, 5};
    double max_sing_err = 0.0;
    for (int i = 0; i < 8; i++) {
        int n0 = extra_n0[i];
        (void)sample_n0;
        int c = 0, t8 = 0, e = 0;
        choose_2adic_C2pos(n0 % 32, &c, &t8, &e);
        int t3 = (n0 % 3 == 0) ? 1 : 0;
        int t5 = 1, exp_v5 = 0;
        if (c != 5) { t5 = (n0 % 5 == 0) ? 1 : 0; exp_v5 = 0; }
        else if (n0 % 5 != 0) { t5 = 1; exp_v5 = 0; }
        else { t5 = (((n0 / 5) % 5) == 1) ? 0 : 1; exp_v5 = 1; }
        int t0 = crt_120(t8, t3, t5);

        /* Check p = 2: sum_{r=0}^6 A_box(n0; 2^r) == 2 and A_box(n0; 128) == 0 */
        double d2 = 1.0;
        for (int r = 1; r <= 7; r++) {
            double ar = A_box_direct(n0, c, t0, 1 << r);
            if (r == 7 && fabs(ar) > max_sing_err) max_sing_err = fabs(ar);
            if (r <= 6) d2 += ar;
        }
        if (fabs(d2 - 2.0) > max_sing_err) max_sing_err = fabs(d2 - 2.0);

        /* Check p = 3: A_box(n0; 3) == 1/3, A_box(n0; 9) == 0 */
        double a3_1 = A_box_direct(n0, c, t0, 3);
        double a3_2 = A_box_direct(n0, c, t0, 9);
        if (fabs(a3_1 - 1.0 / 3.0) > max_sing_err) max_sing_err = fabs(a3_1 - 1.0 / 3.0);
        if (fabs(a3_2) > max_sing_err) max_sing_err = fabs(a3_2);

        /* Check p = 5: delta_5 == 4/5 (if exp_v5==0) or 8/5 (if exp_v5==1), A_box(n0; 125) == 0 */
        double a5_1 = A_box_direct(n0, c, t0, 5);
        double a5_2 = A_box_direct(n0, c, t0, 25);
        double a5_3 = A_box_direct(n0, c, t0, 125);
        double exp_d5 = (exp_v5 == 0) ? 0.8 : 1.6;
        if (fabs(1.0 + a5_1 + a5_2 - exp_d5) > max_sing_err)
            max_sing_err = fabs(1.0 + a5_1 + a5_2 - exp_d5);
        if (fabs(a5_3) > max_sing_err) max_sing_err = fabs(a5_3);
    }

    /* Check p >= 7 exact formula A_box(n; p^r) = eps_p^r p^{-r} (N_{p^r}(n) - N_{p^{r-1}}(n))
       and sum_{r >= 2} |A_box(n; p^r)| <= 3/p */
    int test_p[3] = {7, 11, 13};
    double max_p_tail_ratio = 0.0;
    for (int ip = 0; ip < 3; ip++) {
        int p = test_p[ip];
        int eps_p = (p % 4 == 1) ? 1 : -1;
        for (int ic = 0; ic < 2; ic++) {
            int c = (ic == 0) ? 2 : 5;
            long long test_n[5] = {1, p, (long long)p * p, (long long)p * p * p, (long long)p * p * p * p};
            for (int in = 0; in < 5; in++) {
                long long nv = test_n[in];
                int pr = 1;
                double tail_sum = 0.0;
                for (int r = 1; r <= (p == 7 ? 3 : 2); r++) {
                    int pr_prev = pr;
                    pr *= p;
                    double dir = A_box_direct(nv, c, 1, pr);
                    int N_cur = count_quartic_roots(c, nv, pr);
                    int N_prev = count_quartic_roots(c, nv, pr_prev);
                    int eps_r = (r % 2 == 1) ? eps_p : 1;
                    double form = (double)eps_r * (double)(N_cur - N_prev) / (double)pr;
                    if (fabs(dir - form) > max_sing_err) max_sing_err = fabs(dir - form);
                    if (r >= 2) tail_sum += fabs(form);
                }
                /* Also check analytic tail up to r = 8 from root counts */
                for (int r = (p == 7 ? 4 : 3); r <= 5; r++) {
                    int pr_prev = pr;
                    pr *= p;
                    if (pr > 50000) break;
                    int N_cur = count_quartic_roots(c, nv, pr);
                    int N_prev = count_quartic_roots(c, nv, pr_prev);
                    tail_sum += fabs((double)(N_cur - N_prev) / (double)pr);
                }
                double ratio = tail_sum / (3.0 / (double)p);
                if (ratio > max_p_tail_ratio) max_p_tail_ratio = ratio;
                if (tail_sum > 3.0 / (double)p + 1e-12) {
                    fprintf(stderr, "FAIL tail_sum=%.6f > 3/p at p=%d\n", tail_sum, p);
                    return 1;
                }
            }
        }
    }
    if (max_sing_err > 1e-9) {
        fprintf(stderr, "FAIL singular series identity err = %.3e\n", max_sing_err);
        return 1;
    }

    /* Check 1D shifted quartic sum |g_hat(u, h; q)| / (q^{1/2} * gcd(|h|, q)) */
    int test_q_good[5] = {7, 11, 13, 49, 121};
    double max_good_weyl_const = 0.0;
    for (int iq = 0; iq < 5; iq++) {
        int q = test_q_good[iq];
        double two_pi_q = 6.28318530717958647692 / (double)q;
        for (int u = 1; u < q; u += (q > 20 ? 7 : 1)) {
            if (gcd_i(u, q) != 1) continue;
            for (int h = 1; h <= q; h += (q > 20 ? 5 : 1)) {
                double sr = 0.0, si = 0.0;
                for (int r = 0; r < q; r++) {
                    long long t = (1 + 120LL * r) % q;
                    long long t2 = (t * t) % q;
                    long long ph = ((long long)u * 2LL * ((t2 * t2) % q) + (long long)h * r) % q;
                    double ang = two_pi_q * (double)ph;
                    sr += cos(ang); si += sin(ang);
                }
                double mag = sqrt(sr * sr + si * si);
                double norm = sqrt((double)q) * (double)gcd_i(h, q);
                if (mag / norm > max_good_weyl_const) max_good_weyl_const = mag / norm;
            }
        }
    }
    if (max_good_weyl_const > 3.0 + 1e-9) {
        fprintf(stderr, "FAIL good prime-power quartic sum const = %.6f > 3\n", max_good_weyl_const);
        return 1;
    }
    printf("PASS Part 2: Singular-series identities verified (max_err = %.2e);\n", max_sing_err);
    printf("  Max (sum_{r>=2} |A_box(n;p^r)|) / (3/p) = %.4f <= 1.0000;\n", max_p_tail_ratio);
    printf("  Max |g_hat(u,h;p^r)| / (p^{r/2} gcd(h,p^r)) on p>=7 = %.4f <= 3.0000.\n", max_good_weyl_const);

    /* =========================================================================
     * PART 3: Exhaustive Exception Scan on [1, 50,000,000] (16 \nmid n)
     * ========================================================================= */
    const size_t words = ((size_t)NMAX >> 6) + 2;
    uint64_t *s2_nn  = (uint64_t *)calloc(words, sizeof(uint64_t)); /* z, w >= 0 */
    uint64_t *s2_pos = (uint64_t *)calloc(words, sizeof(uint64_t)); /* z, w >= 1 */
    if (!s2_nn || !s2_pos) {
        fprintf(stderr, "FAIL bitset allocation\n");
        return 1;
    }

    for (long long z = 1; z * z <= NMAX; z++) {
        long long z2 = z * z;
        set_bit(s2_nn, (int)z2); /* w = 0 */
        for (long long w = z; z2 + w * w <= NMAX; w++) {
            int s = (int)(z2 + w * w);
            set_bit(s2_pos, s);
            set_bit(s2_nn, s);
        }
    }
    set_bit(s2_nn, 0);

    /* Precompute ray shifts c * t^4 <= NMAX for t >= 1 (and t = 0 contributes 0 in non-neg) */
    int shifts_C2[200], n_C2 = 0;         /* {1, 2}, t >= 0 */
    int shifts_C2_tpos[200], n_C2_tp = 0; /* {1, 2}, t >= 1 */
    int shifts_C2pos[200], n_C2pos = 0;   /* {2, 5}, t >= 1 (strictly positive Sun-24!) */
    int shifts_C3_nn[300], n_C3_nn = 0;   /* {1, 2, 5}, t >= 0 */
    int shifts_C3_tp[300], n_C3_tp = 0;   /* {1, 2, 5}, t >= 1 */
    int shifts_C10pos[600], n_C10pos = 0; /* 10 strictly positive rays in C12, t >= 1 */
    int shifts_C12_nn[700], n_C12_nn = 0; /* C12, t >= 0 */

    shifts_C2[n_C2++] = 0;
    shifts_C3_nn[n_C3_nn++] = 0;
    shifts_C12_nn[n_C12_nn++] = 0;

    const int C3_vals[3] = {1, 2, 5};
    for (long long t = 1; t * t * t * t <= NMAX; t++) {
        long long t4 = t * t * t * t;
        for (int i = 0; i < 3; i++) {
            long long v = (long long)C3_vals[i] * t4;
            if (v <= NMAX) {
                if (C3_vals[i] <= 2) {
                    shifts_C2[n_C2++] = (int)v;
                    shifts_C2_tpos[n_C2_tp++] = (int)v;
                }
                if (C3_vals[i] == 2 || C3_vals[i] == 5) {
                    shifts_C2pos[n_C2pos++] = (int)v;
                }
                shifts_C3_nn[n_C3_nn++] = (int)v;
                shifts_C3_tp[n_C3_tp++] = (int)v;
            }
        }
        for (int i = 0; i < 12; i++) {
            long long v = (long long)C12[i] * t4;
            if (v <= NMAX) {
                shifts_C12_nn[n_C12_nn++] = (int)v;
                if (C12[i] != 1 && C12[i] != 36) {
                    shifts_C10pos[n_C10pos++] = (int)v;
                }
            }
        }
    }

    /* Sort shift arrays ascending so small shifts (highest hit rate & early break) come first */
    int *arrs[7] = {shifts_C2, shifts_C2_tpos, shifts_C2pos, shifts_C3_nn, shifts_C3_tp, shifts_C10pos, shifts_C12_nn};
    int lens[7]  = {n_C2, n_C2_tp, n_C2pos, n_C3_nn, n_C3_tp, n_C10pos, n_C12_nn};
    for (int a = 0; a < 7; a++) {
        int *A = arrs[a], L = lens[a];
        for (int i = 1; i < L; i++) {
            int key = A[i], j = i - 1;
            while (j >= 0 && A[j] > key) { A[j + 1] = A[j]; j--; }
            A[j + 1] = key;
        }
        /* Deduplicate */
        int w = 0;
        for (int i = 0; i < L; i++) {
            if (w == 0 || A[i] != A[w - 1]) A[w++] = A[i];
        }
        lens[a] = w;
    }
    n_C2 = lens[0]; n_C2_tp = lens[1]; n_C2pos = lens[2];
    n_C3_nn = lens[3]; n_C3_tp = lens[4]; n_C10pos = lens[5]; n_C12_nn = lens[6];

    long long cnt_C2_nn = 0, last_C2_nn = 0;
    long long cnt_C2_pos = 0, last_C2_pos = 0;       /* {1,2} with t,z,w >= 1 */
    long long cnt_C2p_pos = 0, last_C2p_pos = 0;     /* {2,5} with t,z,w >= 1 (strictly pos Sun-24!) */
    long long cnt_C2p_nn = 0, last_C2p_nn = 0;       /* {2,5} with t >= 0, z,w >= 0 */
    long long cnt_C3_nn = 0, last_C3_nn = 0;         /* {1,2,5} with t,z,w >= 0 */
    long long cnt_C3_pos = 0, last_C3_pos = 0;       /* {1,2,5} with t,z,w >= 1 */
    long long cnt_C10p_pos = 0, last_C10p_pos = 0;   /* C10^+ with t,z,w >= 1 */
    long long cnt_C12_nn = 0, last_C12_nn = 0;       /* C12 with t,z,w >= 0 */

    const int checkpoints[6] = {1000, 10000, 100000, 1000000, 10000000, 50000000};
    int cp_idx = 0;

    printf("\nPASS Part 3: Exhaustive scan of 16 \\nmid n in [1, %d]:\n", NMAX);
    printf("  %-10s | %-12s | %-12s | %-12s | %-12s | %-12s\n",
           "Scale N", "C2={1,2}>=0", "C2^+={2,5}>0", "C3={1,2,5}>=0", "C3={1,2,5}>0", "C12>=0");
    printf("  --------------------------------------------------------------------------------------\n");

    for (int n = 1; n <= NMAX; n++) {
        if ((n & 15) != 0) {
            /* 1. C_2 = {1, 2}, non-negative (t, z, w >= 0) */
            int ok = 0;
            for (int i = 0; i < n_C2; i++) {
                int s = shifts_C2[i];
                if (s > n) break;
                if (get_bit(s2_nn, n - s)) { ok = 1; break; }
            }
            if (!ok) { cnt_C2_nn++; last_C2_nn = n; }

            /* 2. C_2 = {1, 2}, t, z, w >= 1 */
            ok = 0;
            for (int i = 0; i < n_C2_tp; i++) {
                int s = shifts_C2_tpos[i];
                if (s >= n) break;
                if (get_bit(s2_pos, n - s)) { ok = 1; break; }
            }
            if (!ok) { cnt_C2_pos++; last_C2_pos = n; }

            /* 3. C_2^+ = {2, 5}, strictly positive (t, z, w >= 1 -> x, y, z, w >= 1!) */
            ok = 0;
            for (int i = 0; i < n_C2pos; i++) {
                int s = shifts_C2pos[i];
                if (s >= n) break;
                if (get_bit(s2_pos, n - s)) { ok = 1; break; }
            }
            if (!ok) {
                cnt_C2p_pos++; last_C2p_pos = n;
                /* Only need to test C_10^+ (>0) and C_3 (>0) when C_2^+ (>0) fails! */
                int ok10 = 0;
                for (int i = 0; i < n_C10pos; i++) {
                    int s = shifts_C10pos[i];
                    if (s >= n) break;
                    if (get_bit(s2_pos, n - s)) { ok10 = 1; break; }
                }
                if (!ok10) { cnt_C10p_pos++; last_C10p_pos = n; }

                int ok3p = 0;
                for (int i = 0; i < n_C3_tp; i++) {
                    int s = shifts_C3_tp[i];
                    if (s >= n) break;
                    if (get_bit(s2_pos, n - s)) { ok3p = 1; break; }
                }
                if (!ok3p) { cnt_C3_pos++; last_C3_pos = n; }
            }

            /* 4. C_2^+ = {2, 5}, non-negative (t, z, w >= 0) */
            if (!get_bit(s2_nn, n)) {
                int ok2n = 0;
                for (int i = 0; i < n_C2pos; i++) {
                    int s = shifts_C2pos[i];
                    if (s > n) break;
                    if (get_bit(s2_nn, n - s)) { ok2n = 1; break; }
                }
                if (!ok2n) { cnt_C2p_nn++; last_C2p_nn = n; }
            }

            /* 5. C_3 = {1, 2, 5} & C_12, non-negative (only possible when C_2 >= 0 fails!) */
            if (last_C2_nn == n) {
                int ok3n = 0;
                for (int i = 0; i < n_C3_nn; i++) {
                    int s = shifts_C3_nn[i];
                    if (s > n) break;
                    if (get_bit(s2_nn, n - s)) { ok3n = 1; break; }
                }
                if (!ok3n) {
                    cnt_C3_nn++; last_C3_nn = n;
                    int ok12 = 0;
                    for (int i = 0; i < n_C12_nn; i++) {
                        int s = shifts_C12_nn[i];
                        if (s > n) break;
                        if (get_bit(s2_nn, n - s)) { ok12 = 1; break; }
                    }
                    if (!ok12) { cnt_C12_nn++; last_C12_nn = n; }
                }
            }
        }
        if (cp_idx < 6 && n == checkpoints[cp_idx]) {
            printf("  %-10d | %-12lld | %-12lld | %-12lld | %-12lld | %-12lld\n",
                   n, cnt_C2_nn, cnt_C2p_pos, cnt_C3_nn, cnt_C3_pos, cnt_C12_nn);
            cp_idx++;
        }
    }

    printf("\nExact Summary on [1, %d] (among %d integers with 16 \\nmid n):\n", NMAX, NMAX - (NMAX / 16));
    printf("  1. C_2   = {1, 2} (t,z,w >= 0)         : exceptions = %lld, largest = %lld\n", cnt_C2_nn, last_C2_nn);
    printf("  2. C_2   = {1, 2} (t,z,w >= 1)         : exceptions = %lld, largest = %lld\n", cnt_C2_pos, last_C2_pos);
    printf("  3. C_2^+ = {2, 5} (t,z,w >= 0)         : exceptions = %lld, largest = %lld\n", cnt_C2p_nn, last_C2p_nn);
    printf("  4. C_2^+ = {2, 5} (t,z,w >= 1, x,y>0!) : exceptions = %lld, largest = %lld\n", cnt_C2p_pos, last_C2p_pos);
    printf("  5. C_3   = {1,2,5} (t,z,w >= 0)        : exceptions = %lld, largest = %lld\n", cnt_C3_nn, last_C3_nn);
    printf("  6. C_3   = {1,2,5} (t,z,w >= 1)        : exceptions = %lld, largest = %lld\n", cnt_C3_pos, last_C3_pos);
    printf("  7. C_10^+ (10 pos rays, t,z,w >= 1)    : exceptions = %lld, largest = %lld\n", cnt_C10p_pos, last_C10p_pos);
    printf("  8. C_12  (12 rays, t,z,w >= 0)         : exceptions = %lld, largest = %lld\n", cnt_C12_nn, last_C12_nn);

    free(s2_nn);
    free(s2_pos);
    return 0;
}
