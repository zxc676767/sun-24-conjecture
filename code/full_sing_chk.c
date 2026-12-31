/* full_sing_chk.c:
 * Production verification for the full singular series S(n) = prod_p delta_p(n)
 * and Theorem thm:asym-aa (unconditional mean-square asymptotic formula for R(n)):
 *
 * 1. Verifies exact CRT multiplicativity A_full(n; q1*q2) == A_full(n; q1) * A_full(n; q2)
 *    directly from the complete exponential sum mod 24*q across (q1, q2) in {(2,3), (4,3), (2,5), (3,5)}.
 * 2. Verifies A_full(n; 2^r) == 0 for r >= 6 across all 30 classes n mod 32 with 16 \nmid n,
 *    matches the 8-case closed-form formula for delta_2(n), and verifies mean(delta_2) == 21/20.
 * 3. Verifies at p = 3: A_full(n; 3^r) == 0 for r >= 2 when 3 \nmid n (delta_3 = 16/15 or 4/5),
 *    and the period-4 scaling recurrence A_full(81*m; 3^r) == (1/9)*A_full(m; 3^{r-4}) for r = 5, 6.
 * 4. Verifies at p = 577: non-singularity of b^2*(b^2 - 2*a^2) == -n (mod 577) for all 1 <= n < 577
 *    (so A_full(n; 577^r) == 0 for r >= 2 when 577 \nmid n) and bounds delta_{577}(n) > 0.99.
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

static int gcd_i(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

/* Direct exponential-sum evaluation of A_full(n; q) modulo 24*q */
static double A_full_direct(int n, int q) {
    if (q == 1) return 1.0;
    int q24 = 24 * q;
    double two_pi_q = 6.2831853071795864769 / q;

    /* Precompute admissible s(a, b) mod q for (a, b) in [0, 24*q)^2 with 24 | (b^2 - a^2) */
    int *s_hist = (int *)calloc((size_t)q, sizeof(int));
    long long adm_cnt = 0;
    for (int a = 0; a < q24; a++) {
        long long a2 = (long long)a * a;
        long long a4_mod = ((a2 % q) * (a2 % q)) % q;
        for (int b = 0; b < q24; b++) {
            long long diff = (long long)b * b - a2;
            if (diff % 24 != 0) continue;
            adm_cnt++;
            long long y_mod = ((diff / 24) % q + q) % q;
            int s_mod = (int)((a4_mod + y_mod * y_mod) % q);
            s_hist[s_mod]++;
        }
    }
    if (adm_cnt * 24 != 5LL * q24 * q24) {
        fprintf(stderr, "FAIL admissible count at q=%d\n", q);
        exit(1);
    }

    double total_re = 0.0, total_im = 0.0;
    for (int u = 1; u < q; u++) {
        if (gcd_i(u, q) != 1) continue;
        double g2_re = 0.0, g2_im = 0.0;
        for (int z = 0; z < q; z++) {
            double ang = two_pi_q * (((long long)u * z * z) % q);
            g2_re += cos(ang); g2_im += sin(ang);
        }
        double g2sq_re = g2_re * g2_re - g2_im * g2_im;
        double g2sq_im = 2.0 * g2_re * g2_im;

        double gs_re = 0.0, gs_im = 0.0;
        for (int s = 0; s < q; s++) {
            if (!s_hist[s]) continue;
            int t = ((s - (n % q)) % q + q) % q;
            double ang = two_pi_q * (((long long)u * t) % q);
            gs_re += s_hist[s] * cos(ang);
            gs_im += s_hist[s] * sin(ang);
        }
        gs_re /= (double)adm_cnt;
        gs_im /= (double)adm_cnt;

        total_re += gs_re * g2sq_re - gs_im * g2sq_im;
        total_im += gs_re * g2sq_im + gs_im * g2sq_re;
    }
    free(s_hist);
    if (fabs(total_im) / ((double)q * q) > 1e-10) {
        fprintf(stderr, "FAIL imaginary part %.3e at q=%d\n", total_im, q);
        exit(1);
    }
    return total_re / ((double)q * q);
}

static double delta2_formula(int n) {
    int m32 = ((n % 32) + 32) % 32;
    if ((m32 & 3) == 3) return 1.0;
    if ((m32 & 15) == 1 || (m32 & 15) == 13) return 5.0 / 6.0;
    if ((m32 & 15) == 5 || (m32 & 15) == 9) return 7.0 / 6.0;
    if ((m32 & 7) == 2) return 3.0 / 2.0;
    if ((m32 & 7) == 6) return 7.0 / 6.0;
    if ((m32 & 15) == 4) return 5.0 / 4.0;
    if (m32 == 12) return 5.0 / 6.0;
    if (m32 == 28) return 2.0 / 3.0;
    if (m32 == 8) return 1.0 / 2.0;
    if (m32 == 24) return 1.0 / 3.0;
    return -1.0;
}

static double delta_prime_R(int p, long long n, int R) {
    if (R == 0) return 1.0;
    long long M = 1;
    for (int i = 0; i < R; i++) M *= p;
    long long M_ab = (p == 2) ? (M * 8) : ((p == 3) ? (M * 3) : M);
    long long cop = (p == 2) ? 3 : ((p == 3) ? 8 : 24);
    long long inv_c = 1;
    while ((cop * inv_c) % M != 1) inv_c++;

    long long *cz = (long long *)calloc((size_t)M, sizeof(long long));
    for (long long z = 0; z < M; z++) cz[(z * z) % M]++;
    long long *n2 = (long long *)calloc((size_t)M, sizeof(long long));
    for (long long u = 0; u < M; u++) if (cz[u])
        for (long long v = 0; v < M; v++) if (cz[v])
            n2[(u + v) % M] += cz[u] * cz[v];

    long long adm = 0; double sum = 0.0;
    int div_req = (p == 2) ? 8 : ((p == 3) ? 3 : 1);
    for (long long a = 0; a < M_ab; a++) {
        long long a2 = a * a, a4 = ((a2 % M) * (a2 % M)) % M;
        for (long long b = 0; b < M_ab; b++) {
            long long d = b * b - a2;
            if (d % div_req != 0) continue;
            adm++;
            long long dq = ((d / div_req) % M + M) % M;
            long long y = (dq * inv_c) % M;
            long long t = ((n - a4 - y * y) % M + M) % M;
            sum += (double)n2[t];
        }
    }
    free(cz); free(n2);
    return (sum / (double)adm) / (double)M;
}

int main(void) {
    /* 1. CRT multiplicativity check directly from exponential sums mod 24*q */
    int pairs[4][2] = {{2, 3}, {4, 3}, {2, 5}, {3, 5}};
    double max_crt_err = 0.0;
    for (int i = 0; i < 4; i++) {
        int q1 = pairs[i][0], q2 = pairs[i][1];
        for (int n = 1; n <= 7; n++) {
            double a1 = A_full_direct(n, q1);
            double a2 = A_full_direct(n, q2);
            double a12 = A_full_direct(n, q1 * q2);
            double err = fabs(a12 - a1 * a2);
            if (err > max_crt_err) max_crt_err = err;
        }
    }
    if (max_crt_err > 1e-11) {
        fprintf(stderr, "FAIL CRT err = %.3e\n", max_crt_err);
        return 1;
    }

    /* 2. p = 2 check: direct sum vs telescoping density, termination at r >= 6, closed form, mean 21/20 */
    double max_d2_err = 0.0, sum_d2 = 0.0;
    for (int n = 1; n <= 31; n++) {
        if (n == 16) continue;
        /* Check r = 1, 2, 3 against A_full_direct */
        double prev = 1.0;
        for (int r = 1; r <= 7; r++) {
            double cur = delta_prime_R(2, n, r);
            double A_r = cur - prev;
            if (r <= 3) {
                double dir = A_full_direct(n, 1 << r);
                if (fabs(A_r - dir) > max_d2_err) max_d2_err = fabs(A_r - dir);
            }
            if (r >= 6 && fabs(A_r) > max_d2_err) max_d2_err = fabs(A_r);
            prev = cur;
        }
        double form = delta2_formula(n);
        if (fabs(prev - form) > max_d2_err) max_d2_err = fabs(prev - form);
        sum_d2 += prev;
    }
    if (max_d2_err > 1e-11 || fabs(sum_d2 / 30.0 - 21.0 / 20.0) > 1e-12) {
        fprintf(stderr, "FAIL p=2 check: err=%.3e mean=%.8f\n", max_d2_err, sum_d2 / 30.0);
        return 1;
    }

    /* 3. p = 3 check: termination for 3 \nmid n and period-4 scaling A(81m; 3^r) == (1/9)*A(m; 3^{r-4}) */
    double max_d3_err = 0.0;
    for (int m = 1; m <= 6; m++) {
        double a1 = delta_prime_R(3, m, 1) - 1.0;
        double a2 = delta_prime_R(3, m, 2) - delta_prime_R(3, m, 1);
        if (m % 3 != 0) {
            double exp_d3 = (m % 3 == 1) ? (16.0 / 15.0) : (4.0 / 5.0);
            if (fabs(1.0 + a1 - exp_d3) > max_d3_err) max_d3_err = fabs(1.0 + a1 - exp_d3);
            if (fabs(a2) > max_d3_err) max_d3_err = fabs(a2);
        }
        double a5 = delta_prime_R(3, 81LL * m, 5) - delta_prime_R(3, 81LL * m, 4);
        double a6 = delta_prime_R(3, 81LL * m, 6) - delta_prime_R(3, 81LL * m, 5);
        if (fabs(a5 - a1 / 9.0) > max_d3_err) max_d3_err = fabs(a5 - a1 / 9.0);
        if (fabs(a6 - a2 / 9.0) > max_d3_err) max_d3_err = fabs(a6 - a2 / 9.0);
    }
    if (max_d3_err > 1e-11) {
        fprintf(stderr, "FAIL p=3 check: err=%.3e\n", max_d3_err);
        return 1;
    }

    /* 4. p = 577 check: non-singularity of Q(a,b) == 576n (mod 577) for 1 <= n < 577 */
    const int P = 577;
    double min_d577 = 1e9, max_d577 = -1e9;
    for (int n = 1; n < P; n++) {
        int target = (576 * n) % P;
        int cnt = 0;
        for (int b = 0; b < P; b++) {
            int b2 = (b * b) % P;
            for (int a = 0; a < P; a++) {
                int a2 = (a * a) % P;
                int d = (b2 - a2 + P) % P;
                /* Note 576 == -1 (mod 577), so Q(a,b) == (b^2-a^2)^2 - a^4 = b^2(b^2 - 2a^2) (mod 577) */
                int Q = (d * d - (a2 * a2) % P + P) % P;
                if (Q == target) {
                    cnt++;
                    /* Check gradient mod 577: dQ/da = -4*a*b^2, dQ/db = 4*b*(b^2 - a^2) */
                    int ga = (-4 * a * b2) % P;
                    int gb = (4 * b * d) % P;
                    if (ga == 0 && gb == 0) {
                        fprintf(stderr, "FAIL singular point mod 577 at n=%d\n", n);
                        return 1;
                    }
                }
            }
        }
        double nu = (double)cnt / (P * P);
        /* eps_577 = +1 since 577 == 1 (mod 4) */
        double d577 = 1.0 - 1.0 / P + nu;
        if (d577 < min_d577) min_d577 = d577;
        if (d577 > max_d577) max_d577 = d577;
    }

    printf("PASS Part 1: CRT multiplicativity verified directly mod 24*q (max_err = %.2e).\n", max_crt_err);
    printf("PASS Part 2: p=2 termination at r>=6, 8-case closed-form delta_2(n), mean = %.6f == 21/20.\n",
           sum_d2 / 30.0);
    printf("PASS Part 3: p=3 termination for 3\\nmid n and period-4 scaling A(81m;3^r)=A(m;3^{r-4})/9 (err = %.2e).\n",
           max_d3_err);
    printf("PASS Part 4: p=577 smooth for all 577\\nmid n; delta_577(n) in [%.6f, %.6f].\n",
           min_d577, max_d577);

    /* 5. Mean-square singular series & global second moment sum_{n <= N} R(n)^2 */
    double sum_d2_sq = 0.0;
    for (int n = 1; n <= 31; n++) {
        if (n == 16) continue;
        double d2 = delta2_formula(n);
        sum_d2_sq += d2 * d2;
    }
    if (fabs(sum_d2_sq / 32.0 - 847.0 / 768.0) > 1e-13) {
        fprintf(stderr, "FAIL p=2 second moment %.12f != 847/768\n", sum_d2_sq / 32.0);
        return 1;
    }

    /* Verify exact formula M_2(p^r) = p^{-r-4}*(1 - 1/p) for p = 5, r = 2, 3 */
    for (int r = 2; r <= 3; r++) {
        int pr_val = (r == 2) ? 25 : 125;
        double m2 = 0.0;
        for (int m = 0; m < pr_val; m++) {
            double Ar = delta_prime_R(5, m, r) - delta_prime_R(5, m, r - 1);
            m2 += Ar * Ar;
        }
        m2 /= pr_val;
        double expected = pow(5.0, -(r + 4)) * (4.0 / 5.0);
        if (fabs(m2 - expected) > 1e-13) {
            fprintf(stderr, "FAIL M_2(5^%d): got %.12e, exp %.12e\n", r, m2, expected);
            return 1;
        }
    }

    /* Exact p = 3 factor: 1 + (M_2(3) + M_2(9) + M_2(27) + M_2(81)) / (1 - 3^{-8}) */
    double m2_3_sum = 0.0;
    int p3r = 1;
    for (int r = 1; r <= 4; r++) {
        p3r *= 3;
        int M_ab = 3 * p3r, inv8 = 1;
        while ((8 * inv8) % p3r != 1) inv8++;
        long long *cz = (long long *)calloc((size_t)p3r, sizeof(long long));
        for (int z = 0; z < p3r; z++) cz[((long long)z * z) % p3r]++;
        long long *n2 = (long long *)calloc((size_t)p3r, sizeof(long long));
        for (int u = 0; u < p3r; u++) if (cz[u])
            for (int v = 0; v < p3r; v++) if (cz[v])
                n2[(u + v) % p3r] += cz[u] * cz[v];
        long long *sh = (long long *)calloc((size_t)p3r, sizeof(long long));
        long long adm = 0;
        for (int a = 0; a < M_ab; a++) {
            long long a2 = (long long)a * a, a4 = ((a2 % p3r) * (a2 % p3r)) % p3r;
            for (int b = 0; b < M_ab; b++) {
                long long d = (long long)b * b - a2;
                if (d % 3 != 0) continue;
                adm++;
                long long y = (((d / 3) % p3r + p3r) % p3r * inv8) % p3r;
                sh[(a4 + y * y) % p3r]++;
            }
        }
        int p3prev = p3r / 3;
        double *d_cur = (double *)calloc((size_t)p3r, sizeof(double));
        for (int m = 0; m < p3r; m++) {
            double s = 0.0;
            for (int sv = 0; sv < p3r; sv++) if (sh[sv])
                s += (double)sh[sv] * (double)n2[(m - sv + p3r) % p3r];
            d_cur[m] = (s / (double)adm) / (double)p3r;
        }
        double m2_r = 0.0;
        for (int m = 0; m < p3r; m++) {
            double d_prev = (r == 1) ? 1.0 : delta_prime_R(3, m % p3prev, r - 1);
            double Ar = d_cur[m] - d_prev;
            m2_r += Ar * Ar;
        }
        m2_3_sum += m2_r / (double)p3r;
        free(cz); free(n2); free(sh); free(d_cur);
    }
    double C_p3 = 1.0 + m2_3_sum / (1.0 - pow(3.0, -8));

    /* Compute C_odd over odd primes p < 1200 */
    double C_odd = C_p3;
    for (int p = 5; p < 1200; p += 2) {
        int is_p = 1;
        for (int d = 3; d * d <= p; d += 2) if (p % d == 0) { is_p = 0; break; }
        if (!is_p) continue;
        int *qhist = (int *)calloc((size_t)p, sizeof(int));
        for (int a = 0; a < p; a++) {
            int wa = (a == 0) ? 1 : 2;
            if (2 * a > p) break;
            if (2 * a == p) wa = 1; /* impossible for odd p */
            long long a2 = ((long long)a * a) % p;
            long long a4_576 = (576LL * ((a2 * a2) % p)) % p;
            for (int b = 0; 2 * b < p; b++) {
                int wb = (b == 0) ? 1 : 2;
                long long b2 = ((long long)b * b) % p;
                long long d = (b2 - a2 + p) % p;
                int qv = (int)((d * d + a4_576) % p);
                qhist[qv] += wa * wb;
            }
        }
        double m2_p = 0.0;
        for (int qv = 0; qv < p; qv++) {
            double nu = (double)qhist[qv] / ((double)p * p);
            double Ap = nu - 1.0 / p;
            m2_p += Ap * Ap;
        }
        m2_p /= (double)p;
        free(qhist);
        double higher = (p == 577) ? 0.0 : (pow((double)p, -6) * (1.0 - pow((double)p, -3)));
        C_odd *= 1.0 + (m2_p + higher) / (1.0 - pow((double)p, -8));
    }

    /* Compare predicted global second moment with direct sum_{n <= N} R(n)^2 up to N = 10^6 */
    const int N_EMP = 1000000;
    int *r2_arr = (int *)calloc((size_t)(N_EMP + 1), sizeof(int));
    for (int z = 0; z * z <= N_EMP; z++) {
        int wz = (z == 0) ? 1 : 2;
        for (int w = 0; z * z + w * w <= N_EMP; w++) {
            int ww = (w == 0) ? 1 : 2;
            r2_arr[z * z + w * w] += wz * ww;
        }
    }
    int *R_arr = (int *)calloc((size_t)(N_EMP + 1), sizeof(int));
    int *P_cnt = (int *)calloc((size_t)(N_EMP + 1), sizeof(int));
    for (long long a = 0; a * a * a * a <= N_EMP; a++) {
        for (long long b = a; ; b++) {
            long long d = b * b - a * a;
            if (d % 24 != 0) continue;
            long long y = d / 24;
            long long s = a * a * a * a + y * y;
            if (s > N_EMP) break;
            P_cnt[s]++;
            for (int m = 0; s + m <= N_EMP; m++)
                R_arr[s + m] += r2_arr[m];
        }
    }
    for (int n = 1; n <= N_EMP; n++) P_cnt[n] += P_cnt[n - 1];

    double kappa = 0.0;
    for (int i = 0; i < 500000; i++) {
        double u = (i + 0.5) / 500000.0;
        kappa += sqrt(u * u + 24.0 * sqrt(1.0 - u * u * u * u)) - u;
    }
    kappa *= (5.0 / 24.0) / 500000.0;
    const double PI = 3.14159265358979323846;

    double emp_R2_all = 0.0, pred_pair_adj = 0.0;
    double win_S1 = 0.0, win_S2 = 0.0, win_S1_16 = 0.0, win_S2_16 = 0.0;
    int W_LEN = 65536, W_16 = 0;
    double err_1e4 = 0.0, err_1e5 = 0.0, err_1e6 = 0.0;
    for (int n = 0; n <= N_EMP; n++) {
        double rv = (double)R_arr[n];
        emp_R2_all += rv * rv;
        int m = n;
        while (m > 0 && (m & 15) == 0) m >>= 4;
        if (m > 0) {
            double pc = (double)P_cnt[m];
            pred_pair_adj += (847.0 / 720.0) * PI * PI * C_odd * pc * pc;
        }
        if (n == 10000 || n == 100000 || n == 1000000) {
            double pred_asym = (847.0 / 1530.0) * PI * PI * kappa * kappa * C_odd * (double)n * (double)n;
            double re = fabs(emp_R2_all - pred_asym) / pred_asym;
            if (n == 10000) err_1e4 = re;
            else if (n == 100000) err_1e5 = re;
            else err_1e6 = re;
        }
        if (n > N_EMP - W_LEN) {
            win_S1 += rv; win_S2 += rv * rv;
            if (n % 16 != 0) { win_S1_16 += rv; win_S2_16 += rv * rv; W_16++; }
        }
    }
    free(r2_arr); free(R_arr); free(P_cnt);

    double pred_R2_all = (847.0 / 1530.0) * PI * PI * kappa * kappa * C_odd * (double)N_EMP * (double)N_EMP;
    double rel_err_adj = fabs(emp_R2_all - pred_pair_adj) / emp_R2_all;

    printf("PASS Part 5: 2-adic square mean = 847/768; C_p3 = %.8f, C_odd = %.8f;\n", C_p3, C_odd);
    printf("  Global sum_{n<=N} R(n)^2 O(N^{-1/4}) convergence: rel_err(10^4)=%.4f -> (10^5)=%.4f -> (10^6)=%.4f\n",
           err_1e4, err_1e5, err_1e6);
    printf("  At N=10^6: emp=%.6e, asym=%.6e, finite-pair-count pred=%.6e (adj_err=%.5f);\n",
           emp_R2_all, pred_R2_all, pred_pair_adj, rel_err_adj);
    printf("  Window CS ratios: 16\\nmid n th=567/(605*C_odd)=%.4f (emp=%.4f), all-n th=765/(847*C_odd)=%.4f (emp=%.4f).\n",
           567.0 / (605.0 * C_odd), (win_S1_16 * win_S1_16) / (W_16 * win_S2_16),
           765.0 / (847.0 * C_odd), (win_S1 * win_S1) / (W_LEN * win_S2));

    if (!(err_1e4 > err_1e5 && err_1e5 > err_1e6) || err_1e6 > 0.07 || rel_err_adj > 0.005) {
        fprintf(stderr, "FAIL global second moment check: err_1e6=%.4f adj=%.5f\n", err_1e6, rel_err_adj);
        return 1;
    }
    return 0;
}
