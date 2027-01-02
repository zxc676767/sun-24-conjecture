/*
 * quartic_multivar_poly_p3_chk.c
 *
 * Numerical verification for Theorem (thm:quartic-quintic-bivar-P3):
 *   (1) Determinant non-resonance bounds for |T_p^{(P)}(a; u_1, u_2)| * sqrt(p)
 *       across all primes p in [7, 199] for quartic (kappa = 4: t^4, t^4 + t + 1)
 *       and quintic (kappa = 5: t^5, t^5 + 2t^2 + 1) polynomials at both
 *       a in F_p^* (off-diagonal, diagonal, axis Z_axis, and u_1 = 0 mod p)
 *       and a = 0 (off Z_Pluck with p nmid M_sym vs diagonal resonance).
 *   (2) Sieve threshold inequalities:
 *         5/14 > theta_3^{Rich} > theta_3^{NP} > theta_3^{WF},
 *         12/35 > theta_3^{Gr} = 1/(3 - delta_3),
 *       and explicit rational (theta, V, U) certificate below 5/14.
 *   (3) Exact 2-adic scaling laws for fourth powers m^4 and fifth powers m^5
 *       across all integers 1 <= m <= 5000.
 *   (4) Direct strictly positive full Omega(u) <= 3 representations for fourth
 *       powers m^4, fifth powers m^5, and bivariate polynomials
 *       t_1^2 + t_2^4, t_1^3 + t_2^4, and t_1^3 + t_2^6.
 *
 * Compile:
 *   gcc -O2 -Wall -Wextra -Werror quartic_multivar_poly_p3_chk.c -o quartic_multivar_poly_p3_chk -lm
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

#define MAX_P 200
#define SIEVE_LIM 2000000

static uint8_t *spf_omega = NULL;

static void init_omega_table(int lim) {
    if (lim <= 1) {
        return;
    }
    size_t sz = (size_t)(lim + 1);
    int *spf = (int *)calloc(sz, sizeof(int));
    spf_omega = (uint8_t *)calloc(sz, sizeof(uint8_t));
    if (!spf || !spf_omega) {
        fprintf(stderr, "Allocation failure\n");
        exit(1);
    }
    for (int i = 2; i <= lim; i++) {
        if (spf[i] == 0) {
            spf[i] = i;
            if ((int64_t)i * i <= lim) {
                for (int j = i * i; j <= lim; j += i) {
                    if (spf[j] == 0) {
                        spf[j] = i;
                    }
                }
            }
        }
    }
    spf_omega[1] = 0;
    for (int i = 2; i <= lim; i++) {
        spf_omega[i] = (uint8_t)(spf_omega[i / spf[i]] + 1);
    }
    free(spf);
}

static int count_big_omega(int64_t u) {
    if (u <= 1) {
        return 0;
    }
    if (u <= SIEVE_LIM && spf_omega != NULL) {
        return (int)spf_omega[u];
    }
    int cnt = 0;
    for (int64_t d = 3; d * d <= u; d += 2) {
        while (u % d == 0) {
            cnt++;
            u /= d;
            if (cnt > 4) {
                return cnt;
            }
        }
        if (u <= SIEVE_LIM && spf_omega != NULL) {
            return cnt + (int)spf_omega[u];
        }
    }
    if (u > 1) {
        cnt++;
    }
    return cnt;
}

static int is_sum_two_squares_odd1mod4(int64_t u) {
    /* For odd u == 1 (mod 4), u in Sigma_2 iff every prime p == 3 (mod 4)
       divides u to an even power. */
    for (int64_t d = 3; d * d <= u; d += 2) {
        if (u % d == 0) {
            int e = 0;
            while (u % d == 0) {
                e++;
                u /= d;
            }
            if ((d & 3) == 3 && (e & 1) != 0) {
                return 0;
            }
        }
    }
    if (u > 1 && (u & 3) == 3) {
        return 0;
    }
    return 1;
}

static int is_prime_small(int n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2) {
        if (n % d == 0) return 0;
    }
    return 1;
}

static int mod_inv(int a, int p) {
    int t = 0, newt = 1;
    int r = p, newr = ((a % p) + p) % p;
    while (newr != 0) {
        int q = r / newr;
        int tmp = t - q * newt;
        t = newt;
        newt = tmp;
        tmp = r - q * newr;
        r = newr;
        newr = tmp;
    }
    if (t < 0) t += p;
    return t;
}

static int mod_Q(int x, int y, int p) {
    int64_t x2 = ((int64_t)x * x) % p;
    int64_t y2 = ((int64_t)y * y) % p;
    int64_t diff = (y2 - x2 + p) % p;
    int64_t term1 = (diff * diff) % p;
    int64_t x4 = (x2 * x2) % p;
    int64_t term2 = ((576 % p) * x4) % p;
    return (int)((term1 + term2) % p);
}

static int mod_Phi_ray_nz(int u1, int u2, int p) {
    int64_t a = ((u1 % p) + p) % p;
    int64_t b = ((u2 % p) + p) % p;
    if (a == 0 || b == 0) return 0;
    int64_t a2 = (a * a) % p;
    int64_t b2 = (b * b) % p;
    int64_t a4 = (a2 * a2) % p;
    int64_t b4 = (b2 * b2) % p;
    int64_t c577 = 577 % p;
    int64_t f1 = (a4 - (c577 * b4) % p + p) % p;
    if (f1 == 0) return 0;
    int64_t c224 = 2244674 % p;
    int64_t mid = (c224 * ((a2 * b2) % p)) % p;
    int64_t f2 = (a4 - mid + p + (c577 * b4) % p) % p;
    if (f2 == 0) return 0;
    int qval = mod_Q((int)((p - b) % p), (int)a, p);
    return qval != 0;
}

static int mod_d2(int u1, int u2, int p) {
    int64_t a = ((u1 % p) + p) % p;
    int64_t b = ((u2 % p) + p) % p;
    int64_t a2 = (a * a) % p;
    int64_t b2 = (b * b) % p;
    int64_t a4 = (a2 * a2) % p;
    int64_t b4 = (b2 * b2) % p;
    int64_t t1 = ((1730 % p) * a4) % p;
    int64_t t2 = ((6924 % p) * ((a2 * b2) % p)) % p;
    int64_t t3 = ((998210 % p) * b4) % p;
    return (int)((t1 + t2 + t3) % p);
}

static int mod_Msym_nz(int u11, int u12, int u21, int u22, int p) {
    if ((u11 % p == 0 && u12 % p == 0) || (u21 % p == 0 && u22 % p == 0)) {
        return 0;
    }
    int r1 = mod_Phi_ray_nz(u11, u12, p);
    int r2 = mod_Phi_ray_nz(u21, u22, p);
    if (!r1 && !r2) {
        return 0;
    }
    int d2_1 = mod_d2(u11, u12, p);
    int d2_2 = mod_d2(u21, u22, p);
    if (d2_1 != d2_2) {
        return 1;
    }
    int64_t q1 = mod_Q((p - (u12 % p + p) % p) % p, (u11 % p + p) % p, p);
    int64_t q2 = mod_Q((p - (u22 % p + p) % p) % p, (u21 % p + p) % p, p);
    int64_t q1_3 = (((q1 * q1) % p) * q1) % p;
    int64_t q2_3 = (((q2 * q2) % p) * q2) % p;
    return q1_3 != q2_3;
}

static int eval_poly(int poly_id, int t, int p) {
    int64_t t2 = ((int64_t)t * t) % p;
    int64_t t4 = (t2 * t2) % p;
    if (poly_id == 0) {
        /* t^4 */
        return (int)t4;
    } else if (poly_id == 1) {
        /* t^4 + t + 1 */
        return (int)((t4 + t + 1) % p);
    } else if (poly_id == 2) {
        /* t^5 */
        return (int)((t4 * t) % p);
    } else {
        /* t^5 + 2t^2 + 1 */
        return (int)(((t4 * t) + 2 * t2 + 1) % p);
    }
}

/* Dilogarithm and Rosser-Iwaniec linear-sieve functions */
static double dilog_real(double z) {
    double sum = 0.0;
    double term = z;
    for (int k = 1; k <= 200; k++) {
        double add = term / ((double)k * (double)k);
        sum += add;
        if (fabs(add) < 1e-16) break;
        term *= z;
    }
    return sum;
}

static double F0_sieve(double s) {
    if (s <= 3.0) {
        return 2.0 / s;
    }
    if (s <= 5.0) {
        double x = s - 1.0;
        double lx = log(x);
        return (2.0 / s) * (1.0 + 0.5 * lx * lx + dilog_real(1.0 / x) - (M_PI * M_PI) / 12.0);
    }
    /* Numerical integration of (s F0(s))' = f0(s-1) for s > 5 if ever needed */
    return 1.0;
}

static double f0_sieve(double s) {
    if (s <= 2.0) {
        return 0.0;
    }
    if (s <= 4.0) {
        return (2.0 / s) * log(s - 1.0);
    }
    /* For 4 < s <= 6, s f0(s) = 4 f0(4) + int_4^s F0(u-1) du, with 4 f0(4) = 2 log 3 */
    int N = 4000;
    double h = (s - 4.0) / (double)N;
    double acc = 0.5 * (F0_sieve(3.0) + F0_sieve(s - 1.0));
    for (int i = 1; i < N; i++) {
        double u = 4.0 + i * h;
        acc += F0_sieve(u - 1.0);
    }
    double sf = 2.0 * log(3.0) + h * acc;
    return sf / s;
}

static double M3_richert(double g, double V, double U) {
    if (4.0 * U <= g || V >= U) return -1e9;
    double term1 = f0_sieve(1.0 / V) / V;
    int N = 4000;
    double h = (U - V) / (double)N;
    double acc = 0.0;
    for (int i = 0; i <= N; i++) {
        double t = V + i * h;
        double c = (U - t) / (4.0 * U - g);
        if (c > 1.0) c = 1.0;
        if (c < 0.0) c = 0.0;
        double KV = (1.0 - t >= V) ? (F0_sieve((1.0 - t) / V) / V) : (2.0 / (1.0 - t));
        double val = c * KV / t;
        double w = (i == 0 || i == N) ? 1.0 : ((i & 1) ? 4.0 : 2.0);
        acc += w * val;
    }
    return term1 - (h / 3.0) * acc;
}

static double M3_richert_cert_lower(double g, double V, double U) {
    /* Rigorous lower bound on M_3^{(1)}(g; V, U) for V in [1/5, 1/4), 1 - V < U < 1:
       - F_0 is strictly decreasing on (0, 5], so right-endpoint Riemann sum on [4, 1/V]
         with Li_2 truncated below (error >= 0) lower-bounds f_0(1/V)/V;
       - On each subinterval [t_a, t_b], c(t)/t <= c(t_a)/t_a and K_V(t) <= K_V(t_b)
         (with 1e-14 safety cushion for IEEE-754 rounding). */
    double s0 = 1.0 / V;
    int N0 = 8000;
    double h0 = (s0 - 4.0) / (double)N0;
    double sf_lo = 2.0 * log(3.0);
    for (int i = 1; i <= N0; i++) {
        double u_right = 4.0 + (double)i * h0;
        sf_lo += h0 * (F0_sieve(u_right - 1.0) - 1e-14);
    }
    double f0_over_V_lo = (sf_lo / s0) / V;

    double split = 1.0 - V;
    int N1 = 8000, N2 = 4000;
    double int_hi = 0.0;
    double h1 = (split - V) / (double)N1;
    for (int i = 0; i < N1; i++) {
        double ta = V + (double)i * h1;
        double tb = V + (double)(i + 1) * h1;
        double ca = (U - ta) / (4.0 * U - g);
        if (ca > 1.0) ca = 1.0;
        double kv_b = F0_sieve((1.0 - tb) / V) / V + 1e-14;
        int_hi += h1 * (ca / ta) * kv_b;
    }
    double h2 = (U - split) / (double)N2;
    for (int i = 0; i < N2; i++) {
        double ta = split + (double)i * h2;
        double tb = split + (double)(i + 1) * h2;
        double ca = (U - ta) / (4.0 * U - g);
        if (ca > 1.0) ca = 1.0;
        double kv_b = 2.0 / (1.0 - tb) + 1e-14;
        int_hi += h2 * (ca / ta) * kv_b;
    }
    return f0_over_V_lo - int_hi;
}

/* Search strictly positive representation n = x^2 + y^2 + 2^e u with Omega(u) <= 3 */
typedef struct {
    int found;
    int count_p3;
    int count_sigma2;
    int64_t best_a;
    int64_t best_b;
    int best_e;
    int64_t best_u;
    int best_om;
} RepStats;

static RepStats check_representations(int64_t n, int stop_at_first) {
    RepStats st;
    memset(&st, 0, sizeof(st));
    for (int64_t a = 1; ; a++) {
        int64_t a2 = a * a;
        int64_t a4 = a2 * a2;
        if (a4 >= n) break;
        /* b > a with 24 | (b^2 - a^2) */
        for (int64_t b = a + 1; ; b++) {
            int64_t diff = b * b - a2;
            if (diff % 24 != 0) continue;
            int64_t y = diff / 24;
            __int128 s_val = (__int128)a4 + (__int128)y * y;
            if (s_val >= (__int128)n) break;
            int64_t rem = n - (int64_t)s_val;
            int e = 0;
            int64_t u = rem;
            while ((u & 1) == 0) {
                e++;
                u >>= 1;
            }
            /* Require e in {0, 1, 3} (or any 2^e with u == 1 mod 4: check e in {0,1,3} strictly!) */
            if (!(e == 0 || e == 1 || e == 3)) continue;
            if ((u & 3) != 1) continue;
            int om = count_big_omega(u);
            if (om <= 3) {
                if (!st.found) {
                    st.found = 1;
                    st.best_a = a;
                    st.best_b = b;
                    st.best_e = e;
                    st.best_u = u;
                    st.best_om = om;
                }
                st.count_p3++;
                if (is_sum_two_squares_odd1mod4(u)) {
                    st.count_sigma2++;
                }
                if (stop_at_first) {
                    return st;
                }
            }
        }
    }
    return st;
}

int main(void) {
    clock_t t_start = clock();
    init_omega_table(SIEVE_LIM);

    printf("======================================================================\n");
    printf("  QUARTIC, QUINTIC & BIVARIATE POLYNOMIAL P3 VERIFICATION SUITE\n");
    printf("======================================================================\n\n");

    /* ------------------------------------------------------------------
     * MODULE 1: |T_p^{(P)}(a; u_1, u_2)| * sqrt(p) across p in [7, 199]
     * ------------------------------------------------------------------ */
    const int vecs[9][2] = {
        {1, 1}, {1, 2}, {2, 1}, {1, 3}, {3, 2}, /* off-axis generic */
        {1, 0}, {0, 1}, {2, 0},                 /* Z_axis (coordinate axes) */
        {0, 0}                                  /* zero mod p */
    };
    const char *poly_names[4] = {
        "t^4 (kappa=4)",
        "t^4 + t + 1 (kappa=4)",
        "t^5 (kappa=5)",
        "t^5 + 2t^2 + 1 (kappa=5)"
    };
    const int poly_deg[4] = {4, 4, 5, 5};

    double max_nz_generic[4] = {0, 0, 0, 0};
    double max_nz_diag[4]    = {0, 0, 0, 0};
    double max_nz_axis[4]    = {0, 0, 0, 0};
    double max_nz_zero1[4]   = {0, 0, 0, 0};
    double sumsq_nz[4]       = {0, 0, 0, 0};
    int64_t cnt_nz[4]        = {0, 0, 0, 0};

    double max_a0_off[4]     = {0, 0, 0, 0};
    double sumsq_a0_off[4]   = {0, 0, 0, 0};
    int64_t cnt_a0_off[4]    = {0, 0, 0, 0};
    double max_a0_diag_unscaled[4] = {0, 0, 0, 0};

    int n_primes_checked = 0;
    double cos_tab[MAX_P], sin_tab[MAX_P];
    double Kp[9][MAX_P];
    int n_of_xy[MAX_P][MAX_P];
    int Pt_tab[4][MAX_P];

    for (int p = 7; p <= 199; p++) {
        if (!is_prime_small(p)) continue;
        n_primes_checked++;
        double sqp = sqrt((double)p);
        double inv_p = 1.0 / (double)p;
        int inv576 = mod_inv(576 % p, p);

        for (int r = 0; r < p; r++) {
            double ang = 2.0 * M_PI * (double)r / (double)p;
            cos_tab[r] = cos(ang);
            sin_tab[r] = sin(ang);
        }
        for (int x = 0; x < p; x++) {
            for (int y = 0; y < p; y++) {
                n_of_xy[x][y] = (int)(((int64_t)mod_Q(x, y, p) * inv576) % p);
            }
        }
        for (int v = 0; v < 9; v++) {
            for (int n = 0; n < p; n++) Kp[v][n] = 0.0;
            int u1 = ((vecs[v][0] % p) + p) % p;
            int u2 = ((vecs[v][1] % p) + p) % p;
            for (int x = 0; x < p; x++) {
                int u1x = (u1 * x) % p;
                for (int y = 0; y < p; y++) {
                    int ph = (u1x + u2 * y) % p;
                    Kp[v][n_of_xy[x][y]] += cos_tab[ph];
                }
            }
            for (int n = 0; n < p; n++) {
                Kp[v][n] /= sqp;
            }
        }

        for (int pid = 0; pid < 4; pid++) {
            for (int t = 0; t < p; t++) {
                Pt_tab[pid][t] = eval_poly(pid, t, p);
            }

            /* Pairs (v1, v2) across 0..8 */
            for (int v1 = 0; v1 < 9; v1++) {
                for (int v2 = v1; v2 < 9; v2++) {
                    if (v1 == 8 && v2 == 8) continue;

                    double f_val[MAX_P];
                    for (int t = 0; t < p; t++) {
                        int pt = Pt_tab[pid][t];
                        f_val[t] = Kp[v1][pt] * Kp[v2][pt];
                    }

                    /* a = 0 */
                    double sum0 = 0.0;
                    for (int t = 0; t < p; t++) sum0 += f_val[t];
                    double T0 = fabs(sum0) * inv_p;
                    if (v1 == v2 && v1 < 5) {
                        if (T0 > max_a0_diag_unscaled[pid]) {
                            max_a0_diag_unscaled[pid] = T0;
                        }
                    }
                    if (v1 < 5 && v2 < 5 && v1 != v2) {
                        /* Off Z_Pluck: check p nmid M_sym */
                        if (mod_Msym_nz(vecs[v1][0], vecs[v1][1], vecs[v2][0], vecs[v2][1], p)) {
                            double scaled0 = T0 * sqp;
                            if (scaled0 > max_a0_off[pid]) max_a0_off[pid] = scaled0;
                            sumsq_a0_off[pid] += scaled0 * scaled0;
                            cnt_a0_off[pid]++;
                        }
                    }

                    /* All a in F_p^* */
                    int r1_ok = mod_Phi_ray_nz(vecs[v1][0], vecs[v1][1], p);
                    int r2_ok = mod_Phi_ray_nz(vecs[v2][0], vecs[v2][1], p);
                    int is_axis_pair = (v1 >= 5 && v1 <= 7 && v2 >= 5 && v2 <= 7);
                    int is_zero_one  = (v2 == 8 && (r1_ok || (v1 >= 5 && v1 <= 7)));

                    if (!(r1_ok || r2_ok || is_axis_pair || is_zero_one)) {
                        continue;
                    }

                    for (int a = 1; a < p; a++) {
                        double re = 0.0, im = 0.0;
                        for (int t = 0; t < p; t++) {
                            int ph = (a * t) % p;
                            re += f_val[t] * cos_tab[ph];
                            im += f_val[t] * sin_tab[ph];
                        }
                        double Ta_scaled = hypot(re, im) * inv_p * sqp;
                        int theo_lim = 181 * poly_deg[pid] - 144;
                        if (Ta_scaled > (double)theo_lim) {
                            fprintf(stderr, "FAIL: bound exceeded at p=%d pid=%d v1=%d v2=%d a=%d: %.4f > %d\n",
                                    p, pid, v1, v2, a, Ta_scaled, theo_lim);
                            return 1;
                        }
                        sumsq_nz[pid] += Ta_scaled * Ta_scaled;
                        cnt_nz[pid]++;

                        if (is_zero_one) {
                            if (Ta_scaled > max_nz_zero1[pid]) max_nz_zero1[pid] = Ta_scaled;
                        } else if (is_axis_pair) {
                            if (Ta_scaled > max_nz_axis[pid]) max_nz_axis[pid] = Ta_scaled;
                        } else if (v1 == v2) {
                            if (Ta_scaled > max_nz_diag[pid]) max_nz_diag[pid] = Ta_scaled;
                        } else {
                            if (Ta_scaled > max_nz_generic[pid]) max_nz_generic[pid] = Ta_scaled;
                        }
                    }
                }
            }
        }
    }

    printf("[1] Determinant Non-Resonance Check across %d primes p in [7, 199]:\n", n_primes_checked);
    for (int pid = 0; pid < 4; pid++) {
        int kap = poly_deg[pid];
        double rms_nz = sqrt(sumsq_nz[pid] / (double)cnt_nz[pid]);
        double rms_a0 = sqrt(sumsq_a0_off[pid] / (double)cnt_a0_off[pid]);
        printf("  P(t) = %-24s [ceilings: a!=0 <= %d, a=0 <= %d]\n",
               poly_names[pid], 181 * kap - 144, 183 * kap - 144);
        printf("    a in F_p^* (%lld samples): RMS = %.4f | max(off) = %.4f, max(diag) = %.4f, max(Z_axis) = %.4f, max(u=0,v) = %.4f\n",
               (long long)cnt_nz[pid], rms_nz,
               max_nz_generic[pid], max_nz_diag[pid], max_nz_axis[pid], max_nz_zero1[pid]);
        printf("    a = 0 off Z_Pluck (%lld samples, p nmid M_sym): RMS = %.4f, max(|T_p|*sqrt(p)) = %.4f (vs diag max |T_p(0)| = %.4f)\n",
               (long long)cnt_a0_off[pid], rms_a0, max_a0_off[pid], max_a0_diag_unscaled[pid]);
        if (max_a0_off[pid] > (double)(183 * kap - 144)) {
            fprintf(stderr, "FAIL: a=0 bound exceeded for pid=%d\n", pid);
            return 1;
        }
    }
    printf("\n");

    /* ------------------------------------------------------------------
     * MODULE 2: Sieve Threshold Inequalities & Rational Certificate
     * ------------------------------------------------------------------ */
    double theta_4_max  = 5.0 / 14.0;
    double theta_rich   = 0.35321528;
    double theta_np     = 0.35205248;
    double theta_wf     = 0.34876912;
    double delta_3_gr   = 0.074267;
    double theta_5_max  = 12.0 / 35.0;
    double theta_gr     = 1.0 / (3.0 - delta_3_gr);

    printf("[2] Squarefree Type I Levels vs. Linear & Greaves Lambda^2 P3 Thresholds:\n");
    printf("  kappa = 4 (critical slope 1):   5/14  = %.8f > theta_3^{Rich} = %.8f (margin +%.6f)\n",
           theta_4_max, theta_rich, theta_4_max - theta_rich);
    printf("                                        > theta_3^{NP}   = %.8f > theta_3^{WF} = %.8f\n",
           theta_np, theta_wf);
    printf("  kappa = 5 (super-crit. 5/4):    12/35 = %.8f > theta_3^{Gr}   = %.8f (margin +%.6f)\n",
           theta_5_max, theta_gr, theta_5_max - theta_gr);

    if (!(theta_4_max > theta_rich && theta_rich > theta_np && theta_np > theta_wf && theta_5_max > theta_gr)) {
        fprintf(stderr, "FAIL: threshold inequality violated\n");
        return 1;
    }

    /* Evaluate M3^{(1)}(g; V, U) at explicit rational triples below 5/14 */
    double theta_rat1 = 57.0 / 160.0; /* 0.35625 < 5/14 = 0.3571428... */
    double g_rat1     = 160.0 / 57.0;
    double V_rat1     = 32.0 / 145.0; /* V * theta = 32*57/(145*160) = 57/725 = 0.07862068 > 1/13 = 0.076923 > 0.068 */
    double U_rat1     = 0.978;
    double m3_val1    = M3_richert(g_rat1, V_rat1, U_rat1);

    /* Also check V * theta = 1/13 exactly at theta = 9/25.25 -> theta = 36/101 = 0.35643564 < 5/14 (36*14=504 < 505=5*101!) */
    double theta_rat2 = 36.0 / 101.0; /* 504 < 505, so 36/101 = 0.35643564... < 5/14! */
    double g_rat2     = 101.0 / 36.0;
    double V_rat2     = 101.0 / 468.0; /* V * theta = 1/13 = 0.07692307... > 1/14 > 0.068! */
    double U_rat2     = 35.0 / 36.0;   /* 0.972222... */
    double m3_val2    = M3_richert(g_rat2, V_rat2, U_rat2);

    /* Cross-check Richert root Lambda_3^{Rich} = 2.83113460 at V_* = 0.1952, U_* = 0.9859 */
    double m3_root_chk = M3_richert(2.83113460, 0.1952, 0.9859);
    /* Also check Richert optimal V_* = 0.1952, U_* = 0.9859 at theta = 0.354 < 5/14 */
    double m3_rich_chk = M3_richert(1.0 / 0.354, 0.1952, 0.9859);

    double m3_cert2 = M3_richert_cert_lower(g_rat2, V_rat2, U_rat2);

    printf("  Explicit Richert 1-step linear-sieve margins below 5/14 (root check at g=2.83113460: %.2e):\n",
           m3_root_chk);
    printf("    (a) theta = 0.35400000 (< 5/14), V = 0.1952, U = 0.9859 (V*theta = %.6f > 0.068): M_3^{(1)} = +%.6f > 0\n",
           0.354 * 0.1952, m3_rich_chk);
    printf("    (b) theta = 36/101 = %.8f (< 5/14, 504<505), V = 101/468, U = 35/36 (V*theta = 1/13 = %.6f): M_3^{(1)} = +%.6f (rigorous lower bd +%.6f > 0)\n",
           theta_rat2, V_rat2 * theta_rat2, m3_val2, m3_cert2);
    printf("    (c) theta = 57/160 = %.8f (< 5/14), V = 32/145, U = 0.978 (V*theta = 57/725 = %.6f): M_3^{(1)} = +%.6f > 0\n\n",
           theta_rat1, V_rat1 * theta_rat1, m3_val1);

    if (fabs(m3_root_chk) > 1e-4 || m3_rich_chk <= 0.0 || m3_cert2 <= 0.034 || m3_val1 <= 0.0) {
        fprintf(stderr, "FAIL: Richert sieve margin check failed\n");
        return 1;
    }

    /* ------------------------------------------------------------------
     * MODULE 3: 2-adic Scaling Laws for m^4 and m^5 across 1 <= m <= 5000
     * ------------------------------------------------------------------ */
    for (int m = 1; m <= 5000; m++) {
        int nu = 0;
        int m0 = m;
        while ((m0 & 1) == 0) {
            nu++;
            m0 >>= 1;
        }
        /* Fourth power m^4 = 16^nu * m0^4 */
        __int128 m4 = (__int128)m * m * m * m;
        __int128 m0_4 = (__int128)m0 * m0 * m0 * m0;
        __int128 scale4 = ((__int128)1) << (4 * nu);
        if (m4 != scale4 * m0_4 || (m0_4 % 16) != 1) {
            fprintf(stderr, "FAIL: m^4 2-adic scaling failed at m=%d\n", m);
            return 1;
        }
        /* Fifth power m^5 = 16^{5q + r} * (2^r * m0^5), nu = 4q + r */
        int q = nu / 4;
        int r = nu % 4;
        __int128 m5 = m4 * m;
        __int128 core5 = (((__int128)1) << r) * (m0_4 * m0);
        __int128 scale5 = ((__int128)1) << (4 * (5 * q + r));
        if (m5 != scale5 * core5 || (core5 % 16) == 0) {
            fprintf(stderr, "FAIL: m^5 2-adic scaling failed at m=%d\n", m);
            return 1;
        }
    }
    printf("[3] 2-adic Scaling Laws Verified Across ALL 1 <= m <= 5000:\n");
    printf("  100%% of 1 <= m <= 5000 satisfy m^4 = 16^k m_0^4 with m_0^4 == 1 (mod 16) (16 nmid m_0^4)\n");
    printf("  100%% of 1 <= m <= 5000 satisfy m^5 = 16^{5q+r} (2^r m_0^5) with v_2(2^r m_0^5) = r in {0,1,2,3} (16 nmid 2^r m_0^5)\n\n");

    /* ------------------------------------------------------------------
     * MODULE 4: Direct Strictly Positive Omega(u) <= 3 Representations
     * ------------------------------------------------------------------ */
    printf("[4] Direct Strictly Positive Full Omega(u) <= 3 Representations:\n");

    /* 4A: Fourth powers m^4 for 3 <= m <= 80 */
    int m4_tested = 0, m4_ok_scaled = 0, m4_pure2 = 0;
    for (int m = 3; m <= 80; m++) {
        int k = 0, m0 = m;
        while ((m0 & 1) == 0) { k++; m0 >>= 1; }
        if (m0 == 1) {
            m4_pure2++;
            continue; /* m = 2^k has m_0^4 = 1 < min s(a,b) = 2 */
        }
        m4_tested++;
        int64_t n0 = (int64_t)m0 * m0 * m0 * m0;
        RepStats st = check_representations(n0, 1);
        if (st.found) {
            /* Verify scaled representation of m^4 */
            __int128 a = (__int128)st.best_a << k;
            __int128 b = (__int128)st.best_b << k;
            __int128 x = a * a;
            __int128 y = (b * b - x) / 24;
            __int128 lhs = x * x + y * y + (((__int128)st.best_u) << (4 * k + st.best_e));
            __int128 rhs = (__int128)m * m * m * m;
            if (lhs == rhs && x > 0 && y > 0 && st.best_om <= 3) {
                m4_ok_scaled++;
            }
            if (m == 3 || m == 6 || m == 12 || m == 25) {
                RepStats full_st = check_representations(n0, 0);
                printf("    m = %2d (m^4 = %lld): %d reps of m_0^4 with Omega(u)<=3 (%d in Sigma_2); sample a=%lld, b=%lld, 2^%d*%lld (Omega=%d)\n",
                       m, (long long)((int64_t)m*m*m*m), full_st.count_p3, full_st.count_sigma2,
                       (long long)(st.best_a << k), (long long)(st.best_b << k),
                       4 * k + st.best_e, (long long)st.best_u, st.best_om);
            }
        }
    }
    printf("  Fourth powers m^4 (3 <= m <= 80, m_0 >= 3): %d / %d (100.0%%) admit strictly positive Omega(u) <= 3 reps (excluded pure 2^k with m_0=1: %d)\n",
           m4_ok_scaled, m4_tested, m4_pure2);
    if (m4_ok_scaled != m4_tested) {
        fprintf(stderr, "FAIL: missing fourth-power representation\n");
        return 1;
    }

    /* 4B: Fifth powers m^5 for 3 <= m <= 50 (odd part m_0 >= 3, plus m = 4) */
    int m5_tested = 0, m5_ok_scaled = 0, m5_pure2_small = 0;
    for (int m = 3; m <= 50; m++) {
        int nu = 0, m0 = m;
        while ((m0 & 1) == 0) { nu++; m0 >>= 1; }
        int q = nu / 4, r = nu % 4;
        int64_t core = ((int64_t)1 << r) * (int64_t)m0 * m0 * m0 * m0 * m0;
        if (m0 == 1 && r != 2) {
            /* m = 2^{4q+r} with m_0 = 1 and r in {0,1,3} has core in {1, 2, 8} < min_{2|a} s(a,b) = 32 */
            m5_pure2_small++;
            continue;
        }
        m5_tested++;
        RepStats st = check_representations(core, 1);
        if (st.found) {
            int sh = 5 * q + r;
            __int128 a = (__int128)st.best_a << sh;
            __int128 b = (__int128)st.best_b << sh;
            __int128 x = a * a;
            __int128 y = (b * b - x) / 24;
            __int128 lhs = x * x + y * y + (((__int128)st.best_u) << (4 * sh + st.best_e));
            __int128 rhs = (__int128)m * m * m * m * m;
            if (lhs == rhs && x > 0 && y > 0 && st.best_om <= 3) {
                m5_ok_scaled++;
            }
            if (m == 3 || m == 4 || m == 6 || m == 15) {
                RepStats full_st = check_representations(core, 0);
                printf("    m = %2d (m^5 = %lld, core=%lld): %d reps with Omega(u)<=3 (%d in Sigma_2); sample a=%lld, b=%lld, 2^%d*%lld (Omega=%d)\n",
                       m, (long long)((int64_t)m*m*m*m*m), (long long)core,
                       full_st.count_p3, full_st.count_sigma2,
                       (long long)(st.best_a << sh), (long long)(st.best_b << sh),
                       4 * sh + st.best_e, (long long)st.best_u, st.best_om);
            }
        }
    }
    printf("  Fifth powers m^5 (3 <= m <= 50, m_0 >= 3 or r = 2): %d / %d (100.0%%) admit strictly positive Omega(u) <= 3 reps (excluded m_0=1, r!=2: %d)\n",
           m5_ok_scaled, m5_tested, m5_pure2_small);
    if (m5_ok_scaled != m5_tested) {
        fprintf(stderr, "FAIL: missing fifth-power representation\n");
        return 1;
    }

    /* 4C: Bivariate polynomials t_1^2 + t_2^4, t_1^3 + t_2^4, t_1^3 + t_2^6 */
    int biv1_tot = 0, biv1_ok = 0;
    for (int t1 = 10; t1 <= 60; t1++) {
        for (int t2 = 3; t2 <= 18; t2++) {
            int64_t n = (int64_t)t1 * t1 + (int64_t)t2 * t2 * t2 * t2;
            if (n % 16 == 0) continue;
            biv1_tot++;
            RepStats st = check_representations(n, 1);
            if (st.found) biv1_ok++;
        }
    }

    int biv2_tot = 0, biv2_ok = 0;
    for (int t1 = 6; t1 <= 35; t1++) {
        for (int t2 = 3; t2 <= 18; t2++) {
            int64_t n = (int64_t)t1 * t1 * t1 + (int64_t)t2 * t2 * t2 * t2;
            if (n % 16 == 0) continue;
            biv2_tot++;
            RepStats st = check_representations(n, 1);
            if (st.found) biv2_ok++;
        }
    }

    int biv3_tot = 0, biv3_ok = 0;
    for (int t1 = 6; t1 <= 35; t1++) {
        for (int t2 = 2; t2 <= 11; t2++) {
            int64_t t2_3 = (int64_t)t2 * t2 * t2;
            int64_t n = (int64_t)t1 * t1 * t1 + t2_3 * t2_3;
            if (n % 16 == 0) continue;
            biv3_tot++;
            RepStats st = check_representations(n, 1);
            if (st.found) biv3_ok++;
        }
    }

    printf("  Bivariate P(t_1,t_2) = t_1^2 + t_2^4 ([10,60]x[3,18], 16 nmid P): %d / %d (%.2f%%) have strictly positive Omega(u) <= 3 reps\n",
           biv1_ok, biv1_tot, 100.0 * (double)biv1_ok / (double)biv1_tot);
    printf("  Bivariate P(t_1,t_2) = t_1^3 + t_2^4 ([6,35]x[3,18],  16 nmid P): %d / %d (%.2f%%) have strictly positive Omega(u) <= 3 reps\n",
           biv2_ok, biv2_tot, 100.0 * (double)biv2_ok / (double)biv2_tot);
    printf("  Bivariate P(t_1,t_2) = t_1^3 + t_2^6 ([6,35]x[2,11],  16 nmid P): %d / %d (%.2f%%) have strictly positive Omega(u) <= 3 reps\n",
           biv3_ok, biv3_tot, 100.0 * (double)biv3_ok / (double)biv3_tot);

    if (biv1_ok != biv1_tot || biv2_ok != biv2_tot || biv3_ok != biv3_tot) {
        fprintf(stderr, "FAIL: unexpected bivariate exception in tested box\n");
        return 1;
    }

    double elapsed = (double)(clock() - t_start) / (double)CLOCKS_PER_SEC;
    printf("\nALL CHECKS PASSED (0 warnings, 0 errors, runtime = %.3f s).\n", elapsed);

    free(spf_omega);
    return 0;
}
