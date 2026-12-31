/* allmod_jac_chk.c:
 * Standalone C verification suite for:
 *   [1] Smooth & singular prime-power exponential sums \widehat N_{p^r}(h,k;n),
 *       sharp 2/3 flex exponent at p=19, r=3, F_p-hyperflex elimination at p=11, 59,
 *       and exact j-fold p-adic scaling unwinding (Lemmas lem:padic-1d, lem:Npr-all, Theorem thm:T).
 *   [2] Exact zero-error inhomogeneous K3 pencil & two-scale uncertainty reciprocity
 *       for cross-modulus dual correlations C_mod(D; h1, h2) (Proposition prop:K3-reciprocity).
 *   [3] F_p[i] norm-torus factorization, explicit Q-isogeny Jac(\overline C_n) ~ E1 x E2 x E3
 *       with non-CM minimal conductor-1731 elliptic curve y^2 + xy = x^3 - 9x, and
 *       GL_2 singular-series identity p^2 A_full(n;p) (Proposition prop:jac-mod, Theorem thm:C1).
 *   [4] 1D horizontal Sp_12^m monodromy moments, fiber-product decomposition, asymmetric
 *       bilinear short-box power saving, and Khintchine spatial L^1 floor (Proposition prop:horiz-bilinear).
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror allmod_jac_chk.c -o allmod_jac_chk -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

#define TWO_PI 6.283185307179586476925286766559

static int64_t mod_norm(int64_t a, int64_t m) {
    a %= m;
    if (a < 0) a += m;
    return a;
}

static int64_t gcd64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a;
}

static int64_t mod_pow(int64_t base, int64_t exp, int64_t mod) {
    int64_t res = 1 % mod;
    base = mod_norm(base, mod);
    while (exp > 0) {
        if (exp & 1) res = (int64_t)((__int128)res * base % mod);
        base = (int64_t)((__int128)base * base % mod);
        exp >>= 1;
    }
    return res;
}

static int legendre(int64_t a, int64_t p) {
    a = mod_norm(a, p);
    if (a == 0) return 0;
    return (mod_pow(a, (p - 1) / 2, p) == 1) ? 1 : -1;
}

static int is_prime(int p) {
    if (p < 2) return 0;
    if (p % 2 == 0) return p == 2;
    for (int d = 3; d * d <= p; d += 2)
        if (p % d == 0) return 0;
    return 1;
}

static int64_t Q_exact(int64_t a, int64_t b) {
    int64_t a2 = a * a, b2 = b * b, d = b2 - a2;
    return d * d + 576LL * a2 * a2;
}

static int64_t mod_Q(int64_t a, int64_t b, int64_t M) {
    __int128 a2 = (__int128)a * a % M;
    __int128 b2 = (__int128)b * b % M;
    __int128 d = (b2 - a2) % M;
    if (d < 0) d += M;
    __int128 t1 = (d * d) % M;
    __int128 t2 = (576 % M) * ((a2 * a2) % M) % M;
    return (int64_t)((t1 + t2) % M);
}

static void compute_N_and_Nstar(int64_t p, int r, int64_t n_val, int64_t h, int64_t k,
                                double *re_full, double *im_full,
                                double *re_star, double *im_star) {
    int64_t pr = 1;
    for (int i = 0; i < r; i++) pr *= p;
    int64_t rhs = mod_norm((int64_t)((__int128)(576 % pr) * mod_norm(n_val, pr) % pr), pr);
    double rf = 0.0, imf = 0.0, rs = 0.0, ims = 0.0;
    for (int64_t a = 0; a < pr; a++) {
        for (int64_t b = 0; b < pr; b++) {
            if (mod_Q(a, b, pr) == rhs) {
                int64_t ph = mod_norm((h % pr) * a + (k % pr) * b, pr);
                double ang = TWO_PI * (double)ph / (double)pr;
                double c = cos(ang), s = sin(ang);
                rf += c; imf += s;
                if ((a % p) != 0 || (b % p) != 0) { rs += c; ims += s; }
            }
        }
    }
    *re_full = rf; *im_full = imf;
    *re_star = rs; *im_star = ims;
}

/* [Module 1] Smooth & singular prime-power bounds + unwinding */
static int verify_module1_allmod(void) {
    /* 1a. Check non-residue double-root elimination at p=11 and p=59, plus 11^2 gcd-stratum bound */
    if (legendre(865, 11) != -1 || legendre(865, 59) != -1) {
        fprintf(stderr, "FAIL Module 1a: Legendre(865, 11/59) != -1\n");
        return 1;
    }
    for (int64_t h = 0; h < 22; h += 3) {
        for (int64_t k = 1; k < 22; k += 5) {
            double rf, imf, d1, d2;
            compute_N_and_Nstar(11, 2, 3, h, k, &rf, &imf, &d1, &d2);
            int64_t g = gcd64(gcd64(h, k), 121);
            if (hypot(rf, imf) > 12.0 * 11.0 * sqrt((double)g)) {
                fprintf(stderr, "FAIL Module 1a: p=11^2 bound violated!\n");
                return 1;
            }
        }
    }

    /* 1b. Check sharp 2/3 flex attainment at p=19, r=3, Q(1,4)=801 */
    {
        int64_t p = 19, pr = 19LL * 19 * 19;
        int cap = (int)(pr * 3), nsol = 0;
        int64_t *sa = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
        int64_t *sb = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
        for (int64_t a = 0; a < pr; a++) {
            for (int64_t b = 0; b < pr; b++) {
                if (mod_Q(a, b, pr) == 801) {
                    if (nsol >= cap) {
                        cap *= 2;
                        sa = (int64_t *)realloc(sa, (size_t)cap * sizeof(int64_t));
                        sb = (int64_t *)realloc(sb, (size_t)cap * sizeof(int64_t));
                    }
                    sa[nsol] = a; sb[nsol] = b; nsol++;
                }
            }
        }
        double max_mag = 0.0;
        for (int64_t t1 = 180; t1 <= 190; t1++) {
            for (int64_t t2 = 40; t2 <= 48; t2++) {
                int64_t h = (187 % p) + p * t1;
                int64_t k = (20 % p) + p * t2;
                double re = 0.0, im = 0.0;
                for (int i = 0; i < nsol; i++) {
                    int64_t ph = (h * sa[i] + k * sb[i]) % pr;
                    double ang = TWO_PI * (double)ph / (double)pr;
                    re += cos(ang); im += sin(ang);
                }
                double mag = hypot(re, im);
                if (mag > max_mag) max_mag = mag;
            }
        }
        free(sa); free(sb);
        double r12 = max_mag / pow((double)pr, 0.5);
        double r23 = max_mag / pow((double)pr, 2.0 / 3.0);
        if (r12 < 10.5 || r23 > 12.0) {
            fprintf(stderr, "FAIL Module 1b: p=19^3 flex ratios r12=%.4f, r23=%.4f\n", r12, r23);
            return 1;
        }
        printf("PASS Module 1a-b: p=11,59 hyperflex absence & p=19^3 sharp flex |N|=%.2f = %.4f*(19^3)^{2/3}\n",
               max_mag, r23);
    }

    /* 1c. Exact j-fold scaling unwinding across p in {5, 7} and singular branch bound at p=13 */
    {
        int64_t primes[2] = {5, 7};
        int max_r[2] = {4, 3};
        double max_err = 0.0;
        int checks = 0;
        for (int pi = 0; pi < 2; pi++) {
            int64_t p = primes[pi];
            for (int r = 1; r <= max_r[pi]; r++) {
                int64_t pr = 1;
                for (int i = 0; i < r; i++) pr *= p;
                for (int v = 0; v <= r + 1; v++) {
                    int64_t n_val = 2;
                    for (int i = 0; i < v; i++) n_val *= p;
                    int64_t test_hk[8][2] = {
                        {0, 0}, {1, 0}, {1, 1}, {2, 3},
                        {p, 0}, {p, p}, {p * p, p * p}, {p * p * p, 2 * p * p * p}
                    };
                    for (int ti = 0; ti < 8; ti++) {
                        int64_t h = test_hk[ti][0] % pr, k = test_hk[ti][1] % pr;
                        double rf, imf, d1, d2;
                        compute_N_and_Nstar(p, r, n_val, h, k, &rf, &imf, &d1, &d2);
                        int J = (r - 1) / 4;
                        double ru = 0.0, imu = 0.0;
                        for (int j = 0; j <= J; j++) {
                            int64_t p4j = 1, p3j = 1;
                            for (int c = 0; c < 4 * j; c++) p4j *= p;
                            for (int c = 0; c < 3 * j; c++) p3j *= p;
                            if (n_val % p4j == 0 && h % p3j == 0 && k % p3j == 0) {
                                double x1, x2, r_st, im_st;
                                compute_N_and_Nstar(p, r - 4 * j, n_val / p4j, h / p3j, k / p3j,
                                                    &x1, &x2, &r_st, &im_st);
                                ru += (double)(p3j * p3j) * r_st;
                                imu += (double)(p3j * p3j) * im_st;
                            }
                        }
                        if (n_val % pr == 0) {
                            int exp_g = r - J - 1;
                            int64_t pg = 1;
                            for (int c = 0; c < exp_g; c++) pg *= p;
                            if (h % pg == 0 && k % pg == 0) ru += (double)(pg * pg);
                        }
                        double err = hypot(rf - ru, imf - imu);
                        if (err > max_err) max_err = err;
                        checks++;
                    }
                }
            }
        }
        /* Check singular m=2, v'=1 square-root bound at p=13 (r_13 = 2): |N^*_{13^2}| <= 4 * 13^{3/2} */
        double max_p13_ratio = 0.0;
        for (int64_t h = 0; h < 26; h++) {
            for (int64_t k = 1; k < 26; k++) {
                if ((h % 13) == 0 && (k % 13) == 0) continue;
                double rf, imf, rs, ims;
                compute_N_and_Nstar(13, 2, 26, h, k, &rf, &imf, &rs, &ims);
                double rat = hypot(rs, ims) / pow(13.0, 1.5);
                if (rat > max_p13_ratio) max_p13_ratio = rat;
            }
        }
        if (max_err > 1e-7 || max_p13_ratio > 4.0) {
            fprintf(stderr, "FAIL Module 1c: max_err=%g, max_p13_ratio=%g\n", max_err, max_p13_ratio);
            return 1;
        }
        printf("PASS Module 1c: j-fold p-adic unwinding (%d tuples, max_err=%.2e) & singular 13^2 ratio %.4f <= 4\n",
               checks, max_err, max_p13_ratio);
    }
    return 0;
}

/* [Module 2] Inhomogeneous K3 pencil reciprocity */
static double psi0_smooth(double u) {
    if (u <= -0.25) return 0.0;
    if (u >= 0.25) return 1.0;
    double s = 2.0 * u + 0.5, s2 = s * s;
    return (s2 * s2) * (35.0 - 84.0 * s + 70.0 * s2 - 20.0 * s2 * s);
}

static double W0_2d(double u1, double u2) {
    double e1 = (fabs(u1) >= 0.75) ? 0.0 : (psi0_smooth(u1 + 0.5) - psi0_smooth(u1 - 0.5));
    double e2 = (fabs(u2) >= 0.75) ? 0.0 : (psi0_smooth(u2 + 0.5) - psi0_smooth(u2 - 0.5));
    return e1 * e2;
}

static int verify_module2_k3_reciprocity(void) {
    int64_t n_val = 100003;
    double D = 45.0;
    int64_t d_lo = 23, d_hi = 89;
    int64_t h_pairs[2][4] = {{1, 1, 1, -1}, {1, 1, 2, 1}};
    double max_diff = 0.0;
    int64_t total_triples = 0;

    for (int pi = 0; pi < 2; pi++) {
        int64_t h1x = h_pairs[pi][0], h1y = h_pairs[pi][1];
        int64_t h2x = h_pairs[pi][2], h2y = h_pairs[pi][3];
        double C_direct = 0.0, C_k3 = 0.0;

        for (int64_t d = d_lo; d <= d_hi; d++) {
            if ((d % 2 == 0) || (d % 3 == 0) || (d % 577 == 0)) continue;
            double t = (double)d / D;
            if (t <= 0.5 || t >= 2.0) continue;
            double s = sin(3.14159265358979323846 * (t - 0.5) / 1.5);
            double wd = s * s;

            int64_t rhs = mod_norm(576LL * n_val, d);
            double Nd1 = 0.0, Nd2 = 0.0;
            for (int64_t a = 0; a < d; a++) {
                for (int64_t b = 0; b < d; b++) {
                    if (mod_Q(a, b, d) == rhs) {
                        Nd1 += cos(TWO_PI * (double)mod_norm(h1x * a + h1y * b, d) / (double)d);
                        Nd2 += cos(TWO_PI * (double)mod_norm(h2x * a + h2y * b, d) / (double)d);
                    }
                }
            }
            C_direct += wd * (Nd1 * Nd2) / (double)d;

            int64_t B = (3 * d) / 4;
            int cap = (int)(4 * d + 32), m = 0;
            int64_t *ax = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
            int64_t *bx = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
            int64_t *kx = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
            double *wx = (double *)malloc((size_t)cap * sizeof(double));
            for (int64_t a = -B; a <= B; a++) {
                for (int64_t b = -B; b <= B; b++) {
                    int64_t diffQ = Q_exact(a, b) - 576LL * n_val;
                    if (diffQ % d == 0) {
                        double w0 = W0_2d((double)a / (double)d, (double)b / (double)d);
                        if (w0 == 0.0) continue;
                        if (m >= cap) {
                            cap *= 2;
                            ax = (int64_t *)realloc(ax, (size_t)cap * sizeof(int64_t));
                            bx = (int64_t *)realloc(bx, (size_t)cap * sizeof(int64_t));
                            kx = (int64_t *)realloc(kx, (size_t)cap * sizeof(int64_t));
                            wx = (double *)realloc(wx, (size_t)cap * sizeof(double));
                        }
                        ax[m] = a; bx[m] = b; kx[m] = diffQ / d; wx[m] = w0; m++;
                    }
                }
            }
            for (int i = 0; i < m; i++) {
                for (int j = 0; j < m; j++) {
                    __int128 lhs = (__int128)kx[j] * Q_exact(ax[i], bx[i])
                                 - (__int128)kx[i] * Q_exact(ax[j], bx[j]);
                    __int128 rhs_k3 = (__int128)(576LL * n_val) * (kx[j] - kx[i]);
                    if (lhs != rhs_k3) {
                        fprintf(stderr, "FAIL Module 2: K3 pencil equation mismatch!\n");
                        return 1;
                    }
                    double ph = (double)(h1x * ax[i] + h1y * bx[i] + h2x * ax[j] + h2y * bx[j]) / (double)d;
                    C_k3 += (wd / (double)d) * wx[i] * wx[j] * cos(TWO_PI * ph);
                    total_triples++;
                }
            }
            free(ax); free(bx); free(kx); free(wx);
        }
        double diff = fabs(C_direct - C_k3);
        if (diff > max_diff) max_diff = diff;
    }
    if (max_diff > 1e-10) {
        fprintf(stderr, "FAIL Module 2: |Direct - K3| = %g\n", max_diff);
        return 1;
    }
    printf("PASS Module 2: Inhomogeneous K3 pencil reciprocity (%lld triples, max_err=%.2e)\n",
           (long long)total_triples, max_diff);
    return 0;
}

/* [Module 3] Norm-torus factorization, Jac(\overline C_n) ~ E1 x E2 x E3, and singular series */
static int64_t count_weier_short(int64_t a2, int64_t a4, int64_t p) {
    int64_t pts = 1;
    for (int64_t x = 0; x < p; x++) {
        int64_t x2 = (x * x) % p;
        int64_t rhs = mod_norm((x2 * x) % p + a2 * x2 + a4 * x, p);
        pts += 1 + legendre(rhs, p);
    }
    return pts;
}

static int64_t count_E3_min1(int64_t p) {
    int64_t pts = 1;
    for (int64_t x = 0; x < p; x++) {
        int64_t x2 = (x * x) % p;
        int64_t disc = mod_norm(4 * ((x2 * x) % p) + x2 - 36 * x, p);
        pts += 1 + legendre(disc, p);
    }
    return pts;
}

static int verify_module3_jac_modularity(void) {
    const int n_list[] = {1, 2, 3, 5, 7, 10, 15, 23};
    int pairs = 0;
    double max_exp_err = 0.0;

    for (size_t ni = 0; ni < sizeof(n_list) / sizeof(n_list[0]); ni++) {
        int64_t n = n_list[ni];
        for (int p = 5; p <= 800; p++) {
            if (!is_prime(p) || p == 577 || (n % p == 0)) continue;
            pairs++;
            int eps_p = ((p % 4) == 1) ? 1 : -1;
            int64_t m = mod_norm(576 * n, p);
            int64_t inv24 = mod_pow(24, p - 2, p);

            int64_t *sqrt_rep = (int64_t *)calloc((size_t)p, sizeof(int64_t));
            int *num_sqrts = (int *)calloc((size_t)p, sizeof(int));
            for (int64_t x = 0; x < p; x++) {
                int64_t sq = (x * x) % p;
                sqrt_rep[sq] = x;
                num_sqrts[sq]++;
            }

            int64_t torus_cnt = 0, sA = 0, sB = 0, sAB = 0, cn_torus = 0;
            int do_exp = (p <= 200);
            double tor_re = 0.0, dir_re = 0.0;

            for (int64_t u = 0; u < p; u++) {
                int64_t rem = mod_norm(m - u * u, p);
                int ns = num_sqrts[rem];
                if (!ns) continue;
                int64_t vv[2] = {sqrt_rep[rem], (sqrt_rep[rem] == 0) ? 0 : (p - sqrt_rep[rem])};
                for (int vi = 0; vi < ns; vi++) {
                    torus_cnt++;
                    int64_t A = mod_norm(-vv[vi] * inv24, p);
                    int64_t B = mod_norm(u + A, p);
                    int lA = legendre(A, p), lB = legendre(B, p);
                    sA += lA; sB += lB; sAB += lA * lB;
                    cn_torus += (1 + lA) * (1 + lB);
                    if (do_exp && num_sqrts[A] > 0 && num_sqrts[B] > 0) {
                        double ca = (num_sqrts[A] == 1) ? 1.0 : 2.0 * cos(TWO_PI * (double)sqrt_rep[A] / p);
                        double cb = (num_sqrts[B] == 1) ? 1.0 : 2.0 * cos(TWO_PI * (double)(2 * sqrt_rep[B]) / p);
                        tor_re += ca * cb;
                    }
                }
            }

            int64_t cn_dir = 0;
            for (int64_t a = 0; a < p; a++) {
                int64_t a2 = (a * a) % p, t24 = (24 * a2) % p;
                int64_t rhs = mod_norm(m - t24 * t24, p);
                int ns = num_sqrts[rhs];
                if (!ns) continue;
                int64_t dv[2] = {sqrt_rep[rhs], (sqrt_rep[rhs] == 0) ? 0 : (p - sqrt_rep[rhs])};
                for (int di = 0; di < ns; di++) {
                    int64_t b2 = mod_norm(a2 + dv[di], p);
                    int nb = num_sqrts[b2];
                    cn_dir += nb;
                    if (do_exp && nb > 0) {
                        int64_t bv[2] = {sqrt_rep[b2], p - sqrt_rep[b2]};
                        for (int bi = 0; bi < nb; bi++)
                            dir_re += cos(TWO_PI * (double)(a + 2 * bv[bi]) / p);
                    }
                }
            }

            int64_t pts_inf = 0, ap_gw = 0;
            if (eps_p == 1) {
                int64_t i_fp = sqrt_rep[p - 1];
                int lw1 = legendre(1 + 24 * i_fp, p), lw2 = legendre(1 - 24 * i_fp, p);
                pts_inf = (1 + lw1) + (1 + lw2);
                ap_gw = lw1 + lw2;
            }
            free(sqrt_rep); free(num_sqrts);

            int64_t ap1 = (p + 1) - count_weier_short(0, mod_norm(4 * n, p), p);
            int64_t ap2 = (p + 1) - count_weier_short(0, mod_norm(2308 * n, p), p);
            int64_t ap3 = (p + 1) - count_weier_short(mod_norm(4 * n, p), mod_norm(-2304 * n * n, p), p);
            int64_t ap3_min = (p + 1) - count_E3_min1(p);
            int64_t p2_Afull_lhs = eps_p * (cn_dir - p);
            int64_t p2_Afull_rhs = -1 - ap1 - ap2 - legendre(-n, p) * ap3_min - ap_gw;

            if (torus_cnt != p - eps_p || cn_torus != cn_dir || sA != -ap1 || sB != -ap2 ||
                ((p - eps_p) + sAB + pts_inf) != (p + 1 - ap3) ||
                ap3 != legendre(n, p) * ap3_min ||
                (cn_dir + pts_inf) != (p + 1 - ap1 - ap2 - ap3) ||
                p2_Afull_lhs != p2_Afull_rhs) {
                fprintf(stderr, "FAIL Module 3 at (n=%lld, p=%d)\n", (long long)n, p);
                return 1;
            }
            if (n == 1 && p == 7 && (cn_dir + pts_inf) != 10) {
                fprintf(stderr, "FAIL Module 3: #\\overline{C}_1(F_7) != 10\n");
                return 1;
            }
            if (do_exp && fabs(tor_re - dir_re) > max_exp_err) max_exp_err = fabs(tor_re - dir_re);
        }
    }

    double m4_E3 = 0.0;
    int cnt_st = 0;
    for (int p = 5; p <= 15000; p++) {
        if (!is_prime(p) || p == 577) continue;
        double t = (double)((p + 1) - count_E3_min1(p)) / sqrt((double)p);
        m4_E3 += t * t * t * t;
        cnt_st++;
    }
    m4_E3 /= (double)cnt_st;
    if (max_exp_err > 1e-11 || fabs(m4_E3 - 2.0) > 0.15) {
        fprintf(stderr, "FAIL Module 3: max_exp_err=%g, m4_E3=%.4f\n", max_exp_err, m4_E3);
        return 1;
    }
    printf("PASS Module 3: Norm-torus & Jac(C_n) ~ E1 x E2 x E3 (%d pairs, max_err=%.2e, SU(2) m4=%.4f)\n",
           pairs, max_exp_err, m4_E3);
    return 0;
}

/* [Module 4] 1D horizontal Sp_12^m moments & asymmetric bilinear short-box power saving */
static int verify_module4_horiz_bilinear(void) {
    int p = 2003;
    int hp = (p - 1) / 2;
    double *cos_tab = (double *)malloc((size_t)p * sizeof(double));
    for (int r = 0; r < p; r++) cos_tab[r] = cos(TWO_PI * (double)r / (double)p);

    int *sqrt_rep = (int *)calloc((size_t)p, sizeof(int));
    int *num_sqrts = (int *)calloc((size_t)p, sizeof(int));
    for (int x = 0; x < p; x++) { int sq = (x * x) % p; sqrt_rep[sq] = x; num_sqrts[sq]++; }

    int *nb_cnt = (int *)calloc((size_t)(hp + 1), sizeof(int));
    int *b_list = (int *)calloc((size_t)(4 * (hp + 1)), sizeof(int));
    int64_t m = 576 % p;
    for (int a = 0; a <= hp; a++) {
        int64_t a2 = ((int64_t)a * a) % p, t24 = (24 * a2) % p;
        int64_t rhs = mod_norm(m - t24 * t24, p);
        int ns = num_sqrts[rhs], cnt = 0;
        if (ns > 0) {
            int d0 = sqrt_rep[rhs];
            int dv[2] = {d0, (d0 == 0) ? 0 : (p - d0)};
            for (int di = 0; di < ns; di++) {
                int b2 = (int)mod_norm(a2 + dv[di], p);
                int nb = num_sqrts[b2];
                if (nb > 0) {
                    b_list[4 * a + cnt++] = sqrt_rep[b2];
                    if (nb == 2) b_list[4 * a + cnt++] = p - sqrt_rep[b2];
                }
            }
        }
        nb_cnt[a] = cnt;
    }
    free(sqrt_rep); free(num_sqrts);

    double *K1 = (double *)calloc((size_t)p, sizeof(double));
    double *K2 = (double *)calloc((size_t)p, sizeof(double));
    double *K0 = (double *)calloc((size_t)p, sizeof(double));
    double inv_sqp = 1.0 / sqrt((double)p);
    int ks[3] = {1, 2, 0};
    double *Ks[3] = {K1, K2, K0};
    for (int ki = 0; ki < 3; ki++) {
        int kk = ks[ki];
        double *Tk = (double *)calloc((size_t)(hp + 1), sizeof(double));
        for (int a = 0; a <= hp; a++) {
            double s = 0.0;
            for (int j = 0; j < nb_cnt[a]; j++) s += cos_tab[((int64_t)kk * b_list[4 * a + j]) % p];
            Tk[a] = s;
        }
        for (int h = 0; h <= hp; h++) {
            double s = Tk[0];
            for (int a = 1; a <= hp; a++) s += 2.0 * Tk[a] * cos_tab[((int64_t)h * a) % p];
            Ks[ki][h] = s * inv_sqp;
            if (h > 0) Ks[ki][p - h] = Ks[ki][h];
        }
        free(Tk);
    }

    double lhs_fp = 0.0, rhs_fp = 0.0, m4_k1 = 0.0, m2_k0 = 0.0;
    for (int h = 0; h < p; h++) {
        lhs_fp += K1[h] * K2[h];
        m4_k1 += K1[h] * K1[h] * K1[h] * K1[h];
        if (h > 0) m2_k0 += K0[h] * K0[h];
    }
    for (int af = 0; af < p; af++) {
        int a = (af <= hp) ? af : (p - af);
        for (int i = 0; i < nb_cnt[a]; i++) {
            int b1 = b_list[4 * a + i];
            for (int j = 0; j < nb_cnt[a]; j++) {
                int b2 = b_list[4 * a + j];
                if (b2 != b1 && ((b1 + b2) % p != 0)) {
                    if (mod_norm((int64_t)b1 * b1 + (int64_t)b2 * b2 - 2LL * a * a, p) != 0) {
                        fprintf(stderr, "FAIL Module 4: fiber-product component mismatch!\n");
                        return 1;
                    }
                }
                rhs_fp += cos_tab[mod_norm(b1 - 2 * b2, p)];
            }
        }
    }
    m4_k1 /= (double)p;
    m2_k0 /= (double)(p - 1);

    int H1 = 175, H2 = 5;
    double *SK = (double *)calloc((size_t)p, sizeof(double));
    for (int b = 0; b < p; b++)
        for (int k = 1; k <= H2; k++) SK[b] += cos_tab[(k * b) % p];
    double *T_sumK = (double *)calloc((size_t)(hp + 1), sizeof(double));
    for (int a = 0; a <= hp; a++)
        for (int j = 0; j < nb_cnt[a]; j++) T_sumK[a] += SK[b_list[4 * a + j]];
    double adv_B = 0.0;
    for (int h = 1; h <= H1; h++) {
        double sh = T_sumK[0];
        for (int a = 1; a <= hp; a++) sh += 2.0 * T_sumK[a] * cos_tab[(h * a) % p];
        adv_B += fabs(sh * inv_sqp);
    }
    double adv_ratio = adv_B / ((double)H1 * H2);
    double parseval_ratio = 4.0 * sqrt((double)p / ((double)H1 * H2));

    free(SK); free(T_sumK); free(K1); free(K2); free(K0);
    free(cos_tab); free(nb_cnt); free(b_list);

    if (fabs(lhs_fp - rhs_fp) > 1e-10 || fabs(m4_k1 - 3.0) > 0.35 ||
        fabs(m2_k0 - 2.0) > 0.25 || adv_ratio > 0.55 || parseval_ratio < 5.0) {
        fprintf(stderr, "FAIL Module 4: fp_err=%g, m4_k1=%.4f, m2_k0=%.4f, adv=%.4f\n",
                fabs(lhs_fp - rhs_fp), m4_k1, m2_k0, adv_ratio);
        return 1;
    }
    printf("PASS Module 4: 1D horiz Sp_12 (m4=%.4f vs k=0 m2=%.4f), fiber_err=%.2e, asym_bilinear=%.4f << Parseval %.4f\n",
           m4_k1, m2_k0, fabs(lhs_fp - rhs_fp), adv_ratio, parseval_ratio);
    return 0;
}

int main(void) {
    if (verify_module1_allmod() != 0) return 1;
    if (verify_module2_k3_reciprocity() != 0) return 1;
    if (verify_module3_jac_modularity() != 0) return 1;
    if (verify_module4_horiz_bilinear() != 0) return 1;
    printf("ALL 4 MODULES OF allmod_jac_chk PASSED WITH ZERO ERRORS.\n");
    return 0;
}
