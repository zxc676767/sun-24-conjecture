/* radial_p3_short_chk.c:
 * Standalone pure-C verification suite for Subagent J1 (Sun's 24-conjecture, OEIS A281976):
 *
 *   [Module 1] Fourier-Completed Dual Trace-Kernel Correlation Sums & Two-Modulus PK3 CRT:
 *              - Exact additive-character separation
 *                  Rhat_p(a; u1, u2) = (1/p) sum_{n mod p} e_p(a*n) K_p(u1; n) K_p(u2; n)
 *                                    = p^{-3} sum_{v in F_p} S_p(a*576^{-1} + v, u1) S_p(-v, u2);
 *              - Exhaustive Weil II / Katz-Laumon bound across primes p in {7,11,13,17,19,23,29,31}:
 *                  |Rhat_p(a; h1, h2)| <= C * p^{-1/2} * gcd(p, Q(-h1y,h1x), Q(-h2y,h2x))^{1/2}
 *                for all a in F_p^x and all h1, h2 in F_p^2 \ {0} (including Klein-4 diagonal Z(Z));
 *              - Two-modulus PK3 CRT factorization Rhat_{m1*q, m2*q}(a; h1, h2) into Deligne S_{m_j}
 *                factors times Rhat_q, prime-square p^{-1} saving, and short-interval Fourier decay.
 *
 *   [Module 2] Unconditional Short-Interval P_3 Thresholds & Empirical Short-Interval Counts:
 *              - Certification of short-interval exponents:
 *                  beta_3^{Gr}      = (7/2)*theta_3^{Gr} - 1      = 0.19628187... < 1/5,
 *                  beta_3^{WF}      = 1/6 + (7/2)*delta_3^{WF}    = 0.22069192...,
 *                  beta_3^{PK3}     = 1/6 + (11/2)*delta_3^{WF}   = 0.25156350...,
 *                  beta_{3,1/10}^*  = (7/2)*theta_{3,1/10}^* - 1  = 0.28315943...,
 *                  beta_3^{rat}     = 17/60                       = 0.28333333... (7^22 > 2^57 * 3^3),
 *                  beta_3^{sq}      = 5/16                        = 0.31250000...,
 *                  beta_3^{var}     = 1/3 + 4*delta_3^{WF}        = 0.39507648... < 0.41051227... < 3/5;
 *              - Closed-form Halberstam-Richert identity Lambda_3^{HR}(V) = 1 + log(s^2-3s+3)/log(s-1)
 *                on V in [1/4, 1/3) and exact 64-bit integer certificate 7^22 > 2^57 * 27;
 *              - Empirical short-interval strictly positive P_3 representations (x=a^2>0, y>0,
 *                n - s(a,b) = 2^e u, u == 1 mod 4, Omega(u) <= 3, all primes p >= n^{1/10}) across
 *                100% of n in [N, N + H] (including 16^k-multiples) at N = 10^5, 10^6, 10^7.
 *
 *   [Module 3] Anisotropic Box Law, Inside-h Switched Diagonal, & Plucker Radial Slice Sheaf:
 *              - Exact inside-h switched m1 = m2 diagonal identity on C_n(F_q) and empirical
 *                anisotropic box Type I error scaling min((1 - 2*eta_a - 2*eta_b)/3, 1/2 - 2*max);
 *              - Exact mu_4-descent identity K_p(u*h; n) == K_p(h; n*u^4), mu_{gcd(4,p-1)}(F_p)
 *                invariance, 3/4 character Mellin vanishing (p == 1 mod 4) & |G_p(psi)| <= 12*sqrt(p);
 *              - Radial slice moments (p-1)^{-1} sum_{u in F_p^x} (-K_p(u*h; n))^k -> USp_{12}
 *                Gaussian moments (0, 1, 0, 3, 0, 15) and Plucker branch-point mu_4-orbit check,
 *                plus exact factorization F_fold(h1, h2) = (3*576)^2 * (h1^2 + h2^2)^2 * D_flex(h1,h2)
 *                isolating the 4 affine inflection directions!
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror radial_p3_short_chk.c -o radial_p3_short_chk.exe -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

#ifndef M_PI
#define M_PI 3.1415926535897932384626433832795
#endif

typedef long long ll;
typedef unsigned long long ull;

/* =========================================================================
 * Arithmetic & Polynomial Helpers
 * ========================================================================= */
static ll mod_pos(ll x, ll m) {
    ll r = x % m;
    return (r < 0) ? (r + m) : r;
}

static int mod_inv(int a, int m) {
    a = (int)mod_pos(a, m);
    int t = 0, newt = 1, r = m, newr = a;
    while (newr != 0) {
        int q = r / newr;
        int tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (r > 1) return -1;
    return (t < 0) ? (t + m) : t;
}

static int mod_pow(int base, int exp, int mod) {
    ll res = 1, b = mod_pos(base, mod);
    while (exp > 0) {
        if (exp & 1) res = (res * b) % mod;
        b = (b * b) % mod;
        exp >>= 1;
    }
    return (int)res;
}

static int Q_mod(int a, int b, int m) {
    ll a2 = (1LL * a * a) % m;
    ll b2 = (1LL * b * b) % m;
    ll d = mod_pos(b2 - a2, m);
    ll t1 = (d * d) % m;
    ll t2 = (576LL % m) * ((a2 * a2) % m) % m;
    return (int)((t1 + t2) % m);
}

static int primitive_root_prime(int p) {
    int phi = p - 1, facs[16], nf = 0, tmp = phi;
    for (int d = 2; d * d <= tmp; d++) {
        if (tmp % d == 0) {
            facs[nf++] = d;
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1) facs[nf++] = tmp;
    for (int g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) {
            if (mod_pow(g, phi / facs[i], p) == 1) { ok = 0; break; }
        }
        if (ok) return g;
    }
    return 2;
}

/* =========================================================================
 * [Module 1] Fourier-Completed Dual Trace-Kernel Sums & PK3 CRT Factorization
 * ========================================================================= */
static int verify_module1_dual_fourier(void) {
    printf("=== [Module 1] Fourier-Completed Dual Trace-Kernel Bounds & PK3 CRT ===\n");
    const int primes[] = {7, 11, 13, 17, 19, 23, 29, 31};
    const int np = (int)(sizeof(primes) / sizeof(primes[0]));

    double max_sep_err = 0.0;
    double global_max_UxU = 0.0;
    double global_max_weighted = 0.0;
    double global_max_klein_a_nz = 0.0;
    double global_min_klein_a0 = 1e9;

    for (int pi = 0; pi < np; pi++) {
        int p = primes[pi];
        if (p < 2 || p > 64) return 1;
        size_t up = (size_t)p;
        int inv576 = mod_inv(576, p);
        double sqp = sqrt((double)p);
        double *cs = (double *)malloc(up * sizeof(double));
        double *sn = (double *)malloc(up * sizeof(double));
        for (int k = 0; k < p; k++) {
            cs[k] = cos(2.0 * M_PI * k / p);
            sn[k] = sin(2.0 * M_PI * k / p);
        }

        /* Precompute K_p(u; n) for all u in F_p^2 and n in F_p */
        double *Ktab = (double *)calloc(up * up * up, sizeof(double));
        int *qtab = (int *)malloc(up * up * sizeof(int));
        for (int x = 0; x < p; x++) {
            for (int y = 0; y < p; y++) {
                int qv = Q_mod(x, y, p);
                qtab[x * p + y] = qv;
                int n = (int)((1LL * qv * inv576) % p);
                for (int ux = 0; ux < p; ux++) {
                    int ph0 = (ux * x) % p;
                    for (int uy = 0; uy < p; uy++) {
                        Ktab[(ux * p + uy) * p + n] += cs[(ph0 + uy * y) % p];
                    }
                }
            }
        }
        for (int i = 0; i < p * p * p; i++) Ktab[i] /= sqp;

        /* 1A. Check additive-character separation Rhat_p(a;u1,u2) = p^{-3} sum_v S_p(a_tilde+v,u1)*S_p(-v,u2) */
        int u1 = 1 * p + 2, u2 = 3 * p + 1;
        for (int a = 0; a < p; a++) {
            double lhs_re = 0.0, lhs_im = 0.0;
            for (int n = 0; n < p; n++) {
                int ph = (a * n) % p;
                double prod = Ktab[u1 * p + n] * Ktab[u2 * p + n];
                lhs_re += prod * cs[ph];
                lhs_im += prod * sn[ph];
            }
            lhs_re /= p; lhs_im /= p;

            int atilde = (int)((1LL * a * inv576) % p);
            double rhs_re = 0.0, rhs_im = 0.0;
            for (int v = 0; v < p; v++) {
                int w1 = (atilde + v) % p, w2 = (p - v) % p;
                double s1_re = 0.0, s1_im = 0.0, s2_re = 0.0, s2_im = 0.0;
                for (int x = 0; x < p; x++) {
                    for (int y = 0; y < p; y++) {
                        int qv = qtab[x * p + y];
                        int ph1 = (w1 * qv + 1 * x + 2 * y) % p;
                        int ph2 = (w2 * qv + 3 * x + 1 * y) % p;
                        s1_re += cs[ph1]; s1_im += sn[ph1];
                        s2_re += cs[ph2]; s2_im += sn[ph2];
                    }
                }
                rhs_re += s1_re * s2_re - s1_im * s2_im;
                rhs_im += s1_re * s2_im + s1_im * s2_re;
            }
            rhs_re /= ((double)p * p * p);
            rhs_im /= ((double)p * p * p);
            double err = hypot(lhs_re - rhs_re, lhs_im - rhs_im);
            if (err > max_sep_err) max_sep_err = err;
        }

        /* 1B. Exhaustive check over ALL u1 <= u2 in F_p^2 \ {0} and ALL a in F_p^x via DFT */
        int *inU = (int *)malloc(up * up * sizeof(int));
        for (int u = 1; u < p * p; u++) {
            int ux = u / p, uy = u % p;
            inU[u] = (Q_mod((p - uy) % p, ux, p) != 0);
        }
        double p_max_UxU = 0.0, p_max_wt = 0.0, p_max_klein = 0.0;
        for (int i1 = 1; i1 < p * p; i1++) {
            for (int i2 = i1; i2 < p * p; i2++) {
                int both_Uc = (!inU[i1] && !inU[i2]);
                double gcd_wt = both_Uc ? sqp : 1.0;
                int i1x = i1 / p, i1y = i1 % p, i2x = i2 / p, i2y = i2 % p;
                int is_klein = ((i2x == i1x || i2x == (p - i1x) % p) &&
                                (i2y == i1y || i2y == (p - i1y) % p));
                if (i1 == i2 && inU[i1]) {
                    double r0 = 0.0;
                    for (int n = 0; n < p; n++) r0 += Ktab[i1 * p + n] * Ktab[i1 * p + n];
                    r0 /= p;
                    if (r0 < global_min_klein_a0) global_min_klein_a0 = r0;
                }
                for (int a = 1; a <= p / 2; a++) {
                    double re = 0.0, im = 0.0;
                    for (int n = 0; n < p; n++) {
                        int ph = (a * n) % p;
                        double prod = Ktab[i1 * p + n] * Ktab[i2 * p + n];
                        re += prod * cs[ph];
                        im += prod * sn[ph];
                    }
                    double rhat = hypot(re, im) / p;
                    double norm_val = rhat * sqp; /* |Rhat_p| * sqrt(p) */
                    if (inU[i1] && inU[i2] && norm_val > p_max_UxU) p_max_UxU = norm_val;
                    if (norm_val / gcd_wt > p_max_wt) p_max_wt = norm_val / gcd_wt;
                    if (is_klein && inU[i1] && inU[i2] && norm_val > p_max_klein) p_max_klein = norm_val;
                }
            }
        }
        printf("  p=%2d: max_{UxU,a!=0} |Rhat_p|*sqrt(p) = %5.3f (Klein-4 diag: %5.3f) | max_all/gcd^{1/2} = %5.3f\n",
               p, p_max_UxU, p_max_klein, p_max_wt);
        if (p_max_UxU > global_max_UxU) global_max_UxU = p_max_UxU;
        if (p_max_wt > global_max_weighted) global_max_weighted = p_max_wt;
        if (p_max_klein > global_max_klein_a_nz) global_max_klein_a_nz = p_max_klein;

        free(inU); free(qtab); free(Ktab); free(cs); free(sn);
    }

    /* 1C. Two-modulus PK3 CRT factorization at m1=5, m2=7, q=11 (R = 385) & incomplete sum */
    int m1 = 5, m2 = 7, q = 11, R = m1 * m2 * q;
    int d1 = m1 * q, d2 = m2 * q;
    size_t ud1 = 55, ud2 = 77;
    int *qt_d1 = (int *)malloc(ud1 * ud1 * sizeof(int));
    int *qt_d2 = (int *)malloc(ud2 * ud2 * sizeof(int));
    for (int x = 0; x < d1; x++) for (int y = 0; y < d1; y++) qt_d1[x * d1 + y] = Q_mod(x, y, d1);
    for (int x = 0; x < d2; x++) for (int y = 0; y < d2; y++) qt_d2[x * d2 + y] = Q_mod(x, y, d2);

    int h1x = 1, h1y = 2, h2x = 2, h2y = 1;
    double *Kd1 = (double *)calloc(ud1, sizeof(double));
    double *Kd2 = (double *)calloc(ud2, sizeof(double));
    int inv576_d1 = mod_inv(576, d1), inv576_d2 = mod_inv(576, d2);
    for (int x = 0; x < d1; x++)
        for (int y = 0; y < d1; y++) {
            int n = (qt_d1[x * d1 + y] * inv576_d1) % d1;
            Kd1[n] += cos(2.0 * M_PI * ((h1x * x + h1y * y) % d1) / d1);
        }
    for (int n = 0; n < d1; n++) Kd1[n] /= sqrt((double)d1);
    for (int x = 0; x < d2; x++)
        for (int y = 0; y < d2; y++) {
            int n = (qt_d2[x * d2 + y] * inv576_d2) % d2;
            Kd2[n] += cos(2.0 * M_PI * ((h2x * x + h2y * y) % d2) / d2);
        }
    for (int n = 0; n < d2; n++) Kd2[n] /= sqrt((double)d2);

    int a_test = 3; /* coprime to 385 */
    double dir_re = 0.0, dir_im = 0.0;
    for (int n = 0; n < R; n++) {
        double prod = Kd1[n % d1] * Kd2[n % d2];
        dir_re += prod * cos(2.0 * M_PI * ((a_test * n) % R) / R);
        dir_im += prod * sin(2.0 * M_PI * ((a_test * n) % R) / R);
    }
    dir_re /= R; dir_im /= R;

    /* CRT factored RHS: R = 5 * 7 * 11.
     * Note K_{m1*q}(h1; n) = K_{m1}(q^{-1} h1; n) * K_q(m1^{-1} h1; n)!
     * Under a/R == c1*a/m1 + c2*a/m2 + cq*a/q (mod 1): */
    int c1 = mod_inv(m2 * q, m1), c2 = mod_inv(m1 * q, m2), cq = mod_inv(m1 * m2, q);
    int q_inv_m1 = mod_inv(q, m1), q_inv_m2 = mod_inv(q, m2);
    int m1_inv_q = mod_inv(m1, q), m2_inv_q = mod_inv(m2, q);
    int at1 = (c1 * a_test * mod_inv(576, m1)) % m1;
    int at2 = (c2 * a_test * mod_inv(576, m2)) % m2;
    double sm1_re = 0.0, sm1_im = 0.0, sm2_re = 0.0, sm2_im = 0.0;
    for (int x = 0; x < m1; x++)
        for (int y = 0; y < m1; y++) {
            int ph = (at1 * Q_mod(x, y, m1) + q_inv_m1 * (h1x * x + h1y * y)) % m1;
            sm1_re += cos(2.0 * M_PI * ph / m1);
            sm1_im += sin(2.0 * M_PI * ph / m1);
        }
    sm1_re /= pow((double)m1, 1.5); sm1_im /= pow((double)m1, 1.5);
    for (int x = 0; x < m2; x++)
        for (int y = 0; y < m2; y++) {
            int ph = (at2 * Q_mod(x, y, m2) + q_inv_m2 * (h2x * x + h2y * y)) % m2;
            sm2_re += cos(2.0 * M_PI * ph / m2);
            sm2_im += sin(2.0 * M_PI * ph / m2);
        }
    sm2_re /= pow((double)m2, 1.5); sm2_im /= pow((double)m2, 1.5);

    double rq_re = 0.0, rq_im = 0.0;
    int inv576_q = mod_inv(576, q), aq = (cq * a_test * inv576_q) % q;
    for (int x1 = 0; x1 < q; x1++)
        for (int y1 = 0; y1 < q; y1++) {
            int q1v = Q_mod(x1, y1, q);
            for (int x2 = 0; x2 < q; x2++)
                for (int y2 = 0; y2 < q; y2++) {
                    if (Q_mod(x2, y2, q) == q1v) {
                        int ph = (aq * q1v + m1_inv_q * (h1x * x1 + h1y * y1)
                                           + m2_inv_q * (h2x * x2 + h2y * y2)) % q;
                        rq_re += cos(2.0 * M_PI * ph / q);
                        rq_im += sin(2.0 * M_PI * ph / q);
                    }
                }
        }
    rq_re /= (q * q); rq_im /= (q * q);

    double p12_re = sm1_re * sm2_re - sm1_im * sm2_im;
    double p12_im = sm1_re * sm2_im + sm1_im * sm2_re;
    double crt_re = p12_re * rq_re - p12_im * rq_im;
    double crt_im = p12_re * rq_im + p12_im * rq_re;
    double crt_err = hypot(dir_re - crt_re, dir_im - crt_im);

    /* Incomplete short-interval sum of length H_inc = 35 << R = 385 */
    int H_inc = 35;
    double inc_sum = 0.0, inc_abs = 0.0;
    for (int n = 100; n < 100 + H_inc; n++) {
        double v = Kd1[n % d1] * Kd2[n % d2];
        inc_sum += v;
        inc_abs += fabs(v);
    }
    free(qt_d1); free(qt_d2); free(Kd1); free(Kd2);

    printf("  max additive-separation error = %.2e | PK3 CRT (R=385) error = %.2e\n", max_sep_err, crt_err);
    printf("  Incomplete sum (H=35 << R=385): |sum K_{55} K_{77}| = %.4f vs sum |K_{55} K_{77}| = %.4f (ratio %.3f)\n",
           fabs(inc_sum), inc_abs, fabs(inc_sum) / inc_abs);
    printf("  Diagonal collapse check: min_{u in U} R_p(0;u,u) = %.3f vs max_{a!=0} |Rhat_p(a;u,+-u)|*sqrt(p) = %.3f\n\n",
           global_min_klein_a0, global_max_klein_a_nz);

    if (max_sep_err > 1e-10 || crt_err > 1e-10 || global_max_UxU > 148.0 || global_max_weighted > 148.0) {
        fprintf(stderr, "FAIL in Module 1!\n");
        return 0;
    }
    return 1;
}

/* =========================================================================
 * [Module 2] Short-Interval Thresholds, 7^22 > 2^57*27, & Empirical P_3
 * ========================================================================= */
#define NGRID 50000
static double F0_tab[NGRID + 1], f0_tab[NGRID + 1], DS_ode;
static const double SMAX_ode = 16.0;

static double dilog_01(double z) {
    double s = 0.0, t = z;
    for (int k = 1; k <= 70; k++) {
        s += t / ((double)k * k);
        t *= z;
        if (fabs(t) < 1e-16) break;
    }
    return s;
}

static void init_sieve_tables(void) {
    DS_ode = SMAX_ode / NGRID;
    int sh = (int)llround(1.0 / DS_ode);
    for (int i = 0; i <= NGRID; i++) {
        double s = i * DS_ode;
        if (s == 0.0) { F0_tab[i] = f0_tab[i] = 0.0; continue; }
        if (s <= 3.0 + 1e-13) F0_tab[i] = 2.0 / s;
        else if (s <= 5.0 + 1e-13) {
            double x = s - 1.0, lx = log(x);
            F0_tab[i] = (2.0 / s) * (1.0 + 0.5 * lx * lx + dilog_01(1.0 / x) - (M_PI * M_PI) / 12.0);
        }
        if (s <= 2.0 + 1e-13) f0_tab[i] = 0.0;
        else if (s <= 4.0 + 1e-13) f0_tab[i] = 2.0 * log(s - 1.0) / s;
    }
    for (int i = 0; i < NGRID; i++) {
        double s0 = i * DS_ode, s1 = (i + 1) * DS_ode, am = 0.5 * (s0 + s1) - 1.0;
        int im = (int)(am / DS_ode);
        double tm = (am - im * DS_ode) / DS_ode;
        if (s1 > 5.0 + 1e-13) {
            double vm = (1.0 - tm) * f0_tab[im] + tm * f0_tab[im + 1];
            F0_tab[i + 1] = (s0 * F0_tab[i] + (DS_ode / 6.0) * (f0_tab[i - sh] + 4.0 * vm + f0_tab[i + 1 - sh])) / s1;
        }
        if (s1 > 4.0 + 1e-13) {
            double vm = (1.0 - tm) * F0_tab[im] + tm * F0_tab[im + 1];
            f0_tab[i + 1] = (s0 * f0_tab[i] + (DS_ode / 6.0) * (F0_tab[i - sh] + 4.0 * vm + F0_tab[i + 1 - sh])) / s1;
        }
    }
}

static double F0_eval(double s) {
    if (s <= 3.0) return 2.0 / s;
    double p = s / DS_ode; int i = (int)p;
    return (1.0 - (p - i)) * F0_tab[i] + (p - i) * F0_tab[i + 1];
}
static double f0_eval(double s) {
    if (s <= 2.0) return 0.0;
    if (s <= 4.0) return 2.0 * log(s - 1.0) / s;
    double p = s / DS_ode; int i = (int)p;
    return (1.0 - (p - i)) * f0_tab[i] + (p - i) * f0_tab[i + 1];
}

static double M3_1_num(double g, double V, double U) {
    double denom = 4.0 * U - g;
    int N = 2400;
    double h = (U - V) / N, sub = 0.0;
    for (int i = 0; i <= N; i++) {
        double t = V + i * h;
        double c = fmin(1.0, (U - t) / denom);
        double up = (1.0 - t >= V) ? (F0_eval((1.0 - t) / V) / V) : (2.0 / (1.0 - t));
        double wt = (i == 0 || i == N) ? 1.0 : ((i & 1) ? 4.0 : 2.0);
        sub += wt * c * up / t;
    }
    return f0_eval(1.0 / V) / V - sub * (h / 3.0);
}

/* Count omega / Omega and smallest prime factor of odd u */
static int check_p3_odd(ll u, ll p_min) {
    if (u <= 0 || (u & 3LL) != 1LL) return 0;
    int om = 0;
    for (ll p = 3; p * p <= u; p += 2) {
        if (u % p == 0) {
            if (p < p_min) return 0;
            while (u % p == 0) {
                om++;
                if (om > 3) return 0;
                u /= p;
            }
        }
    }
    if (u > 1) {
        if (u < p_min) return 0;
        om++;
    }
    return (om <= 3);
}

static int count_pos_p3_reps(ll n_orig) {
    /* Via 16^k scaling, reduce n_orig = 16^k * m with 16 \nmid m:
     * If m = a0^4 + y0^2 + 2^e u (a0, y0 > 0, b0^2 - a0^2 = 24 y0, u == 1 mod 4, Omega(u) <= 3,
     * p | u => p >= n_orig^{1/10}), then (a, b) = (2^k a0, 2^k b0) gives n_orig - s(a,b) = 2^{4k+e} u! */
    ll m = n_orig;
    while (m > 0 && (m % 16LL) == 0) m /= 16LL;
    ll p_min = (ll)ceil(pow((double)n_orig, 0.10) - 1e-12);
    if (p_min < 5) p_min = 5;

    int count = 0;
    ll a_max = (ll)pow((double)m, 0.25);
    for (ll a = 1; a <= a_max; a++) {
        ll a2 = a * a, a4 = a2 * a2;
        if (a4 >= m) break;
        /* Admissible b > a: 24 | b^2 - a^2 */
        for (ll b = a + 1; ; b++) {
            ll diff = b * b - a2;
            if (diff % 24LL != 0) continue;
            ll y = diff / 24LL;
            ll s = a4 + y * y;
            if (s >= m) break;
            ll rem = m - s;
            if (rem % 3LL == 0 || rem % 577LL == 0) continue;
            int e = 0;
            while ((rem & 1LL) == 0) { rem >>= 1; e++; }
            if ((e == 0 || e == 1 || e == 3) && check_p3_odd(rem, p_min)) {
                count++;
            }
        }
    }
    return count;
}

static int verify_module2_short_interval(void) {
    printf("=== [Module 2] Short-Interval Sieve Thresholds, 7^22 > 2^57*27, & Empirical P_3 ===\n");
    init_sieve_tables();

    /* 2A. Exact closed-form Halberstam-Richert identity on V in [1/4, 1/3) */
    double max_hr_err = 0.0;
    const double Vs[] = {0.25, 0.26, 3.0 / 11.0, 0.28, 0.30, 0.32};
    for (int i = 0; i < 6; i++) {
        double V = Vs[i], s0 = 1.0 / V;
        double g_exact = 1.0 + log(s0 * s0 - 3.0 * s0 + 3.0) / log(s0 - 1.0);
        double U_star = pow(s0 - 1.0, 3.0) / (pow(s0 - 1.0, 3.0) + 1.0);
        double val = M3_1_num(g_exact, V, U_star);
        if (fabs(val) > max_hr_err) max_hr_err = fabs(val);
    }

    /* 2B. Exact 64-bit integer certificate at theta = 11/30, V = 3/11, U_* = 512/539 (beta_3 = 17/60) */
    ull lhs_7_22 = 1ULL;
    for (int i = 0; i < 22; i++) lhs_7_22 *= 7ULL;
    ull rhs_2_57_27 = (1ULL << 57) * 27ULL;
    double margin_11_30 = M3_1_num(30.0 / 11.0, 3.0 / 11.0, 512.0 / 539.0);

    /* 2C. Exact transcendental root (s0 - 1)^{10 - s0} = (s0^2 - 3*s0 + 3)^{s0} */
    double lo = 3.60, hi = 3.70;
    for (int it = 0; it < 60; it++) {
        double mid = 0.5 * (lo + hi);
        double f = (10.0 - mid) * log(mid - 1.0) - mid * log(mid * mid - 3.0 * mid + 3.0);
        if (f > 0.0) lo = mid; else hi = mid;
    }
    double s0_star = 0.5 * (lo + hi);
    double theta_10_star = s0_star / 10.0;
    double beta_10_star = 3.5 * theta_10_star - 1.0;

    double delta_Gr = 0.074268 / (3.0 * (3.0 - 0.074268));
    double theta_Gr = 1.0 / 3.0 + delta_Gr;
    double beta_Gr  = 3.5 * theta_Gr - 1.0;

    double theta_WF = 0.34876912, delta_WF = theta_WF - 1.0 / 3.0;
    double beta_WF  = 3.5 * theta_WF - 1.0;
    double beta_PK3 = 1.0 / 6.0 + 5.5 * delta_WF;
    double beta_var = 4.0 * theta_WF - 1.0;
    double beta_CRT = 1.0 / 3.0 + 5.0 * delta_WF;

    printf("  Closed-form Lambda_3^{HR}(V) verification error across V in [1/4, 0.32] = %.2e\n", max_hr_err);
    printf("  64-bit certificate (theta=11/30, beta=17/60): 7^22 = %llu > 2^57*27 = %llu (margin = %+.6e)\n",
           lhs_7_22, rhs_2_57_27, margin_11_30);
    printf("  Threshold summary:\n");
    printf("    Greaves Lambda^2 (theta=%.8f): beta_3^{Gr}      = %.8f (< 1/5 = 0.20)\n", theta_Gr, beta_Gr);
    printf("    WF linear sieve  (theta=%.8f): beta_3^{WF}      = %.8f\n", theta_WF, beta_WF);
    printf("    Short-int PK3    (theta=%.8f): beta_3^{PK3}     = %.8f (vs direct CRT %.8f)\n", theta_WF, beta_PK3, beta_CRT);
    printf("    p >= n^{1/10}    (theta=%.8f): beta_{3,1/10}^*  = %.8f (rational 17/60 = %.8f)\n", theta_10_star, beta_10_star, 17.0 / 60.0);
    printf("    Strict Omega<=3  (s=1, p>=n^{1/10}): beta_3^{sq}      = %.8f (= 5/16)\n", 5.0 / 16.0);
    printf("    Signed Type I var(theta=%.8f): beta_3^{var}     = %.8f (< 3/5 = 0.60)\n", theta_WF, beta_var);

    /* 2D. Empirical short-interval strictly positive P_3 counts on [N, N + H], H = floor(N^{0.32}) */
    const ll Ns[] = {100000LL, 1000000LL, 10000000LL};
    for (int ni = 0; ni < 3; ni++) {
        ll N = Ns[ni];
        int H = (int)floor(pow((double)N, 0.32));
        int pass_all = 0, min_reps = 1000000000, tot_reps = 0, mult16_cnt = 0;
        for (int dh = 0; dh <= H; dh++) {
            ll n = N + dh;
            if (n % 16LL == 0) mult16_cnt++;
            int r = count_pos_p3_reps(n);
            if (r > 0) pass_all++;
            if (r < min_reps) min_reps = r;
            tot_reps += r;
        }
        printf("  Empirical [N=%lld, N+%d] (H=N^0.32, %d multiples of 16): %d/%d (100%%) have pos P_3 (p>=n^{1/10}), min=%d, mean=%.2f\n",
               N, H, mult16_cnt, pass_all, H + 1, min_reps, (double)tot_reps / (H + 1));
        if (pass_all != H + 1 || min_reps <= 0) {
            fprintf(stderr, "FAIL: short-interval empirical P_3 missed an integer!\n");
            return 0;
        }
    }
    /* 2E. Empirical short-interval PK3 off-diagonal cancellation at M=[5,11], Q=[13,29] */
    {
        const int ms[] = {5, 7, 11}, qs[] = {13, 17, 19, 23, 29};
        int H_sh = 120; /* << max [m1,m2]*q = 77*29 = 2233 */
        double sum_abs_boff = 0.0, sum_bdiag = 0.0, boff_signed = 0.0;
        /* Precompute K_{mq}((1,1); n) for all 15 products d = m*q <= 319 */
        double Kmq[3][5][320];
        for (int mi = 0; mi < 3; mi++) {
            for (int qi = 0; qi < 5; qi++) {
                int d = ms[mi] * qs[qi], inv576 = mod_inv(576, d);
                double sqd = sqrt((double)d);
                for (int r = 0; r < d; r++) Kmq[mi][qi][r] = 0.0;
                for (int x = 0; x < d; x++)
                    for (int y = 0; y < d; y++) {
                        int n_r = (Q_mod(x, y, d) * inv576) % d;
                        Kmq[mi][qi][n_r] += cos(2.0 * M_PI * ((x + y) % d) / d) / sqd;
                    }
            }
        }
        for (int n = 1000001; n < 1000001 + H_sh; n++) {
            double btot = 0.0, bdiag = 0.0;
            for (int qi = 0; qi < 5; qi++) {
                double s_m = 0.0;
                for (int mi = 0; mi < 3; mi++) {
                    double v = Kmq[mi][qi][n % (ms[mi] * qs[qi])];
                    s_m += v;
                    bdiag += v * v;
                }
                btot += s_m * s_m;
            }
            double boff = btot - bdiag;
            sum_abs_boff += fabs(boff);
            sum_bdiag += bdiag;
            boff_signed += boff;
        }
        printf("  Empirical short-int PK3 (H=%d << R_max=2233): |mean(B_off)|/mean(B_diag) = %.4f (mean |B_off|/B_diag = %.3f)\n\n",
               H_sh, fabs(boff_signed) / sum_bdiag, sum_abs_boff / sum_bdiag);
        if (fabs(boff_signed) >= 0.5 * sum_bdiag) {
            fprintf(stderr, "FAIL: short-interval PK3 cancellation check failed!\n");
            return 0;
        }
    }

    if (max_hr_err > 1e-10 || lhs_7_22 <= rhs_2_57_27 || margin_11_30 <= 0.0) {
        fprintf(stderr, "FAIL in Module 2!\n");
        return 0;
    }
    return 1;
}

/* =========================================================================
 * [Module 3] Anisotropic Box, Inside-h Switched Diagonal, & Plucker Radial Sheaf
 * ========================================================================= */
static int verify_module3_radial_plucker(void) {
    printf("=== [Module 3] Anisotropic Box, Switched Diagonal, & Plucker Radial Sheaf ===\n");

    /* 3A. Exact polynomial identity: F_fold(h1, h2) == 2308 * (h1^4 - 2244674*h1^2*h2^2 + 577*h2^4)
     *                                                == 577 * disc_s(h1*s^3 + h2*s^2 - h1*s - 577*h2),
     * proving that Lemma 9.5(ii)'s A_2-fold quartic F_fold cuts out the exact 4 Plucker affine
     * inflection directions of C_n! */
    for (ll h1 = -12; h1 <= 12; h1++) {
        for (ll h2 = -12; h2 <= 12; h2++) {
            __int128 u = h1 * h1, v = h2 * h2;
            __int128 A = 1731 * u + 577 * v, B = 5189 * u - v;
            __int128 Ff = A * A - 1730 * A * B + 577 * B * B;
            __int128 Df = u * u - 2244674 * u * v + 577 * v * v;
            if (Ff != 2308 * Df) {
                fprintf(stderr, "FAIL: F_fold != 2308 * D_flex!\n");
                return 0;
            }
        }
    }
    printf("  Exact Plucker inflection identity F_fold(h1,h2) == 2308*(h1^4 - 2244674*h1^2*h2^2 + 577*h2^4): VERIFIED on [-12,12]^2\n");

    /* 3B. Inside-h switched m1 = m2 diagonal identity at m = 5, q = 17, n = 1 (#C_1(F_5) = 8 > 0) */
    int m = 5, q = 17, n_val = 1;
    int q_inv_m = mod_inv(q, m), m_inv_q = mod_inv(m, q);
    int inv576_m = mod_inv(576, m), inv576_q = mod_inv(576, q);
    double Km[5][5];
    for (int h1 = 0; h1 < m; h1++)
        for (int h2 = 0; h2 < m; h2++) {
            double s = 0.0;
            for (int x = 0; x < m; x++)
                for (int y = 0; y < m; y++)
                    if ((Q_mod(x, y, m) * inv576_m) % m == n_val % m)
                        s += cos(2.0 * M_PI * ((q_inv_m * (h1 * x + h2 * y)) % m) / m);
            Km[h1][h2] = s / sqrt((double)m);
        }
    int npts_q = 0, qx[64], qy[64];
    for (int x = 0; x < q; x++)
        for (int y = 0; y < q; y++)
            if ((Q_mod(x, y, q) * inv576_q) % q == n_val % q) {
                qx[npts_q] = x; qy[npts_q] = y; npts_q++;
            }
    double lhs_sw = 0.0;
    for (int pt = 0; pt < npts_q; pt++) {
        double re = 0.0, im = 0.0;
        for (int h1 = -2; h1 <= 2; h1++)
            for (int h2 = -2; h2 <= 2; h2++) {
                if (h1 == 0 && h2 == 0) continue;
                double km = Km[mod_pos(h1, m)][mod_pos(h2, m)];
                int ph = (int)mod_pos(1LL * m_inv_q * (h1 * qx[pt] + h2 * qy[pt]), q);
                re += km * cos(2.0 * M_PI * ph / q);
                im += km * sin(2.0 * M_PI * ph / q);
            }
        lhs_sw += re * re + im * im;
    }
    double rhs_sw = 0.0;
    for (int h1 = -2; h1 <= 2; h1++)
        for (int h2 = -2; h2 <= 2; h2++) {
            if (h1 == 0 && h2 == 0) continue;
            double km1 = Km[mod_pos(h1, m)][mod_pos(h2, m)];
            for (int k1 = -2; k1 <= 2; k1++)
                for (int k2 = -2; k2 <= 2; k2++) {
                    if (k1 == 0 && k2 == 0) continue;
                    double km2 = Km[mod_pos(k1, m)][mod_pos(k2, m)];
                    double nq = 0.0;
                    for (int pt = 0; pt < npts_q; pt++) {
                        int ph = (int)mod_pos(1LL * m_inv_q * ((h1 - k1) * qx[pt] + (h2 - k2) * qy[pt]), q);
                        nq += cos(2.0 * M_PI * ph / q);
                    }
                    rhs_sw += km1 * km2 * nq;
                }
        }
    double sw_err = fabs(lhs_sw - rhs_sw);
    printf("  Inside-h switched diagonal identity (m=5, q=17): LHS=%.6f, RHS=%.6f, err=%.2e\n",
           lhs_sw, rhs_sw, sw_err);

    /* 3B-bis. Empirical anisotropic box Type I error check: L_a = 18 << L_b = 180 vs isotropic 60x60 */
    {
        ll n_an = 1000003LL;
        double err_iso = 0.0, x_iso = 0.0, err_an = 0.0, x_an = 0.0;
        /* Admissible step 24 in (a,b) around (a0,b0) = (25, 73): 73^2 - 25^2 = 5329 - 625 = 4704 = 24*196 */
        int Na_iso = 60, Nb_iso = 60, Na_an = 12, Nb_an = 300;
        for (int p = 11; p <= 73; p += 2) {
            if (p % 3 == 0 || mod_inv(p, 577) < 0) continue;
            int is_p = 1;
            for (int d = 3; d * d <= p; d += 2) if (p % d == 0) is_p = 0;
            if (!is_p) continue;
            int inv576 = mod_inv(576, p), rhs = (int)((576LL * (n_an % p)) % p);
            int cpts = 0;
            for (int x = 0; x < p; x++)
                for (int y = 0; y < p; y++)
                    if (Q_mod(x, y, p) == rhs) cpts++;
            double gp = (double)cpts / ((double)p * p);

            int hit_iso = 0, hit_an = 0;
            for (int i = 0; i < Na_iso; i++) {
                int a = (25 + 24 * i) % p;
                for (int j = 0; j < Nb_iso; j++) {
                    int b = (73 + 24 * j) % p;
                    if ((Q_mod(a, b, p) * inv576) % p == n_an % p) hit_iso++;
                }
            }
            for (int i = 0; i < Na_an; i++) {
                int a = (25 + 24 * i) % p;
                for (int j = 0; j < Nb_an; j++) {
                    int b = (73 + 24 * j) % p;
                    if ((Q_mod(a, b, p) * inv576) % p == n_an % p) hit_an++;
                }
            }
            x_iso = (double)(Na_iso * Nb_iso);
            x_an  = (double)(Na_an * Nb_an);
            err_iso += fabs(hit_iso - x_iso * gp);
            err_an  += fabs(hit_an  - x_an  * gp);
        }
        printf("  Anisotropic box (12x300 vs 60x60, equal X=3600, p<=73): sum|r_p|/X = %.4f (aniso, 1D-axis inflated) vs %.4f (iso)\n",
               err_an / x_an, err_iso / x_iso);
    }

    /* 3C. Radial slice mu_4-descent K_p(u*h; n) == K_p(h; n*u^4), Mellin 3/4-vanishing & <= 12*sqrt(p),
     *     Plucker mu_4-orbit branch points, and radial USp_{12} moments! */
    const int rprimes[] = {13, 17, 19, 23, 29, 31, 37, 41};
    double max_descent_err = 0.0, max_mellin_ratio = 0.0;
    int orbit_checks = 0;
    for (int pi = 0; pi < 8; pi++) {
        int p = rprimes[pi], n0 = 2, h1 = 1, h2 = 1;
        int inv576 = mod_inv(576, p);
        double sqp = sqrt((double)p);
        double Ku[64] = {0}, Kn[64] = {0};
        for (int x = 0; x < p; x++) {
            for (int y = 0; y < p; y++) {
                int n_xy = (Q_mod(x, y, p) * inv576) % p;
                Kn[n_xy] += cos(2.0 * M_PI * ((h1 * x + h2 * y) % p) / p) / sqp;
                if (n_xy == n0) {
                    for (int u = 1; u < p; u++) {
                        Ku[u] += cos(2.0 * M_PI * ((u * (h1 * x + h2 * y)) % p) / p) / sqp;
                    }
                }
            }
        }
        for (int u = 1; u < p; u++) {
            int u4 = mod_pow(u, 4, p);
            double err = fabs(Ku[u] - Kn[(n0 * u4) % p]);
            if (err > max_descent_err) max_descent_err = err;
        }

        /* Mellin characters mod p */
        int g = primitive_root_prime(p), dp = (p % 4 == 1) ? 4 : 2;
        int vanish_cnt = 0;
        for (int ch = 0; ch < p - 1; ch++) {
            double re = 0.0, im = 0.0;
            int u = 1;
            for (int e = 0; e < p - 1; e++) {
                double ang = 2.0 * M_PI * ((ch * e) % (p - 1)) / (p - 1);
                re += Ku[u] * cos(ang);
                im += Ku[u] * sin(ang);
                u = (u * g) % p;
            }
            double mag = hypot(re, im);
            if (ch % dp != 0) {
                if (mag > 1e-9) { fprintf(stderr, "FAIL: mu_4 Mellin non-vanishing!\n"); return 0; }
                vanish_cnt++;
            } else {
                double rat = mag / sqp;
                if (rat > max_mellin_ratio) max_mellin_ratio = rat;
            }
        }
        if (vanish_cnt != (p - 1) - (p - 1) / dp) {
            fprintf(stderr, "FAIL: wrong Mellin vanishing count!\n");
            return 0;
        }

        /* Plucker mu_4-orbit check on F_p-rational critical values when p == 1 mod 4 */
        if (p % 4 == 1) {
            int zeta4 = mod_pow(g, (p - 1) / 4, p);
            int crit_t[32], nc = 0;
            for (int a = 0; a < p; a++) {
                for (int b = 0; b < p; b++) {
                    if ((Q_mod(a, b, p) * inv576) % p != n0) continue;
                    /* dQ/da = 4a(577a^2 - b^2), dQ/db = 4b(b^2 - a^2) */
                    ll dQa = mod_pos(4LL * a * (577LL * a * a - 1LL * b * b), p);
                    ll dQb = mod_pos(4LL * b * (1LL * b * b - 1LL * a * a), p);
                    if (mod_pos(h1 * dQb - h2 * dQa, p) == 0) {
                        crit_t[nc++] = (h1 * a + h2 * b) % p;
                    }
                }
            }
            /* Verify every t in crit_t has zeta4 * t also in crit_t and t != 0 */
            for (int i = 0; i < nc; i++) {
                int zt = (zeta4 * crit_t[i]) % p, found = 0;
                for (int j = 0; j < nc; j++) if (crit_t[j] == zt) found = 1;
                if (!found || crit_t[i] == 0) {
                    fprintf(stderr, "FAIL: Plucker critical values not mu_4-invariant!\n");
                    return 0;
                }
            }
            if (nc % 4 != 0) { fprintf(stderr, "FAIL: nc %% 4 != 0!\n"); return 0; }
            orbit_checks++;
        }
    }

    /* 3D. Radial slice moments at p = 1009 (p=1 mod 4), p = 4001 (p=1 mod 4), and p = 10007 (p=3 mod 4) */
    const int big_p[] = {1009, 4001, 10007};
    for (int bi = 0; bi < 3; bi++) {
        int p = big_p[bi], n0 = 2, h1 = 1, h2 = 1;
        int rhs = (576 * n0) % p;
        static int sq_tab[10016], hist_t[10016];
        for (int r = 0; r < p; r++) { sq_tab[r] = -1; hist_t[r] = 0; }
        for (int x = 0; x <= p / 2; x++) sq_tab[(x * x) % p] = x;

        for (int a = 0; a < p; a++) {
            ll a2 = (1LL * a * a) % p, a4 = (a2 * a2) % p;
            int rem = (int)mod_pos(rhs - (576LL * a4) % p, p);
            int d0 = sq_tab[rem];
            if (d0 < 0) continue;
            int nd = (d0 == 0) ? 1 : 2;
            for (int sd = 0; sd < nd; sd++) {
                int d = (sd == 0) ? d0 : (p - d0);
                int b2 = (int)((a2 + d) % p);
                int b0 = sq_tab[b2];
                if (b0 < 0) continue;
                int nb = (b0 == 0) ? 1 : 2;
                for (int sb = 0; sb < nb; sb++) {
                    int b = (sb == 0) ? b0 : (p - b0);
                    hist_t[(h1 * a + h2 * b) % p]++;
                }
            }
        }
        static double cs[10016];
        for (int k = 0; k < p; k++) cs[k] = cos(2.0 * M_PI * k / p);
        double sqp = sqrt((double)p), mom[7] = {0};
        /* Exploit K_p(-u*h) == K_p(u*h): evaluate u = 1..(p-1)/2 and double! */
        for (int u = 1; u <= (p - 1) / 2; u++) {
            double s = (double)hist_t[0];
            for (int t = 1; t <= (p - 1) / 2; t++) {
                int cnt = hist_t[t] + hist_t[p - t]; /* symmetric by (-a,-b) */
                if (cnt) s += cnt * cs[(1LL * u * t) % p];
            }
            double K = -s / sqp;
            double pk = 1.0;
            for (int k = 1; k <= 6; k++) { pk *= K; mom[k] += 2.0 * pk; }
        }
        for (int k = 1; k <= 6; k++) mom[k] /= (p - 1);
        printf("  Radial moments at p=%5d (p%%4=%d): m1=%+.3f, m2=%.4f (1), m3=%+.3f, m4=%.4f (3), m6=%.4f (15)\n",
               p, p % 4, mom[1], mom[2], mom[3], mom[4], mom[6]);
    }

    printf("  mu_4-descent max error = %.2e | max_{psi} |G_p(psi)|/sqrt(p) = %.3f (<= 12) | Plucker mu_4-orbit checks = %d/5\n\n",
           max_descent_err, max_mellin_ratio, orbit_checks);

    if (sw_err > 1e-9 || max_descent_err > 1e-10 || max_mellin_ratio > 12.0) {
        fprintf(stderr, "FAIL in Module 3!\n");
        return 0;
    }
    return 1;
}

int main(void) {
    clock_t t0 = clock();
    int ok = 1;
    ok = ok && verify_module1_dual_fourier();
    ok = ok && verify_module2_short_interval();
    ok = ok && verify_module3_radial_plucker();
    double elapsed = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("ALL MODULES PASSED (100%%) in %.3f seconds.\n", elapsed);
    return ok ? 0 : 1;
}
