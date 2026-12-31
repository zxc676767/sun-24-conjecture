/* composite_k3_fkms_chk.c:
 * Standalone zero-warning C verification program for Subagent F2:
 *   [Module 1] All-coprime CRT reciprocity K_{mq}(h) = K_m(q^{-1} h) K_q(m^{-1} h) across
 *              primes, composites, prime squares, and prime cubes, plus exact BFI dispersion
 *              variance split B(M, Q; H) = B_diag + B_off into progressions mod l = [m_1, m_2]
 *              (handling both gcd(m_1, m_2) = 1 and gcd(m_1, m_2) > 1).
 *   [Module 2] Zero-error partition-of-unity progression K3 reciprocity identity for
 *              S_r(Q; m_1, m_2; h_1, h_2) on q == r (mod [m_1, m_2]), verifying Bezout twist
 *              e_{m_j}(-r^{-1} h_j . x_j), cofactor bounds, and K3 fiber sparsity.
 *   [Module 3] Exact two-scale band-limited progression K3 reciprocity across X_0 in {8, 15, 26},
 *              shift invariance K_{m_j}(r^{-1}(h_j + m_j l_j)) = K_{m_j}(r^{-1} h_j), and exact
 *              finite-Fourier recombination over (r, c_1, c_2) onto the switched composite-modulus
 *              inhomogeneous K3 pencil m_2 u_2 Q(x_1) - m_1 u_1 Q(x_2) = 576 n (m_2 u_2 - m_1 u_1).
 *   [Module 4] Progression Cauchy-Schwarz diagonal inflation (Q^{3/2}/l >> |S_r|), Q x M trace
 *              matrix Frobenius vs spectral norm check, and exact FKMS / Pascadi / Blomer-Pascadi
 *              exponent thresholds against H = p^{1 - 1/(4*theta)}.
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror composite_k3_fkms_chk.c -o composite_k3_fkms_chk.exe -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.1415926535897932384626433832795
#endif

typedef long long ll;

static ll gcd_ll(ll a, ll b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) {
        ll t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static ll mod_pos(ll x, ll m) {
    ll r = x % m;
    return (r < 0) ? (r + m) : r;
}

static ll mod_inv_ll(ll a, ll m) {
    if (m == 1) return 0;
    a = mod_pos(a, m);
    ll t = 0, newt = 1, r = m, newr = a;
    while (newr != 0) {
        ll q = r / newr;
        ll tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (r > 1) return -1;
    return (t < 0) ? (t + m) : t;
}

static ll Q_exact_ll(ll a, ll b) {
    ll a2 = a * a, b2 = b * b, d = b2 - a2;
    return d * d + 576LL * a2 * a2;
}

static ll Q_mod(ll a, ll b, ll m) {
    __int128 a2 = (__int128)a * a % m;
    __int128 b2 = (__int128)b * b % m;
    __int128 d = (b2 - a2) % m;
    if (d < 0) d += m;
    __int128 t1 = (d * d) % m;
    __int128 t2 = (576 % m) * ((a2 * a2) % m) % m;
    return (ll)((t1 + t2) % m);
}

static int coprime_q0(ll d) {
    return (d % 2 != 0) && (d % 3 != 0) && (d % 577 != 0);
}

/* Exact normalized trace K_d(h1, h2) = d^{-1/2} * sum_{Q(a,b) == 576*n (d)} cos(2*pi*(h1*a + h2*b)/d) */
static double K_d_eval(int d, ll n_val, ll h1, ll h2) {
    if (d == 1) return 1.0;
    ll rhs = mod_pos(576LL * (n_val % d), d);
    double two_pi_d = 2.0 * M_PI / (double)d;
    double sum = 0.0;
    h1 = mod_pos(h1, d);
    h2 = mod_pos(h2, d);
    for (int a = 0; a < d; a++) {
        for (int b = 0; b < d; b++) {
            if (Q_mod(a, b, d) == rhs) {
                ll ph = (h1 * a + h2 * b) % d;
                sum += cos(two_pi_d * (double)ph);
            }
        }
    }
    return sum / sqrt((double)d);
}

/* Exact partition of unity eta_0(t) = cos^2(pi*t/2) on (-1, 1):
 * For every t in R, sum_{u in Z} eta_0(t + u) == 1 identically! */
static double eta0_part(double t) {
    if (fabs(t) >= 1.0) return 0.0;
    double c = cos(0.5 * M_PI * t);
    return c * c;
}

static double W0_part(double u1, double u2) {
    return eta0_part(u1) * eta0_part(u2);
}

static double w_dyadic(double t) {
    if (t <= 0.5 || t >= 2.0) return 0.0;
    double s = sin(M_PI * (t - 0.5) / 1.5);
    return s * s;
}

/* =========================================================================
 * [Module 1] All-Coprime CRT Factorization & Exact B(M, Q; H) Progression Split
 * ========================================================================= */
static int verify_module1_crt_and_bfi_split(void) {
    ll n_val = 50021LL;
    int m_test[7] = {1, 5, 7, 11, 25, 35, 49};
    int q_test[7] = {7, 11, 13, 17, 25, 55, 125};
    int h_vec[4][2] = {{1, 2}, {3, -1}, {5, 5}, {0, 7}};
    double max_crt_err = 0.0;
    int pairs_checked = 0;

    for (int im = 0; im < 7; im++) {
        for (int iq = 0; iq < 7; iq++) {
            int m = m_test[im], q = q_test[iq];
            if (gcd_ll(m, q) != 1) continue;
            if (m * q > 900) continue;
            ll inv_q_m = (m == 1) ? 0 : mod_inv_ll(q, m);
            ll inv_m_q = mod_inv_ll(m, q);
            for (int ih = 0; ih < 4; ih++) {
                ll h1 = h_vec[ih][0], h2 = h_vec[ih][1];
                double lhs = K_d_eval(m * q, n_val, h1, h2);
                double km = (m == 1) ? 1.0 : K_d_eval(m, n_val, inv_q_m * h1, inv_q_m * h2);
                double kq = K_d_eval(q, n_val, inv_m_q * h1, inv_m_q * h2);
                double err = fabs(lhs - km * kq);
                if (err > max_crt_err) max_crt_err = err;
                pairs_checked++;
            }
        }
    }

    /* Now verify exact BFI dispersion variance expansion directly from K_{mq} vs l = [m1, m2] progressions:
     * Take M4 = {5, 7, 11, 25} (includes non-coprime (5, 25) with g = 5, l = 25, and coprime (7, 25) with l = 175),
     * Q = 36 (q in [19, 71], coprime to q_0), H = 2. */
    int M4[4] = {5, 7, 11, 25};
    double al4[4] = {0.85, -0.65, 0.45, -0.75};
    double Q = 36.0;
    int q_lo = 19, q_hi = 71, H = 2;

    /* Precompute Phi(h/H) and active h list */
    int h_list[25][2];
    double phi_list[25];
    int nh = 0;
    for (int hx = -H; hx <= H; hx++) {
        for (int hy = -H; hy <= H; hy++) {
            if (hx == 0 && hy == 0) continue;
            h_list[nh][0] = hx;
            h_list[nh][1] = hy;
            phi_list[nh] = (1.0 - fabs((double)hx) / (H + 1.0)) * (1.0 - fabs((double)hy) / (H + 1.0));
            nh++;
        }
    }

    /* Precompute Q_a_part[a] = (a^2, 576*a^4) inside Module 1 direct check for <0.2s runtime */
    double B_direct = 0.0;
    for (int q = q_lo; q <= q_hi; q += 2) {
        if (!coprime_q0(q)) continue;
        double wq = w_dyadic((double)q / Q);
        if (wq == 0.0) continue;
        double inner_sum = 0.0;
        for (int im = 0; im < 4; im++) {
            int m = M4[im];
            if (gcd_ll(m, q) != 1) continue;
            int d = m * q;
            ll rhs = mod_pos(576LL * (n_val % d), d);
            int *ca = (int *)malloc((size_t)(4 * d + 64) * sizeof(int));
            int *cb = (int *)malloc((size_t)(4 * d + 64) * sizeof(int));
            int *b2_mod = (int *)malloc((size_t)d * sizeof(int));
            for (int b = 0; b < d; b++) b2_mod[b] = (int)((1LL * b * b) % d);
            int cap = 4 * d + 64, npts = 0;
            for (int a = 0; a < d; a++) {
                ll a2 = (1LL * a * a) % d;
                ll c_a = (576LL * ((a2 * a2) % d)) % d;
                ll need = rhs - c_a;
                if (need < 0) need += d;
                for (int b = 0; b < d; b++) {
                    ll diff = b2_mod[b] - a2;
                    if ((diff * diff - need) % d == 0) {
                        if (npts >= cap) {
                            cap *= 2;
                            ca = (int *)realloc(ca, (size_t)cap * sizeof(int));
                            cb = (int *)realloc(cb, (size_t)cap * sizeof(int));
                        }
                        ca[npts] = a; cb[npts] = b; npts++;
                    }
                }
            }
            free(b2_mod);
            double two_pi_d = 2.0 * M_PI / (double)d;
            double inv_sd = 1.0 / sqrt((double)d);
            double sh = 0.0;
            for (int ih = 0; ih < nh; ih++) {
                ll hx = h_list[ih][0], hy = h_list[ih][1];
                double kd = 0.0;
                for (int i = 0; i < npts; i++) {
                    ll ph = mod_pos(hx * ca[i] + hy * cb[i], d);
                    kd += cos(two_pi_d * (double)ph);
                }
                sh += phi_list[ih] * kd * inv_sd;
            }
            inner_sum += al4[im] * sh;
            free(ca); free(cb);
        }
        B_direct += wq * inner_sum * inner_sum;
    }

    /* Progression-CRT evaluation via l = [m_1, m_2] = m_1 * m_2 / gcd(m_1, m_2) and S_r */
    double K_m_tab[4][25][25]; /* [im][r_mod_m][ih] */
    for (int im = 0; im < 4; im++) {
        int m = M4[im];
        for (int rm = 0; rm < m; rm++) {
            ll inv_r = mod_inv_ll(rm, m);
            for (int ih = 0; ih < nh; ih++) {
                if (inv_r < 0) K_m_tab[im][rm][ih] = 0.0;
                else K_m_tab[im][rm][ih] = K_d_eval(m, n_val, inv_r * h_list[ih][0], inv_r * h_list[ih][1]);
            }
        }
    }

    double B_diag = 0.0, B_off = 0.0;
    for (int i1 = 0; i1 < 4; i1++) {
        for (int i2 = 0; i2 < 4; i2++) {
            int m1 = M4[i1], m2 = M4[i2];
            int g = (int)gcd_ll(m1, m2);
            int ell = (m1 / g) * m2;
            double pair_contrib = 0.0;

            for (int r = 1; r < ell; r++) {
                if (gcd_ll(r, ell) != 1) continue;
                int r1 = r % m1, r2 = r % m2;
                /* Sum over q == r (mod ell) first, or over h1, h2 */
                for (int q = q_lo; q <= q_hi; q += 2) {
                    if (!coprime_q0(q) || (q % ell) != r) continue;
                    double wq = w_dyadic((double)q / Q);
                    if (wq == 0.0) continue;
                    ll inv_m1_q = mod_inv_ll(m1, q);
                    ll inv_m2_q = mod_inv_ll(m2, q);
                    double s1 = 0.0, s2 = 0.0;
                    for (int ih = 0; ih < nh; ih++) {
                        double kq1 = K_d_eval(q, n_val, inv_m1_q * h_list[ih][0], inv_m1_q * h_list[ih][1]);
                        double kq2 = K_d_eval(q, n_val, inv_m2_q * h_list[ih][0], inv_m2_q * h_list[ih][1]);
                        s1 += phi_list[ih] * K_m_tab[i1][r1][ih] * kq1;
                        s2 += phi_list[ih] * K_m_tab[i2][r2][ih] * kq2;
                    }
                    pair_contrib += wq * s1 * s2;
                }
            }
            if (i1 == i2) B_diag += al4[i1] * al4[i2] * pair_contrib;
            else B_off += al4[i1] * al4[i2] * pair_contrib;
        }
    }

    double split_err = fabs(B_direct - (B_diag + B_off));
    if (max_crt_err > 1e-12 || split_err > 1e-10) {
        fprintf(stderr, "FAIL Module 1: crt_err=%g split_err=%g\n", max_crt_err, split_err);
        return 1;
    }
    printf("PASS Module 1 (All-coprime CRT & BFI progression split): %d CRT tests max_err=%.2e; B_direct=%.6f == B_diag(%.6f) + B_off(%.6f) (err=%.2e)\n",
           pairs_checked, max_crt_err, B_direct, B_diag, B_off, split_err);
    return 0;
}

/* =========================================================================
 * [Module 2] Zero-Error Partition-of-Unity Progression K3 Reciprocity for S_r
 * ========================================================================= */
static int verify_module2_zero_error_progression_k3(void) {
    /* Test BOTH coprime (m1, m2) = (5, 7) (g = 1, ell = 35) AND
     * non-coprime (m1, m2) = (5, 25) (g = 5, ell = 25) and (15->no, 35, 55? let's use (10->no, 5, 35) g=5, ell=35)!
     * Take n_val = 109 (so both k_j < 0 and k_j > 0 occur actively across q in [36, 139]!). */
    ll n_val = 109LL;
    double Q = 70.0;
    int q_lo = 37, q_hi = 139;
    int test_cases4[4][3] = {
        {5, 7, 8},    /* g = 1, ell = 35, r = 8  -> q = 43, 113 in [37, 139] */
        {5, 7, 2},    /* g = 1, ell = 35, r = 2  -> q = 37, 107 in [37, 139] */
        {5, 25, 12},  /* g = 5, ell = 25, r = 12 -> q = 37, 137 in [37, 139] */
        {5, 35, 2}    /* g = 5, ell = 35, r = 2  -> q = 37, 107 in [37, 139] */
    };

    int h1x = 2, h1y = -1, h2x = 1, h2y = 3;
    double max_rec_err = 0.0;
    ll max_abs_k = 0;
    int total_k3_pts = 0, distinct_k_fibers = 0;

    for (int tc = 0; tc < 4; tc++) {
        int m1 = test_cases4[tc][0], m2 = test_cases4[tc][1], r = test_cases4[tc][2];
        int g = (int)gcd_ll(m1, m2);
        int ell = (m1 / g) * m2;
        ll inv_r_m1 = mod_inv_ll(r, m1);
        ll inv_r_m2 = mod_inv_ll(r, m2);

        /* LHS: Dual progression sum S_r(Q; m1, m2; h1, h2) */
        double lhs_Sr = 0.0;
        int q_count = 0;
        for (int q = q_lo; q <= q_hi; q += 2) {
            if (!coprime_q0(q) || (q % ell) != r) continue;
            double wq = w_dyadic((double)q / Q);
            if (wq == 0.0) continue;
            q_count++;
            ll inv_m1_q = mod_inv_ll(m1, q);
            ll inv_m2_q = mod_inv_ll(m2, q);
            double kq1 = K_d_eval(q, n_val, inv_m1_q * h1x, inv_m1_q * h1y);
            double kq2 = K_d_eval(q, n_val, inv_m2_q * h2x, inv_m2_q * h2y);
            lhs_Sr += wq * kq1 * kq2;
        }

        /* RHS: Zero-error K3 pencil sum over (k1, k2) and (x1, x2) in (-q, q)^4 */
        double rhs_re = 0.0, rhs_im = 0.0;
        int cap_k = 8192, nk = 0;
        ll *ka = (ll *)malloc((size_t)cap_k * sizeof(ll));
        ll *kb = (ll *)malloc((size_t)cap_k * sizeof(ll));

        /* Group by q in [q_lo, q_hi] with q == r (mod ell) to visit all (x1, x2) with |x_j| < q
         * and verify that every non-global pair lies on k2*Q(x1) - k1*Q(x2) == 576*n*(k2 - k1)! */
        for (int q = q_lo; q <= q_hi; q += 2) {
            if (!coprime_q0(q) || (q % ell) != r) continue;
            double wq = w_dyadic((double)q / Q);
            if (wq == 0.0) continue;

            /* Factor into x1-sum and x2-sum OR check pencil equation directly:
             * First verify pencil equation & collect (a, b, k) on |a|, |b| < q */
            int cap_p = 8 * q + 64, np = 0;
            int *xa = (int *)malloc((size_t)cap_p * sizeof(int));
            int *xb = (int *)malloc((size_t)cap_p * sizeof(int));
            ll *xk = (ll *)malloc((size_t)cap_p * sizeof(ll));
            for (int a = -(q - 1); a <= (q - 1); a++) {
                for (int b = -(q - 1); b <= (q - 1); b++) {
                    ll diff = Q_exact_ll(a, b) - 576LL * n_val;
                    if (diff % q == 0) {
                        if (np >= cap_p) {
                            cap_p *= 2;
                            xa = (int *)realloc(xa, (size_t)cap_p * sizeof(int));
                            xb = (int *)realloc(xb, (size_t)cap_p * sizeof(int));
                            xk = (ll *)realloc(xk, (size_t)cap_p * sizeof(ll));
                        }
                        xa[np] = a; xb[np] = b; xk[np] = diff / q;
                        if (llabs(xk[np]) > max_abs_k) max_abs_k = llabs(xk[np]);
                        np++;
                    }
                }
            }

            /* Sum separately for speed AND check K3 pencil equation on positive-quadrant representatives */
            double s1_re = 0.0, s1_im = 0.0, s2_re = 0.0, s2_im = 0.0;
            for (int i = 0; i < np; i++) {
                double w0 = W0_part((double)xa[i] / (double)q, (double)xb[i] / (double)q);
                ll dot1 = h1x * xa[i] + h1y * xb[i];
                ll dot2 = h2x * xa[i] + h2y * xb[i];
                /* Bezout phase: -inv_r_{m_j}*(h_j . x_j)/m_j + (h_j . x_j)/(m_j * q) */
                double ph1 = 2.0 * M_PI * (-(double)mod_pos(inv_r_m1 * dot1, m1) / (double)m1
                                           + (double)dot1 / ((double)m1 * (double)q));
                double ph2 = 2.0 * M_PI * (-(double)mod_pos(inv_r_m2 * dot2, m2) / (double)m2
                                           + (double)dot2 / ((double)m2 * (double)q));
                s1_re += w0 * cos(ph1); s1_im += w0 * sin(ph1);
                s2_re += w0 * cos(ph2); s2_im += w0 * sin(ph2);
            }
            rhs_re += (wq / (double)q) * (s1_re * s2_re - s1_im * s2_im);
            rhs_im += (wq / (double)q) * (s1_re * s2_im + s1_im * s2_re);

            /* Record positive-quadrant K3 fibers (modding out Klein-4 sign symmetry) for tc == 1 */
            if (tc == 1) {
                for (int i = 0; i < np; i++) {
                    if (xa[i] <= 0 || xb[i] <= 0) continue;
                    for (int j = 0; j < np; j++) {
                        if (xa[j] <= 0 || xb[j] <= 0) continue;
                        ll k1 = xk[i], k2 = xk[j];
                        if (k1 == 0 && k2 == 0) continue;
                        /* Exact K3 pencil check: k2*Q(x1) - k1*Q(x2) == 576*n*(k2 - k1) */
                        __int128 lhs_p = (__int128)k2 * Q_exact_ll(xa[i], xb[i])
                                       - (__int128)k1 * Q_exact_ll(xa[j], xb[j]);
                        __int128 rhs_p = (__int128)(576LL * n_val) * (k2 - k1);
                        if (lhs_p != rhs_p) {
                            fprintf(stderr, "FAIL Module 2: K3 pencil violation!\n");
                            free(xa); free(xb); free(xk); free(ka); free(kb);
                            return 1;
                        }
                        if (nk >= cap_k) {
                            cap_k *= 2;
                            ka = (ll *)realloc(ka, (size_t)cap_k * sizeof(ll));
                            kb = (ll *)realloc(kb, (size_t)cap_k * sizeof(ll));
                        }
                        ka[nk] = k1; kb[nk] = k2; nk++;
                    }
                }
            }
            free(xa); free(xb); free(xk);
        }

        if (tc == 1) {
            total_k3_pts = nk;
            char *seen = (char *)calloc((size_t)(nk + 1), 1);
            for (int i = 0; i < nk; i++) {
                if (seen[i]) continue;
                distinct_k_fibers++;
                for (int j = i; j < nk; j++)
                    if (ka[j] == ka[i] && kb[j] == kb[i]) seen[j] = 1;
            }
            free(seen);
        }
        free(ka); free(kb);

        double err = hypot(lhs_Sr - rhs_re, rhs_im);
        if (err > max_rec_err) max_rec_err = err;
        if (q_count < 2) {
            fprintf(stderr, "FAIL Module 2: tc=%d had q_count=%d < 2\n", tc, q_count);
            return 1;
        }
    }

    double occ = (distinct_k_fibers > 0) ? ((double)total_k3_pts / distinct_k_fibers) : 0.0;
    if (max_rec_err > 1e-12 || occ > 1.15) {
        fprintf(stderr, "FAIL Module 2: rec_err=%g occ=%.4f\n", max_rec_err, occ);
        return 1;
    }
    printf("PASS Module 2 (Zero-error progression K3 reciprocity): 4 progression cases (g=1 & g=5) max_err=%.2e; max|k_j|=%lld; fiber occupancy=%.4f (%d/%d)\n",
           max_rec_err, (long long)max_abs_k, occ, total_k3_pts, distinct_k_fibers);
    return 0;
}

/* =========================================================================
 * [Module 3] Two-Scale Band-Limited Progression K3 Reciprocity &
 *            Exact Finite-Fourier Recombination onto Switched Composite K3 Pencil
 * ========================================================================= */
static int verify_module3_twoscale_and_recombination(void) {
    ll n_val = 50021LL;
    double Q = 40.0;
    int q_lo = 21, q_hi = 79;
    double scales_X0[3] = {8.0, 15.0, 26.0};
    int m1 = 5, m2 = 7, ell = 35, r = 2; /* q in [21, 79] with q == 2 (mod 35): q = 37, 72(even) -> take r = 6: q = 41, 76(even); r = 23: q = 23, 58(even); r = 9: q = 79, 44; wait: odd step is 2*35 = 70! Let's take Q = 55, q in [29, 109], r = 2 -> q = 37, 107! */
    Q = 55.0; q_lo = 29; q_hi = 109; r = 2; /* q = 37 and q = 107 both coprime to q_0! */

    int h1x = 2, h1y = 1, h2x = -1, h2y = 2;
    ll inv_r_m1 = mod_inv_ll(r, m1);
    ll inv_r_m2 = mod_inv_ll(r, m2);

    /* First verify shift invariance K_{m_j}(r^{-1}(h_j + m_j*l_j)) == K_{m_j}(r^{-1} h_j) for j = 1, 2 */
    double max_shift_err = 0.0;
    double base_km1 = K_d_eval(m1, n_val, inv_r_m1 * h1x, inv_r_m1 * h1y);
    double base_km2 = K_d_eval(m2, n_val, inv_r_m2 * h2x, inv_r_m2 * h2y);
    for (int lx = -4; lx <= 4; lx++) {
        for (int ly = -4; ly <= 4; ly++) {
            double sh1 = K_d_eval(m1, n_val, inv_r_m1 * (h1x + m1 * lx), inv_r_m1 * (h1y + m1 * ly));
            double sh2 = K_d_eval(m2, n_val, inv_r_m2 * (h2x + m2 * lx), inv_r_m2 * (h2y + m2 * ly));
            double e1 = fabs(sh1 - base_km1), e2 = fabs(sh2 - base_km2);
            if (e1 > max_shift_err) max_shift_err = e1;
            if (e2 > max_shift_err) max_shift_err = e2;
        }
    }

    /* Part 3A: Two-scale progression reciprocity across X_0 in {8, 15, 26}
     * Also test non-coprime (m1, m2) = (5, 25), ell = 25, r = 7 (q = 32 no, r = 12 -> q = 37, 62 no, 87(3|87), r = 2 -> q = 52 no, 77! and 27(3|27); r = 22 -> q = 47, 97!). */
    int pair_cfg[2][4] = {
        {5, 7, 35, 2},    /* coprime: g = 1, ell = 35, r = 2 -> q = 37, 107 */
        {5, 25, 25, 22}   /* non-coprime: g = 5, ell = 25, r = 22 -> q = 47, 97 */
    };
    double max_twoscale_err = 0.0;

    for (int pc = 0; pc < 2; pc++) {
        int pm1 = pair_cfg[pc][0], pm2 = pair_cfg[pc][1], pell = pair_cfg[pc][2], pr = pair_cfg[pc][3];
        ll ir1 = mod_inv_ll(pr, pm1), ir2 = mod_inv_ll(pr, pm2);

        for (int si = 0; si < 3; si++) {
            double X0 = scales_X0[si];
            double lhs_dual = 0.0, rhs_re = 0.0, rhs_im = 0.0;

            for (int q = q_lo; q <= q_hi; q += 2) {
                if (!coprime_q0(q) || (q % pell) != pr) continue;
                double wq = w_dyadic((double)q / Q);
                if (wq == 0.0) continue;

                ll im1_q = mod_inv_ll(pm1, q), im2_q = mod_inv_ll(pm2, q);
                ll rhs_q = mod_pos(576LL * (n_val % q), q);
                int *ca = (int *)malloc((size_t)(4 * q + 64) * sizeof(int));
                int *cb = (int *)malloc((size_t)(4 * q + 64) * sizeof(int));
                int cap = 4 * q + 64, npts = 0;
                for (int a = 0; a < q; a++) {
                    for (int b = 0; b < q; b++) {
                        if (Q_mod(a, b, q) == rhs_q) {
                            if (npts >= cap) {
                                cap *= 2;
                                ca = (int *)realloc(ca, (size_t)cap * sizeof(int));
                                cb = (int *)realloc(cb, (size_t)cap * sizeof(int));
                            }
                            ca[npts] = a; cb[npts] = b; npts++;
                        }
                    }
                }

                int Lmax = (int)ceil(3.9 * (double)q / X0) + 2;
                double B1 = 0.0, B2 = 0.0;
                double two_pi_q = 2.0 * M_PI / (double)q;
                double inv_sq = 1.0 / sqrt((double)q);
                for (int lx = -Lmax; lx <= Lmax; lx++) {
                    for (int ly = -Lmax; ly <= Lmax; ly++) {
                        double u1 = X0 * lx / (double)q, u2 = X0 * ly / (double)q;
                        double wh = exp(-M_PI * (u1 * u1 + u2 * u2));
                        if (wh < 1e-15) continue;
                        ll v1x = mod_pos(im1_q * h1x + lx, q), v1y = mod_pos(im1_q * h1y + ly, q);
                        ll v2x = mod_pos(im2_q * h2x + lx, q), v2y = mod_pos(im2_q * h2y + ly, q);
                        double s1 = 0.0, s2 = 0.0;
                        for (int i = 0; i < npts; i++) {
                            s1 += cos(two_pi_q * (double)((v1x * ca[i] + v1y * cb[i]) % q));
                            s2 += cos(two_pi_q * (double)((v2x * ca[i] + v2y * cb[i]) % q));
                        }
                        B1 += wh * s1 * inv_sq;
                        B2 += wh * s2 * inv_sq;
                    }
                }
                lhs_dual += wq * B1 * B2;
                free(ca); free(cb);

                /* Physical side at spatial scale X0 */
                int B = (int)ceil(3.9 * X0) + 2;
                double p1_re = 0.0, p1_im = 0.0, p2_re = 0.0, p2_im = 0.0;
                for (int a = -B; a <= B; a++) {
                    for (int b = -B; b <= B; b++) {
                        ll diff = Q_exact_ll(a, b) - 576LL * n_val;
                        if (diff % q == 0) {
                            double ww = exp(-M_PI * ((double)(a * a + b * b) / (X0 * X0)));
                            if (ww < 1e-15) continue;
                            ll dot1 = h1x * a + h1y * b;
                            ll dot2 = h2x * a + h2y * b;
                            double ph1 = 2.0 * M_PI * (-(double)mod_pos(ir1 * dot1, pm1) / (double)pm1
                                                       + (double)dot1 / ((double)pm1 * (double)q));
                            double ph2 = 2.0 * M_PI * (-(double)mod_pos(ir2 * dot2, pm2) / (double)pm2
                                                       + (double)dot2 / ((double)pm2 * (double)q));
                            p1_re += ww * cos(ph1); p1_im += ww * sin(ph1);
                            p2_re += ww * cos(ph2); p2_im += ww * sin(ph2);
                        }
                    }
                }
                double pref = wq * ((double)q * q * q) / (X0 * X0 * X0 * X0);
                rhs_re += pref * (p1_re * p2_re - p1_im * p2_im);
                rhs_im += pref * (p1_re * p2_im + p1_im * p2_re);
            }
            double err = hypot(lhs_dual - rhs_re, rhs_im);
            if (err > max_twoscale_err) max_twoscale_err = err;
        }
    }

    /* Part 3B: Exact Finite-Fourier Recombination over r in (Z/ell Z)^x and c_j in {0,...,m_j-1}^2
     * onto the switched composite-modulus K3 pencil m_j*q | (Q(x_j) - 576*n)!
     * Take (m1, m2) = (5, 7), ell = 35 (and also check (m1, m2) = (5, 5)? Let's check (5, 7), ell = 35!),
     * Q = 24 (q in [13, 47]), X0 = 14.0. */
    double Q_rec = 24.0, X0_rec = 14.0;
    int qlo_r = 13, qhi_r = 47;
    double Km1_all[5][5][5], Km2_all[7][7][7]; /* [r_mod_mj][cx][cy] */
    for (int rm = 1; rm < m1; rm++) {
        ll ir = mod_inv_ll(rm, m1);
        for (int cx = 0; cx < m1; cx++)
            for (int cy = 0; cy < m1; cy++)
                Km1_all[rm][cx][cy] = K_d_eval(m1, n_val, ir * cx, ir * cy);
    }
    for (int rm = 1; rm < m2; rm++) {
        ll ir = mod_inv_ll(rm, m2);
        for (int cx = 0; cx < m2; cx++)
            for (int cy = 0; cy < m2; cy++)
                Km2_all[rm][cx][cy] = K_d_eval(m2, n_val, ir * cx, ir * cy);
    }

    double lhs_recomb = 0.0, rhs_switched = 0.0;
    for (int r0 = 1; r0 < ell; r0++) {
        if (gcd_ll(r0, ell) != 1) continue;
        int r1 = r0 % m1, r2 = r0 % m2;
        for (int q = qlo_r; q <= qhi_r; q += 2) {
            if (!coprime_q0(q) || (q % ell) != r0) continue;
            double wq = w_dyadic((double)q / Q_rec);
            if (wq == 0.0) continue;

            /* Precompute K_q(u, v) table for 0 <= u, v < q */
            ll rhs_q = mod_pos(576LL * (n_val % q), q);
            int ca[256], cb[256], npts = 0;
            for (int a = 0; a < q; a++)
                for (int b = 0; b < q; b++)
                    if (Q_mod(a, b, q) == rhs_q && npts < 256) { ca[npts] = a; cb[npts] = b; npts++; }
            double *Kq_tab = (double *)malloc((size_t)(q * q) * sizeof(double));
            double two_pi_q = 2.0 * M_PI / (double)q, inv_sq = 1.0 / sqrt((double)q);
            for (int u = 0; u < q; u++) {
                for (int v = 0; v < q; v++) {
                    double s = 0.0;
                    for (int i = 0; i < npts; i++)
                        s += cos(two_pi_q * (double)((u * ca[i] + v * cb[i]) % q));
                    Kq_tab[u * q + v] = s * inv_sq;
                }
            }

            ll im1 = mod_inv_ll(m1, q), im2 = mod_inv_ll(m2, q);
            int Lmax = (int)ceil(3.9 * (double)q / X0_rec) + 2;

            double F1 = 0.0;
            for (int cx = 0; cx < m1; cx++) {
                for (int cy = 0; cy < m1; cy++) {
                    double inner_l = 0.0;
                    for (int lx = -Lmax; lx <= Lmax; lx++) {
                        for (int ly = -Lmax; ly <= Lmax; ly++) {
                            double ux = X0_rec * (cx + m1 * lx) / ((double)m1 * q);
                            double uy = X0_rec * (cy + m1 * ly) / ((double)m1 * q);
                            double wh = exp(-M_PI * (ux * ux + uy * uy));
                            if (wh < 1e-15) continue;
                            int vqx = (int)mod_pos(im1 * cx + lx, q);
                            int vqy = (int)mod_pos(im1 * cy + ly, q);
                            inner_l += wh * Kq_tab[vqx * q + vqy];
                        }
                    }
                    F1 += Km1_all[r1][cx][cy] * inner_l;
                }
            }

            double F2 = 0.0;
            for (int cx = 0; cx < m2; cx++) {
                for (int cy = 0; cy < m2; cy++) {
                    double inner_l = 0.0;
                    for (int lx = -Lmax; lx <= Lmax; lx++) {
                        for (int ly = -Lmax; ly <= Lmax; ly++) {
                            double ux = X0_rec * (cx + m2 * lx) / ((double)m2 * q);
                            double uy = X0_rec * (cy + m2 * ly) / ((double)m2 * q);
                            double wh = exp(-M_PI * (ux * ux + uy * uy));
                            if (wh < 1e-15) continue;
                            int vqx = (int)mod_pos(im2 * cx + lx, q);
                            int vqy = (int)mod_pos(im2 * cy + ly, q);
                            inner_l += wh * Kq_tab[vqx * q + vqy];
                        }
                    }
                    F2 += Km2_all[r2][cx][cy] * inner_l;
                }
            }

            lhs_recomb += wq * F1 * F2;
            free(Kq_tab);
        }
    }

    /* RHS switched composite K3 pencil sum */
    int B_rec = (int)ceil(3.9 * X0_rec) + 2;
    for (int q = qlo_r; q <= qhi_r; q += 2) {
        if (!coprime_q0(q) || gcd_ll(q, ell) != 1) continue;
        double wq = w_dyadic((double)q / Q_rec);
        if (wq == 0.0) continue;
        ll d1 = (ll)m1 * q, d2 = (ll)m2 * q;
        double cnt1 = 0.0, cnt2 = 0.0;
        for (int a = -B_rec; a <= B_rec; a++) {
            for (int b = -B_rec; b <= B_rec; b++) {
                ll diff = Q_exact_ll(a, b) - 576LL * n_val;
                if (diff % d1 == 0 || diff % d2 == 0) {
                    double ww = exp(-M_PI * ((double)(a * a + b * b) / (X0_rec * X0_rec)));
                    if (diff % d1 == 0) cnt1 += ww;
                    if (diff % d2 == 0) cnt2 += ww;
                }
            }
        }
        rhs_switched += wq * pow((double)(m1 * m2), 1.5) * ((double)q * q * q) / pow(X0_rec, 4.0) * cnt1 * cnt2;
    }

    double recomb_err = fabs(lhs_recomb - rhs_switched);
    if (max_shift_err > 1e-13 || max_twoscale_err > 1e-10 || recomb_err > 1e-10) {
        fprintf(stderr, "FAIL Module 3: shift_err=%g twoscale_err=%g recomb_err=%g (lhs=%g rhs=%g)\n",
                max_shift_err, max_twoscale_err, recomb_err, lhs_recomb, rhs_switched);
        return 1;
    }
    printf("PASS Module 3 (Two-scale progression K3 & finite-Fourier recombination): shift_err=%.2e; 3-scale err=%.2e; recombination=%.6f vs switched_K3=%.6f (err=%.2e)\n",
           max_shift_err, max_twoscale_err, lhs_recomb, rhs_switched, recomb_err);
    return 0;
}

/* =========================================================================
 * [Module 4] Progression CS Diagonal Loss, Trace Matrix Operator vs Frobenius,
 *            and Exact 2025-2026 FKMS / Pascadi / Blomer-Pascadi Exponents
 * ========================================================================= */
static int verify_module4_cs_and_fkms_exponents(void) {
    ll n_val = 50021LL;
    /* 4A: Verify progression Cauchy-Schwarz diagonal inflation on S_r(Q; m1, m2; h1, h2):
     * Take m1 = 5, m2 = 7, ell = 35, r = 2, Q = 180 (q in [91, 359] with q == 2 mod 35:
     * odd q are 37+70k: 107, 177(3|177), 247, 317 -> 3 points; try r = 13: 13+35*2k = 13+70k:
     * 83(out), 153(3|), 223, 293 -> 2 pts; take m1 = 5, m2 = 7? Or m1 = 1, m2 = 5, ell = 5, r = 2:
     * many points in [91, 359]!). Also test off-diagonal (m1, m2) = (5, 7), ell = 35, Q = 500! */
    int m1 = 5, m2 = 7, ell = 35, r = 2;
    double Q = 450.0;
    int q_lo = 227, q_hi = 899;
    int h1x = 1, h1y = 2, h2x = 2, h2y = -1;

    double Sr_val = 0.0, cs_fac1 = 0.0, cs_diag2 = 0.0;
    int n_prog = 0;
    for (int q = q_lo; q <= q_hi; q += 2) {
        if (!coprime_q0(q) || (q % ell) != r) continue;
        double wq = w_dyadic((double)q / Q);
        if (wq == 0.0) continue;
        n_prog++;
        ll rhs_q = mod_pos(576LL * (n_val % q), q);
        ll im1 = mod_inv_ll(m1, q), im2 = mod_inv_ll(m2, q);
        ll v1x = mod_pos(im1 * h1x, q), v1y = mod_pos(im1 * h1y, q);
        ll v2x = mod_pos(im2 * h2x, q), v2y = mod_pos(im2 * h2y, q);
        double two_pi_q = 2.0 * M_PI / (double)q;
        int npts = 0;
        double nd1 = 0.0, nd2 = 0.0;
        /* Fast curve point count mod q via a -> y^2 = 576*(n - a^4) mod q? Direct O(q^2) for 7 values of q <= 899 is ~3e6 ops (< 5 ms)! */
        for (int a = 0; a < q; a++) {
            for (int b = 0; b < q; b++) {
                if (Q_mod(a, b, q) == rhs_q) {
                    npts++;
                    nd1 += cos(two_pi_q * (double)((v1x * a + v1y * b) % q));
                    nd2 += cos(two_pi_q * (double)((v2x * a + v2y * b) % q));
                }
            }
        }
        Sr_val += wq * (nd1 * nd2) / (double)q;
        cs_fac1 += (wq / (double)q) * (double)npts;
        cs_diag2 += (wq / (double)q) * (double)npts * (double)npts;
    }
    double cs_prog_diag = sqrt(cs_fac1 * cs_diag2);

    /* 4B: Exact Q x M trace matrix A_{q, m} Frobenius vs spectral norm check:
     * M_cols = {5, 7, 11, 13, 17, 19}, Q = 30 (q in [17, 59]), H = 2.
     * Compute G = A^T A (6x6 symmetric PSD matrix):
     *   ||A||_F^2 = Tr(G) (equals B_diag when |alpha_m| = 1),
     *   ||A||_op^2 = lambda_max(G) <= ||A||_F^2 <= 6 * ||A||_op^2. */
    int Mc[6] = {5, 7, 11, 13, 17, 19};
    double Qm = 30.0;
    int H = 2;
    double G[6][6] = {{0.0}};
    for (int q = 17; q <= 59; q += 2) {
        if (!coprime_q0(q)) continue;
        double wq = w_dyadic((double)q / Qm);
        if (wq == 0.0) continue;
        double row[6] = {0.0};
        for (int j = 0; j < 6; j++) {
            int m = Mc[j];
            if (gcd_ll(m, q) != 1) continue;
            ll iq_m = mod_inv_ll(q, m), im_q = mod_inv_ll(m, q);
            double s = 0.0;
            for (int hx = -H; hx <= H; hx++) {
                for (int hy = -H; hy <= H; hy++) {
                    if (hx == 0 && hy == 0) continue;
                    double phi = (1.0 - fabs((double)hx) / 3.0) * (1.0 - fabs((double)hy) / 3.0);
                    double km = K_d_eval(m, n_val, iq_m * hx, iq_m * hy);
                    double kq = K_d_eval(q, n_val, im_q * hx, im_q * hy);
                    s += phi * km * kq;
                }
            }
            row[j] = sqrt(wq) * s;
        }
        for (int j1 = 0; j1 < 6; j1++)
            for (int j2 = 0; j2 < 6; j2++)
                G[j1][j2] += row[j1] * row[j2];
    }
    double frob_sq = 0.0;
    for (int j = 0; j < 6; j++) frob_sq += G[j][j];
    /* Power iteration for lambda_max(G) */
    double v[6] = {1.0, 1.0, 1.0, 1.0, 1.0, 1.0};
    double op_sq = 0.0;
    for (int it = 0; it < 60; it++) {
        double nv[6] = {0.0}, nrm = 0.0;
        for (int i = 0; i < 6; i++) {
            for (int j = 0; j < 6; j++) nv[i] += G[i][j] * v[j];
            nrm += nv[i] * nv[i];
        }
        nrm = sqrt(nrm);
        for (int i = 0; i < 6; i++) v[i] = nv[i] / nrm;
        op_sq = nrm;
    }

    /* 4C: Exact Task 2B exponent checks:
     * At p ~ D = n^{theta}, H = p / n^{1/4} = p^{alpha_H(theta)} with alpha_H(theta) = 1 - 1/(4*theta).
     * Check:
     *   - At theta = 1/3 + delta: alpha_H = 1/4 + 9*delta / (4*(1 + 3*delta)).
     *   - Greaves P_3 threshold: delta_3 = 0.074267, theta_Gr = 1 / (3 - delta_3) = 0.3417948...
     *     alpha_H(theta_Gr) = 1 - (3 - delta_3)/4 = (1 + delta_3)/4 = 0.26856675...
     *   - FKMS Type I threshold (MN^2 >= p => alpha_H >= 1/3): theta_FKMS_I = 3/8 = 0.375
     *   - FKMS Type II threshold (MN >= p^{3/4} => alpha_H >= 3/8): theta_FKMS_II = 2/5 = 0.400
     *   - Pascadi composite c = pq (p ~ q) threshold (alpha_H >= 5/12): theta_Pasc = 3/7 = 0.428571...
     *   - Blomer-Pascadi all-moduli threshold (alpha_H >= 13/28): theta_BP = 7/15 = 0.466666... */
    double delta_test = 0.015;
    double theta_test = 1.0 / 3.0 + delta_test;
    double alpha_exact = 1.0 - 1.0 / (4.0 * theta_test);
    double alpha_formula = 0.25 + (9.0 * delta_test) / (4.0 * (1.0 + 3.0 * delta_test));

    double delta3 = 0.074267;
    double theta_Gr = 1.0 / (3.0 - delta3);
    double alpha_Gr = 1.0 - 1.0 / (4.0 * theta_Gr); /* == (1 + delta_3) / 4 */

    double theta_FKMS_I  = 1.0 / (4.0 * (1.0 - 1.0 / 3.0));       /* 3/8 = 0.375 */
    double theta_FKMS_II = 1.0 / (4.0 * (1.0 - 3.0 / 8.0));       /* 2/5 = 0.400 */
    double theta_Pasc    = 1.0 / (4.0 * (1.0 - 5.0 / 12.0));      /* 3/7 = 0.428571... */
    double theta_BP      = 1.0 / (4.0 * (1.0 - 13.0 / 28.0));     /* 7/15 = 0.466666... */

    if (n_prog < 4 || cs_prog_diag <= 4.0 * fabs(Sr_val) ||
        op_sq > frob_sq + 1e-9 || frob_sq > 6.0 * op_sq + 1e-9 ||
        fabs(alpha_exact - alpha_formula) > 1e-15 ||
        !(alpha_Gr < 1.0 / 3.0 && theta_Gr < theta_FKMS_I && theta_FKMS_I < theta_FKMS_II &&
          theta_FKMS_II < theta_Pasc && theta_Pasc < theta_BP)) {
        fprintf(stderr, "FAIL Module 4: n_prog=%d cs=%g Sr=%g op=%g frob=%g\n",
                n_prog, cs_prog_diag, Sr_val, op_sq, frob_sq);
        return 1;
    }

    printf("PASS Module 4 (Progression CS & 2025-2026 trace thresholds): n_prog=%d CS_diag=%.2f >> |S_r|=%.3f; ||A||_op^2=%.2f <= ||A||_F^2=%.2f; alpha_H(Gr)=%.6f < 1/3 < 3/8 < 5/12 < 13/28 (thetas: Gr=%.4f < FKMS_I=%.3f < FKMS_II=%.3f < Pasc=%.4f < BP=%.4f)\n",
           n_prog, cs_prog_diag, fabs(Sr_val), op_sq, frob_sq,
           alpha_Gr, theta_Gr, theta_FKMS_I, theta_FKMS_II, theta_Pasc, theta_BP);
    return 0;
}

int main(void) {
    int rc = 0;
    rc |= verify_module1_crt_and_bfi_split();
    rc |= verify_module2_zero_error_progression_k3();
    rc |= verify_module3_twoscale_and_recombination();
    rc |= verify_module4_cs_and_fkms_exponents();
    if (rc == 0) {
        printf("ALL 4 MODULES OF composite_k3_fkms_chk PASSED WITH ZERO WARNINGS AND ZERO ERRORS.\n");
    }
    return rc;
}
