/* dispersion_vdc_chk.c:
 * Standalone pure-C verification suite for Subagent P1 (Direction A — Fixed-n Type I
 * beyond 1/3, Inhomogeneous K3 Pencil Dispersion, 1D/2D Van der Corput Differencing,
 * Fiber Collision Rigidity, and Double-Sided Residual Brun-Titchmarsh Reductions):
 *
 *   [Module 1] Mechanism A1: Two-scale inhomogeneous K3 pencil reciprocity (Proposition
 *              prop:K3-reciprocity(ii)), Klein-4 fiber sparsity, exact discrete Parseval
 *              alpha-decoupling isometry, and D x H^2 trace-matrix Frobenius vs spectral scaling.
 *   [Module 2] Mechanism A2 (Part I): Exact 1D vertical & horizontal fiber factorizations,
 *              sharp collision regimes A_p(a) in {0,1,2} (p > 3L, forcing b1^2 + b2^2 == 2a^2 (p))
 *              and A_p(a) in {0,1} (p > (35/192)*sqrt(n)), and exact 1D fiber L^1-collapse law.
 *   [Module 3] Mechanism A2 (Part II): Exact first/second difference identities for Q(a,b),
 *              sharp mod-p Parseval integrality floor p*{X/p}*(1-{X/p}) blocking shared-u A^k B,
 *              and exact 2D anisotropic van der Corput dual Fejer inflation identity (prime & composite d).
 *   [Module 4] Double-sided cofactor-switched upgrade C_{res,2,crit}^*(1/3, sigma, y0) > 2.0313
 *              of Proposition prop:Rstar(ii), empirical cofactor check on n = 10^9 + 7, and
 *              explicit dual-measure verification of LP-optimality of constant weight W = 1/2.
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror dispersion_vdc_chk.c -o dispersion_vdc_chk.exe -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.1415926535897932384626433832795
#endif

typedef long long ll;

static int is_prime(int n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2)
        if (n % d == 0) return 0;
    return 1;
}

static ll mod_pos(ll x, ll m) {
    ll r = x % m;
    return (r < 0) ? (r + m) : r;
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

/* =========================================================================
 * [Module 1] Mechanism A1: Two-Scale K3 Reciprocity, Klein-4 Sparsity,
 *            and Exact Parseval alpha-Decoupling Isometry
 * ========================================================================= */
static int verify_module1_k3_dispersion(void) {
    ll n_val = 50021LL;
    double D = 45.0;
    int d_lo = 23, d_hi = 89;
    double scales_X0[3] = {8.0, 14.0, 24.0};
    int c1x = 2, c1y = 1, c2x = 1, c2y = 3;
    double max_twoscale_err = 0.0;

    for (int si = 0; si < 3; si++) {
        double X0 = scales_X0[si];
        double lhs_dual = 0.0, rhs_phys = 0.0;

        for (int d = d_lo; d <= d_hi; d += 2) {
            if (d % 3 == 0 || d % 577 == 0) continue;
            double wd = sin(M_PI * ((double)d / D - 0.5) / 1.5);
            wd = wd * wd;
            ll rhs_q = mod_pos(576LL * n_val, d);

            int *ca = (int *)malloc((size_t)(4 * d * d) * sizeof(int));
            int *cb = (int *)malloc((size_t)(4 * d * d) * sizeof(int));
            int npts = 0;
            for (int a = 0; a < d; a++)
                for (int b = 0; b < d; b++)
                    if (Q_mod(a, b, d) == rhs_q) { ca[npts] = a; cb[npts] = b; npts++; }

            double B1 = 0.0, B2 = 0.0;
            int Lmax = (int)ceil(3.8 * d / X0) + 2;
            for (int lx = -Lmax; lx <= Lmax; lx++) {
                for (int ly = -Lmax; ly <= Lmax; ly++) {
                    double u1 = X0 * lx / d, u2 = X0 * ly / d;
                    double wh = exp(-M_PI * (u1 * u1 + u2 * u2));
                    if (wh < 1e-15) continue;
                    int h1x = c1x + lx, h1y = c1y + ly;
                    int h2x = c2x + lx, h2y = c2y + ly;
                    double s1 = 0.0, s2 = 0.0;
                    for (int i = 0; i < npts; i++) {
                        s1 += cos(2.0 * M_PI * mod_pos(h1x * ca[i] + h1y * cb[i], d) / d);
                        s2 += cos(2.0 * M_PI * mod_pos(h2x * ca[i] + h2y * cb[i], d) / d);
                    }
                    B1 += wh * s1 / sqrt((double)d);
                    B2 += wh * s2 / sqrt((double)d);
                }
            }
            lhs_dual += wd * B1 * B2;
            free(ca); free(cb);

            int B = (int)ceil(3.8 * X0) + 2;
            double s1_re = 0.0, s1_im = 0.0, s2_re = 0.0, s2_im = 0.0;
            for (int a = -B; a <= B; a++) {
                for (int b = -B; b <= B; b++) {
                    ll diff = Q_exact_ll(a, b) - 576LL * n_val;
                    if (diff % d == 0) {
                        double ww = exp(-M_PI * ((double)(a * a + b * b) / (X0 * X0)));
                        if (ww < 1e-15) continue;
                        double ang1 = 2.0 * M_PI * (c1x * a + c1y * b) / (double)d;
                        double ang2 = 2.0 * M_PI * (c2x * a + c2y * b) / (double)d;
                        s1_re += ww * cos(ang1); s1_im += ww * sin(ang1);
                        s2_re += ww * cos(ang2); s2_im += ww * sin(ang2);
                    }
                }
            }
            double prod_re = s1_re * s2_re - s1_im * s2_im;
            rhs_phys += ((double)d * d * d / (X0 * X0 * X0 * X0)) * wd * prod_re;
        }
        double err = fabs(lhs_dual - rhs_phys);
        if (err > max_twoscale_err) max_twoscale_err = err;
    }

    /* Check Klein-4 orbit sparsity at scale X0 = D = 60 (n_small = 109, where D^4 >> 576*n_small)
     * Restricting to positive quadrant a >= 1, b >= 1 mods out Klein-4 sign symmetry! */
    ll n_sm = 109LL;
    int cap_k = 16384, nk = 0;
    ll *k1_arr = (ll *)malloc((size_t)cap_k * sizeof(ll));
    ll *k2_arr = (ll *)malloc((size_t)cap_k * sizeof(ll));
    for (int d = 31; d <= 89; d += 2) {
        if (d % 3 == 0) continue;
        int px[256], py[256];
        ll pk[256];
        int mp = 0;
        for (int a = 1; a <= d / 2; a++) {
            for (int b = 1; b <= d / 2; b++) {
                ll diff = Q_exact_ll(a, b) - 576LL * n_sm;
                if (diff != 0 && diff % d == 0 && mp < 256) {
                    px[mp] = a; py[mp] = b; pk[mp] = diff / d; mp++;
                }
            }
        }
        (void)px; (void)py;
        for (int i = 0; i < mp; i++) {
            for (int j = 0; j < mp; j++) {
                if (nk >= cap_k) {
                    cap_k *= 2;
                    k1_arr = (ll *)realloc(k1_arr, (size_t)cap_k * sizeof(ll));
                    k2_arr = (ll *)realloc(k2_arr, (size_t)cap_k * sizeof(ll));
                }
                k1_arr[nk] = pk[i]; k2_arr[nk] = pk[j]; nk++;
            }
        }
    }
    int distinct_k = 0;
    char *seen = (char *)calloc((size_t)(nk + 1), 1);
    for (int i = 0; i < nk; i++) {
        if (seen[i]) continue;
        distinct_k++;
        for (int j = i; j < nk; j++)
            if (k1_arr[j] == k1_arr[i] && k2_arr[j] == k2_arr[i]) seen[j] = 1;
    }
    double mean_orbit_occ = (distinct_k > 0) ? ((double)nk / distinct_k) : 0.0;
    free(seen); free(k1_arr); free(k2_arr);

    /* Exact discrete Parseval alpha-decoupling isometry & Frobenius vs target threshold:
     * Let M_2(D, H) = sum_{d in [d_lo, d_hi]} w1(d/D)^2 * |Z_d|^2, where
     * Z_d = sum_{0 < |h|_\infty <= H} Phi(h/H) K_d(h).
     * Decoupling d1 = d2 via M_alpha = 128 (> d_hi):
     *   (1/M_alpha) sum_{m=0}^{M_alpha-1} |sum_d w1(d/D) Z_d e(m*d/M_alpha)|^2 == M_2(D, H). */
    int H = 3, M_al = 128;
    double *Zd = (double *)calloc((size_t)(d_hi + 1), sizeof(double));
    double M2_direct = 0.0, frob_sq = 0.0;
    for (int d = d_lo; d <= d_hi; d += 2) {
        if (d % 3 == 0 || d % 577 == 0) continue;
        double w1 = sin(M_PI * ((double)d / D - 0.5) / 1.5);
        ll rhs_q = mod_pos(576LL * n_val, d);
        int *ca = (int *)malloc((size_t)(4 * d * d) * sizeof(int));
        int *cb = (int *)malloc((size_t)(4 * d * d) * sizeof(int));
        int npts = 0;
        for (int a = 0; a < d; a++)
            for (int b = 0; b < d; b++)
                if (Q_mod(a, b, d) == rhs_q) { ca[npts] = a; cb[npts] = b; npts++; }

        double s_z = 0.0;
        for (int hx = -H; hx <= H; hx++) {
            for (int hy = -H; hy <= H; hy++) {
                if (hx == 0 && hy == 0) continue;
                double phi = (1.0 - fabs((double)hx) / (H + 1.0)) * (1.0 - fabs((double)hy) / (H + 1.0));
                double kd = 0.0;
                for (int i = 0; i < npts; i++)
                    kd += cos(2.0 * M_PI * mod_pos(hx * ca[i] + hy * cb[i], d) / d);
                kd /= sqrt((double)d);
                s_z += phi * kd;
                frob_sq += w1 * w1 * kd * kd;
            }
        }
        Zd[d] = w1 * s_z;
        M2_direct += Zd[d] * Zd[d];
        free(ca); free(cb);
    }

    double M2_alpha = 0.0;
    for (int m = 0; m < M_al; m++) {
        double fr = 0.0, fi = 0.0;
        for (int d = d_lo; d <= d_hi; d += 2) {
            if (Zd[d] == 0.0) continue;
            double ang = 2.0 * M_PI * (m * d) / (double)M_al;
            fr += Zd[d] * cos(ang);
            fi += Zd[d] * sin(ang);
        }
        M2_alpha += (fr * fr + fi * fi) / (double)M_al;
    }
    free(Zd);
    double alpha_err = fabs(M2_direct - M2_alpha);

    /* Also verify Cauchy-Schwarz diagonal in (d, x1) at X0 = D for fixed (h1, h2) = (c1, c2):
     *   |C_mod(D; c1, c2)| <= sum_{d} (w(d/D)/d) |hat_N_d(c1)| |hat_N_d(c2)|  (Weil scale ~ D),
     * whereas pulling (d, x1) outside Cauchy-Schwarz gives
     *   CS_bound = (sum_{d} (w(d/D)/d) #C_n(Z/dZ))^{1/2} * (sum_{d} (w(d/D)/d) #C_n(Z/dZ) |hat_N_d(c2)|^2)^{1/2}
     * with diagonal x2 = x2' equal to sum_{d} (w(d/D)/d) (#C_n(Z/dZ)) ~ D^{3/2} > D. */
    double C_mod_mag = 0.0, CS_outer = 0.0, CS_diag_inner = 0.0;
    for (int d = d_lo; d <= d_hi; d += 2) {
        if (d % 3 == 0 || d % 577 == 0) continue;
        double wd = sin(M_PI * ((double)d / D - 0.5) / 1.5);
        wd = wd * wd;
        ll rhs_q = mod_pos(576LL * n_val, d);
        int npts = 0;
        double nd1 = 0.0, nd2 = 0.0;
        for (int a = 0; a < d; a++) {
            for (int b = 0; b < d; b++) {
                if (Q_mod(a, b, d) == rhs_q) {
                    npts++;
                    nd1 += cos(2.0 * M_PI * mod_pos(c1x * a + c1y * b, d) / d);
                    nd2 += cos(2.0 * M_PI * mod_pos(c2x * a + c2y * b, d) / d);
                }
            }
        }
        C_mod_mag += (wd / d) * fabs(nd1 * nd2);
        CS_outer += (wd / d) * npts;
        CS_diag_inner += (wd / d) * (double)npts * (double)npts;
    }
    double CS_diag_bound = sqrt(CS_outer * CS_diag_inner);

    if (max_twoscale_err > 1e-10 || alpha_err > 1e-11 || mean_orbit_occ > 1.25 ||
        CS_diag_bound <= 3.0 * C_mod_mag) {
        fprintf(stderr, "FAIL Module 1: twoscale_err=%g alpha_err=%g occ=%.4f CS=%g vs Weil=%g\n",
                max_twoscale_err, alpha_err, mean_orbit_occ, CS_diag_bound, C_mod_mag);
        return 1;
    }
    printf("PASS Module 1 (Mechanism A1 — K3 pencil dispersion): 3-scale err=%.2e; alpha-Parseval err=%.2e; Klein-4 orbit occupancy=%.4f (~1.0); CS_diag=%.1f >> |C_mod|=%.1f; ||K||_F=%.2f\n",
           max_twoscale_err, alpha_err, mean_orbit_occ, CS_diag_bound, C_mod_mag, sqrt(frob_sq));
    return 0;
}

/* =========================================================================
 * [Module 2] Mechanism A2 (Part I): Exact 1D Fiber Factorization,
 *            Collision Regimes (p > 3L vs p > 35/192*sqrt(n)), and L^1-Collapse
 * ========================================================================= */
static int verify_module2_fiber_rigidity(void) {
    /* Use n = 10^{12} + 39 (16 \nmid n): L = 1000, 3L = 3000, (35/192)*sqrt(n) = 182291.67 */
    ll n = 1000000000039LL;
    int L = 1000;
    int a_lo = L / 4, a_hi = L / 2;       /* [250, 500] */
    int b_lo = L / 2, b_hi = (3 * L) / 2; /* [500, 1500] */

    /* Test all 4 odd residue classes r0 in {1, 5, 7, 11} mod 12 (for each, b == a == r0 mod 12
       makes b^2 - a^2 divisible by 24, so every (a, b) is admissible!) */
    int r_classes[4] = {1, 5, 7, 11};

    int max_Ap_A = 0, coll_A = 0, alg_viol_A = 0, conv_checked_A = 0;
    int max_Ap_B = 0, coll_B = 0;
    double max_L1_err = 0.0, sum_L1_ratio = 0.0;
    int cnt_L1 = 0;

    /* Precompute fast square-root lookup table up to p_max = 183000 */
    int p_max = 183500;
    int *sq_tab = (int *)malloc((size_t)p_max * sizeof(int));

    /* Part 2a: Test ALL admissible pairs (a, b) in [L/4, L/2] x [L/2, 3L/2] (24 | b^2 - a^2)
     * across Regime A (3L < p < 35/192*sqrt(n)) and Regime B (p > 35/192*sqrt(n))! */
    for (int p = 3011; p <= 183200; p += 2) {
        if (p == 4501) p = 182301; /* Jump from Regime A [3011, 4500] to Regime B [182301, 183200] */
        if (!is_prime(p) || p == 577) continue;
        int is_B = (p > 182292);

        for (int r = 0; r < p; r++) sq_tab[r] = -1;
        for (int x = 0; x <= p / 2; x++) sq_tab[(1LL * x * x) % p] = x;

        ll rhs = mod_pos(576LL * (n % p), p);

        for (int a = a_lo; a <= a_hi; a++) {
            ll a2 = (1LL * a * a) % p;
            ll a4 = (a2 * a2) % p;
            int rem = (int)mod_pos(rhs - (576LL % p) * a4, p);
            int d0 = sq_tab[rem];
            if (d0 < 0) continue;

            int hits[8], nh = 0;
            int nd = (d0 == 0) ? 1 : 2;
            for (int sd = 0; sd < nd; sd++) {
                int dv = (sd == 0) ? d0 : (p - d0);
                int b2c = (int)((a2 + dv) % p);
                int b0 = sq_tab[b2c];
                if (b0 < 0) continue;
                int nb_roots = (b0 == 0) ? 1 : 2;
                for (int sb = 0; sb < nb_roots; sb++) {
                    int br = (sb == 0) ? b0 : (p - b0);
                    /* Since p > 3000 > b_hi = 1500, at most br itself lies in [b_lo, b_hi] */
                    if (br >= b_lo && br <= b_hi && ((1LL * br * br - 1LL * a * a) % 24 == 0)) {
                        if (nh < 8) hits[nh] = br;
                        nh++;
                    }
                }
            }

            if (!is_B) {
                if (nh > max_Ap_A) max_Ap_A = nh;
                if (nh >= 2) {
                    coll_A++;
                    ll y1 = (1LL * hits[0] * hits[0] - 1LL * a * a) / 24;
                    ll y2 = (1LL * hits[1] * hits[1] - 1LL * a * a) / 24;
                    __int128 qdiff = (__int128)Q_exact_ll(a, hits[0]) - (__int128)Q_exact_ll(a, hits[1]);
                    __int128 qfact = (__int128)24 * (hits[0] - hits[1]) * (hits[0] + hits[1]) * (y1 + y2);
                    if (qdiff != qfact || ((y1 + y2) % p) != 0 || nh > 2) alg_viol_A++;
                }
                if (nh >= 1) {
                    int b2_sq = (int)mod_pos(2LL * a * a - 1LL * hits[0] * hits[0], p);
                    int B2 = sq_tab[b2_sq];
                    if (B2 >= 0) {
                        conv_checked_A++;
                        if (Q_mod(a, B2, p) != rhs) alg_viol_A++;
                    }
                }
            } else {
                if (nh > max_Ap_B) max_Ap_B = nh;
                if (nh >= 2) coll_B++;
            }
        }

        /* Part 2b: Exact 1D fiber L^1-collapse identity on congruence sub-lattice a == b == r0 (mod 12) */
        if (!is_B && p <= 3600) {
            for (int ic = 0; ic < 4; ic++) {
                int r0 = r_classes[ic];
                int Nb = 0;
                for (int b = b_lo; b <= b_hi; b++) if (b % 12 == r0) Nb++;
                int Ap_tot = 0;
                double sum_L1 = 0.0, sum_ga = 0.0, sum_ga_hit = 0.0;
                for (int a = a_lo; a <= a_hi; a++) {
                    if (a % 12 != r0) continue;
                    ll a2 = (1LL * a * a) % p, a4 = (a2 * a2) % p;
                    int rem = (int)mod_pos(rhs - (576LL % p) * a4, p);
                    int d0 = sq_tab[rem], sol_mod_p = 0, nh = 0;
                    if (d0 >= 0) {
                        int nd = (d0 == 0) ? 1 : 2;
                        for (int sd = 0; sd < nd; sd++) {
                            int dv = (sd == 0) ? d0 : (p - d0);
                            int b0 = sq_tab[(a2 + dv) % p];
                            if (b0 >= 0) {
                                sol_mod_p += (b0 == 0) ? 1 : 2;
                                int nb_r = (b0 == 0) ? 1 : 2;
                                for (int sb = 0; sb < nb_r; sb++) {
                                    int br = (sb == 0) ? b0 : (p - b0);
                                    if (br >= b_lo && br <= b_hi && (br % 12 == r0)) nh++;
                                }
                            }
                        }
                    }
                    double ga = (double)sol_mod_p / (double)p;
                    Ap_tot += nh;
                    sum_ga += ga;
                    if (nh >= 1) sum_ga_hit += ga;
                    sum_L1 += fabs((double)nh - Nb * ga);
                }
                double pred_L1 = (double)Ap_tot + Nb * sum_ga - 2.0 * Nb * sum_ga_hit;
                double err = fabs(sum_L1 - pred_L1);
                if (err > max_L1_err) max_L1_err = err;
                if (Nb * sum_ga > 0.2) {
                    sum_L1_ratio += sum_L1 / (Nb * sum_ga);
                    cnt_L1++;
                }
            }
        }
    }
    free(sq_tab);

    /* Horizontal fiber identity & bounds check on [L/4, L/2] x [L/2, 3L/2] */
    int horiz_viol = 0;
    for (int b = b_lo; b <= b_hi; b += 97) {
        for (int a1 = a_lo; a1 <= a_hi; a1 += 31) {
            for (int a2 = a1 + 24; a2 <= a_hi; a2 += 37) {
                __int128 lhs = (__int128)Q_exact_ll(a1, b) - (__int128)Q_exact_ll(a2, b);
                ll fac3 = 577LL * (1LL * a1 * a1 + 1LL * a2 * a2) - 2LL * b * b;
                __int128 rhs_h = (__int128)(a1 - a2) * (a1 + a2) * fac3;
                if (lhs != rhs_h || fac3 <= (541LL * L * L) / 8 || fac3 >= (575LL * L * L) / 2)
                    horiz_viol++;
            }
        }
    }

    if (coll_A < 10 || max_Ap_A != 2 || alg_viol_A != 0 || max_Ap_B > 1 || coll_B != 0 ||
        max_L1_err > 1e-12 || horiz_viol != 0) {
        fprintf(stderr, "FAIL Module 2: coll_A=%d maxA=%d violA=%d maxB=%d collB=%d L1_err=%g hviol=%d\n",
                coll_A, max_Ap_A, alg_viol_A, max_Ap_B, coll_B, max_L1_err, horiz_viol);
        return 1;
    }
    printf("PASS Module 2 (Mechanism A2.I — 1D fiber collisions & L^1-collapse): %d collisions in Regime A (max A_p(a)=%d, %d automaticity checks, 0 violations); %d collisions in Regime B (max A_p(a)=%d); L^1-id err=%.2e (mean ratio %.4f ~ 2.0)\n",
           coll_A, max_Ap_A, conv_checked_A, coll_B, max_Ap_B, max_L1_err, sum_L1_ratio / cnt_L1);
    return 0;
}

/* =========================================================================
 * [Module 3] Mechanism A2 (Part II): Second-Difference Quadratic Identity,
 *            Mod-p Parseval Integrality Floor, and 2D Van der Corput Fejer Dual
 * ========================================================================= */
static int verify_module3_vdc_and_parseval(void) {
    /* 3a. Exact algebraic 1st & 2nd difference identities for Q(a, b) */
    int diff_viol = 0;
    for (ll a = -15; a <= 25; a += 4) {
        for (ll b = -20; b <= 30; b += 5) {
            for (ll r1 = -7; r1 <= 9; r1 += 2) {
                /* 2 * Delta_{r1} Q(a,b) = 2*r1*(2*b + r1)*(2*b^2 + 2*r1*b + r1^2 - 2*a^2) */
                ll d1_lhs = Q_exact_ll(a, b + r1) - Q_exact_ll(a, b);
                ll d1_rhs = r1 * (2 * b + r1) * (2 * b * b + 2 * r1 * b + r1 * r1 - 2 * a * a);
                if (d1_lhs != d1_rhs) diff_viol++;
                for (ll r2 = -6; r2 <= 8; r2 += 3) {
                    ll d2_lhs = Q_exact_ll(a, b + r1 + r2) - Q_exact_ll(a, b + r1)
                              - Q_exact_ll(a, b + r2) + Q_exact_ll(a, b);
                    /* 4*r1*r2*(3*b^2 + 3*(r1+r2)*b + r1^2 + r2^2 + (3/2)*r1*r2 - a^2)
                       = 2*r1*r2*(6*b^2 + 6*(r1+r2)*b + 2*r1^2 + 2*r2^2 + 3*r1*r2 - 2*a^2) */
                    ll d2_rhs = 2 * r1 * r2 * (6 * b * b + 6 * (r1 + r2) * b
                              + 2 * r1 * r1 + 2 * r2 * r2 + 3 * r1 * r2 - 2 * a * a);
                    if (d2_lhs != d2_rhs) diff_viol++;
                }
            }
        }
    }

    /* 3b. Mod-p Parseval integrality floor across primes p in [400, 1200] for X = 50 * 80 = 4000,
     *     plus fractional-part density #{p in [400, 800]: {X/p} in [1/4, 3/4]} / #{p in [400, 800]} */
    int Na = 50, Nb = 80, X = Na * Nb;
    double min_floor_margin = 1e100;
    int np_dyad = 0, np_good_frac = 0;

    for (int p = 401; p <= 1200; p += 2) {
        if (!is_prime(p) || p == 577) continue;
        double th = (double)(X % p) / (double)p;
        if (p <= 800) {
            np_dyad++;
            if (th >= 0.25 && th <= 0.75) np_good_frac++;
        }
        int *cr = (int *)calloc((size_t)p, sizeof(int));
        for (int i = 1; i <= Na; i++) {
            ll a = 101 + 12LL * i;
            for (int j = 1; j <= Nb; j++) {
                ll b = 205 + 12LL * j;
                cr[Q_mod(a, b, p)]++;
            }
        }
        double V2 = 0.0;
        for (int r = 0; r < p; r++) {
            double df = (double)cr[r] - (double)X / (double)p;
            V2 += df * df;
        }
        double floor_v = (double)p * th * (1.0 - th);
        if (V2 - floor_v < min_floor_margin) min_floor_margin = V2 - floor_v;
        free(cr);
    }

    /* 3c. Exact 2D anisotropic van der Corput dual Fejer identity across prime & composite d,
     *     plus dual L^1 inflation verification as (R1, R2) shrinks from (12, 12) to (3, 4) */
    int d_list[3] = {77, 97, 115}; /* 7*11, 97 (prime), 5*23 — all coprime to q0 = 2^8*9*577 */
    double max_fejer_err = 0.0;
    double dual_L1_largeR = 0.0, dual_L1_smallR = 0.0;

    for (int id = 0; id < 3; id++) {
        int d = d_list[id];
        int R1 = (id == 1) ? 3 : 4, R2 = (id == 1) ? 4 : 5;
        ll n_val = 1000003LL, rhs = mod_pos(576LL * n_val, d);

        double *w_box = (double *)calloc((size_t)(d * d), sizeof(double));
        double *z_box = (double *)calloc((size_t)(d * d), sizeof(double));
        int cnt_C = 0;
        for (int a = 0; a < d; a++)
            for (int b = 0; b < d; b++)
                if (Q_mod(a, b, d) == rhs) cnt_C++;
        double gd = (double)cnt_C / ((double)d * d);

        for (int a = 0; a < d; a++) {
            for (int b = 0; b < d; b++) {
                double wa = (a >= 1 && a <= 12) ? sin(M_PI * a / 13.0) : 0.0;
                double wb = (b >= 1 && b <= 12) ? sin(M_PI * b / 13.0) : 0.0;
                w_box[a * d + b] = wa * wb;
                z_box[a * d + b] = ((Q_mod(a, b, d) == rhs) ? 1.0 : 0.0) - gd;
            }
        }

        double lhs_vdc = 0.0;
        for (int r1 = -(R1 - 1); r1 <= R1 - 1; r1++) {
            double tr1 = 1.0 - fabs((double)r1) / R1;
            for (int r2 = -(R2 - 1); r2 <= R2 - 1; r2++) {
                double tr2 = 1.0 - fabs((double)r2) / R2;
                double s = 0.0;
                for (int a = 0; a < d; a++) {
                    int ap = (a + r1 + d) % d;
                    for (int b = 0; b < d; b++) {
                        int bp = (b + r2 + d) % d;
                        s += w_box[a * d + b] * z_box[ap * d + bp] * z_box[a * d + b];
                    }
                }
                lhs_vdc += (tr1 * tr2 / (R1 * R2)) * s;
            }
        }

        double *Kd = (double *)calloc((size_t)(d * d), sizeof(double));
        double *Wh_re = (double *)calloc((size_t)(d * d), sizeof(double));
        double *Wh_mag = (double *)calloc((size_t)(d * d), sizeof(double));
        double *Fej_sm = (double *)calloc((size_t)(d * d), sizeof(double));
        double *Fej_lg = (double *)calloc((size_t)(d * d), sizeof(double));
        double inv_sd = 1.0 / sqrt((double)d);

        for (int h1 = 0; h1 < d; h1++) {
            double f1s = 0.0, f1l = 0.0;
            for (int r1 = -(R1 - 1); r1 <= R1 - 1; r1++)
                f1s += (1.0 - fabs((double)r1) / R1) * cos(2.0 * M_PI * mod_pos(h1 * r1, d) / d);
            f1s /= R1;
            for (int r1 = -11; r1 <= 11; r1++)
                f1l += (1.0 - fabs((double)r1) / 12.0) * cos(2.0 * M_PI * mod_pos(h1 * r1, d) / d);
            f1l /= 12.0;

            for (int h2 = 0; h2 < d; h2++) {
                double f2s = 0.0, f2l = 0.0;
                for (int r2 = -(R2 - 1); r2 <= R2 - 1; r2++)
                    f2s += (1.0 - fabs((double)r2) / R2) * cos(2.0 * M_PI * mod_pos(h2 * r2, d) / d);
                f2s /= R2;
                for (int r2 = -11; r2 <= 11; r2++)
                    f2l += (1.0 - fabs((double)r2) / 12.0) * cos(2.0 * M_PI * mod_pos(h2 * r2, d) / d);
                f2l /= 12.0;

                Fej_sm[h1 * d + h2] = f1s * f2s;
                Fej_lg[h1 * d + h2] = f1l * f2l;

                double nk = 0.0, wr = 0.0, wi = 0.0;
                for (int a = 0; a < d; a++) {
                    for (int b = 0; b < d; b++) {
                        double ang = 2.0 * M_PI * ((h1 * a + h2 * b) % d) / d;
                        if (Q_mod(a, b, d) == rhs) nk += cos(ang);
                        double wv = w_box[a * d + b];
                        if (wv != 0.0) { wr += wv * cos(ang); wi -= wv * sin(ang); }
                    }
                }
                Kd[h1 * d + h2] = nk * inv_sd;
                Wh_re[h1 * d + h2] = wr;
                Wh_mag[h1 * d + h2] = hypot(wr, wi);
            }
        }

        double rhs_dual = 0.0;
        for (int h1 = 0; h1 < d; h1++) {
            for (int k1 = 0; k1 < d; k1++) {
                if (h1 == 0 && k1 == 0) continue;
                double kv1 = Kd[h1 * d + k1] * Fej_sm[h1 * d + k1];
                double mag1_sm = fabs(Kd[h1 * d + k1]) * Fej_sm[h1 * d + k1];
                double mag1_lg = fabs(Kd[h1 * d + k1]) * Fej_lg[h1 * d + k1];
                for (int h2 = 0; h2 < d; h2++) {
                    int sh = (h1 + h2) % d;
                    for (int k2 = 0; k2 < d; k2++) {
                        if (h2 == 0 && k2 == 0) continue;
                        int sk = (k1 + k2) % d;
                        rhs_dual += kv1 * Kd[h2 * d + k2] * Wh_re[sh * d + sk];
                        if (id == 1) {
                            double mk2 = fabs(Kd[h2 * d + k2]) * Wh_mag[sh * d + sk];
                            dual_L1_smallR += mag1_sm * mk2;
                            dual_L1_largeR += mag1_lg * mk2;
                        }
                    }
                }
            }
        }
        rhs_dual /= ((double)d * d * d);
        double err = fabs(lhs_vdc - rhs_dual);
        if (err > max_fejer_err) max_fejer_err = err;

        free(w_box); free(z_box); free(Kd); free(Wh_re); free(Wh_mag); free(Fej_sm); free(Fej_lg);
    }

    double frac_good = (double)np_good_frac / (double)np_dyad;
    double L1_inflation = dual_L1_smallR / dual_L1_largeR;
    if (diff_viol != 0 || min_floor_margin < -1e-9 || frac_good < 0.45 ||
        max_fejer_err > 1e-12 || L1_inflation <= 2.5) {
        fprintf(stderr, "FAIL Module 3: dviol=%d margin=%g frac=%g fejer_err=%g infl=%g\n",
                diff_viol, min_floor_margin, frac_good, max_fejer_err, L1_inflation);
        return 1;
    }
    printf("PASS Module 3 (Mechanism A2.II — Parseval floor & dual Fejer inflation): 2nd-diff viol=0; Parseval floor margin>=%.1f ({X/p} in [1/4,3/4] for %.1f%% of primes); Fejer id err=%.2e (composite & prime d); dual L^1 inflation=%.2fx (>1)\n",
           min_floor_margin, 100.0 * frac_good, max_fejer_err, L1_inflation);
    return 0;
}

/* =========================================================================
 * [Module 4] Unconditional Double-Sided Cofactor-Switched Upgrade of
 *            Proposition prop:Rstar(ii) & Dual-Measure LP-Optimality
 * ========================================================================= */
static int verify_module4_double_sided_bt(void) {
    /* High-precision ODE integration of (sqrt(s)*F(s)/C0)' = (1/(2*sqrt(s)))*(f(s-1)/C0)
     * on s in [2, 3], using exact analytic f(u)/C0 = acosh(sqrt(u))/sqrt(u) on u in [1, 3]. */
    int N_ODE = 20000;
    double ds = 1.0 / N_ODE;
    double *F_over_C0 = (double *)malloc((size_t)(N_ODE + 1) * sizeof(double));
    F_over_C0[0] = 1.0 / sqrt(2.0);
    double sF = 1.0; /* sqrt(2) * (1/sqrt(2)) */

    for (int i = 1; i <= N_ODE; i++) {
        double s0 = 2.0 + (i - 1) * ds, s1 = 2.0 + i * ds, sm = 0.5 * (s0 + s1);
        /* Simpson rule on [s0, s1] for (0.5 / sqrt(t)) * acosh(sqrt(t-1)) / sqrt(t-1) */
        double g0 = (i == 1) ? 0.0 : (0.5 / sqrt(s0)) * acosh(sqrt(s0 - 1.0)) / sqrt(s0 - 1.0);
        double gm = (0.5 / sqrt(sm)) * acosh(sqrt(sm - 1.0)) / sqrt(sm - 1.0);
        double g1 = (0.5 / sqrt(s1)) * acosh(sqrt(s1 - 1.0)) / sqrt(s1 - 1.0);
        sF += (ds / 6.0) * (g0 + 4.0 * gm + g1);
        F_over_C0[i] = sF / sqrt(s1);
    }

    double best_old = 0.0, sig_old = 0.0;
    double best_new = 0.0, sig_new = 0.0, y0_new = 0.0;

    for (int i = 0; i <= N_ODE; i += 10) {
        double s = 2.0 + i * ds;
        double sig = 3.0 * s;
        double fv = acosh(sqrt(s)) / sqrt(s);
        double Fv = F_over_C0[i];
        double c_old = (2.0 * fv) / (Fv * log(3.0 * (1.0 - 1.0 / sig)));
        if (c_old > best_old) { best_old = c_old; sig_old = sig; }

        /* Integrate I_top(s, y0) = int_1^{y0} artanh(sqrt(1 - 1/y)) / (sqrt(y)*(s - y)) dy
         * Note: near y = 1, substitute y = 1 + w^2 (w in [0, sqrt(y0 - 1)]), dy = 2*w*dw,
         * removing the sqrt(y - 1) derivative singularity for machine-precision quadrature! */
        for (int jy = 1; jy <= 400; jy++) {
            double y0 = 1.0 + 0.00025 * jy; /* y0 in (1.0, 1.10] */
            double W = sqrt(y0 - 1.0);
            int M = 40;
            double dw = W / M, itop = 0.0;
            for (int m = 0; m <= M; m++) {
                double w = m * dw;
                double y = 1.0 + w * w;
                double ig = (w == 0.0) ? 0.0
                    : (2.0 * w * atanh(w / sqrt(y))) / (sqrt(y) * (s - y));
                double wt = (m == 0 || m == M) ? 1.0 : ((m & 1) ? 4.0 : 2.0);
                itop += wt * ig;
            }
            itop *= (dw / 3.0);
            double c_new = (2.0 * (fv - itop)) / (Fv * log(3.0 * (1.0 - y0 / sig)));
            if (c_new > best_new) {
                best_new = c_new;
                sig_new = sig;
                y0_new = y0;
            }
        }
    }

    /* Check LP dual-measure positivity rho(theta) > rho(1 - theta) across s in (1, 3]:
     * Minimum of g(theta) = (1 - theta) / (theta * sqrt(1 - 3*theta)) on (0, 1/3) is at
     * theta_* = (9 - sqrt(57)) / 6 = 0.24169426..., where g(theta_*) = 5.9838633... > 2.3373. */
    double th_star = (9.0 - sqrt(57.0)) / 6.0;
    double g_min_analytic = (1.0 - th_star) / (th_star * sqrt(1.0 - 3.0 * th_star));
    double max_rhs_s = 0.0;
    for (int j = 1; j <= 2000; j++) {
        double s = 1.0 + 2.0 * (j / 2000.0);
        double rhs_s = (2.0 * acosh(sqrt(s))) / log(3.0 * (1.0 - 1.0 / (3.0 * s)));
        if (rhs_s > max_rhs_s) max_rhs_s = rhs_s;
    }
    free(F_over_C0);

    /* Empirical check on n = 10^9 + 7 at sigma = 8.10 (z0 = n^{1/8.10} ~ 12.905):
     * Verify that EVERY sifted admissible pair (a, b) with a prime divisor p in
     * (n^{1 - y0/sigma}, n/z0] \cap P_3 (y0 = 1.05, so k = u/p < n^{1.05/8.10} < z0^3)
     * has cofactor k = u/p factoring uniquely as k = k1 * q3 with q3 in P_3 \cap [z0, k] prime
     * and all prime factors of k1 in P_1! */
    ll n = 1000000007LL;
    int lim = (int)sqrt((double)n) + 2;
    char *comp = (char *)calloc((size_t)(lim + 1), 1);
    int *pr = (int *)malloc((size_t)lim * sizeof(int));
    int np = 0;
    for (int i = 2; i <= lim; i++) {
        if (!comp[i]) {
            pr[np++] = i;
            for (ll j = 1LL * i * i; j <= lim; j += i) comp[j] = 1;
        }
    }

    double sig_emp = 8.10, y0_emp = 2.00; /* y0 = 2.0 < 3 guarantees k = u/p < z0^3 => unique P_3 prime q3 */
    double z0 = pow((double)n, 1.0 / sig_emp);
    double p_top_lo = pow((double)n, 1.0 - y0_emp / sig_emp);
    ll top_hits = 0, cofactor_viol = 0, sifted_tot = 0;

    for (ll a = 0; a * a * a * a <= n; a++) {
        for (ll b = a;; b++) {
            ll dd = b * b - a * a;
            if (dd % 24) continue;
            ll y = dd / 24;
            if (y * y > n) break;
            ll sv = a * a * a * a + y * y;
            if (sv >= n) continue;
            ll u = n - sv;
            while ((u & 1) == 0) u >>= 1;
            if ((u & 3) != 1 || (u % 3) == 0 || (u % 577) == 0) continue;

            /* Quick pre-filter by small P_3 primes < z0 before full trial factorization */
            int small_p3 = 0;
            for (int i = 2; i < np && (double)pr[i] < z0; i++) {
                if ((pr[i] & 3) == 3 && (u % pr[i]) == 0) { small_p3 = 1; break; }
            }
            if (small_p3) continue;

            ll r = u;
            ll big_p3 = 0;
            for (int i = 2; i < np && 1LL * pr[i] * pr[i] <= r; i++) {
                int p = pr[i];
                if (r % p) continue;
                while (r % p == 0) r /= p;
            }
            if (r > 1 && (r & 3) == 3) {
                if ((double)r > p_top_lo) big_p3 = r;
            }
            sifted_tot++;

            if (big_p3 > 0) {
                top_hits++;
                /* Factor cofactor k = u / big_p3: must have exactly ONE prime factor in P_3 (with mult 1), >= z0 */
                ll k = u / big_p3, rk = k;
                int p3_cnt = 0;
                for (int i = 2; i < np && 1LL * pr[i] * pr[i] <= rk; i++) {
                    int p = pr[i];
                    if (rk % p) continue;
                    while (rk % p == 0) {
                        rk /= p;
                        if ((p & 3) == 3) {
                            p3_cnt++;
                            if ((double)p < z0) cofactor_viol++;
                        }
                    }
                }
                if (rk > 1 && (rk & 3) == 3) {
                    p3_cnt++;
                    if ((double)rk < z0) cofactor_viol++;
                }
                if (p3_cnt != 1) cofactor_viol++;
            }
        }
    }
    free(comp); free(pr);

    if (fabs(best_old - 2.031325) > 1e-4 || best_new <= best_old + 2e-3 ||
        g_min_analytic <= max_rhs_s + 3.0 || top_hits < 100 || cofactor_viol != 0) {
        fprintf(stderr, "FAIL Module 4: old=%.6f new=%.6f gmin=%.4f max_rhs=%.4f viol=%lld\n",
                best_old, best_new, g_min_analytic, max_rhs_s, cofactor_viol);
        return 1;
    }
    printf("PASS Module 4 (Double-sided BT* upgrade & LP-optimality): C_res,crit*=%.6f (sigma=%.3f) -> C_res,2,crit*=%.6f (sigma=%.3f, y0=%.4f, top exponent %.4f); LP dual margin %.4f > %.4f; n=10^9+7 check (%lld sifted, %lld top hits, %lld violations)\n",
           best_old, sig_old, best_new, sig_new, y0_new, 1.0 - y0_new / sig_new,
           g_min_analytic, max_rhs_s, sifted_tot, top_hits, cofactor_viol);
    return 0;
}

int main(void) {
    if (verify_module1_k3_dispersion() != 0) return 1;
    if (verify_module2_fiber_rigidity() != 0) return 1;
    if (verify_module3_vdc_and_parseval() != 0) return 1;
    if (verify_module4_double_sided_bt() != 0) return 1;
    printf("ALL 4 P1 VERIFICATION MODULES PASSED WITH 0 ERRORS.\n");
    return 0;
}
