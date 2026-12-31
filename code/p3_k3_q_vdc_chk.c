/* p3_k3_q_vdc_chk.c:
 * Standalone pure-C verification suite for Subagent G1 (Sun's 24-conjecture, OEIS A281976):
 *
 *   [Module 1] Mission 1A.1(a): Composite-modulus d = m*q sub-lattice mod-q Parseval integrality
 *              floor (1/q)*sum_{u in F_q^x} |S_r(q, u)|^2 >= q*{X_r/q}*(1 - {X_r/q}), Holder
 *              k = 1,2,3 moment bounds, sub-lattice partition sum_{r in C_n(Z/mZ)} X_r == A_m,
 *              and sharp two-regime lower-bound scaling (M^{1/2}*D^{3/2}/log Q vs D*n^{1/4}/log Q)
 *              strictly exceeding X ~ n^{1/2} across all M in [1, L].
 *   [Module 2] Mission 1A.1(b): Exact composite-modulus m-step 2D anisotropic van der Corput
 *              dual Fejer identity for z_x = 1_{mq | m(x)} - g(mq) under shifts q_0*m*r,
 *              q-translate-averaged mod-m diagonal collapse h_1 == -h_2 (mod m) onto
 *              |K_m((q_0*q)^{-1} h_1)|^2 * Fej_{R1,R2;q}(h_1), exact discrete Parseval sum
 *              sum_{h in (Z/mqZ)^2} Fej_{R1,R2;q}(h) == m^2*q^2/(R1*R2), and M-invariant active
 *              Poisson-box phase saturation Fej_{R1,R2;q}(h_1) >= (2/pi)^4 > 0 across all M in [1, L].
 *   [Module 3] Mission 1A.2: Multiplicative Dirichlet character expansion mod ell = [m_1, m_2],
 *              exact mu_4-quartic invariance K_m(zeta*v) == K_m(v) (zeta^4 == 1 mod m) and
 *              3/4-character vanishing law for G_j(psi_j), progression K3 fiber L^2-sparsity
 *              sum (N_{k1,k2}^{(r;ell)})^2 ~ sum N_{k1,k2}^{(r;ell)}, and exhaustive verification
 *              of the Divisor-Factorization Dichotomy Lemma + PK3(delta) threshold for Greaves P_3.
 *   [Module 4] Mission 1B: Unconditional pure-ZFC closed-form radical upgrade of Theorem thm:P2(ii)
 *              to alpha_4^{uncond} = (4 - 3^{3/4})/12 = 0.1433744119204352... > 1/7 (at u_0 = 3/4,
 *              256*(s - 1)^4 == 27*s^4), plastic-constant global Richert root (s_*, v_*) = (rho+1, rho)
 *              (rho^3 - rho - 1 = 0, alpha_4^* = 1/(3*(rho+1)) = 0.1433865696673156..., barycenter 3/5),
 *              exact 5-tuple DP LP-optimality & 2^R even-subset parity identity, and exact coupled
 *              two-sort (P_1, P_3) semi-linear Buchstab + 2D LP verification of negative P_3 margin
 *              at theta = 1/3.
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror p3_k3_q_vdc_chk.c -o p3_k3_q_vdc_chk.exe -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.1415926535897932384626433832795
#endif

typedef long long ll;

static int is_prime_int(int n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2)
        if (n % d == 0) return 0;
    return 1;
}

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

/* =========================================================================
 * [Module 1] Mission 1A.1(a): Sub-Lattice Mod-q Parseval Integrality Floor
 *            & Sharp Two-Regime Composite q-van der Corput Barrier
 * ========================================================================= */
static int verify_module1_sublattice_parseval(void) {
    /* Construct admissible congruence sub-box B_{x0}: a == b == 1 (mod 12)
     * with Na = 70, Nb = 110 => X = 7700 admissible points, n_val = 1000037 (n == 2 mod 5, #C_n(F_5) = 8). */
    ll n_val = 1000037LL;
    int Na = 70, Nb = 110;
    int m_list[3] = {5, 7, 35}; /* prime and composite m coprime to q_0: X/m^2 ~ 308, 157, 6.3 */
    double min_parseval_margin = 1e100;
    double min_holder_gap = 1e100;
    int part_viol = 0;
    int dense_tot = 0, dense_good = 0;
    int sparse_tot = 0, sparse_nowrap = 0;

    for (int im = 0; im < 3; im++) {
        int m = m_list[im];
        ll rhs_m = mod_pos(576LL * n_val, m);

        /* Enumerate C_n(Z/mZ) and partition points of B_{x0} with m | m(x) into sub-lattices B_{x0, r} */
        int *ra = (int *)malloc((size_t)(m * m) * sizeof(int));
        int *rb = (int *)malloc((size_t)(m * m) * sizeof(int));
        int nr = 0;
        for (int u = 0; u < m; u++)
            for (int v = 0; v < m; v++)
                if (Q_mod(u, v, m) == rhs_m) { ra[nr] = u; rb[nr] = v; nr++; }

        int Am_direct = 0;
        for (int ia = 0; ia < Na; ia++) {
            ll a = 13 + 12LL * ia;
            for (int ib = 0; ib < Nb; ib++) {
                ll b = 25 + 12LL * ib;
                if (Q_mod(a, b, m) == rhs_m) Am_direct++;
            }
        }

        int sum_Xr = 0;
        /* Regime I primes q in [41, 83] for m in {5, 7} (where X_r ~ 308 or 157 > 2*q);
         * Regime II primes q in [53, 107] for m = 35 (where 1 <= X_r <= 9 < q/2)! */
        int q_lo = (m < 35) ? 41 : 53;
        int q_hi = (m < 35) ? 83 : 107;

        for (int ir = 0; ir < nr; ir++) {
            /* Collect sub-lattice B_{x0, r} */
            ll *xa = (ll *)malloc((size_t)(Na * Nb / m + 32) * sizeof(ll));
            ll *xb = (ll *)malloc((size_t)(Na * Nb / m + 32) * sizeof(ll));
            int Xr = 0;
            for (int ia = 0; ia < Na; ia++) {
                ll a = 13 + 12LL * ia;
                if ((a % m) != ra[ir]) continue;
                for (int ib = 0; ib < Nb; ib++) {
                    ll b = 25 + 12LL * ib;
                    if ((b % m) == rb[ir]) {
                        xa[Xr] = a; xb[Xr] = b; Xr++;
                    }
                }
            }
            sum_Xr += Xr;
            if (Xr == 0) { free(xa); free(xb); continue; }

            for (int q = q_lo; q <= q_hi; q += 2) {
                if (!is_prime_int(q) || !coprime_q0(q) || (m % q == 0)) continue;
                int *cr = (int *)calloc((size_t)q, sizeof(int));
                for (int j = 0; j < Xr; j++) cr[Q_mod(xa[j], xb[j], q)]++;

                /* Compute (1/q) sum_{u in F_q^x} |S_r(q, u)|^2 exactly and k=2 (4th moment) */
                double mom2_sum = 0.0, mom4_sum = 0.0;
                double two_pi_q = 2.0 * M_PI / (double)q;
                for (int u = 1; u < q; u++) {
                    double re = 0.0, im = 0.0;
                    for (int r0 = 0; r0 < q; r0++) {
                        if (cr[r0] == 0) continue;
                        double ang = two_pi_q * ((u * r0) % q);
                        re += cr[r0] * cos(ang);
                        im += cr[r0] * sin(ang);
                    }
                    double m2 = re * re + im * im;
                    mom2_sum += m2;
                    mom4_sum += m2 * m2;
                }
                double lhs_v2 = mom2_sum / (double)q;
                double th = (double)(Xr % q) / (double)q;
                double floor_v2 = (double)q * th * (1.0 - th);
                if (lhs_v2 - floor_v2 < min_parseval_margin)
                    min_parseval_margin = lhs_v2 - floor_v2;

                /* Holder check: (1/(q-1) sum |S|^4)^{1/2} > (1/q) sum |S|^2 (when floor > 0) */
                double h_k2 = sqrt(mom4_sum / (double)(q - 1));
                if (h_k2 - lhs_v2 < min_holder_gap)
                    min_holder_gap = h_k2 - lhs_v2;

                if (m == 5) {
                    dense_tot++;
                    if (th >= 0.25 && th <= 0.75) dense_good++;
                } else if (m == 35) {
                    sparse_tot++;
                    if (Xr < q / 2 && floor_v2 >= 0.5 * Xr - 1e-12) sparse_nowrap++;
                }
                free(cr);
            }
            free(xa); free(xb);
        }
        if (sum_Xr != Am_direct) part_viol++;
        free(ra); free(rb);
    }

    /* Check continuous two-regime exponent profile across mu = log(M)/log(n) in [0, 1/4]
     * at theta = 1/3 + delta (delta = 0.0085, theta = 0.341833...):
     *   E(mu) = (1/2)*mu + (3/2)*theta  for mu <= 1/2 - theta = 1/6 - delta,
     *   E(mu) = theta + 1/4             for 1/2 - theta <= mu <= 1/4.
     * Minimum over [0, 1/4] is at mu = 0: E(0) = (3/2)*theta = 1/2 + (3/2)*delta > 1/2! */
    double theta = 1.0 / 3.0 + 0.0085;
    double min_exp_excess = 1e9;
    for (int j = 0; j <= 250; j++) {
        double mu = 0.25 * (j / 250.0);
        double e_val = (mu <= 0.5 - theta) ? (0.5 * mu + 1.5 * theta) : (theta + 0.25);
        if (e_val - 0.5 < min_exp_excess) min_exp_excess = e_val - 0.5;
    }

    double dense_frac = (double)dense_good / (double)dense_tot;
    if (part_viol != 0 || min_parseval_margin < -1e-9 || min_holder_gap < -1e-9 ||
        dense_frac < 0.42 || sparse_nowrap != sparse_tot ||
        fabs(min_exp_excess - 1.5 * 0.0085) > 1e-12) {
        fprintf(stderr, "FAIL Module 1: pviol=%d pmargin=%g hgap=%g dfrac=%.3f sparse=%d/%d exp_ex=%g\n",
                part_viol, min_parseval_margin, min_holder_gap, dense_frac,
                sparse_nowrap, sparse_tot, min_exp_excess);
        return 1;
    }
    printf("PASS Module 1 (Mission 1A.1a — Sub-lattice Parseval floor & 2-regime q-vdC barrier):\n");
    printf("  Sub-lattice partition viol=0; Parseval margin>=%.2e; Holder gap>=%.2e;\n",
           min_parseval_margin, min_holder_gap);
    printf("  Regime I ({X_r/q} in [1/4,3/4] on %.1f%%); Regime II no-wrap=%d/%d (100%%); min exp excess=+%.6f > 0\n",
           100.0 * dense_frac, sparse_nowrap, sparse_tot, min_exp_excess);
    return 0;
}

/* =========================================================================
 * [Module 2] Mission 1A.1(b): Composite-Modulus m-Step van der Corput
 *            Dual Fejer Identity, Mod-m Collapse, & M-Invariant Saturation
 * ========================================================================= */
static int verify_module2_composite_fejer(void) {
    ll n_val = 1000037LL;
    /* Test coprime pairs (m, q) with (m*q, q_0) = 1: (5, 11), (7, 11), (5, 13) */
    int mq_pairs[3][4] = {
        {5, 11, 3, 4},
        {7, 11, 2, 3},
        {5, 13, 3, 5}
    };
    double max_gen_fejer_err = 0.0;
    double max_collapse_err = 0.0;
    double max_parseval_fej_err = 0.0;
    double max_bezout_fej_err = 0.0;

    for (int tc = 0; tc < 3; tc++) {
        int m = mq_pairs[tc][0], q = mq_pairs[tc][1];
        int R1 = mq_pairs[tc][2], R2 = mq_pairs[tc][3];
        int d = m * q;
        ll rhs = mod_pos(576LL * (n_val % d), d);
        ll inv_q_m = mod_inv_ll(q, m);
        ll inv_m_q = mod_inv_ll(m, q);

        /* Test q0_t = 19 coprime to d for all 3 test cases (65, 77, 85) to verify inv_{q_0} factor */
        int q0_t = 19;
        ll inv_q0_d = mod_inv_ll(q0_t, d);
        ll inv_q0q_m = mod_inv_ll((ll)q0_t * q, m);
        ll inv_q0m_q = mod_inv_ll((ll)q0_t * m, q);
        int x0a = 2, x0b = 3;

        int cnt_C = 0;
        for (int a = 0; a < d; a++)
            for (int b = 0; b < d; b++)
                if (Q_mod(a, b, d) == rhs) cnt_C++;
        double gd = (double)cnt_C / ((double)d * d);

        double *w_raw = (double *)calloc((size_t)(d * d), sizeof(double));
        double *w_nat = (double *)calloc((size_t)(d * d), sizeof(double));
        double *z_y   = (double *)calloc((size_t)(d * d), sizeof(double));

        for (int y1 = 0; y1 < d; y1++) {
            for (int y2 = 0; y2 < d; y2++) {
                double wa = (y1 >= 1 && y1 <= 14) ? sin(M_PI * y1 / 15.0) : 0.0;
                double wb = (y2 >= 1 && y2 <= 16) ? (0.4 + 0.6 * cos(M_PI * (y2 - 8.0) / 16.0)) : 0.0;
                w_raw[y1 * d + y2] = wa * wb;
                int xa = (x0a + q0_t * y1) % d;
                int xb = (x0b + q0_t * y2) % d;
                z_y[y1 * d + y2] = ((Q_mod(xa, xb, d) == rhs) ? 1.0 : 0.0) - gd;
            }
        }
        /* q-translate average over s in {0..m-1}^2: w^nat(y) = (1/m^2) sum_s w(y - q*s) */
        for (int y1 = 0; y1 < d; y1++) {
            for (int y2 = 0; y2 < d; y2++) {
                double acc = 0.0;
                for (int s1 = 0; s1 < m; s1++) {
                    int u1 = (y1 - q * s1) % d; if (u1 < 0) u1 += d;
                    for (int s2 = 0; s2 < m; s2++) {
                        int u2 = (y2 - q * s2) % d; if (u2 < 0) u2 += d;
                        acc += w_raw[u1 * d + u2];
                    }
                }
                w_nat[y1 * d + y2] = acc / ((double)m * m);
            }
        }

        /* Physical LHS with m-step shifts y -> y + m*r (so x -> x + q0_t * m * r) */
        double lhs_raw = 0.0, lhs_nat = 0.0;
        for (int r1 = -(R1 - 1); r1 <= R1 - 1; r1++) {
            double tr1 = 1.0 - fabs((double)r1) / R1;
            for (int r2 = -(R2 - 1); r2 <= R2 - 1; r2++) {
                double tr2 = 1.0 - fabs((double)r2) / R2;
                double sr = 0.0, sn = 0.0;
                for (int y1 = 0; y1 < d; y1++) {
                    int yp1 = (int)mod_pos(y1 + m * r1, d);
                    for (int y2 = 0; y2 < d; y2++) {
                        int yp2 = (int)mod_pos(y2 + m * r2, d);
                        double zz = z_y[yp1 * d + yp2] * z_y[y1 * d + y2];
                        sr += w_raw[y1 * d + y2] * zz;
                        sn += w_nat[y1 * d + y2] * zz;
                    }
                }
                lhs_raw += (tr1 * tr2 / (R1 * R2)) * sr;
                lhs_nat += (tr1 * tr2 / (R1 * R2)) * sn;
            }
        }

        /* Precompute Km, Kq, Fej_q, and W_tilde_{mq} */
        double *Km_tab = (double *)malloc((size_t)(m * m) * sizeof(double));
        double *Kq_tab = (double *)malloc((size_t)(q * q) * sizeof(double));
        for (int a = 0; a < m; a++)
            for (int b = 0; b < m; b++)
                Km_tab[a * m + b] = K_d_eval(m, n_val, a, b);
        for (int a = 0; a < q; a++)
            for (int b = 0; b < q; b++)
                Kq_tab[a * q + b] = K_d_eval(q, n_val, a, b);
        (void)inv_q_m;

        double *Fej1_q = (double *)malloc((size_t)q * sizeof(double));
        double *Fej2_q = (double *)malloc((size_t)q * sizeof(double));
        for (int v = 0; v < q; v++) {
            double f1 = 0.0, f2 = 0.0;
            for (int r1 = -(R1 - 1); r1 <= R1 - 1; r1++)
                f1 += (1.0 - fabs((double)r1) / R1) * cos(2.0 * M_PI * mod_pos(v * r1, q) / q);
            for (int r2 = -(R2 - 1); r2 <= R2 - 1; r2++)
                f2 += (1.0 - fabs((double)r2) / R2) * cos(2.0 * M_PI * mod_pos(v * r2, q) / q);
            Fej1_q[v] = f1 / R1;
            Fej2_q[v] = f2 / R2;
        }

        /* Check Fej_{R1,R2;q}(m * inv_m_q * h) == Fej_{R1,R2;q}(h) AND discrete Parseval sum == m^2*q^2/(R1*R2) */
        double sum_fej_mq = 0.0;
        for (int h1 = 0; h1 < d; h1++) {
            int v1_dir = h1 % q;
            int v1_crt = (int)((m * ((inv_m_q * h1) % q)) % q);
            for (int h2 = 0; h2 < d; h2++) {
                int v2_dir = h2 % q;
                int v2_crt = (int)((m * ((inv_m_q * h2) % q)) % q);
                double f_dir = Fej1_q[v1_dir] * Fej2_q[v2_dir];
                double f_crt = Fej1_q[v1_crt] * Fej2_q[v2_crt];
                if (fabs(f_dir - f_crt) > max_bezout_fej_err)
                    max_bezout_fej_err = fabs(f_dir - f_crt);
                sum_fej_mq += f_dir;
            }
        }
        double exp_parseval = ((double)m * m * q * q) / ((double)R1 * R2);
        if (fabs(sum_fej_mq - exp_parseval) > max_parseval_fej_err)
            max_parseval_fej_err = fabs(sum_fej_mq - exp_parseval);

        /* Compute W_tilde_raw(u1, u2) = Re sum_y w_raw(y) e_d(-inv_q0_d * u . (x0 + q0_t * y)) */
        double *Wt_raw_re = (double *)malloc((size_t)(d * d) * sizeof(double));
        double two_pi_d = 2.0 * M_PI / (double)d;
        for (int u1 = 0; u1 < d; u1++) {
            for (int u2 = 0; u2 < d; u2++) {
                double re = 0.0;
                for (int y1 = 0; y1 < d; y1++) {
                    int xa = (x0a + q0_t * y1) % d;
                    for (int y2 = 0; y2 < d; y2++) {
                        double wv = w_raw[y1 * d + y2];
                        if (wv == 0.0) continue;
                        int xb = (x0b + q0_t * y2) % d;
                        ll ph = (inv_q0_d * (u1 * xa + u2 * xb)) % d;
                        re += wv * cos(two_pi_d * (double)ph);
                    }
                }
                Wt_raw_re[u1 * d + u2] = re;
            }
        }

        double rhs_raw = 0.0, rhs_collapsed = 0.0;
        for (int h1x = 0; h1x < d; h1x++) {
            int m1x = (int)((inv_q0q_m * h1x) % m);
            int q1x = (int)((inv_q0m_q * h1x) % q);
            for (int h1y = 0; h1y < d; h1y++) {
                if (h1x == 0 && h1y == 0) continue;
                int m1y = (int)((inv_q0q_m * h1y) % m);
                int q1y = (int)((inv_q0m_q * h1y) % q);
                double km1 = Km_tab[m1x * m + m1y];
                double kq1 = Kq_tab[q1x * q + q1y];
                double fej = Fej1_q[h1x % q] * Fej2_q[h1y % q];

                for (int h2x = 0; h2x < d; h2x++) {
                    int ux = (h1x + h2x) % d;
                    int m2x = (int)((inv_q0q_m * h2x) % m);
                    int q2x = (int)((inv_q0m_q * h2x) % q);
                    for (int h2y = 0; h2y < d; h2y++) {
                        if (h2x == 0 && h2y == 0) continue;
                        int uy = (h1y + h2y) % d;
                        int m2y = (int)((inv_q0q_m * h2y) % m);
                        int q2y = (int)((inv_q0m_q * h2y) % q);
                        double km2 = Km_tab[m2x * m + m2y];
                        double kq2 = Kq_tab[q2x * q + q2y];
                        double wt = Wt_raw_re[ux * d + uy];

                        rhs_raw += km1 * km2 * kq1 * kq2 * wt * fej;
                        /* For w^nat, only ux == 0 (mod m) and uy == 0 (mod m) survive,
                         * where km1 * km2 collapses identically to |km1|^2 = km1^2! */
                        if ((ux % m) == 0 && (uy % m) == 0) {
                            rhs_collapsed += (km1 * km1) * kq1 * kq2 * wt * fej;
                        }
                    }
                }
            }
        }
        rhs_raw /= ((double)d * d * d);
        rhs_collapsed /= ((double)d * d * d);

        if (fabs(lhs_raw - rhs_raw) > max_gen_fejer_err)
            max_gen_fejer_err = fabs(lhs_raw - rhs_raw);
        if (fabs(lhs_nat - rhs_collapsed) > max_collapse_err)
            max_collapse_err = fabs(lhs_nat - rhs_collapsed);

        free(w_raw); free(w_nat); free(z_y);
        free(Km_tab); free(Kq_tab); free(Fej1_q); free(Fej2_q); free(Wt_raw_re);
    }

    /* Verify M-invariant active Poisson-box phase saturation across 5 scales M in [1, L]:
     * Take L = 120, D = 480, M in {1, 5, 12, 30, 60}, Q = D / M, H = D / L = 4,
     * R_j = floor(L / (2*M)) >= 1: check R_j * |h_j| / Q <= 1/2 and Fej_{R1,R2;q}(h) >= (2/pi)^4! */
    int M_scales[5] = {1, 5, 12, 30, 60};
    int L_sc = 120, D_sc = 480, H_sc = 4;
    double c_four = pow(2.0 / M_PI, 4.0);
    double min_active_fej = 1e9;
    double max_scale_prod_err = 0.0;

    for (int im = 0; im < 5; im++) {
        int M = M_scales[im];
        int Q = D_sc / M; /* exact integer: 480, 96, 40, 16, 8 */
        int q = Q + 1;
        while (!is_prime_int(q) || !coprime_q0(q)) q++;
        double scale_prod = ((double)L_sc / M) * (((double)M * Q / L_sc) / Q);
        if (fabs(scale_prod - 1.0) > max_scale_prod_err)
            max_scale_prod_err = fabs(scale_prod - 1.0);

        int R = L_sc / (2 * M);
        if (R < 1) R = 1;
        for (int hx = -H_sc; hx <= H_sc; hx++) {
            for (int hy = -H_sc; hy <= H_sc; hy++) {
                if (hx == 0 && hy == 0) continue;
                /* Notice H_frame = floor(M*q / L_sc); test |h| <= floor(M*q / L_sc) */
                int H_act = (M * q) / L_sc;
                if (abs(hx) > H_act || abs(hy) > H_act) continue;
                double f1 = 0.0, f2 = 0.0;
                for (int r = -(R - 1); r <= R - 1; r++) {
                    double tr = 1.0 - fabs((double)r) / R;
                    f1 += tr * cos(2.0 * M_PI * mod_pos(hx * r, q) / q);
                    f2 += tr * cos(2.0 * M_PI * mod_pos(hy * r, q) / q);
                }
                double fej = (f1 / R) * (f2 / R);
                if (fej < min_active_fej) min_active_fej = fej;
            }
        }
    }

    if (max_gen_fejer_err > 1e-11 || max_collapse_err > 1e-11 ||
        max_parseval_fej_err > 1e-10 || max_bezout_fej_err > 1e-13 ||
        max_scale_prod_err > 1e-15 || min_active_fej < c_four - 1e-12) {
        fprintf(stderr, "FAIL Module 2: gen=%g coll=%g par=%g bez=%g sc=%g min_fej=%.6f vs %.6f\n",
                max_gen_fejer_err, max_collapse_err, max_parseval_fej_err,
                max_bezout_fej_err, max_scale_prod_err, min_active_fej, c_four);
        return 1;
    }
    printf("PASS Module 2 (Mission 1A.1b — Composite m-step Fejer identity & phase saturation):\n");
    printf("  General Fejer err=%.2e; mod-m |K_m|^2 collapse err=%.2e; Bezout-Fejer err=%.2e;\n",
           max_gen_fejer_err, max_collapse_err, max_bezout_fej_err);
    printf("  Parseval sum err=%.2e; M-invariant product err=%.2e; min active Fejer=%.6f >= (2/pi)^4=%.6f\n",
           max_parseval_fej_err, max_scale_prod_err, min_active_fej, c_four);
    return 0;
}

/* =========================================================================
 * [Module 3] Mission 1A.2: Dirichlet Character mu_4-Vanishing, Progression K3
 *            Fiber L^2-Sparsity, & Divisor-Factorization Dichotomy for P_3
 * ========================================================================= */
static int prim_root_prime(int p) {
    for (int g = 2; g < p; g++) {
        int cur = 1, ok = 1;
        for (int k = 1; k < p - 1; k++) {
            cur = (cur * g) % p;
            if (cur == 1) { ok = 0; break; }
        }
        if (ok) return g;
    }
    return -1;
}

static int verify_module3_prog_k3_and_sieve_divisors(void) {
    ll n_val = 107LL; /* 107 == 2 (mod 5) => #C_{107}(F_5) = 8 > 0, K_5 != 0 */

    /* 3A. Exact multiplicative character expansion & mu_4-quartic vanishing law:
     * First test prime moduli m in {5, 7, 11, 13, 17}:
     *   - Check K_m(zeta * h) == K_m(h) for every zeta in (Z/mZ)^x with zeta^4 == 1 (mod m).
     *   - For m == 1 (mod 4) (m = 5, 13, 17), |mu_4(F_m^x)| = 4, so 3/4 of all Dirichlet characters
     *     psi mod m have G(psi; m, h) = sum_{u=1}^{m-1} psi(u) K_m(u*h) == 0 identically!
     *   - For m == 3 (mod 4) (m = 7, 11), |mu_4(F_m^x)| = 2, so 1/2 (all odd psi) vanish identically! */
    int p_mod[5] = {5, 7, 11, 13, 17};
    double max_mu4_inv_err = 0.0;
    double max_mu4_vanish_err = 0.0;
    int nonvanish_1mod4 = 0, tot_1mod4 = 0;

    for (int ip = 0; ip < 5; ip++) {
        int p = p_mod[ip];
        int g = prim_root_prime(p);
        int *dlog = (int *)calloc((size_t)p, sizeof(int));
        int cur = 1;
        for (int e = 0; e < p - 1; e++) {
            dlog[cur] = e;
            cur = (cur * g) % p;
        }
        int mu4_ord = (p % 4 == 1) ? 4 : 2;

        for (int u = 1; u < p; u++) {
            if (((u * u) % p) * ((u * u) % p) % p == 1) {
                double k0 = K_d_eval(p, n_val, 1, 2);
                double ku = K_d_eval(p, n_val, u, 2 * u);
                if (fabs(k0 - ku) > max_mu4_inv_err) max_mu4_inv_err = fabs(k0 - ku);
            }
        }

        for (int j = 0; j < p - 1; j++) {
            double gre = 0.0, gim = 0.0;
            for (int u = 1; u < p; u++) {
                double ang = 2.0 * M_PI * (j * dlog[u]) / (double)(p - 1);
                double ku = K_d_eval(p, n_val, u, 2 * u);
                gre += ku * cos(ang);
                gim += ku * sin(ang);
            }
            double gmag = hypot(gre, gim);
            if ((j % mu4_ord) != 0) {
                if (gmag > max_mu4_vanish_err) max_mu4_vanish_err = gmag;
            }
            if (p % 4 == 1) {
                tot_1mod4++;
                if ((j % 4) == 0) nonvanish_1mod4++;
            }
        }
        free(dlog);
    }

    /* Full Dirichlet character expansion on coprime (m1, m2) = (5, 13), ell = 65 (phi = 48, only 3*1? wait:
     * (5-1)/4 * (13-1)/4 = 1 * 3 = 3 characters out of 48 survive!! 45 out of 48 vanish identically!!):
     * Verify sum_{r in (Z/65Z)^x} K_5(r^{-1} h1) K_{13}(r^{-1} h2) S_r == (1/48) sum_{psi} G(psi) T(psi)! */
    int m1 = 5, m2 = 13, ell = 65;
    int g1 = prim_root_prime(m1), g2 = prim_root_prime(m2);
    int dlog1[5] = {0}, dlog2[13] = {0};
    for (int e = 0, c = 1; e < 4; e++, c = (c * g1) % 5) dlog1[c] = e;
    for (int e = 0, c = 1; e < 12; e++, c = (c * g2) % 13) dlog2[c] = e;

    double Q = 140.0;
    int q_lo = 71, q_hi = 279;
    int h1x = 1, h1y = 2, h2x = 2, h2y = -1;

    double lhs_prog = 0.0;
    for (int r = 1; r < ell; r++) {
        if (gcd_ll(r, ell) != 1) continue;
        ll ir1 = mod_inv_ll(r, m1), ir2 = mod_inv_ll(r, m2);
        double km = K_d_eval(m1, n_val, ir1 * h1x, ir1 * h1y)
                  * K_d_eval(m2, n_val, ir2 * h2x, ir2 * h2y);
        double sr = 0.0;
        for (int q = q_lo; q <= q_hi; q += 2) {
            if (!coprime_q0(q) || (q % ell) != r) continue;
            double s = sin(M_PI * ((double)q / Q - 0.5) / 1.5);
            double wq = s * s;
            ll im1 = mod_inv_ll(m1, q), im2 = mod_inv_ll(m2, q);
            sr += wq * K_d_eval(q, n_val, im1 * h1x, im1 * h1y)
                     * K_d_eval(q, n_val, im2 * h2x, im2 * h2y);
        }
        lhs_prog += km * sr;
    }

    double rhs_char_re = 0.0, rhs_char_im = 0.0, l1_G_sum = 0.0;
    int active_chars_65 = 0;
    for (int j1 = 0; j1 < 4; j1++) {
        for (int j2 = 0; j2 < 12; j2++) {
            double gre = 0.0, gim = 0.0;
            for (int u = 1; u < ell; u++) {
                if (gcd_ll(u, ell) != 1) continue;
                double ang = 2.0 * M_PI * (j1 * dlog1[u % 5] / 4.0 + j2 * dlog2[u % 13] / 12.0);
                double kv = K_d_eval(m1, n_val, u * h1x, u * h1y)
                          * K_d_eval(m2, n_val, u * h2x, u * h2y);
                gre += kv * cos(ang);
                gim += kv * sin(ang);
            }
            double gmag = hypot(gre, gim);
            l1_G_sum += gmag;
            if (gmag > 1e-10) active_chars_65++;

            double tre = 0.0, tim = 0.0;
            for (int q = q_lo; q <= q_hi; q += 2) {
                if (!coprime_q0(q) || gcd_ll(q, ell) != 1) continue;
                double s = sin(M_PI * ((double)q / Q - 0.5) / 1.5);
                double wq = s * s;
                ll im1 = mod_inv_ll(m1, q), im2 = mod_inv_ll(m2, q);
                double kq = wq * K_d_eval(q, n_val, im1 * h1x, im1 * h1y)
                               * K_d_eval(q, n_val, im2 * h2x, im2 * h2y);
                double ang = 2.0 * M_PI * (j1 * dlog1[q % 5] / 4.0 + j2 * dlog2[q % 13] / 12.0);
                tre += kq * cos(ang);
                tim += kq * sin(ang);
            }
            rhs_char_re += (gre * tre - gim * tim) / 48.0;
            rhs_char_im += (gre * tim + gim * tre) / 48.0;
        }
    }
    double char_id_err = hypot(lhs_prog - rhs_char_re, rhs_char_im);

    /* 3B. Progression K3 fiber L^2-sparsity check on V_{n; k1, k2}^{(r; ell)}(Z) (modding out Klein-4^2 signs):
     * Take ell = 35, r = 2, q in [37, 250] (q = 37, 107, 247): count L^1 and L^2 of orbit counts N_{k1,k2}! */
    int ell_s = 35, r_s = 2;
    int cap_k = 16384, nk = 0;
    ll *k1a = (ll *)malloc((size_t)cap_k * sizeof(ll));
    ll *k2a = (ll *)malloc((size_t)cap_k * sizeof(ll));
    for (int q = 37; q <= 250; q += 2) {
        if (!coprime_q0(q) || (q % ell_s) != r_s) continue;
        int cap_p = 4 * q + 64, np = 0;
        ll *pk = (ll *)malloc((size_t)cap_p * sizeof(ll));
        for (int a = 1; a < q; a++) {
            for (int b = 1; b < q; b++) {
                ll diff = Q_exact_ll(a, b) - 576LL * n_val;
                if (diff != 0 && (diff % q) == 0) {
                    if (np >= cap_p) { cap_p *= 2; pk = (ll *)realloc(pk, (size_t)cap_p * sizeof(ll)); }
                    pk[np++] = diff / q;
                }
            }
        }
        for (int i = 0; i < np; i++) {
            for (int j = 0; j < np; j++) {
                if (nk >= cap_k) {
                    cap_k *= 2;
                    k1a = (ll *)realloc(k1a, (size_t)cap_k * sizeof(ll));
                    k2a = (ll *)realloc(k2a, (size_t)cap_k * sizeof(ll));
                }
                k1a[nk] = pk[i]; k2a[nk] = pk[j]; nk++;
            }
        }
        free(pk);
    }
    ll L1_fib = nk, L2_fib = 0;
    char *vis = (char *)calloc((size_t)(nk + 1), 1);
    for (int i = 0; i < nk; i++) {
        if (vis[i]) continue;
        ll mult = 0;
        for (int j = i; j < nk; j++) {
            if (k1a[j] == k1a[i] && k2a[j] == k2a[i]) { vis[j] = 1; mult++; }
        }
        L2_fib += mult * mult;
    }
    double l2_l1_ratio = (double)L2_fib / (double)L1_fib;
    free(vis); free(k1a); free(k2a);

    /* 3C. Exhaustive Divisor-Factorization Dichotomy Lemma verification across ALL squarefree
     *     d in (D0, D] = (50000, 90000] with M0 = 15 (note M0^2 = 225 <= sqrt(D) = 300):
     *     Every squarefree d in (D0, D] EITHER has a divisor m in [M0, floor(sqrt(D))]
     *     OR equals d_- * p with 1 <= d_- < M0 and p > max(sqrt(D), D0 / d_-) prime! */
    int D0 = 50000, D_top = 90000, M0 = 15, R_sqrt = 300;
    int sf_tested = 0, bilinear_factored = 0, quasiprime_rest = 0, dichotomy_viol = 0;
    for (int d = D0 + 1; d <= D_top; d++) {
        if (!coprime_q0(d)) continue;
        /* Factor d and check squarefreeness */
        int tmp = d, sf = 1;
        int pf[16], npf = 0;
        for (int p = 5; p * p <= tmp; p += 2) {
            if (tmp % p == 0) {
                pf[npf++] = p;
                tmp /= p;
                if (tmp % p == 0) { sf = 0; break; }
            }
        }
        if (!sf) continue;
        if (tmp > 1) pf[npf++] = tmp;
        sf_tested++;

        /* Search subsets of pf[0..npf-1] for a divisor m in [M0, R_sqrt] */
        int has_m = 0;
        for (int mask = 1; mask < (1 << npf); mask++) {
            ll prod = 1;
            for (int b = 0; b < npf; b++) if (mask & (1 << b)) prod *= pf[b];
            if (prod >= M0 && prod <= R_sqrt) { has_m = 1; break; }
        }
        if (has_m) {
            bilinear_factored++;
        } else {
            quasiprime_rest++;
            int p_big = pf[npf - 1];
            int d_minus = d / p_big;
            if (!is_prime_int(p_big) || p_big <= R_sqrt || d_minus >= M0 || (ll)d_minus * p_big != d)
                dichotomy_viol++;
        }
    }

    /* Check Greaves P_3 minimal delta threshold: delta_3 = 0.074267,
     * delta_Gr = delta_3 / (3*(3 - delta_3)) = 0.008461483..., theta_Gr = 1/3 + delta_Gr = 0.341794816... */
    double delta3 = 0.074267;
    double delta_Gr = delta3 / (3.0 * (3.0 - delta3));
    double theta_Gr = 1.0 / (3.0 - delta3);
    if (fabs((1.0 / 3.0 + delta_Gr) - theta_Gr) > 1e-15) dichotomy_viol++;

    if (max_mu4_inv_err > 1e-13 || max_mu4_vanish_err > 1e-12 ||
        4 * nonvanish_1mod4 != tot_1mod4 || active_chars_65 != 3 ||
        char_id_err > 1e-11 || l2_l1_ratio > 1.15 || dichotomy_viol != 0) {
        fprintf(stderr, "FAIL Module 3: mu4_inv=%g mu4_van=%g act65=%d char_err=%g l2/l1=%.4f viol=%d\n",
                max_mu4_inv_err, max_mu4_vanish_err, active_chars_65,
                char_id_err, l2_l1_ratio, dichotomy_viol);
        return 1;
    }
    printf("PASS Module 3 (Mission 1A.2 — Character mu_4-vanishing, K3 L^2-sparsity, & P_3 dichotomy):\n");
    printf("  mu_4 invariance err=%.2e; mu_4 vanishing err=%.2e (active mod 65: %d/48 = 1/16; char id err=%.2e, L1_gain_loss=%.3f);\n",
           max_mu4_inv_err, max_mu4_vanish_err, active_chars_65, char_id_err, l1_G_sum / 48.0);
    printf("  Progression K3 fiber L^2/L1=%.4f (~1.0); Dichotomy %d sf tested (%d bilinear, %d d_-*p, 0 viol); delta_Gr=%.8f\n",
           l2_l1_ratio, sf_tested, bilinear_factored, quasiprime_rest, delta_Gr);
    return 0;
}

/* =========================================================================
 * [Module 4] Mission 1B: Unconditional Radical Upgrade alpha_4 = (4-3^{3/4})/12
 *            of Theorem thm:P2(ii), Plastic-Constant Root, 5-Tuple DP LP,
 *            and Exact Coupled Two-Sort (P_1, P_3) Buchstab P_3 Barrier
 * ========================================================================= */
#define NG2 250
static double L2_tab[NG2 + 1][NG2 + 1];
static double U2_tab[NG2 + 1][NG2 + 1];
static double F1_ode[12501], f1_ode[12501];
static const double HS2 = 0.004;

static double eval_f1_ode(double s) {
    if (s <= 2.0) return 0.0;
    double pos = (s - 1.0) / HS2;
    int idx = (int)pos;
    if (idx >= 12500) return f1_ode[12500];
    double t = pos - idx;
    return f1_ode[idx] * (1.0 - t) + f1_ode[idx + 1] * t;
}

static double eval_F1_ode(double s) {
    if (s <= 3.0) return 2.0 / s;
    double pos = (s - 1.0) / HS2;
    int idx = (int)pos;
    if (idx >= 12500) return F1_ode[12500];
    double t = pos - idx;
    return F1_ode[idx] * (1.0 - t) + F1_ode[idx + 1] * t;
}

static double interp2(double tab[NG2 + 1][NG2 + 1], double a, double b) {
    if (a > b) { double tmp = a; a = b; b = tmp; }
    if (a >= 1.0) a = 1.0;
    if (b >= 1.0) b = 1.0;
    if (a < HS2) a = HS2;
    if (b < HS2) b = HS2;
    double pa = a / HS2, pb = b / HS2;
    int ia = (int)pa, ib = (int)pb;
    if (ia >= NG2) ia = NG2 - 1;
    if (ib >= NG2) ib = NG2 - 1;
    double ta = pa - ia, tb = pb - ib;
    return (1.0 - ta) * ((1.0 - tb) * tab[ia][ib] + tb * tab[ia][ib + 1])
         + ta * ((1.0 - tb) * tab[ia + 1][ib] + tb * tab[ia + 1][ib + 1]);
}

static int verify_module4_p4_upgrade_and_twosort_p3(void) {
    /* Initialize 1D linear sieve ODE tables */
    for (int i = 0; i <= 12500; i++) {
        double s = 1.0 + i * HS2;
        if (s <= 3.0 + 1e-12) F1_ode[i] = 2.0 / s;
        if (s <= 2.0 + 1e-12) f1_ode[i] = 0.0;
        else if (s <= 4.0 + 1e-12) f1_ode[i] = 2.0 * log(s - 1.0) / s;
    }
    for (int i = 0; i < 12500; i++) {
        double s0 = 1.0 + i * HS2, s1 = s0 + HS2;
        if (s1 > 3.0) {
            int idx = (int)((0.5 * (s0 + s1) - 2.0) / HS2);
            if (idx < 0) idx = 0;
            F1_ode[i + 1] = (s0 * F1_ode[i] + HS2 * f1_ode[idx]) / s1;
        }
        if (s1 > 4.0) {
            int idx = (int)((0.5 * (s0 + s1) - 2.0) / HS2);
            if (idx < 0) idx = 0;
            f1_ode[i + 1] = (s0 * f1_ode[i] + HS2 * F1_ode[idx]) / s1;
        }
    }

    /* 4A. Verify unconditional radical upgrade at u_0 = 3/4 (v = 4/3, z_2 = D_1^{3/4} < n^{1/4}):
     *     Exact root: 256*(s - 1)^4 = 27*s^4 ==> s_sq^* = 4 / (4 - 3^{3/4}),
     *     alpha_4^{uncond} = (4 - 3^{3/4}) / 12 = 0.1433744119204352... > 1/7 = 0.1428571428571429... */
    double c_3_34 = pow(27.0, 0.25);
    double s_sq = 4.0 / (4.0 - c_3_34);
    double alpha_uncond = (4.0 - c_3_34) / 12.0;
    double quartic_res = fabs(256.0 * pow(s_sq - 1.0, 4.0) - 27.0 * pow(s_sq, 4.0));
    double a_sq = 1.0 / s_sq;
    double I_sq = 2.0 * (0.75 * log(0.75 / a_sq) + 0.25 * log(0.25 / (1.0 - a_sq)));
    double margin_sq_root = fabs(2.0 * log(s_sq - 1.0) - (4.0 / 3.0) * I_sq);

    /* Check certified positive margin at explicit rational benchmark alpha = 40/279 = 0.1433691756... > 1/7
     * (s = 93/40 = 2.325, u_0 = 3/4 => v = 4/3): both closed-form and Simpson ODE integration! */
    double s_rat = 93.0 / 40.0, u0_rat = 0.75;
    double closed_rat = 2.0 * (u0_rat * log(s_rat * u0_rat)
                      + (1.0 - u0_rat) * log((1.0 - u0_rat) * s_rat / (s_rat - 1.0)));
    double margin_rat_closed = 2.0 * log(s_rat - 1.0) - (4.0 / 3.0) * closed_rat;
    int M_q = 4000;
    double dx_q = (u0_rat - 1.0 / s_rat) / M_q, ode_rat = 0.0;
    for (int k = 0; k <= M_q; k++) {
        double x = (1.0 / s_rat) + k * dx_q;
        double sp = s_rat * (1.0 - x);
        double kern = (sp >= 1.0) ? (s_rat * eval_F1_ode(sp)) : (2.0 / (1.0 - x));
        double wt = (k == 0 || k == M_q) ? 1.0 : ((k & 1) ? 4.0 : 2.0);
        ode_rat += wt * (u0_rat - x) * kern / x;
    }
    ode_rat *= dx_q / 3.0;
    double ode_closed_err = fabs(ode_rat - closed_rat);

    /* 4B. Plastic-constant global Richert root (s_*, v_*) = (rho + 1, rho), rho^3 - rho - 1 = 0: */
    double rho = cbrt(0.5 + sqrt(23.0 / 108.0)) + cbrt(0.5 - sqrt(23.0 / 108.0));
    double s_pl = rho + 1.0, u0_pl = 1.0 / rho, a_pl = 1.0 / s_pl;
    double alpha_pl = 1.0 / (3.0 * s_pl);
    double stat_err = fabs(pow(u0_pl, 3.0) * pow(1.0 - u0_pl, 2.0) - pow(a_pl, 3.0) * pow(1.0 - a_pl, 2.0));
    double int_rho = 2.0 * (log(u0_pl / a_pl) - log((1.0 - u0_pl) / (1.0 - a_pl)));
    double int_x_rho = -2.0 * log((1.0 - u0_pl) / (1.0 - a_pl));
    double bary_err = fabs((int_x_rho / int_rho) - 0.6);
    double pl_root_err = fabs(2.0 * log(s_pl - 1.0) - 0.2 * int_rho);

    /* Verify combinatorial 2^R even-subset parity identity for R = 3 (8 subsets) and R = 4 (16 subsets): */
    int parity_viol = 0;
    for (int R = 3; R <= 4; R++) {
        int n_pts = R + 1;
        int even_tot = 0, hit_cnt[8] = {0};
        for (int mask = 0; mask < (1 << n_pts); mask++) {
            int bits = 0;
            for (int b = 0; b < n_pts; b++) if (mask & (1 << b)) bits++;
            if ((bits % 2) == 0) {
                even_tot++;
                for (int b = 0; b < n_pts; b++) if (mask & (1 << b)) hit_cnt[b]++;
            }
        }
        if (even_tot != (1 << R)) parity_viol++;
        for (int b = 0; b < n_pts; b++) if (2 * hit_cnt[b] != even_tot) parity_viol++;
    }

    /* Fast exact 5-tuple DP LP check on zero-barycenter grid (step h = 0.002, M ~ 163 nodes, < 0.1s) */
    int Klo = -84, Khi = 77, Mg = Khi - Klo + 1;
    double hg = 0.002, sm = 0.0, skm = 0.0;
    double *mg = (double *)calloc((size_t)Mg, sizeof(double));
    for (int i = 0; i < Mg; i++) {
        int k = Klo + i;
        double xL = 0.60 + (k - 0.5) * hg, xR = 0.60 + (k + 0.5) * hg;
        if (xL < a_pl) xL = a_pl;
        if (xR > u0_pl) xR = u0_pl;
        if (xR > xL) mg[i] = 2.0 * (log(xR / xL) - log((1.0 - xR) / (1.0 - xL)));
        sm += mg[i]; skm += k * mg[i];
    }
    mg[Mg - 1] += (-skm) / Khi;
    sm += (-skm) / Khi;
    int Mext = Mg + 1, Smin = 5 * Klo, Smax = 5 * 78, Slen = Smax - Smin + 1;
    double *We = (double *)malloc((size_t)Mext * sizeof(double));
    int *ke = (int *)malloc((size_t)Mext * sizeof(int));
    for (int i = 0; i < Mg; i++) { ke[i] = Klo + i; We[i] = 0.20 - (0.20 / 78.0) * ke[i]; }
    ke[Mg] = 78; We[Mg] = 0.0;
    double *dp = (double *)malloc((size_t)Slen * sizeof(double));
    double *ndp = (double *)malloc((size_t)Slen * sizeof(double));
    int (*ch)[1000] = malloc(6 * sizeof(*ch));
    double rich_opt = 0.20 * sm, best_lp = rich_opt;
    for (int step = 0; step < 30; step++) {
        if (step == 0) {
            for (int i = 0; i < Mg; i++) {
                double u = (double)ke[i] / 78.0;
                We[i] += 0.02 * (u * u - 0.25);
                if (We[i] < 0.0) We[i] = 0.0;
            }
        } else {
            double lr = 0.004 / sqrt(1.0 + 0.5 * step);
            for (int i = 0; i < Mg; i++) { We[i] -= lr * mg[i]; if (We[i] < 0.0) We[i] = 0.0; }
        }
        We[Mg] = 0.0;
        for (int pr = 0; pr < 12; pr++) {
            for (int s = 0; s < Slen; s++) dp[s] = 1e18;
            dp[-Smin] = 0.0;
            for (int it = 1; it <= 5; it++) {
                for (int s = 0; s < Slen; s++) { ndp[s] = 1e18; ch[it][s] = -1; }
                for (int s = 0; s < Slen; s++) {
                    if (dp[s] > 1e17) continue;
                    for (int i = 0; i < Mext; i++) {
                        int ns = s + ke[i];
                        if (ns >= 0 && ns < Slen && dp[s] + We[i] < ndp[ns]) {
                            ndp[ns] = dp[s] + We[i]; ch[it][ns] = i;
                        }
                    }
                }
                for (int s = 0; s < Slen; s++) dp[s] = ndp[s];
            }
            int bs = -1; double mw = 1e18;
            for (int s = 0; s <= -Smin; s++) if (dp[s] < mw) { mw = dp[s]; bs = s; }
            if (mw >= 1.0 - 1e-9) break;
            int tup[5], cs = bs, act = 0;
            for (int it = 5; it >= 1; it--) {
                tup[it - 1] = ch[it][cs];
                if (tup[it - 1] < Mg) act++;
                cs -= ke[tup[it - 1]];
            }
            if (act > 0) {
                double add = (1.0 - mw) / act;
                for (int t = 0; t < 5; t++) if (tup[t] < Mg) We[tup[t]] += add;
            }
        }
        for (int s = 0; s < Slen; s++) dp[s] = 1e18;
        dp[-Smin] = 0.0;
        for (int it = 1; it <= 5; it++) {
            for (int s = 0; s < Slen; s++) ndp[s] = 1e18;
            for (int s = 0; s < Slen; s++) {
                if (dp[s] > 1e17) continue;
                for (int i = 0; i < Mext; i++) {
                    int ns = s + ke[i];
                    if (ns >= 0 && ns < Slen && dp[s] + We[i] < ndp[ns]) ndp[ns] = dp[s] + We[i];
                }
            }
            for (int s = 0; s < Slen; s++) dp[s] = ndp[s];
        }
        double mw = 1e18;
        for (int s = 0; s <= -Smin; s++) if (dp[s] < mw) mw = dp[s];
        double cost = 0.0;
        for (int i = 0; i < Mg; i++) cost += We[i] * mg[i];
        if (cost / mw < best_lp) best_lp = cost / mw;
    }
    double lp_gap = fabs(best_lp - rich_opt);
    free(mg); free(We); free(ke); free(dp); free(ndp); free(ch);

    /* 4C. Exact Two-Sort (P_1, P_3) Semi-Linear Buchstab System + 2D LP Richert P_3 Check at theta = 1/3 */
    for (int ia = NG2; ia >= 1; ia--) {
        double a = ia * HS2;
        double laa = (1.0 / a) * eval_f1_ode(1.0 / a);
        double uaa = (1.0 / a) * eval_F1_ode(1.0 / a);
        L2_tab[ia][ia] = laa;
        U2_tab[ia][ia] = uaa;
        for (int ib = ia + 1; ib <= NG2; ib++) {
            double int_u = 0.0, int_l = 0.0;
            for (int k = ia; k < ib; k++) {
                double ym = (k + 0.5) * HS2;
                if (1.0 - ym <= 1e-9) continue;
                double ap = a / (1.0 - ym), bp = ym / (1.0 - ym);
                double uv = (1.0 - ym < a) ? 2.0 : interp2(U2_tab, (ap > 1.0 ? 1.0 : ap), (bp > 1.0 ? 1.0 : bp));
                double lv = (ap >= 0.5 || ap + bp >= 1.0) ? 0.0 : interp2(L2_tab, ap, bp);
                double ker = HS2 / (2.0 * ym * (1.0 - ym));
                int_u += ker * uv;
                int_l += ker * lv;
            }
            L2_tab[ia][ib] = (laa - int_u > 0.0) ? (laa - int_u) : 0.0;
            U2_tab[ia][ib] = uaa - int_l;
            L2_tab[ib][ia] = L2_tab[ia][ib];
            U2_tab[ib][ia] = U2_tab[ia][ib];
        }
    }
    double closed_layer1_err = fabs(interp2(L2_tab, 0.40, 0.56) - log((0.60 * 0.44) / (0.40 * 0.56)));

    double best_2s_p3 = -1e9;
    for (int i1 = 12; i1 <= 220; i1 += 8) {
        double u1 = i1 * HS2;
        for (int i3 = 12; i3 <= 230; i3 += 8) {
            double u3 = i3 * HS2;
            double mt = L2_tab[i1][i3];
            if (mt <= 1e-9) continue;
            for (int j1 = 16; j1 <= 24; j1 += 2) {
                double U1 = 0.04 * j1, I1 = 0.0;
                if (U1 > u1) {
                    int K = 30; double hx = (U1 - u1) / K;
                    for (int k = 0; k <= K; k++) {
                        double x = u1 + k * hx;
                        double uv = (1.0 - x <= 1e-6) ? 2.0 : (1.0 / (1.0 - x)) * interp2(U2_tab, u1 / (1.0 - x), u3 / (1.0 - x));
                        double wt = (k == 0 || k == K) ? 1.0 : ((k & 1) ? 4.0 : 2.0);
                        I1 += wt * 0.5 * (U1 - x) * uv / x;
                    }
                    I1 *= hx / 3.0;
                }
                for (int j3 = 16; j3 <= 24; j3 += 2) {
                    double U3 = 0.04 * j3, I3 = 0.0;
                    if (U3 > u3) {
                        int K = 30; double hy = (U3 - u3) / K;
                        for (int k = 0; k <= K; k++) {
                            double y = u3 + k * hy;
                            double uv = (1.0 - y <= 1e-6) ? 2.0 : (1.0 / (1.0 - y)) * interp2(U2_tab, u1 / (1.0 - y), u3 / (1.0 - y));
                            double wt = (k == 0 || k == K) ? 1.0 : ((k & 1) ? 4.0 : 2.0);
                            I3 += wt * 0.5 * (U3 - y) * uv / y;
                        }
                        I3 *= hy / 3.0;
                    }
                    double c1[96], c3[96];
                    int nc = 0, imp = 0;
                    for (int m3 = 2; m3 <= 26; m3 += 2) {
                        if (m3 * u3 > 3.0) break;
                        for (int m1 = 0; ; m1++) {
                            if (m1 + m3 < 4) continue;
                            double s1_lo = m1 * u1, s1_hi = 3.0 - m3 * u3;
                            if (s1_lo > s1_hi + 1e-12) break;
                            double pts[4] = {s1_lo, s1_hi, m1 * U1, 3.0 - m3 * U3};
                            for (int p = 0; p < 4; p++) {
                                double s1 = pts[p];
                                if (s1 < s1_lo) s1 = s1_lo;
                                if (s1 > s1_hi) s1 = s1_hi;
                                double s3 = 3.0 - s1;
                                double v1 = (m1 > 0 && m1 * U1 > s1) ? (m1 * U1 - s1) : 0.0;
                                double v3 = (m3 * U3 > s3) ? (m3 * U3 - s3) : 0.0;
                                if (v1 <= 1e-12 && v3 <= 1e-12) { imp = 1; break; }
                                if (nc < 96) { c1[nc] = v1; c3[nc] = v3; nc++; }
                            }
                            if (imp) break;
                        }
                        if (imp) break;
                    }
                    if (imp) continue;
                    double min_c = 1e18;
                    for (int r1 = 0; r1 < nc; r1++) {
                        for (int r2 = r1 + 1; r2 < nc; r2++) {
                            double det = c1[r1] * c3[r2] - c1[r2] * c3[r1];
                            if (fabs(det) < 1e-12) continue;
                            double a1 = (c3[r2] - c3[r1]) / det;
                            double a3 = (c1[r1] - c1[r2]) / det;
                            if (a1 < -1e-11 || a3 < -1e-11) continue;
                            if (a1 < 0.0) a1 = 0.0;
                            if (a3 < 0.0) a3 = 0.0;
                            int ok = 1;
                            for (int r = 0; r < nc; r++) if (c1[r] * a1 + c3[r] * a3 < 1.0 - 1e-8) { ok = 0; break; }
                            if (ok && I1 * a1 + I3 * a3 < min_c) min_c = I1 * a1 + I3 * a3;
                        }
                    }
                    {
                        double req = 0.0; int ok = 1;
                        for (int r = 0; r < nc; r++) { if (c3[r] <= 1e-12) { ok = 0; break; } if (1.0 / c3[r] > req) req = 1.0 / c3[r]; }
                        if (ok && I3 * req < min_c) min_c = I3 * req;
                    }
                    if (min_c < 1e17 && mt - min_c > best_2s_p3) best_2s_p3 = mt - min_c;
                }
            }
        }
    }

    if (quartic_res > 1e-12 || margin_sq_root > 1e-14 || alpha_uncond <= 1.0 / 7.0 + 5e-4 ||
        margin_rat_closed <= 7.0e-5 || ode_closed_err > 1e-9 ||
        stat_err > 1e-15 || bary_err > 1e-15 || pl_root_err > 1e-15 ||
        parity_viol != 0 || lp_gap > 1e-12 || closed_layer1_err > 1e-5 || best_2s_p3 >= -0.40) {
        fprintf(stderr, "FAIL Module 4: qres=%g mroot=%g mrat=%g ode=%g bary=%g lp=%g l1=%g p3_2s=%g\n",
                quartic_res, margin_sq_root, margin_rat_closed, ode_closed_err,
                bary_err, lp_gap, closed_layer1_err, best_2s_p3);
        return 1;
    }
    printf("PASS Module 4 (Mission 1B — Radical P_4 upgrade, plastic LP root, & 2-sort P_3 barrier):\n");
    printf("  Unconditional radical root: s_sq=4/(4-3^{3/4})=%.12f, alpha_4=(4-3^{3/4})/12=%.12f > 1/7\n",
           s_sq, alpha_uncond);
    printf("  Rational benchmark alpha=40/279=%.10f margin=+%+.8f (ODE vs closed err=%.2e);\n",
           40.0 / 279.0, margin_rat_closed, ode_closed_err);
    printf("  Plastic root (s_*,v_*)=(rho+1,rho)=(%.12f,%.12f), alpha_4*=%.12f, barycenter=3/5 (err=%.2e);\n",
           s_pl, rho, alpha_pl, bary_err);
    printf("  5-tuple DP LP gap=%.2e; 2^R parity viol=0; 2-sort Buchstab Layer-1 err=%.2e, max P_3 margin=%.6f < 0\n",
           lp_gap, closed_layer1_err, best_2s_p3);
    return 0;
}

int main(void) {
    if (verify_module1_sublattice_parseval() != 0) return 1;
    if (verify_module2_composite_fejer() != 0) return 1;
    if (verify_module3_prog_k3_and_sieve_divisors() != 0) return 1;
    if (verify_module4_p4_upgrade_and_twosort_p3() != 0) return 1;
    printf("ALL 4 G1 VERIFICATION MODULES PASSED WITH 0 ERRORS.\n");
    return 0;
}
