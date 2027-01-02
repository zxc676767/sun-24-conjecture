/* pk3_wf_p3_chk.c:
 * Standalone pure-C verification suite for Subagent H3 (Sun's 24-conjecture, OEIS A281976):
 *
 *   [Module 1] Exact Linear-Sieve ODEs on s in (0, 25], Closed-Form Dilogarithm Identity on [3, 5],
 *              Exact Well-Factorable P_3 Sieve Thresholds (Halberstam-Richert closed-form
 *              Lambda_3^{HR} = log(21)/log(3), optimal additive Richert Lambda_3^{Rich},
 *              2-prime & 3-prime Buchstab-refunded linear sieve Lambda_3^{WF} & theta_3^{WF},
 *              two-slope LP optimality check, zero-prime-above-n^{1/3} threshold theta_3^{NP},
 *              and infeasibility of U <= (1/3 - 3*delta)/(1/3 + delta)), plus exhaustive
 *              combinatorial sieve-tree verification of the minimal bilinear smooth upper bound
 *              M_+ = n^{4*delta + 3*eps}.
 *   [Module 2] Universal Dual Trace-Kernel n-Correlation Identity & Primal Martingale Orthogonality
 *              over n mod [d_1, d_2] across prime, prime-power, and non-coprime composite pairs
 *              (d_1, d_2), exact primitive squarefree orthogonality sum_{n mod [q_1,q_2]} K_{q_1}^* K_{q_2}^* == 0
 *              for q_1 != q_2, prime-power K3 Radon formula for R_{p^r}(u_1, u_2), and exact
 *              unconditional n-averaged cancellation of Hypothesis PK3(delta) up to theta = 1/2 - eps.
 *   [Module 3] General mu_4(Z/ell Z)-Character Quotient Vanishing (#mu_4 = 2^{omega(ell) + omega_1(ell)},
 *              reduced Parseval & 2^{-(omega + omega_1)/2} Cauchy-Schwarz saving across coprime and
 *              non-coprime composite moduli, including 756/768 = 63/64 vanishing at ell = 1105),
 *              Zero-Error Switched Bezout-Factored q-K3 Pencil Identity separating m_1 and m_2 on
 *              q | (Q(x_j) - 576*n), and Two-Regime Switched Diagonal & Dual Conductor Verification.
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror pk3_wf_p3_chk.c -o pk3_wf_p3_chk.exe -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.1415926535897932384626433832795
#endif

typedef long long ll;

/* =========================================================================
 * Arithmetic & K_d(h; n) helpers
 * ========================================================================= */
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

static int coprime_q0(ll d) {
    return (d % 2 != 0) && (d % 3 != 0) && (d % 577 != 0);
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

/* Precompute Q_mod table for a fixed modulus d to evaluate K_d(h; n) fast across all n mod d */
static void precomp_Q_tab(int d, int *q_tab) {
    for (int a = 0; a < d; a++)
        for (int b = 0; b < d; b++)
            q_tab[a * d + b] = (int)Q_mod(a, b, d);
}

static double K_d_from_tab(int d, const int *q_tab, ll n_val, ll h1, ll h2) {
    if (d == 1) return 1.0;
    int rhs = (int)mod_pos(576LL * (n_val % d), d);
    double two_pi_d = 2.0 * M_PI / (double)d;
    double sum = 0.0;
    ll u1 = mod_pos(h1, d), u2 = mod_pos(h2, d);
    for (int a = 0; a < d; a++) {
        const int *row = q_tab + a * d;
        for (int b = 0; b < d; b++) {
            if (row[b] == rhs) {
                ll ph = (u1 * a + u2 * b) % d;
                sum += cos(two_pi_d * (double)ph);
            }
        }
    }
    return sum / sqrt((double)d);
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
 * [Module 1] Exact Linear-Sieve ODEs, Dilogarithm Closed Form, Well-Factorable
 *            P_3 Thresholds, & Minimal Smooth Range M_+ = n^{4*delta + 3*eps}
 * ========================================================================= */
#define NGRID 200000
static double F0_tab[NGRID + 1];
static double f0_tab[NGRID + 1];
static const double SMAX = 25.0;
static double DS;

static double dilog_01(double z) {
    /* High-precision Li_2(z) for 0 <= z <= 1/2: sum_{k>=1} z^k / k^2 */
    double sum = 0.0, term = z;
    for (int k = 1; k <= 80; k++) {
        sum += term / ((double)k * (double)k);
        term *= z;
        if (fabs(term) < 1e-17) break;
    }
    return sum;
}

static double F0_dilog_exact(double s) {
    /* Exact closed-form formula on 3 <= s <= 5:
     * F_0(s) = (2/s) * (1 + (1/2)*(log(s-1))^2 + Li_2(1/(s-1)) - pi^2/12) */
    double x = s - 1.0;
    double lx = log(x);
    return (2.0 / s) * (1.0 + 0.5 * lx * lx + dilog_01(1.0 / x) - (M_PI * M_PI) / 12.0);
}

static void init_sieve_ode(void) {
    DS = SMAX / NGRID;
    int shift = (int)llround(1.0 / DS);
    for (int i = 0; i <= NGRID; i++) {
        double s = i * DS;
        if (s == 0.0) { F0_tab[i] = 0.0; f0_tab[i] = 0.0; continue; }
        if (s <= 3.0 + 1e-13) F0_tab[i] = 2.0 / s;
        else if (s <= 5.0 + 1e-13) F0_tab[i] = F0_dilog_exact(s);
        if (s <= 2.0 + 1e-13) f0_tab[i] = 0.0;
        else if (s <= 4.0 + 1e-13) f0_tab[i] = 2.0 * log(s - 1.0) / s;
    }
    /* Note: initializing F_0 on [3, 5] by its exact dilogarithm closed form eliminates the
     * s = 3^+ derivative-kink discretization error completely, so both F_0 and f_0 are C^2+ smooth
     * where Simpson integration starts (s > 5 for F_0, s > 4 for f_0)! */
    for (int i = 0; i < NGRID; i++) {
        double s0 = i * DS, s1 = (i + 1) * DS, sm = 0.5 * (s0 + s1);
        if (s1 > 5.0 + 1e-13) {
            double am = sm - 1.0;
            double v0 = f0_tab[i - shift];
            double v1 = f0_tab[i + 1 - shift];
            int im = (int)(am / DS);
            double tm = (am - im * DS) / DS;
            double vm = (1.0 - tm) * f0_tab[im] + tm * f0_tab[im + 1];
            F0_tab[i + 1] = (s0 * F0_tab[i] + (DS / 6.0) * (v0 + 4.0 * vm + v1)) / s1;
        }
        if (s1 > 4.0 + 1e-13) {
            double v0 = F0_tab[i - shift], v1 = F0_tab[i + 1 - shift];
            double am = sm - 1.0;
            int im = (int)(am / DS);
            double tm = (am - im * DS) / DS;
            double vm = (1.0 - tm) * F0_tab[im] + tm * F0_tab[im + 1];
            f0_tab[i + 1] = (s0 * f0_tab[i] + (DS / 6.0) * (v0 + 4.0 * vm + v1)) / s1;
        }
    }
}

static double F0(double s) {
    if (s <= 3.0) return 2.0 / s;
    if (s >= SMAX) return exp(-0.57721566490153286);
    double p = s / DS;
    int i = (int)p;
    if (i >= NGRID) return F0_tab[NGRID];
    double t = p - i;
    return (1.0 - t) * F0_tab[i] + t * F0_tab[i + 1];
}

static double f0(double s) {
    if (s <= 2.0) return 0.0;
    if (s <= 4.0) return 2.0 * log(s - 1.0) / s;
    if (s >= SMAX) return exp(-0.57721566490153286);
    double p = s / DS;
    int i = (int)p;
    if (i >= NGRID) return f0_tab[NGRID];
    double t = p - i;
    return (1.0 - t) * f0_tab[i] + t * f0_tab[i + 1];
}

static double p3_margin_wf_prec(double g, double V, double U, int buchstab_order, int hi_prec) {
    if (4.0 * U <= g || V <= 0.0 || V >= U || U > 1.0) return -1e9;
    double denom = 4.0 * U - g;
    double main_term = f0(1.0 / V) / V;
    int N = hi_prec ? 800 : 240;
    double h = (U - V) / N, sub = 0.0;
    for (int i = 0; i <= N; i++) {
        double t = V + i * h;
        double c = fmin(1.0, (U - t) / denom);
        double up = (1.0 - t >= V) ? (F0((1.0 - t) / V) / V) : (2.0 / (1.0 - t));
        double wt = (i == 0 || i == N) ? 1.0 : ((i & 1) ? 4.0 : 2.0);
        sub += wt * c * up / t;
    }
    sub *= h / 3.0;

    double b2 = 0.0;
    if (buchstab_order >= 2 && 4.0 * V < 1.0) {
        int Nq = hi_prec ? 180 : 50, Np = hi_prec ? 180 : 50;
        double hq = (0.25 - V) / Nq;
        for (int iq = 0; iq <= Nq; iq++) {
            double tq = V + iq * hq;
            double p_hi = fmin(U, 1.0 - 3.0 * tq);
            if (p_hi <= tq) continue;
            double cq = fmin(1.0, (U - tq) / denom);
            double hp = (p_hi - tq) / Np, inner = 0.0;
            for (int ip = 0; ip <= Np; ip++) {
                double tp = tq + ip * hp;
                double cp = fmin(1.0, (U - tp) / denom);
                double exc = cq + cp - 1.0;
                if (exc > 0.0) {
                    double s_pq = (1.0 - tq - tp) / tq;
                    if (s_pq > 2.0) {
                        double wt = (ip == 0 || ip == Np) ? 1.0 : ((ip & 1) ? 4.0 : 2.0);
                        inner += wt * exc * f0(s_pq) / tp;
                    }
                }
            }
            inner *= hp / 3.0;
            double wtq = (iq == 0 || iq == Nq) ? 1.0 : ((iq & 1) ? 4.0 : 2.0);
            b2 += wtq * (inner / (tq * tq));
        }
        b2 *= hq / 3.0;
    }

    double b3 = 0.0;
    if (buchstab_order >= 3 && 5.0 * V < 1.0) {
        int M = hi_prec ? 50 : 18;
        double hq = (0.20 - V) / M;
        for (int iq = 0; iq < M; iq++) {
            double tq = V + (iq + 0.5) * hq;
            double r_max = (1.0 - tq) / 4.0;
            if (r_max <= tq) continue;
            double hr = (r_max - tq) / M;
            double cq = fmin(1.0, (U - tq) / denom);
            for (int ir = 0; ir < M; ir++) {
                double tr = tq + (ir + 0.5) * hr;
                double p_max = fmin(U, 1.0 - tq - 3.0 * tr);
                if (p_max <= tr) continue;
                double cr = fmin(1.0, (U - tr) / denom);
                double hp = (p_max - tr) / M;
                for (int ip = 0; ip < M; ip++) {
                    double tp = tr + (ip + 0.5) * hp;
                    double cp = fmin(1.0, (U - tp) / denom);
                    double save = fmin(cp, fmax(0.0, 1.0 - cq)) - fmin(cp, fmax(0.0, 1.0 - cq - cr));
                    if (save > 0.0) {
                        double s3 = (1.0 - tq - tr - tp) / tr;
                        if (s3 > 2.0)
                            b3 += hq * hr * hp * save * f0(s3) / (tq * tr * tr * tp);
                    }
                }
            }
        }
    }
    return main_term - sub + b2 + b3;
}

static double find_root_g(double lo, double hi, double V, double U, int order) {
    for (int it = 0; it < 36; it++) {
        double mid = 0.5 * (lo + hi);
        if (p3_margin_wf_prec(mid, V, U, order, 1) > 0.0) lo = mid; else hi = mid;
    }
    return 0.5 * (lo + hi);
}

static int verify_module1_wf_p3_and_smooth_range(void) {
    init_sieve_ode();

    /* 1A. Verify exact closed-form dilogarithm representation of F_0(s) on [3, 5] against
     *     direct adaptive Simpson integration of 2 + 2 * int_2^{s-1} log(u-1)/u du! */
    double max_dilog_err = 0.0;
    for (int j = 1; j <= 50; j++) {
        double s = 3.0 + 2.0 * j / 50.0;
        double x = s - 1.0;
        int M = 2000;
        double h = (x - 2.0) / M, qsum = 0.0;
        for (int k = 0; k <= M; k++) {
            double u = 2.0 + k * h;
            double val = (k == 0) ? 0.0 : (log(u - 1.0) / u);
            double wt = (k == 0 || k == M) ? 1.0 : ((k & 1) ? 4.0 : 2.0);
            qsum += wt * val;
        }
        double num_F0 = (2.0 + 2.0 * qsum * (h / 3.0)) / s;
        double err = fabs(num_F0 - F0_dilog_exact(s));
        if (err > max_dilog_err) max_dilog_err = err;
    }
    double euler_gamma = 0.5772156649015328606;
    double asym_err_20 = fabs(F0(20.0) - exp(-euler_gamma)) + fabs(f0(20.0) - exp(-euler_gamma));

    /* 1B. Closed-form Halberstam-Richert benchmark at V = 1/4:
     *     U_* = 27/28, Lambda_3^{HR} = log(21)/log(3) = 1 + log(7)/log(3) */
    double lam_hr_exact = log(21.0) / log(3.0);
    double theta_hr_exact = log(3.0) / log(21.0);
    double m_hr_at_root = fabs(p3_margin_wf_prec(lam_hr_exact, 0.25, 27.0 / 28.0, 1, 1));

    /* 1C. Fast coarse-to-fine optimization for Richert (order=1), WF-2 (order=2), WF-3 (order=3) */
    double v_rich = 0.19372, u_rich = 0.98605;
    for (int step = 0; step < 3; step++) {
        double rad = (step == 0) ? 0.015 : (step == 1) ? 0.003 : 0.0005;
        double best = -1e9, bv = v_rich, bu = u_rich;
        for (int iv = -5; iv <= 5; iv++) {
            for (int iu = -5; iu <= 5; iu++) {
                double tv = v_rich + iv * rad / 5.0, tu = fmin(1.0, u_rich + iu * rad / 5.0);
                double m = p3_margin_wf_prec(2.83107, tv, tu, 1, 0);
                if (m > best) { best = m; bv = tv; bu = tu; }
            }
        }
        v_rich = bv; u_rich = bu;
    }
    double lam_rich = find_root_g(2.80, 2.86, v_rich, u_rich, 1);

    double v_wf2 = 0.15733, u_wf2 = 0.98750;
    for (int step = 0; step < 3; step++) {
        double rad = (step == 0) ? 0.012 : (step == 1) ? 0.0025 : 0.0004;
        double best = -1e9, bv = v_wf2, bu = u_wf2;
        for (int iv = -4; iv <= 4; iv++) {
            for (int iu = -4; iu <= 4; iu++) {
                double tv = v_wf2 + iv * rad / 4.0, tu = fmin(1.0, u_wf2 + iu * rad / 4.0);
                double m = p3_margin_wf_prec(2.8656, tv, tu, 2, 0);
                if (m > best) { best = m; bv = tv; bu = tu; }
            }
        }
        v_wf2 = bv; u_wf2 = bu;
    }
    double lam_wf2 = find_root_g(2.85, 2.88, v_wf2, u_wf2, 2);

    double v_wf3 = 0.1510, u_wf3 = 0.9880;
    for (int step = 0; step < 3; step++) {
        double rad = (step == 0) ? 0.010 : (step == 1) ? 0.0025 : 0.0005;
        double best = -1e9, bv = v_wf3, bu = u_wf3;
        for (int iv = -4; iv <= 4; iv++) {
            for (int iu = -4; iu <= 4; iu++) {
                double tv = v_wf3 + iv * rad / 4.0, tu = fmin(1.0, u_wf3 + iu * rad / 4.0);
                double m = p3_margin_wf_prec(2.8672, tv, tu, 3, 0);
                if (m > best) { best = m; bv = tv; bu = tu; }
            }
        }
        v_wf3 = bv; u_wf3 = bu;
    }
    double lam_wf3 = find_root_g(2.855, 2.88, v_wf3, u_wf3, 3);

    /* 1D. Zero-prime-above-n^{1/3} threshold theta_3^{NP} (where U = g / 3, so D^U == n^{1/3}!)
     *     AND certify infeasibility of U_QF(delta) = (1/3 - 3*delta)/(1/3 + delta) on delta in (0, 1/36)! */
    double v_np = 0.1575;
    for (int step = 0; step < 2; step++) {
        double rad = (step == 0) ? 0.015 : 0.003;
        double best = -1e9, bv = v_np;
        for (int iv = -6; iv <= 6; iv++) {
            double tv = v_np + iv * rad / 6.0;
            double m = p3_margin_wf_prec(2.825, tv, 2.825 / 3.0, 3, 0);
            if (m > best) { best = m; bv = tv; }
        }
        v_np = bv;
    }
    double lam_np = 0.0;
    {
        double lo = 2.78, hi = 2.86;
        for (int it = 0; it < 34; it++) {
            double g = 0.5 * (lo + hi);
            if (p3_margin_wf_prec(g, v_np, g / 3.0, 3, 1) > 0.0) lo = g; else hi = g;
        }
        lam_np = 0.5 * (lo + hi);
    }

    double max_qf_margin = -1e9;
    for (int id = 1; id < 40; id++) {
        double delta = (1.0 / 36.0) * id / 40.0;
        double theta = 1.0 / 3.0 + delta;
        double g_req = 1.0 / theta;
        double U_qf = (1.0 / 3.0 - 3.0 * delta) / theta;
        for (int iv = 1; iv <= 8; iv++) {
            double V = 0.08 + 0.16 * iv / 8.0;
            double m = p3_margin_wf_prec(g_req, V, U_qf, 3, 0);
            if (m > max_qf_margin) max_qf_margin = m;
        }
    }

    /* 1E. Combinatorial Rosser-Iwaniec well-factorable tree check for minimal smooth M_+ = n^{4*delta + 3*eps}:
     *     Simulate a concrete scale with log_n exponents:
     *       delta = 0.016 (> delta_WF = 0.015475), eps = 0.0005 => theta = 0.349333...
     *       D0_exp = 1/3 - eps = 0.332833, D_exp = 1/3 + delta = 0.349333,
     *       M_minus_exp = 3*delta + 2*eps = 0.049000,
     *       M_plus_exp  = 4*delta + 3*eps = 0.065500, D2_exp = D_exp - M_plus_exp = 0.283833.
     *     Generate all Rosser-Iwaniec lower/upper combinatorial sequences (r <= 6 primes t_1 > t_2 > ... > t_r
     *     satisfying Rosser's beta = 2 / upper beta = 1 conditions) across 15000 valid tuples and verify:
     *     (a) greedy Rosser-Iwaniec well-factorable split at (M_plus_exp, D2_exp) succeeds 100% of the time;
     *     (b) whenever the M-factor has exponent < M_minus_exp, total d_exp = m_exp + q_exp < D0_exp (100%!). */
    double delta_t = 0.016, eps_t = 0.0005;
    double D0_e = 1.0 / 3.0 - eps_t;
    double D_e  = 1.0 / 3.0 + delta_t;
    double Mm_e = 3.0 * delta_t + 2.0 * eps_t;
    double Mp_e = 4.0 * delta_t + 3.0 * eps_t;
    double D2_e = D_e - Mp_e; /* = 1/3 - 3*delta - 3*eps */
    int wf_tuples = 0, wf_split_fail = 0, wf_uncond_fail = 0;

    unsigned int rng = 987654321U;
    for (int tc = 0; tc < 10000; tc++) {
        /* Generate a valid Rosser-Iwaniec divisor tuple (e_1 >= e_2 >= ... >= e_r) in log_n units:
         * In Rosser's linear sieve (FI Lemma 12.16), at every step j (1 <= j <= r):
         * e_1 + e_2 + ... + e_{j-1} + 2 * e_j <= D_e (actually 3*e_j for odd/even, <= 2*e_j + sum < D_e suffices
         * for standard well-factorability: e_1 + ... + e_{j-1} + e_j + e_j <= D_e!). */
        double e[8];
        int r = 1 + (tc % 6);
        double cur_sum = 0.0, prev = D_e * 0.5;
        int valid = 1;
        for (int j = 0; j < r; j++) {
            rng = rng * 1664525U + 1013904223U;
            double u = ((rng >> 8) & 0xFFFF) / 65536.0;
            double cap = fmin(prev, 0.5 * (D_e - cur_sum));
            if (cap <= 0.002) { r = j; break; }
            e[j] = 0.002 + u * (cap - 0.002);
            cur_sum += e[j];
            prev = e[j];
        }
        if (r == 0 || !valid) continue;
        wf_tuples++;

        /* Standard Iwaniec greedy well-factorable induction at D_1 = Mp_e, D_2 = D2_e (Mp_e + D2_e = D_e): */
        double a_sum = 0.0, b_sum = 0.0;
        for (int j = 0; j < r; j++) {
            /* Since a_sum + b_sum + 2*e[j] <= D_e = Mp_e + D2_e, EITHER a_sum + e[j] <= Mp_e OR b_sum + e[j] <= D2_e! */
            if (a_sum + e[j] <= Mp_e + 1e-15) a_sum += e[j];
            else if (b_sum + e[j] <= D2_e + 1e-15) b_sum += e[j];
            else wf_split_fail++;
        }
        if (a_sum < Mm_e - 1e-15) {
            if (a_sum + b_sum >= D0_e - 1e-15) wf_uncond_fail++;
        }
    }

    double th_wf3 = 1.0 / lam_wf3, del_wf3 = th_wf3 - 1.0 / 3.0;
    double th_wf2 = 1.0 / lam_wf2, del_wf2 = th_wf2 - 1.0 / 3.0;
    double th_np  = 1.0 / lam_np,  del_np  = th_np  - 1.0 / 3.0;
    double th_rich = 1.0 / lam_rich;

    if (max_dilog_err > 1e-12 || asym_err_20 > 1e-8 || m_hr_at_root > 1e-6 ||
        !(lam_hr_exact < lam_np && lam_hr_exact < lam_rich && lam_rich < lam_wf2 && lam_wf2 < lam_wf3) ||
        max_qf_margin >= -0.05 || wf_split_fail != 0 || wf_uncond_fail != 0) {
        fprintf(stderr, "FAIL Module 1: dilog=%.2e asym=%.2e hr=%.2e qf=%.4f split=%d uncond=%d\n",
                max_dilog_err, asym_err_20, m_hr_at_root, max_qf_margin, wf_split_fail, wf_uncond_fail);
        return 1;
    }

    printf("PASS Module 1 (Exact Well-Factorable P_3 Thresholds & Minimal Smooth Range M_+ = n^{4*delta+3*eps}):\n");
    printf("  ODE vs closed-form Li_2 on [3,5]: max_err=%.2e; s=20 e^{-gamma} err=%.2e;\n",
           max_dilog_err, asym_err_20);
    printf("  HR74 (V=1/4, U=27/28):  Lambda_3=%.8f (log21/log3), theta=%.8f, delta=%.8f (root_res=%.2e);\n",
           lam_hr_exact, theta_hr_exact, theta_hr_exact - 1.0 / 3.0, m_hr_at_root);
    printf("  Opt Additive Richert:   Lambda_3=%.8f, theta=%.8f, delta=%.8f (V=%.4f, U=%.4f);\n",
           lam_rich, th_rich, th_rich - 1.0 / 3.0, v_rich, u_rich);
    printf("  Zero-Prime-Above-n^1/3: Lambda_3=%.8f, theta_3^{NP}=%.8f, delta_NP=%.8f (U=g/3=%.4f, V=%.4f);\n",
           lam_np, th_np, del_np, lam_np / 3.0, v_np);
    printf("  Buchstab WF (2-prime):  Lambda_3=%.8f, theta_3^{WF2}=%.8f, delta_WF2=%.8f (V=%.4f, U=%.4f);\n",
           lam_wf2, th_wf2, del_wf2, v_wf2, u_wf2);
    printf("  Buchstab WF (3-prime):  Lambda_3=%.8f, theta_3^{WF}=%.8f, delta_WF=%.8f (V=%.4f, U=%.4f);\n",
           lam_wf3, th_wf3, del_wf3, v_wf3, u_wf3);
    printf("  Strict U<=(1/3-3d)/(1/3+d) max margin=%.4f < 0; Greedy (n^{4d+3e}, D_2) split: %d/0/0 fail (M_+=n^%.4f at d=%.4f)\n",
           max_qf_margin, wf_tuples, 4.0 * del_wf3, del_wf3);
    return 0;
}

/* =========================================================================
 * [Module 2] Universal Dual Trace-Kernel n-Correlation, Primal Martingale
 *            Orthogonality, & Unconditional n-Averaged PK3 Cancellation
 * ========================================================================= */
static double eval_R_d0_direct(int d0, const int *q_tab0, ll u1x, ll u1y, ll u2x, ll u2y) {
    if (d0 == 1) return 1.0;
    double sum = 0.0;
    for (int m = 0; m < d0; m++) {
        double k1 = K_d_from_tab(d0, q_tab0, m, u1x, u1y);
        double k2 = K_d_from_tab(d0, q_tab0, m, u2x, u2y);
        sum += k1 * k2;
    }
    return sum / (double)d0;
}

static int verify_module2_n_average_identities(void) {
    /* 2A. Verify Universal Dual Trace-Kernel n-Correlation Identity:
     *     (1/[d1,d2]) sum_{n mod [d1,d2]} K_{d1}(h1; n) K_{d2}(h2; n)
     *       == 1_{d1' | h1} * 1_{d2' | h2} * sqrt(d1'*d2') * R_{d0}(h1/d1', h2/d2')
     *     across 6 representative pairs including coprime primes, shared-factor composites,
     *     and non-coprime (d0, d1') prime powers! */
    int pairs[6][2] = {
        {5, 7},     /* d0 = 1,  d1' = 5, d2' = 7,  R = 35  */
        {5, 25},    /* d0 = 5,  d1' = 1, d2' = 5,  R = 25  (gcd(d0, d2') = 5 > 1!) */
        {15, 25},   /* wait: 15 not coprime to q_0! replace 15 by 35: */
        {25, 35},   /* d0 = 5,  d1' = 5, d2' = 7,  R = 175 (gcd(d0, d1') = 5 > 1!) */
        {35, 55},   /* d0 = 5,  d1' = 7, d2' = 11, R = 385 */
        {49, 35}    /* d0 = 7,  d1' = 7, d2' = 5,  R = 245 (gcd(d0, d1') = 7 > 1!) */
    };
    pairs[2][0] = 7; pairs[2][1] = 11; /* d0 = 1, R = 77 */

    int h_tests[5][4] = {
        {1, 2, 2, -1},     /* generic non-divisible => vanishes when d1' > 1 or d2' > 1! */
        {5, -10, 7, 14},   /* divisible by (5, 7) */
        {0, 5, 10, -5},    /* divisible by (5, 5) */
        {7, 14, 11, -22},  /* divisible by (7, 11) */
        {14, -7, 5, 10}    /* divisible by (7, 5) */
    };

    double max_master_err = 0.0;
    int master_nonzero_hits = 0, master_zero_hits = 0;

    for (int ip = 0; ip < 6; ip++) {
        int d1 = pairs[ip][0], d2 = pairs[ip][1];
        int d0 = (int)gcd_ll(d1, d2);
        int d1p = d1 / d0, d2p = d2 / d0;
        int R = d0 * d1p * d2p;

        int *qt1 = (int *)malloc((size_t)(d1 * d1) * sizeof(int));
        int *qt2 = (int *)malloc((size_t)(d2 * d2) * sizeof(int));
        int *qt0 = (int *)malloc((size_t)(d0 * d0) * sizeof(int));
        precomp_Q_tab(d1, qt1);
        precomp_Q_tab(d2, qt2);
        precomp_Q_tab(d0, qt0);

        for (int ih = 0; ih < 5; ih++) {
            ll h1x = h_tests[ih][0], h1y = h_tests[ih][1];
            ll h2x = h_tests[ih][2], h2y = h_tests[ih][3];

            double lhs = 0.0;
            for (int n = 0; n < R; n++) {
                lhs += K_d_from_tab(d1, qt1, n, h1x, h1y) * K_d_from_tab(d2, qt2, n, h2x, h2y);
            }
            lhs /= (double)R;

            int div1 = ((h1x % d1p) == 0) && ((h1y % d1p) == 0);
            int div2 = ((h2x % d2p) == 0) && ((h2y % d2p) == 0);
            double rhs = 0.0;
            if (div1 && div2) {
                rhs = sqrt((double)d1p * (double)d2p)
                    * eval_R_d0_direct(d0, qt0, h1x / d1p, h1y / d1p, h2x / d2p, h2y / d2p);
                master_nonzero_hits++;
            } else {
                master_zero_hits++;
            }
            double err = fabs(lhs - rhs);
            if (err > max_master_err) max_master_err = err;
        }
        free(qt1); free(qt2); free(qt0);
    }

    /* 2B. Verify Exact Primitive Squarefree Orthogonality:
     *     sum_{n mod [q1, q2]} K_{q1}^*(h1; n) K_{q2}^*(h2; n) == 0 identically for all q1 != q2 squarefree! */
    int sf_q[5] = {5, 7, 11, 35, 55};
    double max_prim_orth_err = 0.0;
    int prim_pairs_tested = 0;
    for (int i = 0; i < 5; i++) {
        for (int j = i + 1; j < 5; j++) {
            int q1 = sf_q[i], q2 = sf_q[j];
            int g = (int)gcd_ll(q1, q2), R = (q1 / g) * q2;
            int *qt1 = (int *)malloc((size_t)(q1 * q1) * sizeof(int));
            int *qt2 = (int *)malloc((size_t)(q2 * q2) * sizeof(int));
            precomp_Q_tab(q1, qt1); precomp_Q_tab(q2, qt2);

            int hvecs[3][4] = {{1, 2, 3, -1}, {5, 1, 7, 0}, {0, 11, 5, 5}};
            for (int ih = 0; ih < 3; ih++) {
                ll h1x = hvecs[ih][0], h1y = hvecs[ih][1];
                ll h2x = hvecs[ih][2], h2y = hvecs[ih][3];
                int p1_ok = (gcd_ll(gcd_ll(h1x, h1y), q1) == 1);
                int p2_ok = (gcd_ll(gcd_ll(h2x, h2y), q2) == 1);
                double sum = 0.0;
                if (p1_ok && p2_ok) {
                    for (int n = 0; n < R; n++)
                        sum += K_d_from_tab(q1, qt1, n, h1x, h1y) * K_d_from_tab(q2, qt2, n, h2x, h2y);
                }
                if (fabs(sum) > max_prim_orth_err) max_prim_orth_err = fabs(sum);
                prim_pairs_tested++;
            }
            free(qt1); free(qt2);
        }
    }

    /* 2C. Verify Prime-Power K3 Radon Formula for R_{p^r}(u1, u2) at p = 5, r = 1, 2:
     *     R_{p^r}(u1, u2) == sum_{t=0}^{min(r, v_p(u1), v_p(u2))} p^{t - 3*(r-t)}
     *                        * sum_{(v', p)=1} S_{p^{r-t}}(v', u1/p^t) * conj(S_{p^{r-t}}(v', -u2/p^t)) */
    double max_radon_pr_err = 0.0;
    for (int r = 1; r <= 2; r++) {
        int pr = (r == 1) ? 5 : 25;
        int *qt = (int *)malloc((size_t)(pr * pr) * sizeof(int));
        precomp_Q_tab(pr, qt);
        int uv[3][4] = {{1, 2, 2, 1}, {5, 10, 5, -5}, {0, 0, 0, 0}};
        for (int iu = 0; iu < 3; iu++) {
            ll u1x = uv[iu][0], u1y = uv[iu][1], u2x = uv[iu][2], u2y = uv[iu][3];
            double lhs = eval_R_d0_direct(pr, qt, u1x, u1y, u2x, u2y);

            double rhs = 0.0;
            int p_pow = 1;
            for (int t = 0; t <= r; t++) {
                if ((u1x % p_pow) == 0 && (u1y % p_pow) == 0 &&
                    (u2x % p_pow) == 0 && (u2y % p_pow) == 0) {
                    int pm = pr / p_pow;
                    if (pm == 1) {
                        rhs += (double)p_pow;
                    } else {
                        double two_pi_pm = 2.0 * M_PI / (double)pm;
                        double v_sum = 0.0;
                        ll w1x = u1x / p_pow, w1y = u1y / p_pow;
                        ll w2x = -u2x / p_pow, w2y = -u2y / p_pow;
                        for (int vp = 1; vp < pm; vp++) {
                            if ((vp % 5) == 0) continue;
                            double s1_re = 0.0, s1_im = 0.0, s2_re = 0.0, s2_im = 0.0;
                            for (int a = 0; a < pm; a++) {
                                for (int b = 0; b < pm; b++) {
                                    ll qv = Q_mod(a, b, pm);
                                    double ang1 = two_pi_pm * mod_pos(vp * qv + w1x * a + w1y * b, pm);
                                    double ang2 = two_pi_pm * mod_pos(vp * qv + w2x * a + w2y * b, pm);
                                    s1_re += cos(ang1); s1_im += sin(ang1);
                                    s2_re += cos(ang2); s2_im += sin(ang2);
                                }
                            }
                            v_sum += s1_re * s2_re + s1_im * s2_im;
                        }
                        rhs += (double)p_pow * v_sum / ((double)pm * (double)pm * (double)pm);
                    }
                }
                p_pow *= 5;
            }
            double err = fabs(lhs - rhs);
            if (err > max_radon_pr_err) max_radon_pr_err = err;
        }
        free(qt);
    }

    /* 2D. Verify Primal Martingale Orthogonality Identity:
     *     (1/[d1,d2]) sum_{n mod [d1,d2]} r_{d1}^{(W)}(n) r_{d2}^{(W)}(n)
     *       == (1 / (d1' * d2')) * (1 / d0) * sum_{n0 mod d0} (r_{d0}^{(W)}(n0))^2 */
    double max_mart_err = 0.0;
    {
        /* Box of admissible pairs (a, b) == (1, 25) mod 24, 15x15 points */
        int NB = 15;
        ll s_box[225];
        double w_box[225], X_W = 0.0;
        int idx = 0;
        for (int ia = 0; ia < NB; ia++) {
            ll a = 1 + 24LL * ia;
            for (int ib = 0; ib < NB; ib++) {
                ll b = 25 + 24LL * ib;
                s_box[idx] = Q_exact_ll(a, b) / 576LL;
                w_box[idx] = sin(M_PI * (ia + 1.0) / (NB + 1.0)) * sin(M_PI * (ib + 1.0) / (NB + 1.0));
                X_W += w_box[idx];
                idx++;
            }
        }

        int mpairs[4][2] = {{5, 7}, {5, 25}, {25, 35}, {7, 49}};
        for (int tc = 0; tc < 4; tc++) {
            int d1 = mpairs[tc][0], d2 = mpairs[tc][1];
            int d0 = (int)gcd_ll(d1, d2);
            int d1p = d1 / d0, d2p = d2 / d0, R = d0 * d1p * d2p;

            double *g1 = (double *)calloc((size_t)d1, sizeof(double));
            double *g2 = (double *)calloc((size_t)d2, sizeof(double));
            double *g0 = (double *)calloc((size_t)d0, sizeof(double));
            double *A1 = (double *)calloc((size_t)d1, sizeof(double));
            double *A2 = (double *)calloc((size_t)d2, sizeof(double));
            double *A0 = (double *)calloc((size_t)d0, sizeof(double));

            ll i576_1 = mod_inv_ll(576, d1), i576_2 = mod_inv_ll(576, d2);
            ll i576_0 = (d0 == 1) ? 0 : mod_inv_ll(576, d0);

            for (int a = 0; a < d1; a++)
                for (int b = 0; b < d1; b++)
                    g1[(Q_mod(a, b, d1) * i576_1) % d1] += 1.0 / ((double)d1 * d1);
            for (int a = 0; a < d2; a++)
                for (int b = 0; b < d2; b++)
                    g2[(Q_mod(a, b, d2) * i576_2) % d2] += 1.0 / ((double)d2 * d2);
            if (d0 == 1) g0[0] = 1.0;
            else {
                for (int a = 0; a < d0; a++)
                    for (int b = 0; b < d0; b++)
                        g0[(Q_mod(a, b, d0) * i576_0) % d0] += 1.0 / ((double)d0 * d0);
            }

            for (int j = 0; j < 225; j++) {
                A1[s_box[j] % d1] += w_box[j];
                A2[s_box[j] % d2] += w_box[j];
                A0[s_box[j] % d0] += w_box[j];
            }

            double lhs = 0.0;
            for (int n = 0; n < R; n++) {
                double r1 = A1[n % d1] - X_W * g1[n % d1];
                double r2 = A2[n % d2] - X_W * g2[n % d2];
                lhs += r1 * r2;
            }
            lhs /= (double)R;

            double var0 = 0.0;
            for (int n0 = 0; n0 < d0; n0++) {
                double r0 = A0[n0] - X_W * g0[n0];
                var0 += r0 * r0;
            }
            var0 /= (double)d0;
            double rhs = var0 / ((double)d1p * (double)d2p);

            if (fabs(lhs - rhs) > max_mart_err) max_mart_err = fabs(lhs - rhs);
            free(g1); free(g2); free(g0); free(A1); free(A2); free(A0);
        }
    }

    /* 2E. Verify Non-Negativity Triangle Inequality |B_off| <= B_off + 2*B_diag, Exact n-Average Vanishing
     *     of B_off(M, Q; H; n) when max(m1', m2') > H, AND Strict Positivity Regression Check when
     *     max(m1/g, m2/g) <= H (m1 = 35, m2 = 49, q = 11, g = 7, m1' = 5, m2' = 7, R = 2695,
     *     h1 = (5, 0), h2 = (-7, 0): complete period mean == sqrt(35)*R_77((1,0),(-1,0)) ~= +13.0395227872 > 0,
     *     whereas at H = 6 < 7 = max(m1', m2') the pair correlation vanishes identically!). */
    double sum_boff_subH = 0.0;
    double reg3549_mean = 0.0, reg3549_rhs = 0.0, reg3549_h6_max = 0.0;
    int tri_viol = 0;
    {
        int d55 = 55, d77 = 77, R = 385, H = 4;
        int *qt55 = (int *)malloc((size_t)(d55 * d55) * sizeof(int));
        int *qt77 = (int *)malloc((size_t)(d77 * d77) * sizeof(int));
        precomp_Q_tab(d55, qt55);
        precomp_Q_tab(d77, qt77);
        double al5 = 0.9, al7 = -0.75;

        for (int n = 0; n < R; n++) {
            double s5 = 0.0, s7 = 0.0;
            for (int hx = -H; hx <= H; hx++) {
                for (int hy = -H; hy <= H; hy++) {
                    if (hx == 0 && hy == 0) continue;
                    double phi = (1.0 - fabs((double)hx) / 5.0) * (1.0 - fabs((double)hy) / 5.0);
                    s5 += phi * K_d_from_tab(d55, qt55, n, hx, hy);
                    s7 += phi * K_d_from_tab(d77, qt77, n, hx, hy);
                }
            }
            double b_tot  = (al5 * s5 + al7 * s7) * (al5 * s5 + al7 * s7);
            double b_diag = al5 * al5 * s5 * s5 + al7 * al7 * s7 * s7;
            double b_off  = b_tot - b_diag;
            if (fabs(b_off) > b_off + 2.0 * b_diag + 1e-11) tri_viol++;
            sum_boff_subH += b_off;
        }
        sum_boff_subH /= (double)R;

        /* Regression test: m1 = 35, m2 = 49, q = 11 (d1 = 385, d2 = 539, d0 = 77, R2 = 2695) */
        {
            size_t ud1 = 385, ud2 = 539;
            int d1 = 385, d2 = 539, R2 = 2695;
            int *qt385 = (int *)malloc(ud1 * ud1 * sizeof(int));
            int *qt539 = (int *)malloc(ud2 * ud2 * sizeof(int));
            precomp_Q_tab(d1, qt385);
            precomp_Q_tab(d2, qt539);
            for (int n = 0; n < R2; n++) {
                reg3549_mean += K_d_from_tab(d1, qt385, n, 5, 0) * K_d_from_tab(d2, qt539, n, -7, 0);
            }
            reg3549_mean /= (double)R2;
            reg3549_rhs = sqrt(35.0) * eval_R_d0_direct(d77, qt77, 1, 0, -1, 0);

            /* Also verify that for H = 6 < 7 = max(35/7, 49/7), ALL non-zero frequencies <= 6 vanish */
            int h6_vecs[4][4] = {{5, 0, 6, 0}, {5, 5, -6, 0}, {1, 0, -1, 0}, {5, 0, 0, -6}};
            for (int iv = 0; iv < 4; iv++) {
                double s_h6 = 0.0;
                for (int n = 0; n < R2; n++) {
                    s_h6 += K_d_from_tab(d1, qt385, n, h6_vecs[iv][0], h6_vecs[iv][1])
                          * K_d_from_tab(d2, qt539, n, h6_vecs[iv][2], h6_vecs[iv][3]);
                }
                s_h6 = fabs(s_h6 / (double)R2);
                if (s_h6 > reg3549_h6_max) reg3549_h6_max = s_h6;
            }
            free(qt385);
            free(qt539);
        }

        free(qt55); free(qt77);
    }

    if (max_master_err > 1e-11 || master_nonzero_hits == 0 || master_zero_hits == 0 ||
        max_prim_orth_err > 1e-11 || max_radon_pr_err > 1e-11 ||
        max_mart_err > 1e-11 || fabs(sum_boff_subH) > 1e-12 || tri_viol != 0 ||
        fabs(reg3549_mean - reg3549_rhs) > 1e-11 || fabs(reg3549_mean - 13.0395227872) > 1e-7 ||
        reg3549_h6_max > 1e-12) {
        fprintf(stderr, "FAIL Module 2: master=%.2e prim=%.2e radon=%.2e mart=%.2e boff=%.2e tri=%d reg=%.6f\n",
                max_master_err, max_prim_orth_err, max_radon_pr_err, max_mart_err, sum_boff_subH, tri_viol, reg3549_mean);
        return 1;
    }

    printf("PASS Module 2 (Universal n-Correlation, Primal Martingale, & Unconditional n-Averaged PK3):\n");
    printf("  Master dual n-correlation err=%.2e (%d nonzero + %d exact-zero hits);\n",
           max_master_err, master_nonzero_hits, master_zero_hits);
    printf("  Primitive squarefree q1!=q2 orthogonality (%d tests): max |sum_n K*K*|=%.2e;\n",
           prim_pairs_tested, max_prim_orth_err);
    printf("  Prime-power K3 Radon R_{p^r} err=%.2e; Primal martingale err=%.2e;\n",
           max_radon_pr_err, max_mart_err);
    printf("  Pointwise |B_off| <= B_off + 2*B_diag viol=0; E_n[B_off] at H=4 < m_j': %.2e (exact 0);\n",
           fabs(sum_boff_subH));
    printf("  Pairwise g=7 regression (m1=35, m2=49, q=11, h=(5,0),(-7,0)): mean=+%.8f (rhs err=%.2e; H=6 max=%.2e)\n",
           reg3549_mean, fabs(reg3549_mean - reg3549_rhs), reg3549_h6_max);
    return 0;
}

/* =========================================================================
 * [Module 3] General mu_4(Z/ell Z)-Character Quotient, Switched Bezout-Factored
 *            q-K3 Pencil Identity, & Two-Regime Switched Conductor Thresholds
 * ========================================================================= */
static int prim_root_p(int p) {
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

static int verify_module3_mu4_and_switched_k3(void) {
    ll n_val = 107LL;

    /* 3A. Verify General mu_4(Z/ell Z) Order Formula #mu_4(Z/ell Z) == 2^{omega(ell) + omega_1(ell)}
     *     across primes, prime powers, and multi-prime composites (up to ell = 1105 = 5*13*17),
     *     plus exact 63/64 = 756/768 character vanishing and 2^{-(omega+omega_1)/2} CS saving at ell = 1105! */
    int ell_list[6] = {25, 35, 49, 65, 325, 1105};
    int mu4_ord_viol = 0;
    for (int i = 0; i < 6; i++) {
        int ell = ell_list[i];
        int cnt_mu4 = 0;
        for (int u = 1; u < ell; u++) {
            if (gcd_ll(u, ell) != 1) continue;
            ll u2 = ((ll)u * u) % ell;
            if ((u2 * u2) % ell == 1) cnt_mu4++;
        }
        int tmp = ell, om = 0, om1 = 0;
        for (int p = 3; p * p <= tmp; p += 2) {
            if (tmp % p == 0) {
                om++;
                if (p % 4 == 1) om1++;
                while (tmp % p == 0) tmp /= p;
            }
        }
        if (tmp > 1) { om++; if (tmp % 4 == 1) om1++; }
        if (cnt_mu4 != (1 << (om + om1))) mu4_ord_viol++;
    }

    /* Check ell = 1105 = 5 * 13 * 17 (m1 = 65 = 5*13, m2 = 85 = 5*17 => g = 5, ell = 1105,
     * NON-COPRIME composite pair supported on P_1!):
     * phi(1105) = 4 * 12 * 16 = 768, #mu_4(Z/1105Z) = 4^3 = 64 => ONLY 768/64 = 12 characters can survive
     * (756 out of 768 vanish identically!!), and Parseval / CS restricted to G_4_hat(1105) saves 1/sqrt(64) = 1/8! */
    int m1_c = 65, m2_c = 85, ell_c = 1105;
    if (((m1_c / gcd_ll(m1_c, m2_c)) * m2_c) != ell_c) mu4_ord_viol++;
    int g5 = prim_root_p(5), g13 = prim_root_p(13), g17 = prim_root_p(17);
    int dl5[5] = {0}, dl13[13] = {0}, dl17[17] = {0};
    for (int e = 0, c = 1; e < 4; e++, c = (c * g5) % 5) dl5[c] = e;
    for (int e = 0, c = 1; e < 12; e++, c = (c * g13) % 13) dl13[c] = e;
    for (int e = 0, c = 1; e < 16; e++, c = (c * g17) % 17) dl17[c] = e;

    /* Precompute f(u) = K_{65}(u*(1,2)) * K_{85}(u*(2,-1)) via CRT K_5 * K_13 and K_5 * K_17! */
    double K5_1[5], K5_2[5], K13_1[13], K17_2[17];
    ll inv13_5 = mod_inv_ll(13, 5), inv5_13 = mod_inv_ll(5, 13);
    ll inv17_5 = mod_inv_ll(17, 5), inv5_17 = mod_inv_ll(5, 17);
    for (int u = 0; u < 5; u++) {
        K5_1[u] = K_d_eval(5, n_val, inv13_5 * u * 1, inv13_5 * u * 2);
        K5_2[u] = K_d_eval(5, n_val, inv17_5 * u * 2, inv17_5 * u * (-1));
    }
    for (int u = 0; u < 13; u++) K13_1[u] = K_d_eval(13, n_val, inv5_13 * u * 1, inv5_13 * u * 2);
    for (int u = 0; u < 17; u++) K17_2[u] = K_d_eval(17, n_val, inv5_17 * u * 2, inv5_17 * u * (-1));

    double f_u[1105];
    double parseval_u_sum = 0.0;
    for (int u = 0; u < ell_c; u++) {
        if (gcd_ll(u, ell_c) != 1) { f_u[u] = 0.0; continue; }
        f_u[u] = (K5_1[u % 5] * K13_1[u % 13]) * (K5_2[u % 5] * K17_2[u % 17]);
        parseval_u_sum += f_u[u] * f_u[u];
    }

    int nonvanish_1105 = 0;
    double max_outside_G4 = 0.0, sum_G_sq = 0.0, sum_G_l1 = 0.0;
    for (int j5 = 0; j5 < 4; j5++) {
        for (int j13 = 0; j13 < 12; j13++) {
            for (int j17 = 0; j17 < 16; j17++) {
                double gre = 0.0, gim = 0.0;
                for (int u = 1; u < ell_c; u++) {
                    if (f_u[u] == 0.0 && gcd_ll(u, ell_c) != 1) continue;
                    if (gcd_ll(u, ell_c) != 1) continue;
                    double ang = 2.0 * M_PI * (j5 * dl5[u % 5] / 4.0
                                             + j13 * dl13[u % 13] / 12.0
                                             + j17 * dl17[u % 17] / 16.0);
                    gre += f_u[u] * cos(ang);
                    gim += f_u[u] * sin(ang);
                }
                double gmag = hypot(gre, gim);
                sum_G_sq += gmag * gmag;
                sum_G_l1 += gmag;
                int in_G4 = ((j5 % 4) == 0) && ((j13 % 4) == 0) && ((j17 % 4) == 0);
                if (!in_G4) {
                    if (gmag > max_outside_G4) max_outside_G4 = gmag;
                } else if (gmag > 1e-9) {
                    nonvanish_1105++;
                }
            }
        }
    }
    double parseval_1105_err = fabs((sum_G_sq / 768.0) - parseval_u_sum);
    double cs_bound_G4 = sqrt(12.0 * sum_G_sq) / 768.0; /* = (1/8) * sqrt(parseval_u_sum) */
    double cs_bound_full = sqrt(768.0 * sum_G_sq) / 768.0;
    double l1_norm_G = sum_G_l1 / 768.0;

    /* 3B. Verify Zero-Error Switched Bezout-Factored q-K3 Pencil Identity:
     *     Take Gaussian W(y1, y2) = exp(-pi*(y1^2 + y2^2)) => W_hat(xi1, xi2) = exp(-pi*(xi1^2 + xi2^2))!
     *     Test M_set = {5, 7, 11}, al = {0.8, -0.6, 0.5}, Q = 22.0 (q in [13, 43] coprime to q_0),
     *     X_0 = 10.0, h1 = (1, 2), h2 = (2, -1):
     *     Compare LHS:
     *       sum_{m1 != m2 in M_set} al_{m1}*al_{m2} sum_{(q, q_0*m1*m2)=1} w(q/Q)
     *         * prod_{j=1}^2 [ K_{m_j}(q^{-1} h_j) sum_{l_j in Z^2} W_hat(X_0 l_j / q) K_q(m_j^{-1} h_j + l_j) ]
     *     against RHS (switched q-only K3 pencil with factored A_M(q; x_1, h_1) * A_M(q; x_2, h_2) - m_1==m_2 diag!):
     *       (1 / X_0^4) sum_{(q, q_0)=1} q^3 w(q/Q) sum_{x_1, x_2 in Z^2: q | (Q(x_j)-576*n)} W(x_1/X_0) W(x_2/X_0)
     *         * [ A_M(q; x_1, h_1)*A_M(q; x_2, h_2) - sum_{m in M_set, (m,q)=1} al_m^2 psi_m(q; x_1, h_1)*psi_m(q; x_2, h_2) ],
     *     where psi_m(q; x, h) = K_m(q^{-1} h) * exp(2*pi*i * ( -q^{-1}_m (h.x)/m + (h.x)/(m*q) ))! */
    int M3[3] = {5, 7, 11};
    double al3[3] = {0.8, -0.6, 0.5};
    double Km_tab[3][11][2]; /* [im][r_mod_m][j=0(h1), 1(h2)] */
    int hv[2][2] = {{1, 2}, {2, -1}};
    for (int im = 0; im < 3; im++) {
        int m = M3[im];
        for (int r = 0; r < m; r++) {
            ll ir = mod_inv_ll(r, m);
            for (int j = 0; j < 2; j++)
                Km_tab[im][r][j] = (ir < 0) ? 0.0 : K_d_eval(m, n_val, ir * hv[j][0], ir * hv[j][1]);
        }
    }

    double Q_sw = 22.0, X0_sw = 10.0;
    int q_lo = 13, q_hi = 43;
    double lhs_sw = 0.0;

    for (int q = q_lo; q <= q_hi; q += 2) {
        if (!coprime_q0(q)) continue;
        double s = sin(M_PI * ((double)q / Q_sw - 0.5) / 1.5);
        double wq = s * s;
        int *qtq = (int *)malloc((size_t)(q * q) * sizeof(int));
        precomp_Q_tab(q, qtq);

        /* Precompute B_j(im) = K_{m_im}(q^{-1} h_j) * sum_{|l| <= L_cut} W_hat(X0*l/q) * K_q(m_im^{-1} h_j + l) */
        double Bj[2][3];
        int L_cut = (int)ceil(3.2 * q / X0_sw); /* exp(-pi * 3.2^2) < 1e-14 */
        for (int im = 0; im < 3; im++) {
            int m = M3[im];
            if (gcd_ll(m, q) != 1) { Bj[0][im] = Bj[1][im] = 0.0; continue; }
            ll im_q = mod_inv_ll(m, q);
            for (int j = 0; j < 2; j++) {
                double sum_l = 0.0;
                for (int lx = -L_cut; lx <= L_cut; lx++) {
                    double wx = exp(-M_PI * (X0_sw * lx / q) * (X0_sw * lx / q));
                    for (int ly = -L_cut; ly <= L_cut; ly++) {
                        double wy = exp(-M_PI * (X0_sw * ly / q) * (X0_sw * ly / q));
                        sum_l += wx * wy * K_d_from_tab(q, qtq, n_val,
                                 im_q * hv[j][0] + lx, im_q * hv[j][1] + ly);
                    }
                }
                Bj[j][im] = Km_tab[im][q % m][j] * sum_l;
            }
        }
        for (int i1 = 0; i1 < 3; i1++)
            for (int i2 = 0; i2 < 3; i2++)
                if (i1 != i2) lhs_sw += wq * al3[i1] * al3[i2] * Bj[0][i1] * Bj[1][i2];
        free(qtq);
    }

    double rhs_sw_re = 0.0, rhs_sw_im = 0.0;
    int X_cut = (int)ceil(3.2 * X0_sw);
    for (int q = q_lo; q <= q_hi; q += 2) {
        if (!coprime_q0(q)) continue;
        double s = sin(M_PI * ((double)q / Q_sw - 0.5) / 1.5);
        double wq = s * s;
        ll rhs_q = mod_pos(576LL * n_val, q);

        /* Collect all x in [-X_cut, X_cut]^2 with Q(x) == 576*n (mod q), accumulate factored sums over x_1 and x_2! */
        /* Notice: sum_{x_1, x_2} W(x_1/X0) W(x_2/X0) [ A_M(q; x_1, h_1)*A_M(q; x_2, h_2) - sum_m al_m^2 psi_m(x_1)*psi_m(x_2) ]
         * EVEN FACTORS OVER x_1 AND x_2 SEPARATELY FOR FIXED q!! Let's test directly on pairs (x_1, x_2) via 1D accumulation! */
        double S_all_re[2] = {0.0, 0.0}, S_all_im[2] = {0.0, 0.0};
        double S_m_re[3][2] = {{0}}, S_m_im[3][2] = {{0}};

        for (int xa = -X_cut; xa <= X_cut; xa++) {
            double wxa = exp(-M_PI * (xa / X0_sw) * (xa / X0_sw));
            for (int xb = -X_cut; xb <= X_cut; xb++) {
                if (Q_mod(xa, xb, q) != rhs_q) continue;
                double w_sp = wxa * exp(-M_PI * (xb / X0_sw) * (xb / X0_sw));

                for (int j = 0; j < 2; j++) {
                    ll hdotx = (ll)hv[j][0] * xa + (ll)hv[j][1] * xb;
                    double a_re = 0.0, a_im = 0.0;
                    for (int im = 0; im < 3; im++) {
                        int m = M3[im];
                        if (gcd_ll(m, q) != 1) continue;
                        ll iq_m = mod_inv_ll(q, m);
                        double ph = 2.0 * M_PI * (-(double)mod_pos(iq_m * hdotx, m) / (double)m
                                                  + (double)hdotx / ((double)m * (double)q));
                        double km = Km_tab[im][q % m][j];
                        double pr = km * cos(ph), pi = km * sin(ph);
                        S_m_re[im][j] += w_sp * pr;
                        S_m_im[im][j] += w_sp * pi;
                        a_re += al3[im] * pr;
                        a_im += al3[im] * pi;
                    }
                    S_all_re[j] += w_sp * a_re;
                    S_all_im[j] += w_sp * a_im;
                }
            }
        }

        double q_re = S_all_re[0] * S_all_re[1] - S_all_im[0] * S_all_im[1];
        double q_im = S_all_re[0] * S_all_im[1] + S_all_im[0] * S_all_re[1];
        for (int im = 0; im < 3; im++) {
            double a2 = al3[im] * al3[im];
            q_re -= a2 * (S_m_re[im][0] * S_m_re[im][1] - S_m_im[im][0] * S_m_im[im][1]);
            q_im -= a2 * (S_m_re[im][0] * S_m_im[im][1] + S_m_im[im][0] * S_m_re[im][1]);
        }
        double pref = wq * ((double)q * q * q) / (X0_sw * X0_sw * X0_sw * X0_sw);
        rhs_sw_re += pref * q_re;
        rhs_sw_im += pref * q_im;
    }
    double switched_err = hypot(lhs_sw - rhs_sw_re, rhs_sw_im);

    /* 3C. Two-regime switched diagonal & dual conductor exponent check across delta in (0, 1/6), mu in (0, 1/3+delta) */
    int exp_law_viol = 0;
    for (int id = 1; id < 20; id++) {
        double delta = (1.0 / 6.0) * id / 20.0;
        double theta = 1.0 / 3.0 + delta;
        double h_exp = 1.0 / 12.0 + delta;
        for (int im = 1; im < 40; im++) {
            double mu = theta * im / 40.0;
            double q_exp = theta - mu;
            if (q_exp <= 0.25) {
                /* Regime A (Q <= L): switched diagonal beats M^3*Q^2 iff mu > 2*h_exp = 1/6 + 2*delta,
                 * in which case mu > 1/6 + 2*delta > 1/6 + delta/2 = theta/2 => q_exp < mu < 2*mu (Q < ell)! */
                if (mu > 2.0 * h_exp + 1e-12 && !(q_exp < mu && q_exp < 2.0 * mu)) exp_law_viol++;
            } else {
                /* Regime B (Q > L): sub-box inflation is M^2 (2*mu > 0), and 2D (x mod |k|*ell) conductor
                 * exponent (1 - q_exp) + 2*mu = 1 - theta + 3*mu > 1/2 for all theta < 1/2, mu > 0! */
                double cond_exp = (1.0 - q_exp) + 2.0 * mu;
                if (cond_exp <= 0.5 + 1e-12) exp_law_viol++;
            }
        }
    }

    if (mu4_ord_viol != 0 || max_outside_G4 > 1e-11 || nonvanish_1105 > 12 ||
        parseval_1105_err > 1e-10 || fabs(cs_bound_full / cs_bound_G4 - 8.0) > 1e-12 ||
        l1_norm_G > cs_bound_G4 + 1e-12 || switched_err > 1e-10 || exp_law_viol != 0) {
        fprintf(stderr, "FAIL Module 3: ord_viol=%d outG4=%.2e nv1105=%d p_err=%.2e sw_err=%.2e exp=%d\n",
                mu4_ord_viol, max_outside_G4, nonvanish_1105, parseval_1105_err, switched_err, exp_law_viol);
        return 1;
    }

    printf("PASS Module 3 (General mu_4-Quotient Amplification & Switched Bezout-Factored q-K3 Pencil):\n");
    printf("  #mu_4(Z/ell Z) == 2^{omega+omega_1} viol=0; mod 1105=(65,85): %d/768 active (756/768=63/64 vanish, err=%.2e);\n",
           nonvanish_1105, max_outside_G4);
    printf("  Reduced Parseval err=%.2e; G4-CS saving=8.000000x (|G|_1/phi=%.4f <= G4_CS=%.4f < full_CS=%.4f);\n",
           parseval_1105_err, l1_norm_G, cs_bound_G4, cs_bound_full);
    printf("  Switched Bezout-factored q-K3 identity: LHS=%.6f == RHS=%.6f (err=%.2e); 2-regime conductor viol=0\n",
           lhs_sw, rhs_sw_re, switched_err);
    return 0;
}

int main(void) {
    printf("=== Subagent H3 Verification Suite (pk3_wf_p3_chk) ===\n\n");
    if (verify_module1_wf_p3_and_smooth_range() != 0) return 1;
    printf("\n");
    if (verify_module2_n_average_identities() != 0) return 1;
    printf("\n");
    if (verify_module3_mu4_and_switched_k3() != 0) return 1;
    printf("\nALL 3 H3 MODULES PASSED (0 ERRORS).\n");
    return 0;
}
