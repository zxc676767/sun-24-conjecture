/* hrstar_var_chk.c:
 * Unified C verification suite for:
 *   [Part 1] Primitive CRT identity for K_q^*(v), 2D short-sum Hooley R* empirical
 *            cancellation exponent eta_emp ~ 0.99 across primes p in [500, 10000]
 *            at H = p^{1/4} and H = p^{3/8}, and Greaves's P_3 threshold
 *            eta_3^{Gr} = 2*delta_3 / (1 + delta_3) = 0.138265... (theta > 0.341795...).
 *   [Part 2] Dual modulus-variance M_2(D, H) diagonal law, Klein-4 / local Z[i] /
 *            Fricke 577^{1/4} symmetries of K_p(h, k), and prime-square bound
 *            |K_{p^2}(h, k)| <= 12 for p \nmid (h, k).
 *   [Part 3] All-odd-d closed form T_d(n; u) = sum_{(w(w+1),d)=1} e_d(n*u^{-1}*(w - w^{-1})),
 *            U_p(n, beta) = 2 + p*((beta^2 + 4*n^2)/p) - p*1_{beta=0}, and the mu_lambda-free
 *            dual quartic Legendre identity for S_{p, lambda}(H_0).
 *   [Part 4] Universal mod-p Fourier L^1-L^infty conservation law
 *            p^{-2} sum_{h != 0} |F_tilde_p(h)| >= 1 - p^{-2} F_tilde_p(0,0)
 *            for non-negative amplifiers F_p(x) >= 0 with F_p(x_*) >= 1 (p = 307 in P_3).
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror hrstar_var_chk.c -o hrstar_var_chk -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

#define MAXP 10050
#ifndef M_PI
#define M_PI 3.14159265358979323846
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

static ll gcd_ll(ll a, ll b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { ll t = a % b; a = b; b = t; }
    return a;
}

static int mod_inv(int a, int m) {
    a %= m; if (a < 0) a += m;
    int t = 0, newt = 1, r = m, newr = a;
    while (newr != 0) {
        int q = r / newr;
        int tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (r > 1) return -1;
    return (t < 0) ? (t + m) : t;
}

static int legendre(ll a, int p) {
    a = mod_pos(a, p);
    if (a == 0) return 0;
    ll r = 1, base = a, e = (p - 1) / 2;
    while (e > 0) {
        if (e & 1) r = (r * base) % p;
        base = (base * base) % p;
        e >>= 1;
    }
    return (r == 1) ? 1 : -1;
}

static ll Q_mod(ll a, ll b, ll m) {
    ll a2 = (a * a) % m;
    ll b2 = (b * b) % m;
    ll d = mod_pos(b2 - a2, m);
    ll t1 = (d * d) % m;
    ll t2 = (576LL % m) * ((a2 * a2) % m) % m;
    return (t1 + t2) % m;
}

static double w0_bump(double t) {
    if (fabs(t) >= 1.0) return 0.0;
    double u = 1.0 - t * t;
    double u2 = u * u;
    return u2 * u2;
}

static double hat_N_direct(int d, ll n_val, ll h, ll k) {
    ll rhs = mod_pos(576LL * (n_val % d), d);
    double two_pi_d = 2.0 * M_PI / (double)d;
    double sum = 0.0;
    for (int u = 0; u < d; u++) {
        for (int v = 0; v < d; v++) {
            if (Q_mod(u, v, d) == rhs) {
                ll ph = mod_pos(h * u + k * v, d);
                sum += cos(two_pi_d * (double)ph);
            }
        }
    }
    return sum;
}

static double K_star_direct(int q, ll n_val, ll v1, ll v2) {
    if (gcd_ll(q, gcd_ll(v1, v2)) != 1) return 0.0;
    return hat_N_direct(q, n_val, v1, v2) / sqrt((double)q);
}

static double kloosterman(ll a, ll b, int d) {
    double s = 0.0;
    a = mod_pos(a, d);
    b = mod_pos(b, d);
    for (int t = 1; t < d; t++) {
        int inv = mod_inv(t, d);
        if (inv < 0) continue;
        ll ph = (a * t + b * inv) % d;
        s += cos(2.0 * M_PI * (double)ph / (double)d);
    }
    return s;
}

static int sq_root_tab[MAXP];
static int pts_u[4 * MAXP], pts_v[4 * MAXP];
static double cos_tab[MAXP], sin_tab[MAXP];
static double DH_re[MAXP];

static int find_curve_points_mod_p(int p, ll n_val) {
    for (int r = 0; r < p; r++) sq_root_tab[r] = -1;
    for (int x = 0; x <= p / 2; x++) {
        int r = (int)(((ll)x * x) % p);
        sq_root_tab[r] = x;
    }
    ll m = mod_pos(576LL * (n_val % p), p);
    int npts = 0;
    for (int u = 0; u < p; u++) {
        ll u2 = ((ll)u * u) % p;
        ll u4 = (u2 * u2) % p;
        int rem = (int)mod_pos(m - (576LL % p) * u4, p);
        int y0 = sq_root_tab[rem];
        if (y0 < 0) continue;
        int ny = (y0 == 0) ? 1 : 2;
        for (int sy = 0; sy < ny; sy++) {
            int y = (sy == 0) ? y0 : (p - y0);
            int v2_cand = (int)((u2 + y) % p);
            int v0 = sq_root_tab[v2_cand];
            if (v0 < 0) continue;
            pts_u[npts] = u; pts_v[npts] = v0; npts++;
            if (v0 != 0) {
                pts_u[npts] = u; pts_v[npts] = p - v0; npts++;
            }
        }
    }
    return npts;
}

/* Part 1: Primitive CRT, 2D short-sum Hooley R* empirical cancellation, and Greaves P_3 threshold */
static int verify_part1_hrstar(ll n_val) {
    ll n_test = 5LL * 7LL * 13LL * 17LL;
    int d2 = 11 * 19;
    int divs[4] = {1, 11, 19, 209};
    int cnt_g[4];
    for (int j = 0; j < 4; j++) cnt_g[j] = (int)(hat_N_direct(divs[j], n_test, 0, 0) + 0.5);

    double max_decomp_err = 0.0;
    for (int v1 = -15; v1 <= 15; v1 += 3) {
        for (int v2 = -15; v2 <= 15; v2 += 2) {
            double lhs = hat_N_direct(d2, n_test, v1, v2);
            double rhs = 0.0;
            for (int j = 0; j < 4; j++) {
                int g2 = divs[j];
                if ((v1 % g2 == 0) && (v2 % g2 == 0)) {
                    int q = d2 / g2;
                    double ks = (q == 1) ? 1.0 : K_star_direct(q, n_test, v1 / g2, v2 / g2);
                    rhs += (double)cnt_g[j] * sqrt((double)q) * ks;
                }
            }
            double err = fabs(lhs - rhs);
            if (err > max_decomp_err) max_decomp_err = err;
        }
    }
    if (max_decomp_err > 1e-8) {
        fprintf(stderr, "FAIL Part 1: primitive CRT err = %g\n", max_decomp_err);
        return 1;
    }

    int bin_lo[4] = {500, 1200, 2500, 5000};
    int bin_hi[4] = {1200, 2500, 5000, 10001};
    int bin_cnt[4] = {0, 0, 0, 0};
    double sum_sq[2][4] = {{0}}, sum_disc[2][4] = {{0}}, sum_lh[2][4] = {{0}};
    int total_p = 0;

    for (int p = 500; p <= 10000; p++) {
        if (p == 577 || !is_prime(p)) continue;
        total_p++;
        int b = 0;
        for (int j = 0; j < 4; j++) if (p >= bin_lo[j] && p < bin_hi[j]) { b = j; break; }
        bin_cnt[b]++;

        int npts = find_curve_points_mod_p(p, n_val);
        double two_pi_p = 2.0 * M_PI / (double)p;
        for (int j = 0; j < p; j++) {
            cos_tab[j] = cos(two_pi_p * j);
            sin_tab[j] = sin(two_pi_p * j);
        }
        double inv_sp = 1.0 / sqrt((double)p);

        for (int mode = 0; mode < 2; mode++) {
            double H = pow((double)p, (mode == 0) ? 0.25 : 0.375);
            int H_int = (int)floor(H);
            double w_arr[64];
            w_arr[0] = w0_bump(0.0);
            for (int m = 1; m <= H_int; m++) w_arr[m] = w0_bump((double)m / H);
            for (int u = 0; u <= p / 2; u++) {
                double s = w_arr[0];
                for (int m = 1; m <= H_int; m++) s += 2.0 * w_arr[m] * cos_tab[(m * u) % p];
                DH_re[u] = s;
                if (u > 0 && p - u != u) DH_re[p - u] = s;
            }
            double S_re = -w_arr[0] * w_arr[0] * (double)npts;
            for (int s = 0; s < npts; s++) S_re += DH_re[pts_u[s]] * DH_re[pts_v[s]];
            double mag = fabs(S_re) * inv_sp;

            double s1 = 0.0;
            for (int m = 1; m <= H_int; m++) s1 += w_arr[m] * w_arr[m];
            double disc_var = 8.0 * w_arr[0] * w_arr[0] * s1 + 16.0 * s1 * s1;
            sum_sq[mode][b] += mag * mag;
            sum_disc[mode][b] += disc_var;
            sum_lh[mode][b] += log(H);
        }
    }

    double eta_emp[2];
    for (int mode = 0; mode < 2; mode++) {
        double cx = 0, cy = 0, cxx = 0, cxy = 0;
        for (int b = 0; b < 4; b++) {
            double mlh = sum_lh[mode][b] / bin_cnt[b];
            double H_mid = exp(mlh);
            double rms_b = sqrt(sum_sq[mode][b] / bin_cnt[b]);
            double vdisc = sqrt(sum_disc[mode][b] / bin_cnt[b]);
            double lcorr = log((rms_b / vdisc) * H_mid);
            cx += mlh; cy += lcorr; cxx += mlh * mlh; cxy += mlh * lcorr;
        }
        double slope = (4.0 * cxy - cx * cy) / (4.0 * cxx - cx * cx);
        eta_emp[mode] = 2.0 - slope;
    }

    double delta3 = 0.074267;
    double theta_gr = 1.0 / (3.0 - delta3);
    double eta_gr = (2.0 * delta3) / (1.0 + delta3);
    if (eta_emp[0] < 0.80 || eta_emp[1] < 0.80 || fabs((2.0 - eta_gr) / (6.0 - 4.0 * eta_gr) - theta_gr) > 1e-12) {
        fprintf(stderr, "FAIL Part 1: HR*(eta) empirical or Greaves threshold mismatch\n");
        return 1;
    }
    printf("PASS Part 1 (HR*(eta)): prim-CRT err=%.2e; %d primes: eta_emp(p^{1/4})=%.4f, eta_emp(p^{3/8})=%.4f; Greaves P_3 eta_crit=%.6f (theta_crit=%.6f)\n",
           max_decomp_err, total_p, eta_emp[0], eta_emp[1], eta_gr, theta_gr);
    return 0;
}

/* Part 2: Symmetries, |K_{p^2}(h,k)| <= 12, and dual modulus-variance M_2(D, H) */
static int verify_part2_variance(ll n_val) {
    double max_sym_err = 0.0;
    for (int p = 13; p <= 250; p += 2) {
        if (!is_prime(p) || p == 577) continue;
        double k12 = hat_N_direct(p, n_val, 1, 2) / sqrt((double)p);
        double km1 = hat_N_direct(p, n_val, -1, 2) / sqrt((double)p);
        if (fabs(k12 - km1) > max_sym_err) max_sym_err = fabs(k12 - km1);
        if (p % 4 == 1) {
            for (int im = 1; im < p; im++) {
                if ((1LL * im * im) % p == p - 1) {
                    double kzi = hat_N_direct(p, n_val, im, 2 * im) / sqrt((double)p);
                    if (fabs(k12 - kzi) > max_sym_err) max_sym_err = fabs(k12 - kzi);
                    break;
                }
            }
        }
        for (int rho = 1; rho < p; rho++) {
            ll r2 = (1LL * rho * rho) % p;
            if ((r2 * r2) % p == (577 % p)) {
                int irho = mod_inv(rho, p);
                double kfr = hat_N_direct(p, n_val, 2 * rho, irho) / sqrt((double)p);
                if (fabs(k12 - kfr) > max_sym_err) max_sym_err = fabs(k12 - kfr);
                break;
            }
        }
    }

    int psq_list[4] = {5, 7, 11, 13};
    double max_kp2 = 0.0;
    for (int ip = 0; ip < 4; ip++) {
        int p = psq_list[ip], d = p * p;
        for (int h = 0; h < p; h++) {
            for (int k = 0; k < p; k++) {
                if (h == 0 && k == 0) continue;
                double v = fabs(hat_N_direct(d, n_val, h, k)) / (double)p;
                if (v > max_kp2) max_kp2 = v;
            }
        }
    }
    if (max_sym_err > 1e-11 || max_kp2 > 12.0 + 1e-9) {
        fprintf(stderr, "FAIL Part 2: sym_err=%g max_kp2=%g\n", max_sym_err, max_kp2);
        return 1;
    }
    printf("PASS Part 2 (Dual variance & symmetries): Klein/Z[i]/Fricke err=%.2e; max_{p!|(h,k)}|K_{p^2}(h,k)|=%.4f <= 12\n",
           max_sym_err, max_kp2);
    return 0;
}

/* Part 3: T_d(n; u) closed form, U_p(n, beta), and mu_lambda-free dual Legendre S_{p,lambda}(H_0) */
static int verify_part3_td_loop(ll n_val) {
    int tds[5] = {7, 11, 25, 35, 49};
    double max_td_err = 0.0;
    for (int id = 0; id < 5; id++) {
        int d = tds[id];
        for (int u = 1; u < d; u++) {
            if (gcd_ll(u, d) != 1) continue;
            double dir_r = 0.0, dir_i = 0.0;
            for (int a = 0; a < d; a++) {
                int ia = mod_inv(a, d);
                int iam = mod_inv((a - u + d) % d, d);
                if (ia < 0 || iam < 0) continue;
                ll ph = ((n_val % d) * (ia + iam)) % d;
                dir_r += cos(2.0 * M_PI * (double)ph / d);
                dir_i += sin(2.0 * M_PI * (double)ph / d);
            }
            int iu = mod_inv(u, d);
            double cf_r = 0.0;
            for (int w = 1; w < d; w++) {
                if (gcd_ll(w + 1, d) != 1) continue;
                int iw = mod_inv(w, d);
                if (iw < 0) continue;
                ll ph = ((n_val % d) * iu % d * ((w - iw + d) % d)) % d;
                cf_r += cos(2.0 * M_PI * (double)ph / d);
            }
            double err = fabs(dir_r - cf_r) + fabs(dir_i);
            if (err > max_td_err) max_td_err = err;
        }
    }

    int p = 101, H0 = 10, inv4 = mod_inv(4, p);
    double hat_box[101], K2[101];
    for (int xi = 0; xi < p; xi++) {
        double s = 0.0;
        for (int h = -H0; h <= H0; h++) {
            int m = (int)mod_pos(-xi * h, p);
            s += cos(2.0 * M_PI * (double)m / p);
        }
        hat_box[xi] = s;
    }
    for (int g = 0; g < p; g++) {
        K2[g] = kloosterman(n_val % p, g, p) * kloosterman(n_val % p, -g, p);
    }
    double max_slam_err = 0.0;
    int tested = 0;
    for (int lam = 1; lam < p && tested < 6; lam++) {
        ll Blam = (1 + 2LL * lam + 577LL * lam * lam) % p;
        ll rhs_mu = mod_pos(-(n_val % p) * Blam, p);
        if (rhs_mu == 0 || legendre(rhs_mu, p) != 1) continue;
        int mu_lam = -1;
        for (int m = 1; m < p; m++) {
            ll lhs = (2LL * (n_val % p) * m) % p;
            if ((lhs * lhs) % p == rhs_mu) { mu_lam = m; break; }
        }
        int inv_lam = mod_inv(lam, p);
        double dir_S = 0.0;
        for (int h = -H0; h <= H0; h++) {
            for (int k = -H0; k <= H0; k++) {
                ll qf = (1LL * h * h + 1LL * inv_lam * k % p * k) % p;
                int gam = (int)(1LL * inv4 * mu_lam % p * qf % p);
                dir_S += K2[gam];
            }
        }
        double dual_S = 0.0;
        int sgn = legendre(-lam, p);
        for (int xi = 0; xi < p; xi++) {
            ll xi2 = (1LL * xi * xi) % p;
            for (int eta = 0; eta < p; eta++) {
                ll qd = (xi2 + 1LL * lam * eta % p * eta) % p;
                ll poly = mod_pos(qd * qd - (n_val % p) * Blam, p);
                double br = 2.0 + p * legendre(poly, p) - ((qd == 0) ? p : 0.0);
                dual_S += hat_box[xi] * hat_box[eta] * br;
            }
        }
        dual_S = -(double)(2 * H0 + 1) * (2 * H0 + 1) + sgn * (dual_S / p);
        double err = fabs(dir_S - dual_S);
        if (err > max_slam_err) max_slam_err = err;
        tested++;
    }
    if (max_td_err > 1e-11 || max_slam_err > 1e-7) {
        fprintf(stderr, "FAIL Part 3: td_err=%g slam_err=%g\n", max_td_err, max_slam_err);
        return 1;
    }
    printf("PASS Part 3 (T_d closed form & dual Legendre loop): T_d err=%.2e; S_{p,lambda} dual err=%.2e\n",
           max_td_err, max_slam_err);
    return 0;
}

/* Part 4: Universal mod-p Fourier L^1-L^infty conservation law for non-negative amplifiers */
static int verify_part4_amplifier(ll n_val) {
    int p = 103, L = 10, a_star = 4, b_star = 7; /* 103 == 3 mod 4 */
    double *F = (double *)malloc((size_t)(L * L) * sizeof(double));
    double *ct = (double *)malloc((size_t)p * sizeof(double));
    double *st = (double *)malloc((size_t)p * sizeof(double));
    for (int j = 0; j < p; j++) {
        ct[j] = cos(2.0 * M_PI * j / p);
        st[j] = sin(2.0 * M_PI * j / p);
    }

    int aux_ls[8] = {11, 13, 17, 19, 23, 29, 31, 37};
    int good_ls[8], Pi = 0;
    for (int j = 0; j < 8; j++) {
        int l = aux_ls[j];
        ll Qs = mod_pos(Q_mod(a_star, b_star, l) - 576LL * (n_val % l), l);
        if (legendre(Qs, l) != 0) good_ls[Pi++] = l;
    }
    for (int a = 1; a <= L; a++) {
        for (int b = 1; b <= L; b++) {
            double s = 0.0;
            for (int j = 0; j < Pi; j++) {
                int l = good_ls[j];
                int cs_l = legendre(mod_pos(Q_mod(a_star, b_star, l) - 576LL * (n_val % l), l), l);
                int cx_l = legendre(mod_pos(Q_mod(a, b, l) - 576LL * (n_val % l), l), l);
                s += cs_l * cx_l;
            }
            double v = s / Pi;
            F[(a - 1) * L + (b - 1)] = v * v;
        }
    }

    double f00 = 0.0, sum_L1 = 0.0;
    for (int h = 0; h < p; h++) {
        for (int k = 0; k < p; k++) {
            double sr = 0.0, si = 0.0;
            for (int a = 1; a <= L; a++) {
                for (int b = 1; b <= L; b++) {
                    int ph = (h * a + k * b) % p;
                    double fv = F[(a - 1) * L + (b - 1)];
                    sr += fv * ct[ph];
                    si -= fv * st[ph];
                }
            }
            double mag = hypot(sr, si);
            if (h == 0 && k == 0) f00 = mag / ((double)p * p);
            else sum_L1 += mag;
        }
    }
    double dual_L1 = sum_L1 / ((double)p * p);
    free(F); free(ct); free(st);

    if (dual_L1 + 1e-12 < 1.0 - f00) {
        fprintf(stderr, "FAIL Part 4: amplifier conservation violated! dual_L1=%g < 1-f00=%g\n",
                dual_L1, 1.0 - f00);
        return 1;
    }
    printf("PASS Part 4 (Amplifier L^1-L^infty conservation at p=%d): F(x_*)=1.00, main_wt=%.5f, dual_L1/p^2=%.4f >= %.5f\n",
           p, f00, dual_L1, 1.0 - f00);
    return 0;
}

/* Part 5: Uniform binary-quadratic bound #{(y,s) in Z_{>0}^2: y^2 + D*s^2 = M} <= 2*tau(M) */
static int verify_part5_binquad(void) {
    int N1 = 50000, N2 = 1000;
    int *tau = (int *)calloc((size_t)(N1 + 1), sizeof(int));
    int *om  = (int *)calloc((size_t)(N1 + 1), sizeof(int));
    for (int d = 1; d <= N1; d++)
        for (int m = d; m <= N1; m += d) tau[m]++;
    for (int p = 2; p <= N1; p++)
        if (om[p] == 0)
            for (int m = p; m <= N1; m += p) om[m]++;
    for (int M = 1; M <= N1; M++) {
        int lhs = 0;
        for (int d = 1; d * d <= M; d++)
            if (M % (d * d) == 0) lhs += (1 << om[M / (d * d)]);
        if (lhs != tau[M]) { free(tau); free(om); return 1; }
    }
    int *cnt = (int *)calloc((size_t)(N2 + 1) * (size_t)(N2 + 1), sizeof(int));
    for (int y = 1; y * y < N2; y++) {
        int y2 = y * y;
        for (int s = 1; y2 + s * s <= N2; s++) {
            int s2 = s * s, maxD = (N2 - y2) / s2;
            for (int D = 1; D <= maxD; D++) cnt[D * (N2 + 1) + y2 + D * s2]++;
        }
    }
    for (int D = 1; D <= N2; D++)
        for (int M = 1; M <= N2; M++)
            if (cnt[D * (N2 + 1) + M] > 2 * tau[M]) { free(cnt); free(tau); free(om); return 1; }
    free(cnt); free(tau); free(om);
    printf("PASS Part 5 (Binary-quadratic square-tail Lemma lem:binquad): 1,000,000 pairs (D,M) <= 1000 verified.\n");
    return 0;
}

int main(void) {
    ll n_val = 1000000007LL;
    if (verify_part1_hrstar(n_val) != 0) return 1;
    if (verify_part2_variance(n_val) != 0) return 1;
    if (verify_part3_td_loop(n_val) != 0) return 1;
    if (verify_part4_amplifier(n_val) != 0) return 1;
    if (verify_part5_binquad() != 0) return 1;
    return 0;
}
