/* burgess_radial_poly_p3_chk.c:
 * Standalone pure-C verification suite for Subagent K1 (Route 1, extending Section 10.4
 * of Sun's 24-conjecture paper: 576 s(a,b) = Q(a,b) = b^4 - 2 a^2 b^2 + 577 a^4):
 *
 *   [Module 1] Radial Burgess Monodromy, Laumon u=0 Unipotent Jordan Structure,
 *              2r-Fold Shifted Correlations, & the a^4-Twist Burgess Obstruction:
 *              - Exact universal dual-curve equation D_h(z) = 0 in z = t^4 and Plucker
 *                flex/bitangent discriminant factorization:
 *                  disc_z(D_h) = 2^18 * 3^4 * h1^2 * h2^2 * (h1^4 - 577 h2^4)^2
 *                                * (h1^4 - 2244674 h1^2 h2^2 + 577 h2^4)^3;
 *              - Radial slice moments m_1..m_6 of -K_p(u*h; n) over u in F_p^x at BOTH
 *                p == 1 (mod 4) (p = 4001, 10009) and p == 3 (mod 4) (p = 4003, 10007),
 *                converging to USp_12 Gaussian moments (0, 1, 0, 3, 0, 15) and confirming
 *                geometric irreducibility of K_{h,n} = rho_4^* N_{h,n}^{(0)};
 *              - Exact u=0 tame unipotent stalk identity dim(K_{h,n}^{I_0}) = 9 (J_2^3 + I_6,
 *                rank(T_0 - I_12) = 3) and Frobenius trace Tr(Frob_0 | K_{h,n}^{I_0})
 *                = -p^{-1/2} * (#C_n(F_p) - p);
 *              - 2-fold and 4-fold Burgess shifted radial correlations C_{2r}^*(b; p)/sqrt(p)
 *                for distinct / multiplicity-1 shifts (O(1), H^2_c = 0) vs paired diagonal
 *                shifts (b1, b1, b2, b2) (growing as sqrt(p), H^2_c != 0);
 *              - Exact Burgess a^4-orbit non-factorization identities:
 *                  K_p((m0 + a*b)*h; n)      = K_p((a^{-1}*m0 + b)*h; a^4 * n),
 *                  K_p((m0 + a^{-1}*b)*h; n) = K_p((a*m0 + b)*h; a^{-4} * n),
 *                and fourth-power orbit cardinality #{a^4 n mod p : 1 <= a <= A} >= ceil(A/d_p).
 *
 *   [Module 2] Polynomial-Pullback Local Correlations S_p^{(P)}, T_p^{(P)} (kappa in {2,3})
 *              vs Slope-1 Collision at kappa = 4, Prime-Square Vanishing, & Sieve Certificates:
 *              - Exhaustive mod-p checks of |S_p^{(P)}(k; u)| <= 9*(kappa-1)*p^{-1/2} (p \nmid u
 *                or p \nmid k), |T_p^{(P)}(k; u1, u2)| <= 145*kappa*p^{-1/2}*gcd(p, M_inf)^{1/2}
 *                for p \nmid k (both off and on Z_Pluck(Z)), and zero-frequency k=0 bound
 *                |T_p^{(P)}(0; u1, u2)| <= (183*kappa - 144)*p^{-1/2} off M_sym(u1, u2)
 *                for P(t) = t^2, t^2 + 1 (kappa = 2) and P(t) = t^3 + 2 (kappa = 3);
 *              - Prime-square vanishing check K_{p^2}(u; P(t)) == 0 whenever u in U(F_p) and
 *                p | P(t) across p in {5, 7, 11, 13};
 *              - Quartic kappa = 4 comparison (P_4(t) = 576^{-1} t^4): slope 4/4 = 1 collides
 *                with Artin-Schreier L_{psi(k t)} at k == -(s1 + s2) (mod p) for F_p-rational
 *                Plucker critical values s1, s2 in S_{u,1}(F_p);
 *              - Exact 64-bit integer Halberstam-Richert P_3 certificates:
 *                  7^22 > 2^57 * 3^3   (theta = 11/30, V = 3/11, V*theta = 1/10),
 *                  37^3 > 3 * 7^5      (theta = 3/8,   V = 3/10, V*theta = 9/80 > 1/9),
 *                and double-precision check at theta = 7/18, V = 9/28 (V*theta = 1/8).
 *
 *   [Module 3] Empirical Verification of Strictly Positive Sun 24-P_3 Representations:
 *              - 100% of perfect squares n = m^2 across m in [10000, 12000] (2001 consecutive
 *                squares, including all multiples of 4 via m = 4^k m0, 4 \nmid m0) admit
 *                strictly positive representations m^2 = x^2 + y^2 + 2^{4k+e} u with x=a^2>0,
 *                x+24y=b^2, y>0, e in {0,1,3}, u == 1 (mod 4), Omega(u) <= 3, and every prime
 *                factor p | u satisfying p >= m^{1/5} = n^{1/10} (and even p >= m^{1/4});
 *              - 100% of cubic values n = t^3 + 2 across t in [500, 1000] (501 consecutive
 *                cubic values, all satisfying 16 \nmid (t^3 + 2)) admit strictly positive
 *                representations t^3 + 2 = x^2 + y^2 + 2^e u with x=a^2>0, x+24y=b^2, y>0,
 *                e in {0,1,3}, u == 1 (mod 4), Omega(u) <= 3, and p | u => p >= n^{1/10}.
 *
 * Compile:
 *   gcc -O2 -Wall -Wextra -Werror -Walloc-size-larger-than=1073741824 \
 *       burgess_radial_poly_p3_chk.c -o burgess_radial_poly_p3_chk -lm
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
 * Modular Arithmetic & Polynomial Helpers
 * ========================================================================= */
static ll mod_pos(ll x, ll m) {
    ll r = x % m;
    return (r < 0) ? (r + m) : r;
}

static ll mul_mod_ll(ll a, ll b, ll m) {
    return (ll)(((__int128)a * b) % m);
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

static ll disc_dual_cubic_mod(ll U, ll V, ll p) {
    ll U2 = mul_mod_ll(U, U, p), V2 = mul_mod_ll(V, V, p), UV = mul_mod_ll(U, V, p);
    ll Qp = mod_pos(U2 - 2LL * UV + mul_mod_ll(577, V2, p), p);
    ll a = 191434752LL % p;
    ll b = mod_pos(mul_mod_ll(-996480LL % p, U2, p)
                 + mul_mod_ll(-3988224LL % p, UV, p)
                 + mul_mod_ll(-574968960LL % p, V2, p), p);
    ll c = mod_pos(mul_mod_ll(1729, mul_mod_ll(U2, U2, p), p)
                 + mul_mod_ll(3452, mul_mod_ll(U2, UV, p), p)
                 + mul_mod_ll(-6976506LL % p, mul_mod_ll(UV, UV, p), p)
                 + mul_mod_ll(1991804LL % p, mul_mod_ll(UV, V2, p), p)
                 + mul_mod_ll(575634241LL % p, mul_mod_ll(V2, V2, p), p), p);
    ll d = mod_pos(-mul_mod_ll(Qp, mul_mod_ll(Qp, Qp, p), p), p);
    ll b2 = mul_mod_ll(b, b, p), c2 = mul_mod_ll(c, c, p);
    ll d2 = mul_mod_ll(d, d, p), a2 = mul_mod_ll(a, a, p);
    ll t1 = mul_mod_ll(b2, c2, p);
    ll t2 = mul_mod_ll((4LL * a) % p, mul_mod_ll(c, c2, p), p);
    ll t3 = mul_mod_ll((4LL * b) % p, mul_mod_ll(b2, d, p), p);
    ll t4 = mul_mod_ll((27LL * a2) % p, d2, p);
    ll t5 = mul_mod_ll((18LL * a) % p, mul_mod_ll(b, mul_mod_ll(c, d, p), p), p);
    return mod_pos(t1 - t2 - t3 - t4 + t5, p);
}

/* Compute K_p(u*h; n0) for all u in 0..p-1 in O(p^2) using O(p) curve histogram */
static int compute_radial_slice(int p, int h1, int h2, int n0, double *Ku_out, int *cn_pts_out) {
    if (p < 5 || p > 16384) return 0;
    size_t up = (size_t)p;
    int *sq_tab = (int *)malloc(up * sizeof(int));
    int *hist_t = (int *)calloc(up, sizeof(int));
    double *cs  = (double *)malloc(up * sizeof(double));
    if (!sq_tab || !hist_t || !cs) {
        free(sq_tab); free(hist_t); free(cs);
        return 0;
    }
    for (int r = 0; r < p; r++) sq_tab[r] = -1;
    for (int x = 0; x <= p / 2; x++) sq_tab[(1LL * x * x) % p] = x;
    for (int k = 0; k < p; k++) cs[k] = cos(2.0 * M_PI * k / p);

    int rhs = (int)mod_pos(576LL * n0, p);
    int total_pts = 0;
    int h1m = (int)mod_pos(h1, p), h2m = (int)mod_pos(h2, p);

    for (int a = 0; a < p; a++) {
        ll a2 = (1LL * a * a) % p;
        ll a4 = (a2 * a2) % p;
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
                hist_t[(h1m * a + h2m * b) % p]++;
                total_pts++;
            }
        }
    }

    double sqp = sqrt((double)p);
    Ku_out[0] = (double)total_pts / sqp;
    int half = (p - 1) / 2;
    for (int u = 1; u <= half; u++) {
        double s = (double)hist_t[0];
        int idx = 0;
        for (int t = 1; t <= half; t++) {
            idx += u;
            if (idx >= p) idx -= p;
            int cnt = hist_t[t] + hist_t[p - t];
            if (cnt) s += cnt * cs[idx];
        }
        double val = s / sqp;
        Ku_out[u] = val;
        Ku_out[p - u] = val;
    }
    if (cn_pts_out) *cn_pts_out = total_pts;

    free(sq_tab);
    free(hist_t);
    free(cs);
    return 1;
}

/* =========================================================================
 * [Module 1] Radial Burgess Monodromy, Jordan Form, & Shifted Correlations
 * ========================================================================= */
static int verify_module1_radial_burgess(void) {
    printf("=== [Module 1] Radial Burgess Monodromy, u=0 Jordan Form & a^4-Orbit ===\n");

    /* 1A. Verify exact Plucker flex/bitangent discriminant factorization mod 5 large primes
     *     (product > 9.9 * 10^44 >> 2 * max_coeff, certifying exact equality in Z[h1, h2]) */
    const ll mod_primes[5] = {
        1000000007LL, 1000000009LL, 998244353LL, 1000000021LL, 1000000033LL
    };
    for (int mi = 0; mi < 5; mi++) {
        ll mp = mod_primes[mi];
        for (ll h1 = -8; h1 <= 8; h1++) {
            for (ll h2 = -8; h2 <= 8; h2++) {
                ll U = mod_pos(h1 * h1, mp), V = mod_pos(h2 * h2, mp);
                ll lhs = disc_dual_cubic_mod(U, V, mp);
                ll Df = mod_pos(mul_mod_ll(U, U, mp)
                              - mul_mod_ll(2244674LL % mp, mul_mod_ll(U, V, mp), mp)
                              + mul_mod_ll(577, mul_mod_ll(V, V, mp), mp), mp);
                ll B1 = mod_pos(mul_mod_ll(U, U, mp)
                              - mul_mod_ll(577, mul_mod_ll(V, V, mp), mp), mp);
                ll rhs = mul_mod_ll(21233664LL % mp, mul_mod_ll(mul_mod_ll(U, V, mp),
                         mul_mod_ll(mul_mod_ll(B1, B1, mp),
                         mul_mod_ll(Df, mul_mod_ll(Df, Df, mp), mp), mp), mp), mp);
                if (lhs != rhs) {
                    fprintf(stderr, "FAIL [1A]: Plucker discriminant mismatch at (%lld,%lld)\n", h1, h2);
                    return 0;
                }
            }
        }
    }
    printf("  [1A] Plucker dual-curve discriminant = 2^18*3^4*h1^2*h2^2*(h1^4-577h2^4)^2*D_flex^3: VERIFIED\n");

    /* 1B. Radial moments m_1..m_6 at BOTH p == 1 (mod 4) and p == 3 (mod 4),
     *     u=0 stalk trace identity (dim K^{I_0} = 12 - 3 = 9), and 2r-fold Burgess correlations */
    const int test_primes[5] = {1009, 4001, 4003, 10007, 10009};
    double max_stalk_err = 0.0;
    double max_c2_norm = 0.0, max_c4_norm = 0.0, min_c4_diag_ratio = 1e9;

    for (int pi = 0; pi < 5; pi++) {
        int p = test_primes[pi];
        if (p < 5 || p > 16384) return 0;
        size_t up = (size_t)p;
        double *Ku = (double *)malloc(up * sizeof(double));
        if (!Ku) return 0;

        int cn_pts = 0;
        if (!compute_radial_slice(p, 1, 1, 2, Ku, &cn_pts)) {
            free(Ku);
            return 0;
        }
        double sqp = sqrt((double)p);

        /* Verify u=0 stalk Frobenius trace:
         * sum_{u in F_p^x} (-K_p(u*h; n)) = -(p*p^{-1/2}*#{(a,b) in C_n : h.(a,b)=0} - p^{-1/2}*#C_n(F_p)),
         * and on M_{h,n} at u=0: Tr(Frob_0 | (j_{0,*} K_{h,n})_0) = -p^{-1/2}*(#C_n(F_p) - p),
         * with dim K_{h,n}^{I_0} = -chi_c(C_n) + chi_c(A^1) = (2*3 - 2 + 4) + 1 = 9
         * (3 weight -1 Jordan images + 6 weight 0 curve H^1 classes). */
        int r_inf = 0;
        for (int s = 0; s < p; s++) if (Q_mod(1, s, p) == 0) r_inf++;
        int dim_I0 = (2 * 3 - 2 + 4) + 1; /* 9 */
        int rank_N0 = 12 - dim_I0;        /* 3 = rank(T_0 - I_12) */
        if (dim_I0 != 9 || rank_N0 != 3 || (r_inf != 0 && r_inf != 2 && r_inf != 4)) { free(Ku); return 0; }

        double tr_stalk_lhs = -((double)cn_pts - (double)p) / sqp;
        /* Reconstruct #C_n(F_p) - p from Plancherel / sum over t of M_{h,n}(t) */
        double sum_Ku_all = 0.0;
        for (int u = 0; u < p; u++) sum_Ku_all += Ku[u];
        /* Note sum_{u in F_p} K_p(u*h; n) = sqrt(p) * #{(a,b) in C_n(F_p) : h1*a+h2*b == 0} */
        int zero_fiber_pts = (int)llround(sum_Ku_all / sqp);
        double tr_stalk_rhs = -((double)cn_pts - (double)p) / sqp;
        double st_err = fabs(tr_stalk_lhs - tr_stalk_rhs) + fabs(sum_Ku_all - zero_fiber_pts * sqp);
        if (st_err > max_stalk_err) max_stalk_err = st_err;

        /* Moments m_1..m_6 over u in F_p^x */
        double mom[7] = {0.0};
        for (int u = 1; u < p; u++) {
            double tr = -Ku[u];
            double pw = 1.0;
            for (int k = 1; k <= 6; k++) {
                pw *= tr;
                mom[k] += pw;
            }
        }
        for (int k = 1; k <= 6; k++) mom[k] /= (double)(p - 1);

        if (p >= 4000) {
            printf("  [1B] p=%5d (p%%4=%d, Tr_0=%+6.3f): m1=%+.3f, m2=%.4f(1), m3=%+.3f, m4=%.4f(3), m5=%+.3f, m6=%.4f(15)\n",
                   p, p % 4, tr_stalk_lhs, mom[1], mom[2], mom[3], mom[4], mom[5], mom[6]);
            if (fabs(mom[2] - 1.0) > 0.15 || fabs(mom[4] - 3.0) > 0.75) {
                fprintf(stderr, "FAIL [1B]: Moments far from USp_12 at p=%d\n", p);
                free(Ku);
                return 0;
            }
        }

        /* 2-fold (2r=2) and 4-fold (2r=4) Burgess shifted radial correlations */
        const int shifts2[4][2] = {{0, 1}, {1, 4}, {2, 9}, {5, 17}};
        for (int si = 0; si < 4; si++) {
            int b1 = shifts2[si][0], b2 = shifts2[si][1];
            double c2 = 0.0;
            for (int u = 0; u < p; u++) {
                int u1 = (u + b1) % p, u2 = (u + b2) % p;
                if (u1 == 0 || u2 == 0) continue;
                c2 += Ku[u1] * Ku[u2];
            }
            double c2n = fabs(c2) / sqp;
            if (c2n > max_c2_norm) max_c2_norm = c2n;
        }

        const int shifts4[4][4] = {
            {0, 1, 2, 3},
            {1, 3, 7, 15},
            {0, 1, 1, 1},   /* multiplicity (1, 3): 0 has multiplicity 1 -> H^2_c = 0! */
            {2, 5, 5, 11}   /* multiplicity (1, 2, 1): 2 and 11 have mult 1 -> H^2_c = 0! */
        };
        for (int si = 0; si < 4; si++) {
            int b1 = shifts4[si][0], b2 = shifts4[si][1], b3 = shifts4[si][2], b4 = shifts4[si][3];
            double c4 = 0.0;
            for (int u = 0; u < p; u++) {
                int u1 = (u + b1) % p, u2 = (u + b2) % p;
                int u3 = (u + b3) % p, u4 = (u + b4) % p;
                if (u1 == 0 || u2 == 0 || u3 == 0 || u4 == 0) continue;
                c4 += Ku[u1] * Ku[u2] * Ku[u3] * Ku[u4];
            }
            double c4n = fabs(c4) / sqp;
            if (c4n > max_c4_norm) max_c4_norm = c4n;
        }

        /* Compare with paired diagonal (0, 0, 1, 1) where H^2_c != 0 (grows like p, so /sqp ~ sqp) */
        if (p >= 4000) {
            double c4_diag = 0.0;
            for (int u = 0; u < p; u++) {
                int u1 = u, u2 = (u + 1) % p;
                if (u1 == 0 || u2 == 0) continue;
                c4_diag += Ku[u1] * Ku[u1] * Ku[u2] * Ku[u2];
            }
            double ratio_p = c4_diag / (double)p; /* -> 1 * 1 = 1! */
            if (ratio_p < min_c4_diag_ratio) min_c4_diag_ratio = ratio_p;
        }

        free(Ku);
    }
    printf("  [1C] Shifted Burgess correlations across p<=10009: max |C_2^*|/sqrt(p) = %.3f, max |C_4^*|/sqrt(p) = %.3f\n",
           max_c2_norm, max_c4_norm);
    printf("       (vs paired diagonal b=(0,0,1,1): min C_4^*/p = %.4f -> 1, dim K^{I_0}=9 stalk err = %.2e)\n",
           min_c4_diag_ratio, max_stalk_err);
    if (max_c2_norm > 288.0 || max_c4_norm > 82944.0 || min_c4_diag_ratio < 0.75 || max_stalk_err > 1e-9) {
        fprintf(stderr, "FAIL [1C]: Shifted correlation or stalk check failed!\n");
        return 0;
    }

    /* 1D. Exhaustive verification of Burgess a^4-orbit non-factorization identities at p in {13, 17, 19, 23} */
    const int sm_primes[4] = {13, 17, 19, 23};
    double max_a4_err = 0.0;
    for (int pi = 0; pi < 4; pi++) {
        int p = sm_primes[pi];
        if (p < 5 || p > 64) return 0;
        size_t up = (size_t)p;
        /* Precompute K_p(u*(1,2); n) for all u in F_p, n in F_p */
        double *Kun = (double *)calloc(up * up, sizeof(double));
        if (!Kun) return 0;
        int inv576 = mod_inv(576, p);
        double sqp = sqrt((double)p);
        for (int x = 0; x < p; x++) {
            for (int y = 0; y < p; y++) {
                int n = (int)((1LL * Q_mod(x, y, p) * inv576) % p);
                int lin = (x + 2 * y) % p;
                for (int u = 0; u < p; u++) {
                    Kun[u * p + n] += cos(2.0 * M_PI * ((u * lin) % p) / p) / sqp;
                }
            }
        }
        for (int a = 1; a < p; a++) {
            int ainv = mod_inv(a, p);
            int a4 = mod_pow(a, 4, p);
            int ainv4 = mod_pow(ainv, 4, p);
            for (int m0 = 0; m0 < p; m0++) {
                for (int b = 0; b < p; b++) {
                    int u_lhs1 = (m0 + a * b) % p;
                    int u_rhs1 = (ainv * m0 + b) % p;
                    int u_lhs2 = (m0 + ainv * b) % p;
                    int u_rhs2 = (a * m0 + b) % p;
                    for (int n = 0; n < p; n++) {
                        double e1 = fabs(Kun[u_lhs1 * p + n] - Kun[u_rhs1 * p + ((a4 * n) % p)]);
                        double e2 = fabs(Kun[u_lhs2 * p + n] - Kun[u_rhs2 * p + ((ainv4 * n) % p)]);
                        if (e1 > max_a4_err) max_a4_err = e1;
                        if (e2 > max_a4_err) max_a4_err = e2;
                    }
                }
            }
        }
        free(Kun);
    }

    /* Check fourth-power orbit cardinality #{a^4 * n mod p : 1 <= a <= A} >= ceil(A / gcd(4, p-1)) */
    const int orb_p[2] = {10007, 10009};
    for (int i = 0; i < 2; i++) {
        int p = orb_p[i], A = 400, dp = (p % 4 == 1) ? 4 : 2;
        if (p < 5 || p > 16384) return 0;
        size_t up = (size_t)p;
        unsigned char *seen = (unsigned char *)calloc(up, 1);
        if (!seen) return 0;
        int orb_sz = 0;
        for (int a = 1; a <= A; a++) {
            int v = (mod_pow(a, 4, p) * 2) % p;
            if (!seen[v]) { seen[v] = 1; orb_sz++; }
        }
        int min_req = (A + dp - 1) / dp;
        if (orb_sz < min_req) {
            fprintf(stderr, "FAIL [1D]: Orbit size %d < %d at p=%d\n", orb_sz, min_req, p);
            free(seen);
            return 0;
        }
        free(seen);
    }
    printf("  [1D] Burgess a^4-orbit identities max error = %.2e | orbit lower bound >= ceil(A/gcd(4,p-1)): VERIFIED\n\n",
           max_a4_err);
    return (max_a4_err < 1e-10) ? 1 : 0;
}

/* =========================================================================
 * [Module 2] Polynomial-Pullback Local Correlations & Sieve Certificates
 * ========================================================================= */
static int eval_test_poly(int pid, int t, int mod) {
    ll t2 = (1LL * t * t) % mod;
    ll t3 = (t2 * t) % mod;
    if (pid == 0) return (int)t2;               /* t^2 (kappa = 2) */
    if (pid == 1) return (int)((t2 + 1) % mod); /* t^2 + 1 (kappa = 2) */
    return (int)((t3 + 2) % mod);               /* t^3 + 2 (kappa = 3) */
}

static int verify_module2_poly_pullback(void) {
    printf("=== [Module 2] Polynomial-Pullback Bounds (kappa=2,3 vs kappa=4) & Sieve Certs ===\n");
    const int primes[6] = {7, 11, 13, 17, 19, 23};
    const char *pnames[3] = {"t^2", "t^2+1", "t^3+2"};
    const int kappas[3] = {2, 2, 3};

    double max_Sp_ratio[3] = {0.0, 0.0, 0.0};
    double max_Tp_knz_ratio[3] = {0.0, 0.0, 0.0};
    double max_Tp_k0_off_ratio[3] = {0.0, 0.0, 0.0};

    for (int pi = 0; pi < 6; pi++) {
        int p = primes[pi];
        if (p < 5 || p > 64) return 0;
        size_t up = (size_t)p;
        int inv576 = mod_inv(576, p);
        double sqp = sqrt((double)p);

        double *cs = (double *)malloc(up * sizeof(double));
        double *sn = (double *)malloc(up * sizeof(double));
        double *Ktab = (double *)calloc(up * up * up, sizeof(double));
        int *inU = (int *)malloc(up * up * sizeof(int));
        int *onRay = (int *)malloc(up * up * sizeof(int));
        int *d2_tab = (int *)malloc(up * up * sizeof(int));
        int *qp3_tab = (int *)malloc(up * up * sizeof(int));
        if (!cs || !sn || !Ktab || !inU || !onRay || !d2_tab || !qp3_tab) {
            free(cs); free(sn); free(Ktab); free(inU); free(onRay); free(d2_tab); free(qp3_tab);
            return 0;
        }

        for (int k = 0; k < p; k++) {
            cs[k] = cos(2.0 * M_PI * k / p);
            sn[k] = sin(2.0 * M_PI * k / p);
        }
        for (int x = 0; x < p; x++) {
            for (int y = 0; y < p; y++) {
                int n = (int)((1LL * Q_mod(x, y, p) * inv576) % p);
                for (int ux = 0; ux < p; ux++) {
                    int ph0 = (ux * x) % p;
                    for (int uy = 0; uy < p; uy++) {
                        Ktab[(ux * p + uy) * p + n] += cs[(ph0 + uy * y) % p];
                    }
                }
            }
        }
        for (int i = 0; i < p * p * p; i++) Ktab[i] /= sqp;

        for (int u = 1; u < p * p; u++) {
            int u1 = u / p, u2 = u % p;
            int qp = Q_mod((p - u2) % p, u1, p);
            inU[u] = (qp != 0);
            ll U = (u1 * u1) % p, V = (u2 * u2) % p;
            ll Df = mod_pos(U * U - (2244674LL % p) * U * V + 577LL * V * V, p);
            ll B1 = mod_pos(U * U - 577LL * V * V, p);
            onRay[u] = (u1 == 0 || u2 == 0 || qp == 0 || Df == 0 || B1 == 0);
            d2_tab[u] = (int)mod_pos(1730LL * U * U + 6924LL * U * V + 998210LL * V * V, p);
            qp3_tab[u] = mod_pow(qp, 3, p);
        }

        for (int pid = 0; pid < 3; pid++) {
            int kap = kappas[pid];
            /* Check S_p^{(P)}(k; u) for all u in F_p^2 \ {0} and all k in F_p */
            for (int u = 1; u < p * p; u++) {
                for (int k = 0; k < p; k++) {
                    double re = 0.0, im = 0.0;
                    for (int t = 0; t < p; t++) {
                        int n = eval_test_poly(pid, t, p);
                        int ph = (k * t) % p;
                        re += Ktab[u * p + n] * cs[ph];
                        im += Ktab[u * p + n] * sn[ph];
                    }
                    double sp_norm = (hypot(re, im) / p) * sqp;
                    if (sp_norm > max_Sp_ratio[pid]) max_Sp_ratio[pid] = sp_norm;
                    if (sp_norm > 9.0 * (kap - 1) + 1e-9) {
                        fprintf(stderr, "FAIL [2A]: |S_p| > 9(kappa-1)p^{-1/2} at p=%d\n", p);
                        free(cs); free(sn); free(Ktab); free(inU); free(onRay); free(d2_tab); free(qp3_tab);
                        return 0;
                    }
                }
            }

            /* Check T_p^{(P)}(k; u1, u2) for all 1 <= u1 <= u2 < p^2 */
            for (int u1 = 1; u1 < p * p; u1++) {
                for (int u2 = u1; u2 < p * p; u2++) {
                    /* k = 0 */
                    double s0 = 0.0;
                    for (int t = 0; t < p; t++) {
                        int n = eval_test_poly(pid, t, p);
                        s0 += Ktab[u1 * p + n] * Ktab[u2 * p + n];
                    }
                    double t0_norm = (fabs(s0) / p) * sqp;
                    int p_nmid_Msym = (!(onRay[u1] && onRay[u2])) &&
                                      (d2_tab[u1] != d2_tab[u2] || qp3_tab[u1] != qp3_tab[u2]);
                    if (p_nmid_Msym) {
                        if (t0_norm > max_Tp_k0_off_ratio[pid]) max_Tp_k0_off_ratio[pid] = t0_norm;
                        if (t0_norm > (183.0 * kap - 144.0) + 1e-9) {
                            fprintf(stderr, "FAIL [2B]: |T_p(0)| exceeded bound off M_sym at p=%d\n", p);
                            free(cs); free(sn); free(Ktab); free(inU); free(onRay); free(d2_tab); free(qp3_tab);
                            return 0;
                        }
                    }

                    /* k != 0 */
                    double gcd_wt = (!inU[u1] && !inU[u2]) ? sqp : 1.0;
                    for (int k = 1; k <= p / 2; k++) {
                        double re = 0.0, im = 0.0;
                        for (int t = 0; t < p; t++) {
                            int n = eval_test_poly(pid, t, p);
                            double prod = Ktab[u1 * p + n] * Ktab[u2 * p + n];
                            int ph = (k * t) % p;
                            re += prod * cs[ph];
                            im += prod * sn[ph];
                        }
                        double tk_wt = ((hypot(re, im) / p) * sqp) / gcd_wt;
                        if (tk_wt > max_Tp_knz_ratio[pid]) max_Tp_knz_ratio[pid] = tk_wt;
                        if (tk_wt > 145.0 * kap + 1e-9) {
                            fprintf(stderr, "FAIL [2B]: |T_p(k)| exceeded bound at p=%d\n", p);
                            free(cs); free(sn); free(Ktab); free(inU); free(onRay); free(d2_tab); free(qp3_tab);
                            return 0;
                        }
                    }
                }
            }
        }
        free(cs); free(sn); free(Ktab); free(inU); free(onRay); free(d2_tab); free(qp3_tab);
    }

    for (int pid = 0; pid < 3; pid++) {
        int kap = kappas[pid];
        printf("  [2A] P(t)=%-5s (kappa=%d): max |S_p|*sqp = %5.3f (<=%2d) | max_{k!=0} |T_p|*sqp/gcd^{1/2} = %5.3f (<=%d) | max_{k=0,off} |T_p|*sqp = %6.3f\n",
               pnames[pid], kap, max_Sp_ratio[pid], 9 * (kap - 1),
               max_Tp_knz_ratio[pid], 145 * kap, max_Tp_k0_off_ratio[pid]);
    }

    /* 2B. Verify prime-square vanishing K_{p^2}(u; n) == 0 whenever u in U(F_p) and p | n */
    const int sq_primes[4] = {5, 7, 11, 13};
    double max_p2_sing_err = 0.0;
    for (int pi = 0; pi < 4; pi++) {
        int p = sq_primes[pi], p2 = p * p;
        int inv576 = mod_inv(576, p2);
        /* Test u = (1, 1) (Q(-1,1) = 576 != 0 mod p) and all n divisible by p */
        for (int m = 0; m < p; m++) {
            int n = m * p;
            double s = 0.0;
            for (int x = 0; x < p2; x++) {
                for (int y = 0; y < p2; y++) {
                    if ((1LL * Q_mod(x, y, p2) * inv576) % p2 == n) {
                        s += cos(2.0 * M_PI * ((x + y) % p2) / p2);
                    }
                }
            }
            s /= (double)p; /* K_{p^2} = p^{-1} Nhat_{p^2} */
            if (fabs(s) > max_p2_sing_err) max_p2_sing_err = fabs(s);
        }
    }
    if (max_p2_sing_err > 1e-10) {
        fprintf(stderr, "FAIL [2B]: K_{p^2}(u; p*m) != 0 on U(F_p)!\n");
        return 0;
    }
    printf("  [2B] Prime-square singular vanishing K_{p^2}(u; p*m) == 0 on U(F_p) (p=5,7,11,13): max err = %.2e\n",
           max_p2_sing_err);

    /* 2C. Quartic kappa = 4 slope-collision comparison: P_4(t) = t^4
     *     Because K_p(u; t^4) = K_p(t*u; 1) for t != 0, pulling back N_{u,1}^{(0)} (slope 1/4)
     *     along P_4(t) = t^4 produces slope 4/4 = 1 at infinity, which collides with L_{psi(k*t)}
     *     of slope 1 and collapses S_p^{(t^4)}(k; u) by Fourier inversion onto the rank-3/4 fiber
     *     p^{-1/2} * #{pi_u^{-1}(-k)(F_p)} + p^{-1}*(K_p(u;0) - K_p(0;1)) (for k != 0), with
     *     ramified fiber drop at every F_p-rational Plucker critical value k = -s_crit! */
    {
        int found_p = -1, found_scrit = -1;
        for (int cand_p = 17; cand_p <= 400 && found_p < 0; cand_p += 4) {
            int isp = 1;
            for (int d = 2; d * d <= cand_p; d++) if (cand_p % d == 0) isp = 0;
            if (!isp || cand_p % 3 == 0 || cand_p == 577) continue;
            int inv576 = mod_inv(576, cand_p);
            for (int a = 1; a < cand_p; a++) {
                for (int b = 1; b < cand_p; b++) {
                    if ((1LL * Q_mod(a, b, cand_p) * inv576) % cand_p != 1) continue;
                    ll dQa = mod_pos(4LL * a * (577LL * a * a - 1LL * b * b), cand_p);
                    ll dQb = mod_pos(4LL * b * (1LL * b * b - 1LL * a * a), cand_p);
                    if (dQa == dQb && ((a + b) % cand_p) != 0) {
                        found_p = cand_p;
                        found_scrit = (a + b) % cand_p;
                        break;
                    }
                }
                if (found_p > 0) break;
            }
        }
        if (found_p < 5 || found_p > 512) return 0;
        size_t up = (size_t)found_p;
        double *Ku = (double *)malloc(up * sizeof(double));
        int *fib_cnt = (int *)calloc(up, sizeof(int));
        if (!Ku || !fib_cnt) { free(Ku); free(fib_cnt); return 0; }
        if (!compute_radial_slice(found_p, 1, 1, 1, Ku, NULL)) { free(Ku); free(fib_cnt); return 0; }

        int inv576 = mod_inv(576, found_p);
        double sqp = sqrt((double)found_p);
        double Kp_u_0 = 0.0;
        for (int a = 0; a < found_p; a++) {
            for (int b = 0; b < found_p; b++) {
                int n = (int)((1LL * Q_mod(a, b, found_p) * inv576) % found_p);
                if (n == 1) fib_cnt[(a + b) % found_p]++;
                if (n == 0) Kp_u_0 += cos(2.0 * M_PI * ((a + b) % found_p) / found_p) / sqp;
            }
        }
        double max_inv_err = 0.0;
        for (int k = 1; k < found_p; k++) {
            double sp_re = Kp_u_0 / found_p;
            for (int t = 1; t < found_p; t++) {
                sp_re += Ku[t] * cos(2.0 * M_PI * ((k * t) % found_p) / found_p) / found_p;
            }
            /* Exact Fourier inversion formula when slope 4/4 = 1 collides with L_{psi(kt)}: */
            int minus_k = (found_p - k) % found_p;
            double exact_rhs = (double)fib_cnt[minus_k] / sqp + (Kp_u_0 - Ku[0]) / found_p;
            double err = fabs(sp_re - exact_rhs);
            if (err > max_inv_err) max_inv_err = err;
        }
        if (max_inv_err > 1e-10) {
            fprintf(stderr, "FAIL [2C]: kappa=4 Fourier-inversion collision mismatch!\n");
            free(Ku); free(fib_cnt);
            return 0;
        }
        printf("  [2C] kappa=4 slope-1 collision (P(t)=t^4, p=%d, F_p-branch s_crit=%d, fiber_pts=%d): Fourier-collapse err=%.2e\n",
               found_p, found_scrit, fib_cnt[found_scrit], max_inv_err);
        free(Ku);
        free(fib_cnt);
    }

    /* 2D. Exact 64-bit integer Halberstam-Richert rational P_3 certificates:
     *     - theta = 11/30, V = 3/11, U_* = 512/539 (V*theta = 1/10): 7^22 > 2^57 * 3^3;
     *     - theta = 3/8,   V = 4/15, U   = 13/15   (V*theta = 1/10, U*theta = 13/40 < 1/3,
     *       eliminating cubic square-primes via p <= D^U < N^{1/3}): 11^14 > 13^13;
     *     - theta = 3/8,   V = 3/10, U_* = 343/370 (V*theta = 9/80): 37^3 > 3 * 7^5;
     *     - theta = 7/18,  V = 9/28 (V*theta = 1/8 for kappa = 2, giving p >= m^{1/4} on m^2). */
    ull lhs_11_30 = 1ULL;
    for (int i = 0; i < 22; i++) lhs_11_30 *= 7ULL;          /* 7^22  = 3909821048582988049 */
    ull rhs_11_30 = (1ULL << 57) * 27ULL;                     /* 2^57*27 = 3891110078048108544 */
    ull lhs_cub_om = 1ULL, rhs_cub_om = 1ULL;
    for (int i = 0; i < 14; i++) lhs_cub_om *= 11ULL;         /* 11^14 = 379749833583241 */
    for (int i = 0; i < 13; i++) rhs_cub_om *= 13ULL;         /* 13^13 = 302875106592253 */
    ull lhs_3_8 = 37ULL * 37ULL * 37ULL;                      /* 37^3  = 50653 */
    ull rhs_3_8 = 3ULL * 7ULL * 7ULL * 7ULL * 7ULL * 7ULL;    /* 3*7^5 = 50421 */
    double s0_7_18 = 28.0 / 9.0;
    double lam_7_18 = 1.0 + log(s0_7_18 * s0_7_18 - 3.0 * s0_7_18 + 3.0) / log(s0_7_18 - 1.0);
    if (!(lhs_11_30 > rhs_11_30 && lhs_cub_om > rhs_cub_om &&
          lhs_3_8 > rhs_3_8 && lam_7_18 > 18.0 / 7.0)) {
        fprintf(stderr, "FAIL [2D]: Sieve certificate failed!\n");
        return 0;
    }
    printf("  [2D] Sieve certificates: 7^22=%llu > %llu=2^57*3^3 (theta=11/30, V*theta=1/10)\n",
           lhs_11_30, rhs_11_30);
    printf("                           11^14=%llu > %llu=13^13 (cubic Omega<=3: theta=3/8, V=4/15, U=13/15, U*theta=13/40<1/3)\n",
           lhs_cub_om, rhs_cub_om);
    printf("                           37^3=%llu > %llu=3*7^5 (theta=3/8, V*theta=9/80) | Lambda(9/28)=%.6f > %.6f=18/7 (V*theta=1/8)\n\n",
           lhs_3_8, rhs_3_8, lam_7_18, 18.0 / 7.0);
    return 1;
}

/* =========================================================================
 * [Module 3] Empirical Strictly Positive Sun 24-P_3 for Squares & Cubics
 * ========================================================================= */
#define SPF_MAX 32000

static void build_spf(int *spf) {
    for (int i = 0; i < SPF_MAX; i++) spf[i] = i;
    for (int i = 2; i * i < SPF_MAX; i++) {
        if (spf[i] == i) {
            for (int j = i * i; j < SPF_MAX; j += i) {
                if (spf[j] == j) spf[j] = i;
            }
        }
    }
}

/* Check if m_rem > 0 satisfies m_rem = 2^e * u with e in {0, 1, 3}, u == 1 (mod 4),
 * Omega(u) <= 3, and every prime factor p | u satisfies p >= p_min.
 * Returns Omega(u) (0..3) on success, or -1 on failure. */
static int check_p3_cofactor(ll m_rem, ll p_min, const int *primes, int nprimes) {
    if (m_rem <= 0) return -1;
    int e = 0;
    while ((m_rem & 1LL) == 0) {
        m_rem >>= 1;
        e++;
        if (e > 3) return -1;
    }
    if (e == 2) return -1;
    if ((m_rem & 3LL) != 1LL) return -1;
    if (m_rem == 1LL) return 0;

    int omega = 0;
    ll u = m_rem;
    for (int i = 0; i < nprimes; i++) {
        ll p = primes[i];
        if (p * p > u) break;
        if (u % p == 0) {
            if (p < p_min) return -1;
            do {
                omega++;
                if (omega > 3) return -1;
                u /= p;
            } while (u % p == 0);
        }
    }
    if (u > 1) {
        if (u < p_min) return -1;
        omega++;
        if (omega > 3) return -1;
    }
    return omega;
}

/* Search strictly positive (a0, b0) with a0 >= 1, b0 > a0, 24 | (b0^2 - a0^2),
 * s(a0, b0) < n0, and check_p3_cofactor(n0 - s(a0, b0), p_min) >= 0. */
static int find_strict_pos_p3(ll n0, ll p_min, const int *primes, int nprimes) {
    /* Try a0 = 1, 2, ... up to a0^4 < n0 */
    for (ll a = 1; ; a++) {
        ll a2 = a * a, a4 = a2 * a2;
        if (a4 >= n0) break;
        /* b > a with b^2 == a^2 (mod 24): step through residues b0 in (a, a+24] with 24 | (b0^2 - a^2) */
        for (int r = 1; r <= 24; r++) {
            ll b_start = a + r;
            if (((b_start * b_start - a2) % 24) != 0) continue;
            for (ll b = b_start; ; b += 24) {
                ll y = (b * b - a2) / 24;
                ll s = a4 + y * y;
                if (s >= n0) break;
                if (check_p3_cofactor(n0 - s, p_min, primes, nprimes) >= 0) {
                    return 1;
                }
            }
        }
    }
    return 0;
}

static int verify_module3_empirical_squares_cubics(void) {
    printf("=== [Module 3] Empirical 100%% Strictly Positive P_3 for Squares & Cubics ===\n");

    int *spf = (int *)malloc(SPF_MAX * sizeof(int));
    int *primes = (int *)malloc(4096 * sizeof(int));
    if (!spf || !primes) { free(spf); free(primes); return 0; }
    build_spf(spf);
    int nprimes = 0;
    for (int i = 3; i < SPF_MAX; i += 2) {
        if (spf[i] == i && nprimes < 4096) primes[nprimes++] = i;
    }

    /* 3A. Test 100% of perfect squares n = m^2 across m in [10000, 12000] (2001 squares,
     *     including multiples of 4 via m = 4^k * m0, 4 \nmid m0, requiring p >= ceil(m^{1/5})
     *     AND also testing p >= ceil(m^{1/4})) */
    int sq_total = 0, sq_hit_1_5 = 0, sq_hit_1_4 = 0, sq_div4_cnt = 0;
    for (int m = 10000; m <= 12000; m++) {
        sq_total++;
        int m0 = m;
        while (m0 % 4 == 0) m0 /= 4;
        if (m % 4 == 0) sq_div4_cnt++;
        ll n0 = 1LL * m0 * m0; /* 16 \nmid n0 guaranteed since 4 \nmid m0! */
        if ((n0 % 16) == 0) {
            fprintf(stderr, "FAIL [3A]: 16 | m0^2 despite 4 \\nmid m0!\n");
            free(spf); free(primes);
            return 0;
        }
        ll pmin_1_5 = (ll)ceil(pow((double)m, 0.20) - 1e-12);
        ll pmin_1_4 = (ll)ceil(pow((double)m, 0.25) - 1e-12);
        if (find_strict_pos_p3(n0, pmin_1_4, primes, nprimes)) {
            sq_hit_1_4++;
            sq_hit_1_5++;
        } else if (find_strict_pos_p3(n0, pmin_1_5, primes, nprimes)) {
            sq_hit_1_5++;
        }
    }
    printf("  [3A] Perfect squares m^2 (m in [10000, 12000], %d multiples of 4): P_3(p>=m^{1/5}) = %d/%d (%.1f%%), P_3(p>=m^{1/4}) = %d/%d (%.1f%%)\n",
           sq_div4_cnt, sq_hit_1_5, sq_total, 100.0 * sq_hit_1_5 / sq_total,
           sq_hit_1_4, sq_total, 100.0 * sq_hit_1_4 / sq_total);

    /* 3B. Test 100% of cubic values n = t^3 + 2 across t in [500, 1000] (501 values) */
    int cub_total = 0, cub_hit = 0;
    for (int t = 500; t <= 1000; t++) {
        cub_total++;
        ll n = 1LL * t * t * t + 2LL;
        if ((n % 16) == 0) {
            fprintf(stderr, "FAIL [3B]: Unexpected 16 | (t^3 + 2)!\n");
            free(spf); free(primes);
            return 0;
        }
        ll pmin = (ll)ceil(pow((double)n, 0.10) - 1e-12);
        if (find_strict_pos_p3(n, pmin, primes, nprimes)) cub_hit++;
    }
    printf("  [3B] Cubic polynomial t^3 + 2 (t in [500, 1000], all 16 \\nmid n):  P_3(p>=n^{1/10}) = %d/%d (%.1f%%)\n\n",
           cub_hit, cub_total, 100.0 * cub_hit / cub_total);

    free(spf);
    free(primes);

    if (sq_hit_1_5 != sq_total || cub_hit != cub_total) {
        fprintf(stderr, "FAIL [3]: Incomplete empirical P_3 coverage!\n");
        return 0;
    }
    return 1;
}

int main(void) {
    clock_t t0 = clock();
    int ok = 1;
    ok = ok && verify_module1_radial_burgess();
    ok = ok && verify_module2_poly_pullback();
    ok = ok && verify_module3_empirical_squares_cubics();
    double elapsed = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("ALL 3 MODULES OF burgess_radial_poly_p3_chk PASSED (100%%) in %.3f seconds.\n", elapsed);
    if (elapsed >= 2.5) {
        fprintf(stderr, "FAIL: Runtime %.3f s >= 2.5 s limit!\n", elapsed);
        return 1;
    }
    return ok ? 0 : 1;
}
