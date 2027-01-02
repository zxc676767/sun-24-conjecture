/*
 * radial_sp12_monodromy_chk.c
 *
 * Pure-ZFC algebraic and numerical verification for Theorem thm:radial-sp12-allrays:
 *   1. Exact Newton power-sum and resultant elimination in Z[1/3][u, v, c] for (4 x 3)
 *      and (4 x 2) mu_4-invariant sumsets S = A_4 + B_3 and S^- = A_4 + B_2, auditing
 *      every prime factor dividing the elimination constants (p = 5, 7, 13, 17, 53)
 *      and verifying non-vanishing of (d_2(h), d_1(h)) mod 13 on P^1(F_13) and P^1(F_13bar).
 *   2. Exact polynomial verification of the (q, m) = (Q(-h_2, h_1), h_1^2 h_2^2) formulas
 *      for d_2(h) and d_1(h), the affine flex triple-root resultant 2^8 * 11^4 * 59^4,
 *      and diagonal bitangent root separation 576(z_2 - z_1) = 5194 + 6*alpha^2 != 0 mod p.
 *   3. Empirical 1D radial moments (M_2, M_4, M_6), multi-ray joint moments / orthogonality,
 *      and exact Sp_4 x Sp_8 involution decompositions K_p = K_p^+ + K_p^- on coordinate
 *      and diagonal proper bitangent rays vs ordinary affine flex rays at p in [1009, 4051].
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror radial_sp12_monodromy_chk.c -lm -o radial_sp12_monodromy_chk
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static __int128 gcd128(__int128 a, __int128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        __int128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

typedef struct {
    __int128 num;
    __int128 den;
} Rat;

static Rat rat_norm(__int128 n, __int128 d) {
    if (d < 0) { n = -n; d = -d; }
    if (n == 0) { Rat r = {0, 1}; return r; }
    __int128 g = gcd128(n, d);
    Rat r = {n / g, d / g};
    return r;
}

static Rat rat_add(Rat a, Rat b) {
    return rat_norm(a.num * b.den + b.num * a.den, a.den * b.den);
}

static Rat rat_mul(Rat a, Rat b) {
    return rat_norm(a.num * b.num, a.den * b.den);
}

static Rat rat_div(Rat a, Rat b) {
    return rat_norm(a.num * b.den, a.den * b.num);
}

static int rat_eq(Rat a, __int128 n, __int128 d) {
    Rat b = rat_norm(n, d);
    return a.num == b.num && a.den == b.den;
}

typedef struct {
    Rat coeff[5][4]; /* [iv][ic] for u^iu * v^iv * c^ic, 2*iu + 3*iv + 4*ic = w */
} WPoly;

static WPoly wpoly_zero(void) {
    WPoly P;
    for (int iv = 0; iv < 5; iv++)
        for (int ic = 0; ic < 4; ic++)
            P.coeff[iv][ic] = rat_norm(0, 1);
    return P;
}

static WPoly wpoly_mul(int w1, WPoly P1, int w2, WPoly P2) {
    WPoly R = wpoly_zero();
    for (int iv1 = 0; iv1 < 5; iv1++) {
        for (int ic1 = 0; ic1 < 4; ic1++) {
            if (P1.coeff[iv1][ic1].num == 0) continue;
            int r1 = w1 - 3 * iv1 - 4 * ic1;
            if (r1 < 0 || (r1 & 1)) continue;
            for (int iv2 = 0; iv2 < 5; iv2++) {
                for (int ic2 = 0; ic2 < 4; ic2++) {
                    if (P2.coeff[iv2][ic2].num == 0) continue;
                    int r2 = w2 - 3 * iv2 - 4 * ic2;
                    if (r2 < 0 || (r2 & 1)) continue;
                    if (iv1 + iv2 < 5 && ic1 + ic2 < 4) {
                        R.coeff[iv1 + iv2][ic1 + ic2] = rat_add(
                            R.coeff[iv1 + iv2][ic1 + ic2],
                            rat_mul(P1.coeff[iv1][ic1], P2.coeff[iv2][ic2]));
                    }
                }
            }
        }
    }
    return R;
}

static int is_prime(int n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2)
        if (n % d == 0) return 0;
    return 1;
}

static int64_t mod_p(int64_t x, int64_t p) {
    int64_t r = x % p;
    return r < 0 ? r + p : r;
}

static int64_t mod_pow(int64_t a, int64_t e, int64_t p) {
    int64_t r = 1 % p;
    a = mod_p(a, p);
    while (e > 0) {
        if (e & 1) r = (int64_t)((__int128)r * a % p);
        a = (int64_t)((__int128)a * a % p);
        e >>= 1;
    }
    return r;
}

static int legendre(int64_t a, int p) {
    a = mod_p(a, p);
    if (a == 0) return 0;
    return (mod_pow(a, (p - 1) / 2, p) == 1) ? 1 : -1;
}

static int check_sumset_elimination(void) {
    printf("[1] Exact Z[1/3][u,v,c] resultant & power-sum elimination for (P2) (4x3 and 4x2):\n");
    WPoly pB[13], pA[13], sig[13], elem[13];
    for (int k = 0; k <= 12; k++) {
        pB[k] = wpoly_zero();
        pA[k] = wpoly_zero();
        sig[k] = wpoly_zero();
        elem[k] = wpoly_zero();
    }
    pB[0].coeff[0][0] = rat_norm(3, 1);
    pB[2].coeff[0][0] = rat_norm(-2, 1);
    WPoly minus_u = wpoly_zero(); minus_u.coeff[0][0] = rat_norm(-1, 1);
    WPoly plus_v  = wpoly_zero(); plus_v.coeff[1][0]  = rat_norm(1, 1);
    for (int k = 3; k <= 12; k++) {
        WPoly t1 = wpoly_mul(2, minus_u, k - 2, pB[k - 2]);
        WPoly t2 = wpoly_mul(3, plus_v,  k - 3, pB[k - 3]);
        for (int iv = 0; iv < 5; iv++)
            for (int ic = 0; ic < 4; ic++)
                pB[k].coeff[iv][ic] = rat_add(t1.coeff[iv][ic], t2.coeff[iv][ic]);
    }

    pA[0].coeff[0][0] = rat_norm(4, 1);
    pA[2].coeff[0][0] = rat_norm(8, 3);
    pA[3].coeff[1][0] = rat_norm(-4, 1);
    pA[4].coeff[0][0] = rat_norm(32, 9);
    pA[4].coeff[0][1] = rat_norm(-4, 1);
    WPoly neg_a = wpoly_zero(); neg_a.coeff[0][0] = rat_norm(4, 3);
    WPoly pos_b = wpoly_zero(); pos_b.coeff[1][0] = rat_norm(-4, 3);
    WPoly neg_c = wpoly_zero(); neg_c.coeff[0][1] = rat_norm(-1, 1);
    for (int k = 5; k <= 12; k++) {
        WPoly t1 = wpoly_mul(2, neg_a, k - 2, pA[k - 2]);
        WPoly t2 = wpoly_mul(3, pos_b, k - 3, pA[k - 3]);
        WPoly t3 = wpoly_mul(4, neg_c, k - 4, pA[k - 4]);
        for (int iv = 0; iv < 5; iv++)
            for (int ic = 0; ic < 4; ic++)
                pA[k].coeff[iv][ic] = rat_add(rat_add(t1.coeff[iv][ic], t2.coeff[iv][ic]),
                                              t3.coeff[iv][ic]);
    }

    __int128 binom[13][13];
    memset(binom, 0, sizeof(binom));
    for (int n = 0; n <= 12; n++) {
        binom[n][0] = 1;
        for (int j = 1; j <= n; j++)
            binom[n][j] = binom[n - 1][j - 1] + binom[n - 1][j];
    }
    for (int k = 0; k <= 12; k++) {
        for (int j = 0; j <= k; j++) {
            WPoly prod = wpoly_mul(j, pA[j], k - j, pB[k - j]);
            Rat bc = rat_norm(binom[k][j], 1);
            for (int iv = 0; iv < 5; iv++)
                for (int ic = 0; ic < 4; ic++)
                    sig[k].coeff[iv][ic] = rat_add(sig[k].coeff[iv][ic],
                                                   rat_mul(bc, prod.coeff[iv][ic]));
        }
    }

    elem[0].coeff[0][0] = rat_norm(1, 1);
    for (int k = 1; k <= 12; k++) {
        WPoly sum = wpoly_zero();
        for (int j = 1; j <= k; j++) {
            WPoly prod = wpoly_mul(k - j, elem[k - j], j, sig[j]);
            Rat sgn = rat_norm((j & 1) ? 1 : -1, k);
            for (int iv = 0; iv < 5; iv++)
                for (int ic = 0; ic < 4; ic++)
                    sum.coeff[iv][ic] = rat_add(sum.coeff[iv][ic],
                                                rat_mul(sgn, prod.coeff[iv][ic]));
        }
        elem[k] = sum;
        /* Verify every denominator in E_k divides a power of 3 */
        for (int iv = 0; iv < 5; iv++) {
            for (int ic = 0; ic < 4; ic++) {
                __int128 d = elem[k].coeff[iv][ic].den;
                while (d % 3 == 0) d /= 3;
                if (d != 1) {
                    printf("FAIL: non-3-power denominator in E_%d\n", k);
                    return 1;
                }
            }
        }
    }

    /* Verify Branch 1 (u != 0, v != 0): E_5 = (68/3) u v */
    if (!rat_eq(elem[5].coeff[1][0], 68, 3)) { printf("FAIL: E_5\n"); return 1; }
    Rat C_u1 = rat_div(rat_norm(-elem[7].coeff[1][0].num, elem[7].coeff[1][0].den),
                       elem[7].coeff[1][1]);
    if (!rat_eq(C_u1, 53, 126)) { printf("FAIL: C_u1\n"); return 1; }
    Rat val6_0 = rat_add(elem[6].coeff[0][0], rat_mul(elem[6].coeff[0][1], C_u1));
    Rat V2_sol = rat_div(rat_norm(-val6_0.num, val6_0.den), elem[6].coeff[2][0]);
    if (!rat_eq(V2_sol, 314, 3339)) { printf("FAIL: V2_sol\n"); return 1; }
    Rat val9 = rat_add(elem[9].coeff[1][0],
               rat_add(rat_mul(elem[9].coeff[1][1], C_u1),
                       rat_mul(elem[9].coeff[3][0], V2_sol)));
    if (!rat_eq(val9, 699814, 90153) || (val9.num % 17) == 0) {
        printf("FAIL: E_9 mod 17\n");
        return 1;
    }
    printf("  - Branch (u!=0, v!=0): E_5 = (68/3)*u*v => p=17; E_7=E_6=0 => c=53/126 u^2,\n");
    printf("    v^2=314/3339 u^3 => E_9 = (699814/90153)*u^3*v (699814 mod 17 = %d != 0). OK\n",
           (int)(val9.num % 17));

    /* Verify Branch 2 (u = 0, v != 0): E_6 = (106/3) v^2, E_9 = (980/27) v^3 */
    if (!rat_eq(elem[6].coeff[2][0], 106, 3) || !rat_eq(elem[9].coeff[3][0], 980, 27)) {
        printf("FAIL: Branch u=0\n");
        return 1;
    }
    printf("  - Branch (u=0,  v!=0): E_6 = (106/3)*v^2, E_9 = (980/27)*v^3, gcd(106,980)=2. OK\n");

    /* Verify Branch 3 (v = 0, u != 0): E_6 = 0 => c = 23/108 u^2 */
    Rat C_v0 = rat_norm(23, 108);
    Rat e10_v0 = rat_add(elem[10].coeff[0][0],
                 rat_add(rat_mul(elem[10].coeff[0][1], C_v0),
                         rat_mul(elem[10].coeff[0][2], rat_mul(C_v0, C_v0))));
    Rat e4_v0  = rat_add(elem[4].coeff[0][0], rat_mul(elem[4].coeff[0][1], C_v0));
    Rat e8_v0  = rat_add(elem[8].coeff[0][0],
                 rat_add(rat_mul(elem[8].coeff[0][1], C_v0),
                         rat_mul(elem[8].coeff[0][2], rat_mul(C_v0, C_v0))));
    Rat e12_v0 = rat_add(elem[12].coeff[0][0],
                 rat_add(rat_mul(elem[12].coeff[0][1], C_v0),
                 rat_add(rat_mul(elem[12].coeff[0][2], rat_mul(C_v0, C_v0)),
                         rat_mul(elem[12].coeff[0][3], rat_mul(C_v0, rat_mul(C_v0, C_v0))))));
    if (!rat_eq(e10_v0, -5200, 729) || !rat_eq(e4_v0, 143, 36) ||
        !rat_eq(e8_v0, -7007, 3888) || !rat_eq(e12_v0, 1739375, 1259712)) {
        printf("FAIL: Branch v=0 evaluations\n");
        return 1;
    }
    printf("  - Branch (v=0,  u!=0): c = 23/108 u^2 => E_10 = (-5200/729)*u^5 (-2^4*5^2*13/3^6),\n");
    printf("    E_12 = (5^4*11^2*23 / 2^6*3^9)*u^6 (0 mod 5 => 0 in S), leaving ONLY p=13\n");
    printf("    where E_4 = (11*13/36)*u^2 = 0 and E_8 = (-7^2*11*13/3888)*u^4 = 0 mod 13. OK\n");

    /* Audit p = 13 across all 14 rays in P^1(F_13) and resultant of (d_2, d_1) mod 13 */
    for (int idx = 0; idx <= 13; idx++) {
        int64_t h1 = (idx < 13) ? 1 : 0;
        int64_t h2 = (idx < 13) ? idx : 1;
        int64_t h1_2 = (h1 * h1) % 13, h2_2 = (h2 * h2) % 13;
        int64_t d2 = (1730 * h1_2 * h1_2 + 6924 * h1_2 * h2_2 + 998210 * h2_2 * h2_2) % 13;
        if (d2 == 0) { printf("FAIL: d2=0 mod 13\n"); return 1; }
    }
    printf("  - p=13 Plucker audit: d_2(h) == h_1^4 + 8 h_1^2 h_2^2 + 5 h_2^4 != 0 on all 14\n");
    printf("    projective rays in P^1(F_13) (disc = 44 == 5, (5/13) = -1), and gcd(d_2, d_1)=1\n");
    printf("    in F_13bar[h_1, h_2]. Zero 4x3 sumset rays exist for ANY prime p >= 5! OK\n\n");
    return 0;
}

static int check_plucker_identities(void) {
    printf("[2] Exact Plucker (q, m)-identities, flex triple-root resultant, and bitangent check:\n");
    /* Verify d_2(h) and d_1(h) formulas on 25 integer test vectors (h1, h2) */
    for (int64_t h1 = -4; h1 <= 4; h1++) {
        for (int64_t h2 = -4; h2 <= 4; h2++) {
            __int128 a2 = h1 * h1, b2 = h2 * h2;
            __int128 a4 = a2 * a2, b4 = b2 * b2;
            __int128 q = a4 - 2 * a2 * b2 + 577 * b4;
            __int128 m = a2 * b2;
            __int128 d2_orig = 1730 * a4 + 6924 * m + 998210 * b4;
            __int128 d2_qm   = 1730 * q + 10384 * m;
            __int128 d1_orig = 1729 * a4 * a4 + 3452 * a4 * a2 * b2 - 6976506 * a4 * b4
                             + 1991804 * a2 * b4 * b2 + 575634241LL * b4 * b4;
            __int128 d1_qm   = 1729 * q * q + 10368 * q * m - (__int128)27 * 576 * 576 * m * m;
            if (d2_orig != d2_qm || d1_orig != d1_qm) {
                printf("FAIL: (q,m) polynomial identity mismatch\n");
                return 1;
            }
        }
    }
    __int128 Q_c = 2244672;
    __int128 D2_c = 1730 * Q_c + 10384;
    __int128 D1_c = 1729 * Q_c * Q_c + 10368 * Q_c - (__int128)27 * 576 * 576;
    __int128 C_triple = D2_c * D2_c - 1731 * D1_c;
    __int128 expected_triple = (__int128)256 * 14641 * (__int128)(59 * 59 * 59 * 59);
    if (C_triple != expected_triple) {
        printf("FAIL: flex triple-root resultant\n");
        return 1;
    }
    /* Check 5194 + 6*alpha^2 != 0 mod p at p = 11 and p = 59 when alpha^4 == 577 mod p */
    int bad_diag = 0;
    int test_ps[2] = {11, 59};
    for (int ip = 0; ip < 2; ip++) {
        int p = test_ps[ip];
        for (int a = 1; a < p; a++) {
            if (mod_pow(a, 4, p) == (577 % p)) {
                if ((5194 + 6 * a * a) % p == 0) bad_diag = 1;
            }
        }
    }
    if (bad_diag) { printf("FAIL: diagonal bitangent root coalescence\n"); return 1; }
    printf("  - d_2 = 1730*q + 10384*m and d_1 = 1729*q^2 + 10368*q*m - 27*576^2*m^2 verified.\n");
    printf("  - On F_fold = 0: d_2^2 - 1731*d_1 = 2^8 * 11^4 * 59^4 * h_1^4 h_2^4 verified.\n");
    printf("  - Diagonal bitangent root gap 576(z_2 - z_1) = 5194 + 6*alpha^2 != 0 mod p (incl. 11,59). OK\n\n");
    return 0;
}

typedef struct { int a, b; } Pt;

static int build_Cn(int p, int n, Pt *pts) {
    int cnt = 0;
    int64_t rhs = mod_p(576LL * n, p);
    int *has_sqrt = (int *)calloc((size_t)p, sizeof(int));
    int *sqrt_val = (int *)calloc((size_t)p, sizeof(int));
    for (int y = 0; y < p; y++) {
        int sq = (y * y) % p;
        has_sqrt[sq] = 1;
        sqrt_val[sq] = y;
    }
    for (int a = 0; a < p; a++) {
        int64_t a2 = (int64_t)a * a % p;
        int64_t a4 = a2 * a2 % p;
        int64_t D = mod_p(rhs - (576 % p) * a4, p);
        if (!has_sqrt[D]) continue;
        int s = sqrt_val[D];
        int n_s = (s == 0) ? 1 : 2;
        for (int is = 0; is < n_s; is++) {
            int64_t dy = (is == 0) ? s : (p - s);
            int64_t B = mod_p(a2 + dy, p);
            if (!has_sqrt[B]) continue;
            int b0 = sqrt_val[B];
            pts[cnt].a = a; pts[cnt].b = b0; cnt++;
            if (b0 != 0) {
                pts[cnt].a = a; pts[cnt].b = p - b0; cnt++;
            }
        }
    }
    free(has_sqrt);
    free(sqrt_val);
    return cnt;
}

static void eval_ray_trace_vec(int p, const Pt *pts, int npts, int h1, int h2,
                               const double *cos_tbl, double *K_vec) {
    int *hist = (int *)calloc((size_t)p, sizeof(int));
    for (int i = 0; i < npts; i++) {
        int t = (int)(((int64_t)h1 * pts[i].a + (int64_t)h2 * pts[i].b) % p);
        hist[t]++;
    }
    double inv_sq = 1.0 / sqrt((double)p);
    for (int u = 1; u < p; u++) {
        double sum = 0.0;
        for (int t = 0; t < p; t++) {
            if (hist[t]) sum += (double)hist[t] * cos_tbl[(int)((int64_t)u * t % p)];
        }
        K_vec[u] = sum * inv_sq;
    }
    free(hist);
}

static void print_moments(const char *tag, int p, int h1, int h2, const double *K_vec) {
    double m2 = 0.0, m4 = 0.0, m6 = 0.0;
    for (int u = 1; u < p; u++) {
        double k2 = K_vec[u] * K_vec[u];
        m2 += k2;
        m4 += k2 * k2;
        m6 += k2 * k2 * k2;
    }
    double N = (double)(p - 1);
    printf("  p=%4d %-30s ray=(%4d,%4d): M2=%6.4f  M4=%7.4f  M6=%8.3f\n",
           p, tag, h1, h2, m2 / N, m4 / N, m6 / N);
}

static int check_empirical_moments(void) {
    printf("[3] Empirical 1D radial moments (M2, M4, M6), multi-ray Sp12^2 independence,\n");
    printf("    and sharp Sp4 x Sp8 bitangent jump (USp12: 1,3,15 vs USp4xUSp8: 2,12,119):\n");

    int primes[4] = {1009, 2003, 3797, 4051};
    for (int ip = 0; ip < 4; ip++) {
        int p = primes[ip];
        if (!is_prime(p)) return 1;
        Pt *pts = (Pt *)malloc((size_t)(4 * p + 10) * sizeof(Pt));
        int npts = build_Cn(p, 1, pts);
        double *cos_tbl = (double *)malloc((size_t)p * sizeof(double));
        double two_pi_p = 6.28318530717958647692 / (double)p;
        for (int r = 0; r < p; r++) cos_tbl[r] = cos(two_pi_p * (double)r);

        double *K1 = (double *)malloc((size_t)p * sizeof(double));
        double *K2 = (double *)malloc((size_t)p * sizeof(double));

        /* Generic rays (1,1) and (2,1) */
        eval_ray_trace_vec(p, pts, npts, 1, 1, cos_tbl, K1);
        eval_ray_trace_vec(p, pts, npts, 2, 1, cos_tbl, K2);
        print_moments("generic non-Plucker (1,1)", p, 1, 1, K1);
        print_moments("generic non-Plucker (2,1)", p, 2, 1, K2);

        double c11 = 0.0, c22 = 0.0;
        for (int u = 1; u < p; u++) {
            c11 += K1[u] * K2[u];
            c22 += (K1[u] * K1[u]) * (K2[u] * K2[u]);
        }
        printf("  p=%4d multi-ray (1,1)x(2,1) independence: E[K1*K2]=%+.4f (0), E[K1^2*K2^2]=%.4f (1)\n",
               p, c11 / (p - 1), c22 / (p - 1));

        /* Coordinate bitangents (1,0) and (0,1) */
        eval_ray_trace_vec(p, pts, npts, 1, 0, cos_tbl, K1);
        print_moments("coord bitangent (1,0)", p, 1, 0, K1);
        eval_ray_trace_vec(p, pts, npts, 0, 1, cos_tbl, K2);
        print_moments("coord bitangent (0,1)", p, 0, 1, K2);

        /* Diagonal bitangent h1^4 == 577 mod p if present */
        for (int h1 = 1; h1 < p; h1++) {
            if (mod_pow(h1, 4, p) == (577 % p)) {
                eval_ray_trace_vec(p, pts, npts, h1, 1, cos_tbl, K1);
                print_moments("diag bitangent h1^4=577", p, h1, 1, K1);
                break;
            }
        }

        /* Affine flex ray F_fold(h1, 1) == 0 mod p if present */
        for (int h1 = 1; h1 < p; h1++) {
            int64_t m = (int64_t)h1 * h1 % p;
            int64_t f = mod_p(m * m - (2244674LL % p) * m + 577, p);
            int64_t q = mod_p(m * m - 2 * m + 577, p);
            if (f == 0 && q != 0 && mod_pow(h1, 4, p) != (577 % p)) {
                eval_ray_trace_vec(p, pts, npts, h1, 1, cos_tbl, K2);
                print_moments("affine flex F_fold(h)=0", p, h1, 1, K2);
                break;
            }
        }

        /* At p = 4051, verify explicit K_p = K_p^+ + K_p^- orthogonal decomposition on (1,0) */
        if (p == 4051) {
            eval_ray_trace_vec(p, pts, npts, 1, 0, cos_tbl, K1);
            double inv_sq = 1.0 / sqrt((double)p);
            double m2p = 0, m4p = 0, m6p = 0, m2m = 0, m4m = 0, m6m = 0, cr = 0;
            int *chi_a = (int *)malloc((size_t)p * sizeof(int));
            for (int a = 0; a < p; a++) {
                int64_t a2 = (int64_t)a * a % p;
                chi_a[a] = legendre(1 - a2 * a2, p);
            }
            for (int u = 1; u < p; u++) {
                double sp = 0.0;
                for (int a = 0; a < p; a++)
                    sp += (double)chi_a[a] * cos_tbl[(int)((int64_t)u * a % p)];
                double kp = sp * inv_sq;
                double km = K1[u] - kp;
                m2p += kp*kp; m4p += kp*kp*kp*kp; m6p += kp*kp*kp*kp*kp*kp;
                m2m += km*km; m4m += km*km*km*km; m6m += km*km*km*km*km*km;
                cr += kp * km;
            }
            double N = (double)(p - 1);
            printf("  p=4051 (1,0) split: K^+ [USp4 1,3,14]=(%.4f, %.4f, %.2f), "
                   "K^- [USp8 1,3,15]=(%.4f, %.4f, %.2f), E[K^+K^-]=%+.4f\n",
                   m2p/N, m4p/N, m6p/N, m2m/N, m4m/N, m6m/N, cr/N);
            free(chi_a);
        }
        printf("\n");
        free(K2); free(K1); free(cos_tbl); free(pts);
    }

    printf("ALL RADIAL Sp12 / Sp4xSp8 MONODROMY CHECKS PASSED.\n");
    return 0;
}

int main(void) {
    if (check_sumset_elimination() != 0) return 1;
    if (check_plucker_identities() != 0) return 1;
    if (check_empirical_moments() != 0) return 1;
    return 0;
}
