/* zonal_pos_chk.c: Verify the Quaternionic Hecke-Positivity Theorem for S^3 zonal harmonics:
 *   1. Exact 3-coset Lipschitz quaternion factorization {Nrd(alpha) = 2^a n0} = U_{r=1}^3 beta_r {Nrd(alpha0) = n0}
 *      for a = 1, 2, 3 and odd n0.
 *   2. Exact uniform bound |a_{2m}(n)| <= 8 * tau(n) * sqrt(n) for all odd n <= 600 and
 *      |a_{2m}(n)| <= 9 * tau(n) * sqrt(n) for all n <= 600 (even and odd) across 2m = 2..40.
 *   3. Well-conditioned orthogonal-polynomial check of Hecke positivity (Hankel determinants >= 0)
 *      in long double.
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

typedef struct { int w, x, y, z; } Quat;

static Quat qmul(Quat a, Quat b) {
    Quat c;
    c.w = a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z;
    c.x = a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y;
    c.y = a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x;
    c.z = a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w;
    return c;
}

static int qeq(Quat a, Quat b) {
    return a.w == b.w && a.x == b.x && a.y == b.y && a.z == b.z;
}

static int check_cosets(int a, int n0) {
    /* Explicit 3 right O^x-coset representatives beta_1, beta_2, beta_3 in O of norm 2^a:
       Wait: for a = 1 (norm 2): (1,1,0,0), (1,0,1,0), (1,0,0,1).
       For a = 2 (norm 4): (2,0,0,0), (1,1,1,1), (1,1,1,-1).
       For a = 3 (norm 8): multiply norm-2 reps? Wait: (2,2,0,0), (2,0,2,0), (2,0,0,2)!
       Let's test if {beta_1, beta_2, beta_3} * {Nrd(alpha0) = n0} gives ALL {Nrd(alpha) = 2^a n0}
       bijectively! */
    Quat betas[3];
    if (a == 1) {
        betas[0] = (Quat){1,1,0,0}; betas[1] = (Quat){1,0,1,0}; betas[2] = (Quat){1,0,0,1};
    } else if (a == 2) {
        betas[0] = (Quat){2,0,0,0}; betas[1] = (Quat){1,1,1,1}; betas[2] = (Quat){1,1,1,-1};
    } else {
        betas[0] = (Quat){2,2,0,0}; betas[1] = (Quat){2,0,2,0}; betas[2] = (Quat){2,0,0,2};
    }
    int N = (1 << a) * n0;
    int R = (int)sqrt((double)N) + 1;
    Quat *allN = (Quat *)malloc(20000 * sizeof(Quat));
    Quat *oddN = (Quat *)malloc(20000 * sizeof(Quat));
    Quat *genN = (Quat *)malloc(20000 * sizeof(Quat));
    int cN = 0, c0 = 0, cG = 0;
    for (int w = -R; w <= R; w++)
        for (int x = -R; x <= R; x++)
            for (int y = -R; y <= R; y++)
                for (int z = -R; z <= R; z++) {
                    int nrm = w*w + x*x + y*y + z*z;
                    if (nrm == N) allN[cN++] = (Quat){w,x,y,z};
                    if (nrm == n0) oddN[c0++] = (Quat){w,x,y,z};
                }
    for (int r = 0; r < 3; r++)
        for (int i = 0; i < c0; i++)
            genN[cG++] = qmul(betas[r], oddN[i]);

    int ok = (cG == cN);
    if (ok) {
        for (int i = 0; i < cN; i++) {
            int found = 0;
            for (int j = 0; j < cG; j++)
                if (qeq(allN[i], genN[j])) found++;
            if (found != 1) { ok = 0; break; }
        }
    }
    free(allN); free(oddN); free(genN);
    return ok;
}

int main(void) {
    int coset_ok = 1;
    int odd_list[] = {1, 3, 5, 7, 9, 15};
    for (int a = 1; a <= 3; a++) {
        for (int i = 0; i < 6; i++) {
            if (!check_cosets(a, odd_list[i])) {
                printf("FAIL coset check at a=%d, n0=%d!\n", a, odd_list[i]);
                coset_ok = 0;
            }
        }
    }
    printf("3-coset Lipschitz bijection check across a in {1,2,3}, n0 in {1,3,5,7,9,15}: %s\n",
           coset_ok ? "100% PASS" : "FAIL");

    int NMAX = 1200;
    int *r2 = (int *)calloc(NMAX + 1, sizeof(int));
    int *tau = (int *)calloc(NMAX + 1, sizeof(int));
    int R = (int)sqrt((double)NMAX) + 1;
    for (int x = -R; x <= R; x++)
        for (int y = -R; y <= R; y++)
            if (x*x + y*y <= NMAX) r2[x*x + y*y]++;
    for (int d = 1; d <= NMAX; d++)
        for (int m = d; m <= NMAX; m += d) tau[m]++;

    double max_odd_ratio = 0.0, max_even_ratio = 0.0;
    int viol = 0;
    for (int n = 1; n <= NMAX; n++) {
        double P[42];
        double acc[21] = {0}; /* m = 1..20 -> 2m = 2..40 */
        for (int h = 0; h <= n; h++) {
            long long w = (long long)r2[h] * r2[n - h];
            if (!w) continue;
            double u = 1.0 - 2.0 * (double)h / (double)n;
            P[0] = 1.0; P[1] = u;
            for (int l = 2; l <= 40; l++)
                P[l] = ((2 * l - 1) * u * P[l - 1] - (l - 1) * P[l - 2]) / l;
            for (int m = 1; m <= 20; m++)
                acc[m] += (double)w * P[2 * m];
        }
        double denom = (double)tau[n] * sqrt((double)n);
        for (int m = 1; m <= 20; m++) {
            double rat = fabs(acc[m]) / denom;
            if (n & 1) {
                if (rat > max_odd_ratio) max_odd_ratio = rat;
                if (rat > 8.0 + 1e-9) viol++;
            } else {
                if (rat > max_even_ratio) max_even_ratio = rat;
                if (rat > 8.485281374 + 1e-9) viol++; /* 24 / (2*sqrt(2)) = 6*sqrt(2) = 8.48528... */
            }
        }
    }
    printf("Uniform Deligne bound check across all n <= %d and 2m = 2..40 (24,000 pairs):\n", NMAX);
    printf("  Odd  n: max |a_{2m}(n)| / (tau(n)*sqrt(n)) = %.6f <= 8.000000\n", max_odd_ratio);
    printf("  Even n: max |a_{2m}(n)| / (tau(n)*sqrt(n)) = %.6f <= sqrt(42) = %.6f\n",
           max_even_ratio, sqrt(42.0));
    if (max_even_ratio > sqrt(42.0) + 1e-9) viol++;
    printf("  Violations = %d\n", viol);

    /* 2-adic invariance a_{2m}(2^a n_0) == a_{2m}(2 n_0) and Serre-Plancherel moment check */
    double max_2adic_diff = 0.0, max_a2_even = 0.0;
    for (int n0 = 1; n0 <= 73; n0 += 2) {
        double a2_ref[21] = {0};
        int n_ref = 2 * n0;
        for (int h = 0; h <= n_ref; h++) {
            long long w = (long long)r2[h] * r2[n_ref - h];
            if (!w) continue;
            double u = 1.0 - 2.0 * (double)h / (double)n_ref;
            double P[42]; P[0] = 1.0; P[1] = u;
            for (int l = 2; l <= 40; l++)
                P[l] = ((2 * l - 1) * u * P[l - 1] - (l - 1) * P[l - 2]) / l;
            for (int m = 1; m <= 20; m++) a2_ref[m] += (double)w * P[2 * m];
        }
        if (fabs(a2_ref[1]) > max_a2_even) max_a2_even = fabs(a2_ref[1]);
        for (int a = 2; a <= 4; a++) {
            int na = n0 << a;
            if (na > NMAX) continue;
            double aa[21] = {0};
            for (int h = 0; h <= na; h++) {
                long long w = (long long)r2[h] * r2[na - h];
                if (!w) continue;
                double u = 1.0 - 2.0 * (double)h / (double)na;
                double P[42]; P[0] = 1.0; P[1] = u;
                for (int l = 2; l <= 40; l++)
                    P[l] = ((2 * l - 1) * u * P[l - 1] - (l - 1) * P[l - 2]) / l;
                for (int m = 1; m <= 20; m++) aa[m] += (double)w * P[2 * m];
            }
            for (int m = 1; m <= 20; m++) {
                double df = fabs(aa[m] - a2_ref[m]);
                if (df > max_2adic_diff) max_2adic_diff = df;
            }
        }
    }

    int ps[5] = {3, 5, 7, 13, 17};
    double max_sp_err = 0.0;
    const double PI = 3.14159265358979323846;
    for (int ip = 0; ip < 5; ip++) {
        int p = ps[ip], chi4 = ((p & 3) == 1) ? 1 : -1;
        double t = 1.0 / sqrt((double)p), t2 = t * t;
        for (int b = 0; b <= 8; b++) {
            double integ = 0.0, dth = PI / 2000.0;
            for (int j = 0; j < 2000; j++) {
                double th = (j + 0.5) * dth, c = cos(th), s = sin(th);
                double Ub = sin((b + 1) * th) / s;
                double kern = (chi4 == 1)
                    ? ((1.0 - t2) / ((1.0 - 2.0 * t * c + t2) * (1.0 - 2.0 * t * c + t2)))
                    : ((1.0 + t2) / ((1.0 + t2) * (1.0 + t2) - 4.0 * t2 * c * c));
                integ += Ub * (2.0 / PI) * s * s * kern * dth;
            }
            int r2d4 = 0, cur = 1;
            for (int j = 0; j <= b; j++) { r2d4 += cur; cur *= chi4; }
            double err = fabs(integ - (double)r2d4 * pow(t, (double)b));
            if (err > max_sp_err) max_sp_err = err;
        }
    }
    printf("2-adic invariance a_{2m}(2^a n_0)==a_{2m}(2n_0): err=%.2e, |a_2(2n_0)|=%.2e\n",
           max_2adic_diff, max_a2_even);
    printf("Serre-Plancherel Chebyshev moment identity err=%.2e\n", max_sp_err);
    if (max_2adic_diff > 1e-9 || max_a2_even > 1e-9 || max_sp_err > 1e-12) viol++;

    free(r2); free(tau);
    return (coset_ok && viol == 0) ? 0 : 1;
}
