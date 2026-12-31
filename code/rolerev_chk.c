/* rolerev_chk.c: Verify closed-form sub-sqrt(n) Chen role-reversal parity ratio
 *   UB(theta, alpha) / LB(theta, alpha)
 *     = [2 * \int_0^{1-2*alpha} du / (sqrt(u)*(theta - u))]
 *       / [(1/sqrt(theta)) * \int_1^{theta/alpha} dt / sqrt(t*(t-1))]
 *     = 2 * artanh(sqrt((1 - 2*alpha)/theta))
 *       / log(sqrt(theta/alpha) + sqrt(theta/alpha - 1))
 *   >= 2*sqrt(2) = 2.828427124746... for all theta in (1/3, 1/2],
 *   alpha in ((1 - theta)/2, theta).
 * Also checks Wirsing/Karamata asymptotic sum_{k <= x, p|k => p=1(4)} h*(k).
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

static double num_int_lb(double theta, double alpha) {
    /* (1/sqrt(theta)) * \int_1^{theta/alpha} dt / sqrt(t*(t-1))
       Substitute t = 1 + w^2, w from 0 to sqrt(theta/alpha - 1):
       dt / sqrt(t*(t-1)) = 2 dw / sqrt(1 + w^2). */
    double W = sqrt(theta / alpha - 1.0);
    int N = 20000;
    double h = W / N, s = 0.0;
    for (int i = 0; i <= N; i++) {
        double w = i * h;
        double f = 2.0 / sqrt(1.0 + w * w);
        double wt = (i == 0 || i == N) ? 1.0 : ((i & 1) ? 4.0 : 2.0);
        s += wt * f;
    }
    return (s * h / 3.0) / sqrt(theta);
}

static double num_int_ub(double theta, double alpha) {
    /* 2 * \int_0^{1-2*alpha} du / (sqrt(u)*(theta - u))
       Substitute u = y^2, y from 0 to sqrt(1 - 2*alpha):
       du / (sqrt(u)*(theta - u)) = 2 dy / (theta - y^2). */
    double Y = sqrt(1.0 - 2.0 * alpha);
    int N = 20000;
    double h = Y / N, s = 0.0;
    for (int i = 0; i <= N; i++) {
        double y = i * h;
        double f = 2.0 / (theta - y * y);
        double wt = (i == 0 || i == N) ? 1.0 : ((i & 1) ? 4.0 : 2.0);
        s += wt * f;
    }
    return 2.0 * (s * h / 3.0);
}

static double closed_ratio(double theta, double alpha) {
    double r = sqrt((1.0 - 2.0 * alpha) / theta);
    double num = 2.0 * 0.5 * log((1.0 + r) / (1.0 - r)); /* 2 * artanh(r) */
    double s = theta / alpha;
    double den = log(sqrt(s) + sqrt(s - 1.0));
    return num / den;
}

int main(void) {
    double max_err = 0.0;
    double min_ratio = 1e100, min_th = 0.0, min_al = 0.0;
    int checked = 0;

    for (int it = 1; it <= 500; it++) {
        double theta = 1.0 / 3.0 + (0.5 - 1.0 / 3.0) * (it / 500.0);
        double al_lo = 0.5 * (1.0 - theta);
        double al_hi = theta;
        for (int ia = 1; ia < 500; ia++) {
            double alpha = al_lo + (al_hi - al_lo) * (ia / 500.0);
            double cr = closed_ratio(theta, alpha);
            if (cr < min_ratio) {
                min_ratio = cr;
                min_th = theta;
                min_al = alpha;
            }
            if ((it % 50 == 0) && (ia % 50 == 0)) {
                double lb = num_int_lb(theta, alpha);
                double ub = num_int_ub(theta, alpha);
                double nr = ub / lb;
                double err = fabs(cr - nr);
                if (err > max_err) max_err = err;
                checked++;
            }
        }
    }

    printf("Quadrature vs closed-form checked on %d points: max_err = %.3e\n",
           checked, max_err);
    printf("Grid infimum of UB/LB = %.10f at (theta=%.6f, alpha=%.6f)\n",
           min_ratio, min_th, min_al);
    printf("Theoretical infimum 2*sqrt(2) = %.10f\n", 2.0 * sqrt(2.0));
    printf("Sample values at theta = 0.50:\n");
    double als[5] = {1.0/3.0, 0.36, 0.40, 0.45, 0.4999};
    for (int i = 0; i < 5; i++) {
        printf("  alpha = %.4f -> UB/LB = %.6f\n", als[i], closed_ratio(0.5, als[i]));
    }

    /* Discrete Wirsing check for sum_{k <= K, p|k => p=1(4), p!=577} 1/phi_1(k) */
    int K = 2000000;
    char *comp = (char *)calloc(K + 1, 1);
    char *ok = (char *)malloc(K + 1);
    for (int i = 0; i <= K; i++) ok[i] = 1;
    ok[0] = 0;
    /* even numbers excluded */
    for (int j = 2; j <= K; j += 2) ok[j] = 0;
    double V1 = 1.0;
    for (int p = 3; p <= K; p += 2) {
        if (!comp[p]) {
            for (long long j = (long long)p * p; j <= K; j += 2 * p)
                comp[j] = 1;
            if ((p & 3) == 3 || p == 577) {
                for (int j = p; j <= K; j += p) ok[j] = 0;
            } else {
                V1 *= (1.0 - 1.0 / p);
            }
        }
    }
    /* Compute h*(k) = prod_{p^a || k} ((1/p^a - 1/p^{a+1}) / (1 - 1/p)) = 1/k !!
       Wait: when g(p^a) = p^{-a}, (p^{-a} - p^{-a-1}) / (1 - p^{-1}) = p^{-a} = 1/k! */
    double H1 = 0.0;
    for (int k = 1; k <= K; k += 2) {
        if (ok[k]) H1 += 1.0 / k;
    }
    double gamma_e = 0.5772156649015328606;
    double pred = (2.0 * exp(-0.5 * gamma_e) / sqrt(3.14159265358979323846)) * (1.0 / V1);
    printf("Wirsing check at K = %d: H1(K) = %.6f, pred = %.6f, ratio = %.6f\n",
           K, H1, pred, H1 / pred);

    free(comp);
    free(ok);
    return (max_err < 1e-9 && min_ratio > 2.0 * sqrt(2.0)) ? 0 : 1;
}
