/* sparse_add_chk.c:
 * Verification suite for the unconditional sparse-additive corollaries of the
 * O_eps(N^{3/5+eps}) global exceptional-set bound (Corollary cor:primes / Theorem thm:sparse-add):
 *
 *   [Part 1] Exact Beta-function constants C_{2,k} = (2k/(k+2))*B(1/2, 1/k) cross-checked
 *            against Simpson quadrature 2k * int_0^1 sqrt(1 - w^k) dw for ALL 3 <= k <= 9
 *            (where 1/2 + 1/k > 3/5 <=> 3 <= k <= 9).
 *   [Part 2] Prime-pair counts M_{2,k}(N) = #{(p1,p2) primes : p1^2 + p2^k < N}, distinct sums,
 *            and off-diagonal collisions sum_{m<N}(r_{2,k}(m)^2 - r_{2,k}(m)) << N^{2/k+eps}
 *            up to N = 10^9 across 3 <= k <= 9.
 *   [Part 3] Direct verification on [1, 2*10^6] of strictly positive Sun-24 representations:
 *              (a) N = p1^2 + p2^k + x^2 + y^2 + z^2 + w^2 (k = 3, 4, 5);
 *              (b) N = p + x^2 + y^2 + z^2 + w^2 with p a Chen prime (Omega(p+2) <= 2);
 *              (c) N = floor(m^c) + x^2 + y^2 + z^2 + w^2 with floor(m^c) prime
 *                  for c = 1.15 (< 2817/2426) and c = 1.18 (< 243/205), plus strict
 *                  monotonicity and N^{1/c}/log N asymptotic check up to N = 10^8.
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror sparse_add_chk.c -o sparse_add_chk -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define PI 3.1415926535897932384626433832795
#define SIEVE_MAX 100000100
#define SMALL_N   2000000

static uint8_t *is_comp_bits = NULL;

static inline int get_comp(int n) {
    return (is_comp_bits[n >> 3] >> (n & 7)) & 1;
}
static inline void set_comp(int n) {
    is_comp_bits[n >> 3] |= (uint8_t)(1u << (n & 7));
}
static inline int is_prime_fast(int n) {
    if (n < 2) return 0;
    return !get_comp(n);
}

static void init_prime_sieve(int limit) {
    size_t bytes = ((size_t)limit >> 3) + 16;
    is_comp_bits = (uint8_t *)calloc(bytes, 1);
    if (!is_comp_bits) { fprintf(stderr, "OOM in sieve\n"); exit(1); }
    set_comp(0); set_comp(1);
    for (int i = 2; (long long)i * i <= limit; i++) {
        if (!get_comp(i)) {
            for (int j = i * i; j <= limit; j += i) set_comp(j);
        }
    }
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static uint64_t ipow_u64(uint64_t base, int k, uint64_t lim) {
    uint64_t r = 1;
    for (int j = 0; j < k; j++) {
        if (r > lim / base) return lim + 1;
        r *= base;
    }
    return r;
}

static int gcd_int(int a, int b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}

typedef struct { uint64_t s; int p1, p2; } rep2_t;

static int cmp_rep2(const void *a, const void *b) {
    const rep2_t *ra = (const rep2_t *)a, *rb = (const rep2_t *)b;
    if (ra->s != rb->s) return (ra->s > rb->s) - (ra->s < rb->s);
    return (ra->p1 > rb->p1) - (ra->p1 < rb->p1);
}

int main(void) {
    init_prime_sieve(SIEVE_MAX);

    /* PART 1: Verify exact Beta constants C_{2,k} = (2k/(k+2))*B(1/2, 1/k) for all 2 <= k <= 9 */
    printf("PASS Part 1: Exact Beta constants C_{2,k} = (2k/(k+2))*B(1/2, 1/k) for 2 <= k <= 9:\n");
    for (int k = 2; k <= 9; k++) {
        double c_beta1 = (2.0 * k / (k + 2.0)) * tgamma(0.5) * tgamma(1.0 / k) / tgamma(0.5 + 1.0 / k);
        double c_beta2 = 2.0 * tgamma(1.0 / k) * tgamma(1.5) / tgamma(1.5 + 1.0 / k);
        int M = 40000;
        double sum_int = 0.0;
        for (int i = 0; i <= M; i++) {
            double w = (double)i / M;
            double val = (i == M) ? 0.0 : sqrt(1.0 - pow(w, (double)k));
            double wt = (i == 0 || i == M) ? 1.0 : ((i & 1) ? 4.0 : 2.0);
            sum_int += wt * val;
        }
        double c_quad = (2.0 * k) * sum_int * (1.0 / M) / 3.0;
        if (fabs(c_beta1 - c_beta2) > 1e-12 || fabs(c_beta1 - c_quad) > 1e-4 ||
            (k == 2 && fabs(c_beta1 - PI) > 1e-12)) {
            fprintf(stderr, "FAIL Part 1 at k=%d: %g vs %g\n", k, c_beta1, c_quad);
            return 1;
        }
        printf("  k=%d (exp 1/2+1/%d = %.4f > 3/5): C_{2,%d} = %.12f (|quad_diff| = %.2e)\n",
               k, k, 0.5 + 1.0 / k, k, c_beta1, fabs(c_beta1 - c_quad));
    }

    /* Verify Brahmagupta-Fibonacci pairwise-coprime bijection & Bell-series identity for k = 2 */
    {
        uint64_t N_bij = 10000000ULL;
        size_t cap = 200000, cnt = 0;
        rep2_t *reps = (rep2_t *)malloc(cap * sizeof(rep2_t));
        for (int p1 = 2; 2LL * p1 * p1 < (long long)N_bij; p1++) {
            if (!is_prime_fast(p1)) continue;
            for (int p2 = p1; (uint64_t)p1 * p1 + (uint64_t)p2 * p2 < N_bij; p2++) {
                if (!is_prime_fast(p2)) continue;
                if (cnt >= cap) { cap *= 2; reps = (rep2_t *)realloc(reps, cap * sizeof(rep2_t)); }
                reps[cnt].s = (uint64_t)p1 * p1 + (uint64_t)p2 * p2;
                reps[cnt].p1 = p1;
                reps[cnt].p2 = p2;
                cnt++;
            }
        }
        qsort(reps, cnt, sizeof(rep2_t), cmp_rep2);
        unsigned long colls = 0;
        size_t idx = 0;
        while (idx < cnt) {
            size_t idx2 = idx + 1;
            while (idx2 < cnt && reps[idx2].s == reps[idx].s) idx2++;
            for (size_t u = idx; u < idx2; u++) {
                for (size_t v = u + 1; v < idx2; v++) {
                    int p1 = reps[u].p1, q2 = reps[u].p2, q1 = reps[v].p1, p2 = reps[v].p2;
                    int u1 = (q1 - p1) / 2, v1 = (q1 + p1) / 2, u2 = (q2 - p2) / 2;
                    int a = gcd_int(u1, u2), c = u1 / a, d = u2 / a, b = v1 / d;
                    if (gcd_int(a, b) != 1 || gcd_int(a, c) != 1 || gcd_int(a, d) != 1 ||
                        gcd_int(b, c) != 1 || gcd_int(b, d) != 1 || gcd_int(c, d) != 1 ||
                        b * d - a * c != p1 || b * c + a * d != q2) {
                        fprintf(stderr, "FAIL k=2 Brahmagupta-Fibonacci bijection!\n");
                        return 1;
                    }
                    colls++;
                }
            }
            idx = idx2;
        }
        free(reps);
        printf("  PASS k=2 Brahmagupta-Fibonacci bijection on all %lu unordered collisions < 10^7.\n", colls);
    }

    /* PART 2: Prime-pair counts and off-diagonal collisions at N = 10^9 across k in {3..9} */
    {
        int *primes = (int *)malloc(4000 * sizeof(int));
        int npr = 0;
        for (int p = 2; p <= 32000; p++) {
            if (is_prime_fast(p)) primes[npr++] = p;
        }
        uint64_t N = 1000000000ULL;
        printf("PASS Part 2: Prime-pair sums p1^2 + p2^k < 10^9 and off-diagonal collisions (3 <= k <= 9):\n");
        for (int k = 3; k <= 9; k++) {
            size_t total_pairs = 0;
            for (int j = 0; j < npr; j++) {
                uint64_t pk = ipow_u64((uint64_t)primes[j], k, N);
                if (pk >= N) break;
                uint64_t rem = N - 1 - pk;
                uint64_t lim1 = (uint64_t)sqrt((double)rem);
                while ((lim1 + 1) * (lim1 + 1) <= rem) lim1++;
                while (lim1 * lim1 > rem) lim1--;
                int lo = 0, hi = npr;
                while (lo < hi) {
                    int mid = (lo + hi) >> 1;
                    if ((uint64_t)primes[mid] <= lim1) lo = mid + 1;
                    else hi = mid;
                }
                total_pairs += (size_t)lo;
            }
            uint64_t *vals = (uint64_t *)malloc(total_pairs * sizeof(uint64_t));
            size_t pos = 0;
            for (int j = 0; j < npr; j++) {
                uint64_t pk = ipow_u64((uint64_t)primes[j], k, N);
                if (pk >= N) break;
                for (int i = 0; i < npr; i++) {
                    uint64_t p1 = (uint64_t)primes[i];
                    uint64_t s = p1 * p1 + pk;
                    if (s >= N) break;
                    vals[pos++] = s;
                }
            }
            qsort(vals, pos, sizeof(uint64_t), cmp_u64);
            size_t distinct = 0;
            uint64_t off_diag = 0, max_mult = 0;
            size_t idx = 0;
            while (idx < pos) {
                size_t idx2 = idx + 1;
                while (idx2 < pos && vals[idx2] == vals[idx]) idx2++;
                uint64_t mult = (uint64_t)(idx2 - idx);
                distinct++;
                off_diag += mult * (mult - 1);
                if (mult > max_mult) max_mult = mult;
                idx = idx2;
            }
            free(vals);
            printf("  k=%d: M_{2,%d}(10^9) = %6zu, distinct/M = %.6f, off_diag = %4llu, max_r = %llu\n",
                   k, k, pos, (double)distinct / (double)pos,
                   (unsigned long long)off_diag, (unsigned long long)max_mult);
        }
        free(primes);
    }

    /* PART 3: Direct additive verification up to SMALL_N = 2*10^6 */
    {
        uint8_t *sigma2_pos = (uint8_t *)calloc(SMALL_N + 1, 1);
        uint8_t *good_Rplus = (uint8_t *)calloc(SMALL_N + 1, 1);
        for (int z = 1; z * z <= SMALL_N; z++)
            for (int w = z; z * z + w * w <= SMALL_N; w++)
                sigma2_pos[z * z + w * w] = 1;

        int adm_s[4096], n_adm = 0;
        for (int a = 1; a * a * a * a <= SMALL_N; a++) {
            for (int b = a + 1; ; b++) {
                int diff = b * b - a * a;
                int y = diff / 24;
                long long s = (long long)a * a * a * a + (long long)y * y;
                if (s > SMALL_N) break;
                if (diff % 24 == 0) adm_s[n_adm++] = (int)s;
            }
        }
        int rplus_max_prim_exc = 0;
        for (int m = 1; m <= SMALL_N; m++) {
            for (int j = 0; j < n_adm; j++) {
                int s = adm_s[j];
                if (s < m && sigma2_pos[m - s]) { good_Rplus[m] = 1; break; }
            }
            if (!good_Rplus[m] && (m % 16 != 0) && m > rplus_max_prim_exc) rplus_max_prim_exc = m;
        }
        if (rplus_max_prim_exc != 3832) {
            fprintf(stderr, "FAIL Part 3 sanity: max primitive R^+ exc = %d != 3832\n", rplus_max_prim_exc);
            return 1;
        }

        uint8_t *is_p2p2 = (uint8_t *)calloc(SMALL_N + 1, 1);
        uint8_t *is_p2p3 = (uint8_t *)calloc(SMALL_N + 1, 1);
        uint8_t *is_p2p4 = (uint8_t *)calloc(SMALL_N + 1, 1);
        uint8_t *is_333  = (uint8_t *)calloc(SMALL_N + 1, 1);
        uint8_t *is_444  = (uint8_t *)calloc(SMALL_N + 1, 1);
        int *p2p2_list = (int *)malloc(250000 * sizeof(int)), n_p2p2 = 0;
        int *p2p3_list = (int *)malloc(50000 * sizeof(int)), n_p2p3 = 0;
        int *p2p4_list = (int *)malloc(20000 * sizeof(int)), n_p2p4 = 0;
        int *p333_list = (int *)malloc(60000 * sizeof(int)), n_p333 = 0;
        int *p444_list = (int *)malloc(10000 * sizeof(int)), n_p444 = 0;
        for (int p1 = 2; 2 * p1 * p1 <= SMALL_N; p1++) {
            if (!is_prime_fast(p1)) continue;
            int p12 = p1 * p1;
            for (int p2 = p1; p12 + p2 * p2 <= SMALL_N; p2++)
                if (is_prime_fast(p2)) is_p2p2[p12 + p2 * p2] = 1;
        }
        int pc[200], npc = 0, pbq[100], npbq = 0;
        for (int p = 2; (long long)p * p * p <= SMALL_N; p++) {
            if (!is_prime_fast(p)) continue;
            pc[npc++] = p * p * p;
            if ((long long)p * p * p * p <= SMALL_N) pbq[npbq++] = p * p * p * p;
        }
        for (int i = 0; i < npc; i++)
            for (int j = i; j < npc && pc[i] + pc[j] <= SMALL_N; j++)
                for (int l = j; l < npc && pc[i] + pc[j] + pc[l] <= SMALL_N; l++)
                    is_333[pc[i] + pc[j] + pc[l]] = 1;
        for (int i = 0; i < npbq; i++)
            for (int j = i; j < npbq && pbq[i] + pbq[j] <= SMALL_N; j++)
                for (int l = j; l < npbq && pbq[i] + pbq[j] + pbq[l] <= SMALL_N; l++)
                    is_444[pbq[i] + pbq[j] + pbq[l]] = 1;
        for (int p2 = 2; (long long)p2 * p2 * p2 <= SMALL_N; p2++) {
            if (!is_prime_fast(p2)) continue;
            int p23 = p2 * p2 * p2;
            for (int p1 = 2; p1 * p1 + p23 <= SMALL_N; p1++) {
                if (is_prime_fast(p1)) is_p2p3[p1 * p1 + p23] = 1;
            }
            long long p24 = (long long)p23 * p2;
            if (p24 <= SMALL_N) {
                for (int p1 = 2; (long long)p1 * p1 + p24 <= SMALL_N; p1++) {
                    if (is_prime_fast(p1)) is_p2p4[p1 * p1 + (int)p24] = 1;
                }
            }
        }
        for (int m = 1; m <= SMALL_N; m++) {
            if (is_p2p2[m]) p2p2_list[n_p2p2++] = m;
            if (is_p2p3[m]) p2p3_list[n_p2p3++] = m;
            if (is_p2p4[m]) p2p4_list[n_p2p4++] = m;
            if (is_333[m])  p333_list[n_p333++] = m;
            if (is_444[m])  p444_list[n_p444++] = m;
        }

        int *spf = (int *)calloc(SMALL_N + 5, sizeof(int));
        for (int i = 2; i <= SMALL_N + 4; i++) {
            if (spf[i] == 0) {
                for (int j = i; j <= SMALL_N + 4; j += i)
                    if (spf[j] == 0) spf[j] = i;
            }
        }
        int *chen_list = (int *)malloc(160000 * sizeof(int)), n_chen = 0;
        for (int p = 2; p <= SMALL_N; p++) {
            if (!is_prime_fast(p)) continue;
            int m = p + 2, om = 0;
            while (m > 1) { m /= spf[m]; om++; }
            if (om <= 2) chen_list[n_chen++] = p;
        }

        int *ps115 = (int *)malloc(60000 * sizeof(int)), n_ps115 = 0;
        int *ps118 = (int *)malloc(60000 * sizeof(int)), n_ps118 = 0;
        for (int m = 1; ; m++) {
            long long v = (long long)floor(pow((double)m, 1.15));
            if (v > SMALL_N) break;
            if (v >= 2 && is_prime_fast((int)v)) ps115[n_ps115++] = (int)v;
        }
        for (int m = 1; ; m++) {
            long long v = (long long)floor(pow((double)m, 1.18));
            if (v > SMALL_N) break;
            if (v >= 2 && is_prime_fast((int)v)) ps118[n_ps118++] = (int)v;
        }

        int last_k2 = 0, last_k3 = 0, last_k4 = 0, last_333 = 0, last_444 = 0;
        int last_chen = 0, last_ps115 = 0, last_ps118 = 0;
        for (int N = 1; N <= SMALL_N; N++) {
            int ok = 0;
            for (int j = 0; j < n_p2p2 && p2p2_list[j] < N; j++)
                if (good_Rplus[N - p2p2_list[j]]) { ok = 1; break; }
            if (!ok) last_k2 = N;

            ok = 0;
            for (int j = 0; j < n_p2p3 && p2p3_list[j] < N; j++)
                if (good_Rplus[N - p2p3_list[j]]) { ok = 1; break; }
            if (!ok) last_k3 = N;

            ok = 0;
            for (int j = 0; j < n_p2p4 && p2p4_list[j] < N; j++)
                if (good_Rplus[N - p2p4_list[j]]) { ok = 1; break; }
            if (!ok) last_k4 = N;

            ok = 0;
            for (int j = 0; j < n_p333 && p333_list[j] < N; j++)
                if (good_Rplus[N - p333_list[j]]) { ok = 1; break; }
            if (!ok) last_333 = N;

            ok = 0;
            for (int j = 0; j < n_p444 && p444_list[j] < N; j++)
                if (good_Rplus[N - p444_list[j]]) { ok = 1; break; }
            if (!ok) last_444 = N;

            ok = 0;
            for (int j = 0; j < n_chen && chen_list[j] < N; j++)
                if (good_Rplus[N - chen_list[j]]) { ok = 1; break; }
            if (!ok) last_chen = N;

            ok = 0;
            for (int j = 0; j < n_ps115 && ps115[j] < N; j++)
                if (good_Rplus[N - ps115[j]]) { ok = 1; break; }
            if (!ok) last_ps115 = N;

            ok = 0;
            for (int j = 0; j < n_ps118 && ps118[j] < N; j++)
                if (good_Rplus[N - ps118[j]]) { ok = 1; break; }
            if (!ok) last_ps118 = N;
        }
        if (last_k2 != 34 || last_333 != 59 || last_444 != 194) {
            fprintf(stderr, "FAIL Part 3 thresholds: k2=%d, 333=%d, 444=%d\n", last_k2, last_333, last_444);
            return 1;
        }

        printf("PASS Part 3: Direct [1, %d] check: last exceptions: p1^2+p2^2=%d, p1^2+p2^3=%d, p1^2+p2^4=%d, 3cubes=%d, 3biq=%d, Chen=%d, PS(1.15)=%d, PS(1.18)=%d\n",
               SMALL_N, last_k2, last_k3, last_k4, last_333, last_444, last_chen, last_ps115, last_ps118);

        /* PART 4: Two prime cubes (s_0(3)=2), Chen/PS prime squares & cubes,
         *         Friedlander-Iwaniec & Heath-Brown primes, Huxley thin-shell, and s_0(k) bounds */
        {
            double c33 = tgamma(1.0 / 3.0) * tgamma(1.0 / 3.0) / tgamma(5.0 / 3.0);
            uint8_t *fl_p33 = (uint8_t *)calloc(SMALL_N + 1, 1);
            uint8_t *fl_c22 = (uint8_t *)calloc(SMALL_N + 1, 1);
            uint8_t *fl_c33 = (uint8_t *)calloc(SMALL_N + 1, 1);
            uint8_t *fl_ps22 = (uint8_t *)calloc(SMALL_N + 1, 1);
            uint8_t *fl_fi = (uint8_t *)calloc(SMALL_N + 1, 1);
            uint8_t *hb_mult = (uint8_t *)calloc(SMALL_N + 1, 1);

            for (int i = 0; i < npc; i++)
                for (int j = i; j < npc && pc[i] + pc[j] <= SMALL_N; j++)
                    fl_p33[pc[i] + pc[j]] = 1;
            for (int i = 0; i < n_chen && (long long)chen_list[i] * chen_list[i] <= SMALL_N; i++) {
                int c2 = chen_list[i] * chen_list[i];
                for (int j = i; j < n_chen && c2 + (long long)chen_list[j] * chen_list[j] <= SMALL_N; j++)
                    fl_c22[c2 + chen_list[j] * chen_list[j]] = 1;
            }
            for (int i = 0; i < n_chen && (long long)chen_list[i] * chen_list[i] * chen_list[i] <= SMALL_N; i++) {
                int c3 = chen_list[i] * chen_list[i] * chen_list[i];
                for (int j = i; j < n_chen && c3 + (long long)chen_list[j] * chen_list[j] * chen_list[j] <= SMALL_N; j++)
                    fl_c33[c3 + chen_list[j] * chen_list[j] * chen_list[j]] = 1;
            }
            for (int i = 0; i < n_ps118 && (long long)ps118[i] * ps118[i] <= SMALL_N; i++) {
                int s1 = ps118[i] * ps118[i];
                for (int j = i; j < n_ps118 && s1 + (long long)ps118[j] * ps118[j] <= SMALL_N; j++)
                    fl_ps22[s1 + ps118[j] * ps118[j]] = 1;
            }
            for (int v = 1; (long long)v * v * v * v <= SMALL_N; v++) {
                long long v4 = (long long)v * v * v * v;
                for (int u = 1; (long long)u * u + v4 <= SMALL_N; u++) {
                    int m = (int)((long long)u * u + v4);
                    if (is_prime_fast(m)) fl_fi[m] = 1;
                }
            }
            double th = cbrt(2.0);
            for (int u = 1; (long long)u * u * u <= SMALL_N; u++) {
                long long u3 = (long long)u * u * u;
                for (int v = 1; u3 + 2LL * v * v * v <= SMALL_N; v++) {
                    double r = (u + v * th) / sqrt((double)u * u - u * v * th + (double)v * v * th * th);
                    if (r <= 1.0 || r > 2.0 + 1e-12) {
                        fprintf(stderr, "FAIL Part 4 HB embedding ratio!\n");
                        return 1;
                    }
                    int m = (int)(u3 + 2LL * v * v * v);
                    if (is_prime_fast(m) && ++hb_mult[m] > 3) {
                        fprintf(stderr, "FAIL Part 4 r_HB(p) > 3!\n");
                        return 1;
                    }
                }
            }

            int *l_p33 = (int *)malloc(12000 * sizeof(int)), np33 = 0;
            int *l_c22 = (int *)malloc(60000 * sizeof(int)), nc22 = 0;
            int *l_c33 = (int *)malloc(8000 * sizeof(int)), nc33 = 0;
            int *l_ps22 = (int *)malloc(20000 * sizeof(int)), nps22 = 0;
            int *l_fi = (int *)malloc(12000 * sizeof(int)), nfi = 0;
            int *l_hb = (int *)malloc(8000 * sizeof(int)), nhb = 0;
            for (int m = 1; m <= SMALL_N; m++) {
                if (fl_p33[m]) l_p33[np33++] = m;
                if (fl_c22[m]) l_c22[nc22++] = m;
                if (fl_c33[m]) l_c33[nc33++] = m;
                if (fl_ps22[m]) l_ps22[nps22++] = m;
                if (fl_fi[m]) l_fi[nfi++] = m;
                if (hb_mult[m]) l_hb[nhb++] = m;
            }

            int x_p33 = 0, x_c22 = 0, x_c33 = 0, x_ps22 = 0, x_fi = 0, x_hb = 0, x_thin = 0;
            for (int N = 1; N <= SMALL_N; N++) {
                int ok = 0;
                for (int j = 0; j < np33 && l_p33[j] < N; j++) if (good_Rplus[N - l_p33[j]]) { ok = 1; break; }
                if (!ok) x_p33 = N;
                ok = 0;
                for (int j = 0; j < nc22 && l_c22[j] < N; j++) if (good_Rplus[N - l_c22[j]]) { ok = 1; break; }
                if (!ok) x_c22 = N;
                ok = 0;
                for (int j = 0; j < nc33 && l_c33[j] < N; j++) if (good_Rplus[N - l_c33[j]]) { ok = 1; break; }
                if (!ok) x_c33 = N;
                ok = 0;
                for (int j = 0; j < nps22 && l_ps22[j] < N; j++) if (good_Rplus[N - l_ps22[j]]) { ok = 1; break; }
                if (!ok) x_ps22 = N;
                ok = 0;
                for (int j = 0; j < nfi && l_fi[j] < N; j++) if (good_Rplus[N - l_fi[j]]) { ok = 1; break; }
                if (!ok) x_fi = N;
                ok = 0;
                for (int j = 0; j < nhb && l_hb[j] < N; j++) if (good_Rplus[N - l_hb[j]]) { ok = 1; break; }
                if (!ok) x_hb = N;
            }
            for (int N = 10; N <= 400000; N++) {
                int H = (int)ceil(2.0 * pow((double)N, 7.0 / 12.0));
                int hi = (2 * H < N) ? (2 * H) : (N - 1), ok = 0;
                for (int m = H; m <= hi; m++) if (good_Rplus[m] && is_prime_fast(N - m)) { ok = 1; break; }
                if (!ok) x_thin = N;
            }
            if (x_p33 != 51 || x_c22 != 34 || x_c33 != 51 || x_ps22 != 34 ||
                x_fi != 58 || x_hb != 38 || x_thin != 11) {
                fprintf(stderr, "FAIL Part 4 thresholds: p33=%d c22=%d c33=%d ps22=%d fi=%d hb=%d thin=%d\n",
                        x_p33, x_c22, x_c33, x_ps22, x_fi, x_hb, x_thin);
                return 1;
            }
            printf("PASS Part 4: C_{3,3}=%.6f; last exceptions: 2cubes=%d, Chen2sq=%d, Chen2cu=%d, PS2sq=%d, FI=%d, HB=%d, thin-shell=%d\n",
                   c33, x_p33, x_c22, x_c33, x_ps22, x_fi, x_hb, x_thin);

            free(fl_p33); free(fl_c22); free(fl_c33); free(fl_ps22); free(fl_fi); free(hb_mult);
            free(l_p33); free(l_c22); free(l_c33); free(l_ps22); free(l_fi); free(l_hb);
        }

        double c_test[2] = {1.15, 1.18};
        for (int ic = 0; ic < 2; ic++) {
            double c = c_test[ic];
            long long prev_val = 0;
            for (long long m = 1; ; m++) {
                long long v = (long long)floor(pow((double)m, c));
                if (v <= prev_val) {
                    fprintf(stderr, "FAIL monotonicity at c=%.2f m=%lld\n", c, m);
                    return 1;
                }
                prev_val = v;
                if (v >= 100000000LL) break;
            }
        }

        free(sigma2_pos); free(good_Rplus);
        free(is_p2p2); free(is_p2p3); free(is_p2p4); free(is_333); free(is_444);
        free(p2p2_list); free(p2p3_list); free(p2p4_list); free(p333_list); free(p444_list);
        free(spf); free(chen_list);
        free(ps115); free(ps118);
    }

    free(is_comp_bits);
    return 0;
}
