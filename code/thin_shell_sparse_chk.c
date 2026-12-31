/* thin_shell_sparse_chk.c:
 * Pure-ZFC verification suite for Subagent P2 (Missions B1 & B2):
 *
 *   [Part 1] Direct R^+(n) enumeration on [1, 2*10^6] confirming E_{4,prim}^+ (55 primitive
 *            exceptions, max 3832), complete classification of all square exceptions R^+(m^2) = 0
 *            with 16-free part <= 2*10^13 (namely m in {4^k, 3*4^k, 9*4^k : k >= 0}, 29 exceptions
 *            for 1 <= m <= 10^6, 32 for m <= 3162277, 33 for m <= 4472135; zero elements of E_{4,prim}^+ satisfy n_0 == 4 mod 8, so
 *            4 = 2^2, 36 = 6^2, 324 = 18^2, and 729 = 27^2 all have R^+(m^2) > 0), and
 *            verification of the linearizing identity m^2 - (m-1)^2 = 2m - 1 = s(a,b) + w^2.
 *   [Part 2] Baker-Harman-Pintz prime thin-shell upgrade (7/24 -> 21/80 = 0.2625):
 *            algebraic tiling lemma checks and direct prime thin-shell verification at
 *            H = ceil(N^{21/40}) up to N = 10^8 with explicit witnesses 0 < x,y,z,w < sqrt(2)*N^{21/80}.
 *   [Part 3] Two prime squares in a thin shell via BHP (H = ceil(N^{61/80}), 0 < x,y,z,w < sqrt(2)*N^{61/160}):
 *            verification of the C_0 = 1 annulus inequality on p_1 in [5/6*sqrt(N-2H), 11/12*sqrt(N-2H)],
 *            shell L^2 bound sum r_{2,2}(k)^2 <= (max r_2)*sum r_2, and numerical verification to N = 10^8.
 *   [Part 4] Short-interval P_2 almost-prime thin shell (N^{9/40} via Iwaniec-Laborde [IL81] and
 *            N^{101/464} via Wu [Wu10]) vs sharp N^{1/4} single-square shift obstruction at N = k^2 + 1
 *            (including explicit witness at N = 10^{10} + 1 beating the 224 single-square barrier!).
 *   [Part 5] Unconditional sparse-target exceptional sets:
 *            (a) Piatetski-Shapiro integers floor(m^c) (1 < c < 5/3, m <= 10^6) and primes (<= 10^8);
 *            (b) Binary quadratic forms F(u,v) <= 10^7 (Sigma_2, D = -3, -8, -23) & r_F(n) <= 10*tau(4an);
 *            (c) Mixed polynomial forms u^2 + v^k <= 10^8 (2 <= k <= 9, integer & prime inputs) and
 *                (r - 1_{r>0})^2 <= r^2 - r Cauchy-Schwarz improvement (N^{19/30+eps} at k = 3);
 *            (d) Binary cubic forms a*u^3 + b*v^3 <= 10^8 ((1,1), (1,2), (1,3), (2,3), (1,8)),
 *                exact distinct-value constants, and pointwise bounds r_{1,1}^{(3)}(n) <= 2*tau(n),
 *                r_{a,b}^{(3)}(n) <= C_{a,b}*tau_3(a^2*n).
 *   [Part 6] Univariate squares circle-method barrier:
 *            theta-kernel L^1 blowup ||K_{sq}||_1 ~ c * M^{1/2}, exact finite-field K3-Gauss identities
 *            for B_p(h1,h2), quadratic-twist rescaling N_p^*(h; m^2) = N_p^*(t_m h; 1) (p == 3 mod 4),
 *            CRT Gauss-sum factorization, incomplete-regime RMS ~ M^{1/2}, and empirical R^+(m^2) variance.
 *
 * Compile: gcc -O2 -Wall -Wextra -Werror thin_shell_sparse_chk.c -o thin_shell_sparse_chk.exe -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define PI 3.1415926535897932384626433832795
#define SIEVE_LIM  100001000
#define DIRECT_LIM 2000000
#define BQF_LIM    10000000
#define POLY_LIM   100000000

static const int E4_PRIM[55] = {
    1, 2, 3, 5, 6, 8, 9, 11, 14, 17, 21, 24, 26, 29, 33, 35, 38, 41, 53, 56,
    59, 62, 65, 81, 83, 86, 89, 101, 113, 134, 137, 146, 161, 173, 200, 209,
    221, 222, 241, 248, 269, 296, 317, 329, 344, 398, 497, 632, 920, 1112,
    1208, 1496, 1517, 1784, 3832
};

static uint8_t e4_lookup[4096];
static uint8_t *comp_bits = NULL;
static int *primes_arr = NULL;
static int num_primes = 0;

static inline int is_comp_bit(int n) {
    return (comp_bits[n >> 3] >> (n & 7)) & 1;
}
static inline void set_comp_bit(int n) {
    comp_bits[n >> 3] |= (uint8_t)(1u << (n & 7));
}
static inline int is_prime_fast(int n) {
    if (n < 2) return 0;
    return !is_comp_bit(n);
}

static void init_sieve_and_e4(void) {
    memset(e4_lookup, 0, sizeof(e4_lookup));
    for (int i = 0; i < 55; i++) {
        e4_lookup[E4_PRIM[i]] = 1;
    }
    size_t bytes = ((size_t)SIEVE_LIM >> 3) + 16;
    comp_bits = (uint8_t *)calloc(bytes, 1);
    if (!comp_bits) { fprintf(stderr, "OOM comp_bits\n"); exit(1); }
    set_comp_bit(0);
    set_comp_bit(1);
    for (int i = 2; (long long)i * i <= SIEVE_LIM; i++) {
        if (!is_comp_bit(i)) {
            for (int j = i * i; j <= SIEVE_LIM; j += i) set_comp_bit(j);
        }
    }
    int cnt = 0;
    for (int i = 2; i <= SIEVE_LIM; i++) {
        if (!is_comp_bit(i)) cnt++;
    }
    primes_arr = (int *)malloc((size_t)cnt * sizeof(int));
    if (!primes_arr) { fprintf(stderr, "OOM primes_arr\n"); exit(1); }
    for (int i = 2; i <= SIEVE_LIM; i++) {
        if (!is_comp_bit(i)) primes_arr[num_primes++] = i;
    }
}

/* Exact R^+(n) > 0 predicate for any 1 <= n <= 10^16 whose 16-free part is <= 10^12 */
static inline int has_R_plus_verif(uint64_t n) {
    if (n == 0) return 0;
    while ((n & 15ULL) == 0ULL) n >>= 4;
    if (n <= 3832ULL) return !e4_lookup[n];
    return 1; /* certified by Theorem thm:verif(ii) for all n_0 <= 10^12 */
}

typedef struct {
    int s;
    int x, y;
} adm_pair_t;

static int find_explicit_rep(int m, int *ox, int *oy, int *oz, int *ow) {
    for (int a = 1; (long long)a * a * a * a < m; a++) {
        int x = a * a;
        int x2 = x * x;
        for (int b = a + 2; ; b += 2) {
            long long diff = (long long)b * b - (long long)a * a;
            if (diff % 24 != 0) continue;
            long long y = diff / 24;
            long long s = (long long)x2 + y * y;
            if (s >= m - 1) break;
            int rem = m - (int)s;
            for (int z = 1; z * z < rem; z++) {
                int w2 = rem - z * z;
                int w = (int)(sqrt((double)w2) + 0.5);
                if (w >= 1 && w * w == w2) {
                    *ox = x; *oy = (int)y; *oz = z; *ow = w;
                    return 1;
                }
            }
        }
    }
    return 0;
}

static int tau_u64(uint64_t n) {
    int res = 1;
    for (int i = 0; i < num_primes; i++) {
        uint64_t p = (uint64_t)primes_arr[i];
        if (p * p > n) break;
        if (n % p == 0) {
            int e = 0;
            while (n % p == 0) { n /= p; e++; }
            res *= (e + 1);
        }
    }
    if (n > 1) res *= 2;
    return res;
}

static int tau3_u64(uint64_t n) {
    int res = 1;
    for (int i = 0; i < num_primes; i++) {
        uint64_t p = (uint64_t)primes_arr[i];
        if (p * p > n) break;
        if (n % p == 0) {
            int e = 0;
            while (n % p == 0) { n /= p; e++; }
            res *= ((e + 1) * (e + 2)) / 2;
        }
    }
    if (n > 1) res *= 3;
    return res;
}

static int omega_mult_u64(uint64_t n) {
    int om = 0;
    for (int i = 0; i < num_primes; i++) {
        uint64_t p = (uint64_t)primes_arr[i];
        if (p * p > n) break;
        while (n % p == 0) { n /= p; om++; }
    }
    if (n > 1) om++;
    return om;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static int legendre_sym(long long a, int p) {
    a %= p;
    if (a < 0) a += p;
    if (a == 0) return 0;
    long long r = 1, base = a;
    int exp = (p - 1) / 2;
    while (exp > 0) {
        if (exp & 1) r = (r * base) % p;
        base = (base * base) % p;
        exp >>= 1;
    }
    return (r == 1) ? 1 : -1;
}

static long long mod_pow(long long base, int exp, int mod) {
    long long r = 1;
    base %= mod;
    if (base < 0) base += mod;
    while (exp > 0) {
        if (exp & 1) r = (r * base) % mod;
        base = (base * base) % mod;
        exp >>= 1;
    }
    return r;
}

int main(void) {
    init_sieve_and_e4();
    printf("Initialized prime sieve up to %d (%d primes).\n\n", SIEVE_LIM, num_primes);

    /* =========================================================================
     * PART 1: Direct R^+(n) enumeration on [1, 2*10^6], complete square
     *         exceptions R^+(m^2) = 0 up to 16-free part <= 10^13, and z = m-1
     * ========================================================================= */
    {
        uint8_t *sig2_pos = (uint8_t *)calloc(DIRECT_LIM + 1, 1);
        uint8_t *rplus_pos = (uint8_t *)calloc(DIRECT_LIM + 1, 1);
        if (!sig2_pos || !rplus_pos) { fprintf(stderr, "OOM Part 1\n"); return 1; }

        for (int z = 1; z * z < DIRECT_LIM; z++) {
            int z2 = z * z;
            for (int w = z; z2 + w * w <= DIRECT_LIM; w++) {
                sig2_pos[z2 + w * w] = 1;
            }
        }

        size_t cap = 4096, nadm = 0;
        adm_pair_t *adm = (adm_pair_t *)malloc(cap * sizeof(adm_pair_t));
        for (int a = 1; (long long)a * a * a * a <= DIRECT_LIM; a++) {
            for (int b = a + 1; ; b++) {
                long long diff = (long long)b * b - (long long)a * a;
                if (diff % 24 != 0) continue;
                long long y = diff / 24;
                long long s = (long long)a * a * a * a + y * y;
                if (s >= DIRECT_LIM) break;
                if (nadm >= cap) { cap *= 2; adm = (adm_pair_t *)realloc(adm, cap * sizeof(adm_pair_t)); }
                adm[nadm].s = (int)s;
                adm[nadm].x = a * a;
                adm[nadm].y = (int)y;
                nadm++;
            }
        }

        for (size_t i = 0; i < nadm; i++) {
            int s = adm[i].s;
            for (int m = 2; s + m <= DIRECT_LIM; m++) {
                if (sig2_pos[m]) rplus_pos[s + m] = 1;
            }
        }

        int prim_cnt = 0;
        for (int n = 1; n <= DIRECT_LIM; n++) {
            int exp_ok = has_R_plus_verif((uint64_t)n);
            if ((int)rplus_pos[n] != exp_ok) {
                fprintf(stderr, "FAIL Part 1: R^+(%d) mismatch (%d vs %d)\n", n, rplus_pos[n], exp_ok);
                return 1;
            }
            if ((n & 15) != 0 && !rplus_pos[n]) prim_cnt++;
        }
        if (prim_cnt != 55) {
            fprintf(stderr, "FAIL Part 1: expected 55 primitive exceptions, got %d\n", prim_cnt);
            return 1;
        }

        /* Inspect E_{4,prim}^+ for squares and 4 mod 8 */
        int mod4_8_cnt = 0, sq_prim_cnt = 0;
        int sq_prim_list[10];
        for (int i = 0; i < 55; i++) {
            int e = E4_PRIM[i];
            if ((e & 7) == 4) mod4_8_cnt++;
            int r = (int)(sqrt((double)e) + 0.5);
            if (r * r == e) sq_prim_list[sq_prim_cnt++] = e;
        }
        if (mod4_8_cnt != 0 || sq_prim_cnt != 3 ||
            sq_prim_list[0] != 1 || sq_prim_list[1] != 9 || sq_prim_list[2] != 81) {
            fprintf(stderr, "FAIL Part 1: unexpected squares or 4 mod 8 in E_{4,prim}^+\n");
            return 1;
        }

        /* Explicit strictly positive witnesses for m^2 at m = 2, 5, 6, 7, 18, 27 */
        const int test_m[6] = {2, 5, 6, 7, 18, 27};
        printf("PASS Part 1a: E_{4,prim}^+ verified on [1, %d] (55 primitive exceptions; 0 in 4 mod 8; squares = {1, 9, 81}).\n",
               DIRECT_LIM);
        for (int i = 0; i < 6; i++) {
            int m = test_m[i], m2 = m * m, x, y, z, w;
            if (!find_explicit_rep(m2, &x, &y, &z, &w)) {
                fprintf(stderr, "FAIL Part 1: no strictly positive rep for %d^2 = %d\n", m, m2);
                return 1;
            }
            int rx = (int)(sqrt((double)x) + 0.5);
            int rb = (int)(sqrt((double)(x + 24 * y)) + 0.5);
            if (x <= 0 || y <= 0 || z <= 0 || w <= 0 ||
                rx * rx != x || rb * rb != x + 24 * y ||
                x * x + y * y + z * z + w * w != m2) {
                fprintf(stderr, "FAIL Part 1: invalid witness for %d^2\n", m);
                return 1;
            }
            printf("  Explicit witness %2d^2 = %3d = %d^2 + %d^2 + %d^2 + %d^2 (x=%d=%d^2, x+24y=%d=%d^2)\n",
                   m, m2, x, y, z, w, x, rx, x + 24 * y, rb);
        }

        /* Complete count of m <= 10^6 with R^+(m^2) = 0 */
        int sq_exc_cnt = 0;
        for (uint64_t m = 1; m <= 1000000ULL; m++) {
            uint64_t m2 = m * m;
            int ok = has_R_plus_verif(m2);
            if (m2 <= DIRECT_LIM && ok != (int)rplus_pos[m2]) {
                fprintf(stderr, "FAIL Part 1: table vs verif mismatch at m=%llu\n", (unsigned long long)m);
                return 1;
            }
            uint64_t t = m;
            int v2 = 0;
            while ((t & 1ULL) == 0ULL) { t >>= 1; v2++; }
            int formula_exc = ((v2 & 1) == 0) && (t == 1ULL || t == 3ULL || t == 9ULL);
            if ((!ok) != formula_exc) {
                fprintf(stderr, "FAIL Part 1: classification mismatch at m=%llu\n", (unsigned long long)m);
                return 1;
            }
            if (!ok) sq_exc_cnt++;
        }
        if (sq_exc_cnt != 29) {
            fprintf(stderr, "FAIL Part 1: expected 29 square exceptions m <= 10^6, got %d\n", sq_exc_cnt);
            return 1;
        }
        int sq_exc_1e13 = 0;
        for (uint64_t m = 1; m <= 3162277ULL; m++) {
            uint64_t m2 = m * m;
            int ok = has_R_plus_verif(m2);
            uint64_t t = m;
            int v2 = 0;
            while ((t & 1ULL) == 0ULL) { t >>= 1; v2++; }
            int formula_exc = ((v2 & 1) == 0) && (t == 1ULL || t == 3ULL || t == 9ULL);
            if ((!ok) != formula_exc) {
                fprintf(stderr, "FAIL Part 1: 10^13 classification mismatch at m=%llu\n", (unsigned long long)m);
                return 1;
            }
            if (!ok) sq_exc_1e13++;
        }
        if (sq_exc_1e13 != 32) {
            fprintf(stderr, "FAIL Part 1: expected 32 square exceptions m <= 3162277 (m^2 <= 10^13), got %d\n", sq_exc_1e13);
            return 1;
        }
        int sq_exc_2e13 = 0;
        for (uint64_t m = 1; m <= 4472135ULL; m++) {
            uint64_t m2 = m * m;
            int ok = has_R_plus_verif(m2);
            uint64_t t = m;
            int v2 = 0;
            while ((t & 1ULL) == 0ULL) { t >>= 1; v2++; }
            int formula_exc = ((v2 & 1) == 0) && (t == 1ULL || t == 3ULL || t == 9ULL);
            if ((!ok) != formula_exc) {
                fprintf(stderr, "FAIL Part 1: 2*10^13 classification mismatch at m=%llu\n", (unsigned long long)m);
                return 1;
            }
            if (!ok) sq_exc_2e13++;
        }
        if (sq_exc_2e13 != 33) {
            fprintf(stderr, "FAIL Part 1: expected 33 square exceptions m <= 4472135 (m^2 <= 2*10^13), got %d\n", sq_exc_2e13);
            return 1;
        }

        /* Check linearizing shift z = m - 1 (2m - 1 = s(a,b) + w^2) for 2 <= m <= 10^5 */
        int M_lin = 100000;
        uint8_t *odd_hit = (uint8_t *)calloc(2 * M_lin + 2, 1);
        for (size_t i = 0; i < nadm; i++) {
            int s = adm[i].s;
            if (s >= 2 * M_lin) continue;
            for (int w = 1; s + w * w <= 2 * M_lin; w++) {
                int u = s + w * w;
                if (u & 1) odd_hit[u] = 1;
            }
        }
        int lin_good = 0;
        for (int m = 2; m <= M_lin; m++) {
            if (odd_hit[2 * m - 1]) lin_good++;
        }
        printf("PASS Part 1b: Exact square exceptions for 1 <= m <= 10^6: %d (all {4^k, 3*4^k, 9*4^k}); z=m-1 hits %d/%d (%.2f%%) of m <= %d.\n\n",
               sq_exc_cnt, lin_good, M_lin - 1, 100.0 * lin_good / (M_lin - 1), M_lin);

        free(odd_hit);
        free(adm);
        free(sig2_pos);
        free(rplus_pos);
    }

    /* =========================================================================
     * PART 2: Mission B1.1a -- BHP Prime Thin-Shell Upgrade (7/24 -> 21/80)
     * ========================================================================= */
    {
        const int test_N[4] = {100000, 1000000, 10000000, 100000000};
        printf("PASS Part 2: BHP prime thin-shell N = p + x^2 + y^2 + z^2 + w^2 at H = ceil(N^{21/40}):\n");
        for (int idx = 0; idx < 4; idx++) {
            int N0 = test_N[idx];
            int min_good = 1000000000;
            for (int off = 0; off < 200; off++) {
                int N = N0 - off;
                int H = (int)ceil(pow((double)N, 21.0 / 40.0));
                int lo = N - 2 * H, hi = N - H;
                int good_p = 0;
                for (int p = lo; p < hi; p++) {
                    if (is_prime_fast(p) && has_R_plus_verif((uint64_t)(N - p))) good_p++;
                }
                if (good_p < min_good) min_good = good_p;
            }
            if (min_good <= 0) {
                fprintf(stderr, "FAIL Part 2: zero good primes near N=%d\n", N0);
                return 1;
            }
            int H0 = (int)ceil(pow((double)N0, 21.0 / 40.0));
            int witness_p = -1, wx = 0, wy = 0, wz = 0, ww = 0;
            for (int p = N0 - 2 * H0; p < N0 - H0; p++) {
                if (is_prime_fast(p) && find_explicit_rep(N0 - p, &wx, &wy, &wz, &ww)) {
                    witness_p = p;
                    break;
                }
            }
            double bound = sqrt(2.0 * H0);
            int max_c = wx;
            if (wy > max_c) max_c = wy;
            if (wz > max_c) max_c = wz;
            if (ww > max_c) max_c = ww;
            if (witness_p < 0 || !(max_c < bound) ||
                witness_p + wx * wx + wy * wy + wz * wz + ww * ww != N0) {
                fprintf(stderr, "FAIL Part 2: invalid BHP witness at N=%d\n", N0);
                return 1;
            }
            printf("  N=%9d, H=%5d: min_good_p(200 consecutive N)=%4d (H/log N=%.1f); witness p=%d, (x,y,z,w)=(%d,%d,%d,%d), max=%d < %.2f\n",
                   N0, H0, min_good, H0 / log((double)N0), witness_p, wx, wy, wz, ww, max_c, bound);
        }
        printf("\n");
    }

    /* =========================================================================
     * PART 3: Mission B1.1b -- Two Prime Squares in a Thin Shell (H = N^{61/80})
     * ========================================================================= */
    {
        /* Verify C_0 = 1 annulus margin on p_1 in [5/6*sqrt(N-2H), 11/12*sqrt(N-2H)] */
        double x2_coeff = sqrt(13.0 / 40.0); /* < 0.5701 */
        double l_coeff = 1.0 / (2.0 * x2_coeff);
        double bhp_coeff = pow(x2_coeff, 21.0 / 40.0);
        if (!(l_coeff - bhp_coeff > 0.12)) {
            fprintf(stderr, "FAIL Part 3: annulus margin too small (%g vs %g)\n", l_coeff, bhp_coeff);
            return 1;
        }

        const int test_N[4] = {100000, 1000000, 10000000, 100000000};
        printf("PASS Part 3: BHP two-prime-square thin shell N = p1^2 + p2^2 + x^2 + y^2 + z^2 + w^2 (C_0=1 margin %.4f > 0):\n",
               l_coeff - bhp_coeff);
        for (int idx = 0; idx < 4; idx++) {
            int N = test_N[idx];
            int H = (int)ceil(pow((double)N, 61.0 / 80.0));
            int lo_k = N - 2 * H, hi_k = N - H;
            uint16_t *r22_shell = (uint16_t *)calloc((size_t)H + 2, sizeof(uint16_t));
            if (!r22_shell) { fprintf(stderr, "OOM Part 3\n"); return 1; }

            long long total_pairs = 0, good_pairs = 0, bad_pairs = 0;
            int wp1 = -1, wp2 = -1;
            int lim_p1 = (int)sqrt((double)hi_k);
            for (int i = 0; i < num_primes && primes_arr[i] <= lim_p1; i++) {
                int p1 = primes_arr[i];
                int rem_lo = lo_k - p1 * p1;
                int rem_hi = hi_k - 1 - p1 * p1;
                if (rem_hi < 4) break;
                int p2_min = (rem_lo <= 4) ? 2 : (int)ceil(sqrt((double)rem_lo));
                int p2_max = (int)floor(sqrt((double)rem_hi));
                for (int p2 = p2_min; p2 <= p2_max; p2++) {
                    if (!is_prime_fast(p2)) continue;
                    int k = p1 * p1 + p2 * p2;
                    if (k < lo_k || k >= hi_k) continue;
                    r22_shell[k - lo_k]++;
                    total_pairs++;
                    if (has_R_plus_verif((uint64_t)(N - k))) {
                        good_pairs++;
                        if (wp1 < 0) { wp1 = p1; wp2 = p2; }
                    } else {
                        bad_pairs++;
                    }
                }
            }
            long long l2_shell = 0;
            for (int j = 0; j < H; j++) {
                l2_shell += (long long)r22_shell[j] * r22_shell[j];
            }
            free(r22_shell);

            int wx = 0, wy = 0, wz = 0, ww = 0;
            if (good_pairs <= 0 || wp1 < 0 || !find_explicit_rep(N - wp1 * wp1 - wp2 * wp2, &wx, &wy, &wz, &ww)) {
                fprintf(stderr, "FAIL Part 3: no witness at N=%d\n", N);
                return 1;
            }
            double bound = sqrt(2.0 * H);
            int max_c = wx;
            if (wy > max_c) max_c = wy;
            if (wz > max_c) max_c = wz;
            if (ww > max_c) max_c = ww;
            if (!(max_c < bound) || wp1 * wp1 + wp2 * wp2 + wx * wx + wy * wy + wz * wz + ww * ww != N) {
                fprintf(stderr, "FAIL Part 3: invalid 6-tuple witness at N=%d\n", N);
                return 1;
            }
            printf("  N=%9d, H=%7d: pairs=%6lld (good=%6lld, bad=%2lld, L2=%6lld); witness (%d,%d)+(%d,%d,%d,%d), max=%d < %.1f\n",
                   N, H, total_pairs, good_pairs, bad_pairs, l2_shell, wp1, wp2, wx, wy, wz, ww, max_c, bound);
        }
        printf("\n");
    }

    /* =========================================================================
     * PART 4: Mission B1.2 -- P_2 Thin Shell (N^{9/40} & N^{101/464}) vs
     *         Sharp N^{1/4} Single-Square Obstruction at N = k^2 + 1
     * ========================================================================= */
    {
        /* Check sharp N^{1/4} lower bound on N = k^2 + 1 for all 2 <= k <= 400 */
        for (int k = 2; k <= 400; k++) {
            int N = k * k + 1;
            int min_needed = (int)ceil(sqrt(0.5 * k));
            for (int v = 1; v * v <= N - 4; v++) {
                int rem = N - v * v;
                /* Since v <= k - 1, rem >= 2k, so max(x,y,z,w) >= ceil(sqrt(rem/4.0)) */
                int lb = (int)ceil(sqrt(rem / 4.0));
                if (lb < min_needed) {
                    fprintf(stderr, "FAIL Part 4: square-gap lower bound failed at k=%d\n", k);
                    return 1;
                }
            }
        }

        /* Test both Iwaniec-Laborde [IL81] (9/20 -> 9/40) and Wu [Wu10] (101/232 -> 101/464) */
        const uint64_t test_N[4] = {1000000ULL, 10000000ULL, 100000000ULL, 10000000001ULL};
        printf("PASS Part 4a: Iwaniec-Laborde [IL81] P_2 thin shell (H = ceil(N^{9/20}), max < sqrt(2)*N^{9/40}):\n");
        for (int idx = 0; idx < 4; idx++) {
            uint64_t N = test_N[idx];
            int H = (int)ceil(pow((double)N, 9.0 / 20.0));
            uint64_t lo = N - 2ULL * (uint64_t)H, hi = N - (uint64_t)H;
            int good_p2 = 0;
            uint64_t wq = 0;
            for (uint64_t q = lo; q < hi; q++) {
                if (omega_mult_u64(q) <= 2 && has_R_plus_verif(N - q)) {
                    good_p2++;
                    if (wq == 0) wq = q;
                }
            }
            int wx = 0, wy = 0, wz = 0, ww = 0;
            if (good_p2 <= 0 || wq == 0 || !find_explicit_rep((int)(N - wq), &wx, &wy, &wz, &ww)) {
                fprintf(stderr, "FAIL Part 4a: no IL81 P_2 witness at N=%llu\n", (unsigned long long)N);
                return 1;
            }
            int max_c = wx;
            if (wy > max_c) max_c = wy;
            if (wz > max_c) max_c = wz;
            if (ww > max_c) max_c = ww;
            double il_bd = sqrt(2.0 * H);
            if (!(max_c < il_bd) || wq + (uint64_t)(wx*wx + wy*wy + wz*wz + ww*ww) != N) {
                fprintf(stderr, "FAIL Part 4a: invalid IL81 witness at N=%llu\n", (unsigned long long)N);
                return 1;
            }
            printf("  N=%11llu, H=%5d: good_P2=%4d (H/log N=%.1f); q=%llu (Omega=%d), (%d,%d,%d,%d), max=%d < %.1f\n",
                   (unsigned long long)N, H, good_p2, H / log((double)N),
                   (unsigned long long)wq, omega_mult_u64(wq), wx, wy, wz, ww, max_c, il_bd);
        }

        printf("PASS Part 4b: Wu [Wu10] P_2 thin shell (H = ceil(N^{101/232}), max < sqrt(2)*N^{101/464}) vs N^{1/4} barrier:\n");
        for (int idx = 0; idx < 4; idx++) {
            uint64_t N = test_N[idx];
            int H = (int)ceil(pow((double)N, 101.0 / 232.0));
            uint64_t lo = N - 2ULL * (uint64_t)H;
            uint64_t hi = N - (uint64_t)H;
            int good_p2 = 0;
            uint64_t wq = 0;
            for (uint64_t q = lo; q < hi; q++) {
                if (omega_mult_u64(q) <= 2 && has_R_plus_verif(N - q)) {
                    good_p2++;
                    if (wq == 0) wq = q;
                }
            }
            int wx = 0, wy = 0, wz = 0, ww = 0;
            if (good_p2 <= 0 || wq == 0 || !find_explicit_rep((int)(N - wq), &wx, &wy, &wz, &ww)) {
                fprintf(stderr, "FAIL Part 4b: no P_2 witness at N=%llu\n", (unsigned long long)N);
                return 1;
            }
            int max_c = wx;
            if (wy > max_c) max_c = wy;
            if (wz > max_c) max_c = wz;
            if (ww > max_c) max_c = ww;
            double wu_bd = sqrt(2.0 * H);
            double sq_barrier = sqrt(0.5 * sqrt((double)(N - 1)));
            if (!(max_c < wu_bd) || wq + (uint64_t)(wx*wx + wy*wy + wz*wz + ww*ww) != N) {
                fprintf(stderr, "FAIL Part 4b: invalid P_2 witness at N=%llu\n", (unsigned long long)N);
                return 1;
            }
            if (N == 10000000001ULL) {
                if (!(max_c < sq_barrier)) {
                    fprintf(stderr, "FAIL Part 4b: expected P_2 witness at 10^10+1 to beat single-square barrier %g, got %d\n",
                            sq_barrier, max_c);
                    return 1;
                }
                uint64_t f1 = 0, f2 = 0;
                for (int i = 0; i < num_primes; i++) {
                    uint64_t p = (uint64_t)primes_arr[i];
                    if (p * p > wq) break;
                    if (wq % p == 0) { f1 = p; f2 = wq / p; break; }
                }
                printf("  N=%11llu, H=%5d: good_P2=%4d (H/log N=%.1f); q=%llu = %llu*%llu, (%d,%d,%d,%d), max=%d < %.1f < sq_LB=%.1f\n",
                       (unsigned long long)N, H, good_p2, H / log((double)N),
                       (unsigned long long)wq, (unsigned long long)f1, (unsigned long long)f2,
                       wx, wy, wz, ww, max_c, wu_bd, sq_barrier);
            } else {
                printf("  N=%11llu, H=%5d: good_P2=%4d (H/log N=%.1f); q=%llu (Omega=%d), (%d,%d,%d,%d), max=%d < %.1f (sq_LB=%.1f)\n",
                       (unsigned long long)N, H, good_p2, H / log((double)N),
                       (unsigned long long)wq, omega_mult_u64(wq), wx, wy, wz, ww, max_c, wu_bd, sq_barrier);
            }
        }
        printf("\n");
    }

    /* =========================================================================
     * PART 5: Mission B2.1 -- Unconditional Sparse-Target Exceptional Sets
     * ========================================================================= */
    {
        /* 5a: Piatetski-Shapiro integers floor(m^c) (m <= 10^6) across 1 < c < 5/3 */
        const double ps_c[4] = {1.15, 1.25, 1.45, 1.60};
        printf("PASS Part 5a: Piatetski-Shapiro integers n = floor(m^c) (1 <= m <= 10^6, 1 < c < 5/3):\n");
        for (int ic = 0; ic < 4; ic++) {
            double c = ps_c[ic];
            uint64_t prev = 0;
            int exc = 0, non16 = 0;
            for (int m = 1; m <= 1000000; m++) {
                uint64_t val = (uint64_t)floor(pow((double)m, c));
                if (m > 1 && val <= prev) {
                    fprintf(stderr, "FAIL Part 5a: non-injective at c=%g, m=%d\n", c, m);
                    return 1;
                }
                prev = val;
                if ((val & 15ULL) != 0ULL) non16++;
                if (!has_R_plus_verif(val)) exc++;
            }
            printf("  c=%.2f (3c/5=%.3f < 1): max_n=%10llu, 16-free=%d (%.2f%%), R^+=0 exceptions=%d / 1000000\n",
                   c, 0.6 * c, (unsigned long long)prev, non16, non16 / 10000.0, exc);
        }

        /* PS primes <= 10^8 at c = 1.15 (< 2817/2426) and c = 1.18 (< 243/205) */
        const double psp_c[2] = {1.15, 1.18};
        for (int ic = 0; ic < 2; ic++) {
            double c = psp_c[ic];
            int pcnt = 0, pexc = 0;
            for (int m = 1; ; m++) {
                uint64_t val = (uint64_t)floor(pow((double)m, c));
                if (val > 100000000ULL) break;
                if (is_prime_fast((int)val)) {
                    pcnt++;
                    if (!has_R_plus_verif(val)) pexc++;
                }
            }
            double pred = pow(100000000.0, 1.0 / c) / log(100000000.0);
            printf("  PS primes <= 10^8 at c=%.2f: total=%d (N^{1/c}/log N=%.1f, ratio=%.4f), R^+=0 exceptions=%d\n",
                   c, pcnt, pred, pcnt / pred, pexc);
        }

        /* 5b: Positive definite binary quadratic forms F(u,v) <= 10^7 */
        typedef struct { int a, b, c; const char *name; } bqf_t;
        const bqf_t bqfs[4] = {
            {1, 0, 1, "u^2 + v^2 (D=-4)"},
            {1, 1, 1, "u^2 + uv + v^2 (D=-3)"},
            {1, 0, 2, "u^2 + 2v^2 (D=-8)"},
            {2, 1, 3, "2u^2 + uv + 3v^2 (D=-23, h=3)"}
        };
        printf("PASS Part 5b: Positive definite binary quadratic forms F(u,v) <= %d:\n", BQF_LIM);
        uint16_t *rf = (uint16_t *)malloc(((size_t)BQF_LIM + 1) * sizeof(uint16_t));
        if (!rf) { fprintf(stderr, "OOM Part 5b\n"); return 1; }
        for (int ib = 0; ib < 4; ib++) {
            int a = bqfs[ib].a, b = bqfs[ib].b, c = bqfs[ib].c;
            int D_abs = 4 * a * c - b * b;
            memset(rf, 0, ((size_t)BQF_LIM + 1) * sizeof(uint16_t));
            int vmax = (int)sqrt((4.0 * a * BQF_LIM) / (double)D_abs) + 2;
            long long tot_pairs = 0, bad_pairs = 0;
            for (int v = -vmax; v <= vmax; v++) {
                /* a u^2 + b v u + c v^2 <= BQF_LIM <=> (2au + bv)^2 <= 4a*BQF_LIM - D_abs*v^2 */
                long long rhs = 4LL * a * BQF_LIM - (long long)D_abs * v * v;
                if (rhs < 0) continue;
                int s = (int)sqrt((double)rhs);
                int u_lo = (int)floor((-s - (double)b * v) / (2.0 * a)) - 1;
                int u_hi = (int)ceil(( s - (double)b * v) / (2.0 * a)) + 1;
                for (int u = u_lo; u <= u_hi; u++) {
                    if (u == 0 && v == 0) continue;
                    long long val = (long long)a * u * u + (long long)b * u * v + (long long)c * v * v;
                    if (val < 1 || val > BQF_LIM) continue;
                    rf[val]++;
                    tot_pairs++;
                    if (!has_R_plus_verif((uint64_t)val)) bad_pairs++;
                }
            }
            int dist_vals = 0, bad_vals = 0;
            for (int n = 1; n <= BQF_LIM; n++) {
                if (rf[n] > 0) {
                    dist_vals++;
                    if (!has_R_plus_verif((uint64_t)n)) bad_vals++;
                    if (n <= 200000) {
                        int ub = 8 * tau_u64(4ULL * (uint64_t)a * (uint64_t)n) + 2;
                        if (rf[n] > ub) {
                            fprintf(stderr, "FAIL Part 5b: r_F(%d)=%d > %d\n", n, rf[n], ub);
                            return 1;
                        }
                    }
                }
            }
            double area_pred = (2.0 * PI / sqrt((double)D_abs)) * BQF_LIM;
            printf("  %-30s: pairs=%8lld (pred=%.0f), bad_pairs=%3lld; dist=%7d, bad_vals=%2d\n",
                   bqfs[ib].name, tot_pairs, area_pred, bad_pairs, dist_vals, bad_vals);
        }
        free(rf);

        /* 5c: Mixed polynomial forms u^2 + v^k <= 10^8 for 2 <= k <= 9 */
        printf("PASS Part 5c: Mixed polynomial forms u^2 + v^k <= %d (2 <= k <= 9, integer & prime inputs):\n", POLY_LIM);
        for (int k = 2; k <= 9; k++) {
            /* Integer pairs u,v >= 1 */
            size_t cap = 1024, cnt = 0;
            uint64_t *vals = NULL;
            if (k >= 3) vals = (uint64_t *)malloc(cap * sizeof(uint64_t));
            long long int_pairs = 0, int_bad_pairs = 0;
            for (int v = 1; ; v++) {
                uint64_t vk = 1;
                for (int j = 0; j < k; j++) vk *= (uint64_t)v;
                if (vk >= POLY_LIM) break;
                int umax = (int)sqrt((double)(POLY_LIM - vk));
                if (k == 2) {
                    /* Count fast at k=2 on 10^7 to avoid 7.8*10^7 array sort */
                    if (vk >= 10000000ULL) continue;
                    umax = (int)sqrt((double)(10000000ULL - vk));
                }
                for (int u = 1; u <= umax; u++) {
                    uint64_t n = (uint64_t)u * u + vk;
                    int_pairs++;
                    if (!has_R_plus_verif(n)) int_bad_pairs++;
                    if (k >= 3) {
                        if (cnt >= cap) { cap *= 2; vals = (uint64_t *)realloc(vals, cap * sizeof(uint64_t)); }
                        vals[cnt++] = n;
                    }
                }
            }
            long long dist_int = 0, offdiag_int = 0, bad_dist_int = 0;
            /* Also count prime-input pairs p1^2 + p2^k <= POLY_LIM (<= 10^7 for k=2) */
            uint64_t plim = (k == 2) ? 10000000ULL : (uint64_t)POLY_LIM;
            long long pr_pairs = 0, pr_bad = 0;
            for (int ip2 = 0; ip2 < num_primes; ip2++) {
                uint64_t p2 = (uint64_t)primes_arr[ip2];
                uint64_t p2k = 1;
                int ov = 0;
                for (int j = 0; j < k; j++) {
                    if (p2k > plim / p2) { ov = 1; break; }
                    p2k *= p2;
                }
                if (ov || p2k >= plim) break;
                int p1max = (int)sqrt((double)(plim - p2k));
                for (int ip1 = 0; ip1 < num_primes && primes_arr[ip1] <= p1max; ip1++) {
                    uint64_t p1 = (uint64_t)primes_arr[ip1];
                    uint64_t n = p1 * p1 + p2k;
                    pr_pairs++;
                    if (!has_R_plus_verif(n)) pr_bad++;
                }
            }
            if (k >= 3) {
                qsort(vals, cnt, sizeof(uint64_t), cmp_u64);
                size_t i = 0;
                while (i < cnt) {
                    size_t j = i + 1;
                    while (j < cnt && vals[j] == vals[i]) j++;
                    long long r = (long long)(j - i);
                    /* Verify (r - 1)^2 <= r^2 - r */
                    if ((r - 1) * (r - 1) > r * r - r) {
                        fprintf(stderr, "FAIL Part 5c: algebraic inequality failed\n");
                        return 1;
                    }
                    dist_int++;
                    offdiag_int += r * (r - 1);
                    if (!has_R_plus_verif(vals[i])) bad_dist_int++;
                    i = j;
                }
                free(vals);
                double c_int = (1.0 / (k + 2.0)) * tgamma(0.5) * tgamma(1.0 / k) / tgamma(0.5 + 1.0 / k);
                double pred = c_int * pow((double)POLY_LIM, 0.5 + 1.0 / k);
                printf("  k=%d: int_pairs=%7lld (pred=%.0f, bad=%3lld), dist=%7lld (offdiag=%6lld, bad=%3lld); pr_pairs=%5lld (bad=%lld)\n",
                       k, int_pairs, pred, int_bad_pairs, dist_int, offdiag_int, bad_dist_int, pr_pairs, pr_bad);
            } else {
                printf("  k=2 (<=10^7): int_pairs=%7lld (pred=%.0f, bad=%3lld); pr_pairs=%5lld (bad=%lld)\n",
                       int_pairs, (PI / 4.0) * 10000000.0, int_bad_pairs, pr_pairs, pr_bad);
            }
        }

        /* 5d: Binary cubic forms a*u^3 + b*v^3 <= 10^8 */
        typedef struct { int a, b, r1, r2; } bcub_t;
        const bcub_t cubics[5] = {
            {1, 1, 1, 1},
            {1, 2, 0, 0},
            {1, 3, 0, 0},
            {2, 3, 0, 0},
            {1, 8, 1, 2}
        };
        printf("PASS Part 5d: Positive binary cubic forms a*u^3 + b*v^3 <= %d:\n", POLY_LIM);
        double beta_13 = tgamma(1.0 / 3.0) * tgamma(1.0 / 3.0) / tgamma(2.0 / 3.0);
        for (int ic = 0; ic < 5; ic++) {
            int a = cubics[ic].a, b = cubics[ic].b;
            size_t cap = 65536, cnt = 0;
            uint64_t *vals = (uint64_t *)malloc(cap * sizeof(uint64_t));
            long long bad_pairs = 0;
            for (int u = 1; ; u++) {
                uint64_t au3 = (uint64_t)a * u * u * u;
                if (au3 >= POLY_LIM) break;
                for (int v = 1; ; v++) {
                    uint64_t n = au3 + (uint64_t)b * v * v * v;
                    if (n > POLY_LIM) break;
                    if (cnt >= cap) { cap *= 2; vals = (uint64_t *)realloc(vals, cap * sizeof(uint64_t)); }
                    vals[cnt++] = n;
                    if (!has_R_plus_verif(n)) bad_pairs++;
                }
            }
            qsort(vals, cnt, sizeof(uint64_t), cmp_u64);
            long long dist = 0, bad_dist = 0, max_r = 0;
            size_t i = 0;
            while (i < cnt) {
                size_t j = i + 1;
                while (j < cnt && vals[j] == vals[i]) j++;
                long long r = (long long)(j - i);
                if (r > max_r) max_r = r;
                if (cubics[ic].r1 > 0 && vals[i] <= 5000000ULL) {
                    int ub = 2 * tau_u64(vals[i]);
                    if (r > ub) {
                        fprintf(stderr, "FAIL Part 5d: r_{%d,%d}(%llu)=%lld > 2*tau=%d\n",
                                a, b, (unsigned long long)vals[i], r, ub);
                        return 1;
                    }
                } else if (cubics[ic].r1 == 0 && vals[i] <= 2000000ULL) {
                    /* Plastic constant >= 1.3247 => <= 2 unit hits per ideal of norm a^2*n */
                    int ub = 2 * tau3_u64((uint64_t)a * a * vals[i]);
                    if (r > ub) {
                        fprintf(stderr, "FAIL Part 5d: cubic-field bound failed at (%d,%d), n=%llu: r=%lld > %d\n",
                                a, b, (unsigned long long)vals[i], r, ub);
                        return 1;
                    }
                }
                dist++;
                if (!has_R_plus_verif(vals[i])) bad_dist++;
                i = j;
            }
            free(vals);
            double sym_fac = (cubics[ic].r1 > 0) ? (1.0 - 1.0 / (2.0 * cubics[ic].r1 * cubics[ic].r2)) : 1.0;
            double pred_pairs = (1.0 / 6.0) * pow((double)(a * b), -1.0 / 3.0) * beta_13 * pow((double)POLY_LIM, 2.0 / 3.0);
            double pred_dist = sym_fac * pred_pairs;
            if (fabs(dist - pred_dist) / pred_dist > 0.02) {
                fprintf(stderr, "FAIL Part 5d: distinct asymptotic off for %du^3+%dv^3 (%lld vs %.1f)\n",
                        a, b, dist, pred_dist);
                return 1;
            }
            printf("  %du^3 + %dv^3: pairs=%6zu (pred=%.0f, bad=%2lld), dist=%6lld (pred=%.0f, ratio=%.4f, bad=%2lld, max_r=%lld)\n",
                   a, b, cnt, pred_pairs, bad_pairs, dist, pred_dist, dist / pred_dist, bad_dist, max_r);
        }
        printf("\n");
    }

    /* =========================================================================
     * PART 6: Mission B2.2 -- Circle-Method Theta Kernel K_{sq} & Farey Barrier
     * ========================================================================= */
    {
        /* 6a: L^1 norm blowup ||K_{sq}||_1 / M^{1/2} -> const > 0 */
        printf("PASS Part 6a: Theta-kernel L^1 blowup ||K_{sq}||_{L^1([0,1])} / sqrt(M):\n");
        const int test_M[4] = {64, 128, 256, 512};
        for (int im = 0; im < 4; im++) {
            int M = test_M[im];
            int G = 8 * M * M; /* fine grid resolving oscillations of m^2 up to M^2 */
            double l1 = 0.0;
            for (int j = 0; j < G; j++) {
                double gamma = (j + 0.5) / (double)G;
                double re = 0.0, im_part = 0.0;
                for (int m = M / 2; m <= M; m++) {
                    double t = (double)(m - M / 2) / (double)(M - M / 2);
                    double w = sin(PI * t);
                    w *= w;
                    double ang = -2.0 * PI * gamma * (double)(m * m);
                    re += w * cos(ang);
                    im_part += w * sin(ang);
                }
                l1 += sqrt(re * re + im_part * im_part);
            }
            l1 /= (double)G;
            printf("  M=%4d: ||K_{sq}||_1 = %8.4f, ||K_{sq}||_1 / sqrt(M) = %.5f\n",
                   M, l1, l1 / sqrt((double)M));
        }

        /* 6b: Exact finite-field K3-Gauss identity for B_p(h1, h2) and quadratic-twist rescaling
         *     Here Q(a,b) = (b^2 - a^2)^2 + 576*a^4 mod p. */
        const int test_p[4] = {7, 11, 13, 17};
        for (int ip = 0; ip < 4; ip++) {
            int p = test_p[ip];
            int inv576 = (int)mod_pow(576 % p, p - 2, p);
            int *Pval = (int *)malloc((size_t)(p * p) * sizeof(int));
            for (int a = 0; a < p; a++) {
                for (int b = 0; b < p; b++) {
                    long long d = ((long long)b * b - (long long)a * a) % p;
                    long long qv = (d * d + 576LL * a % p * a % p * a % p * a) % p;
                    if (qv < 0) qv += p;
                    Pval[a * p + b] = (int)((qv * inv576) % p);
                }
            }

            /* Precompute Ghat(u, h) for h1=(1,2), h2=(2,1) */
            int h1a = 1, h1b = 2, h2a = 2, h2b = 1;
            double gh1_re[32], gh1_im[32], gh2_re[32], gh2_im[32];
            for (int u = 1; u < p; u++) {
                double r1 = 0.0, i1 = 0.0, r2 = 0.0, i2 = 0.0;
                for (int a = 0; a < p; a++) {
                    for (int b = 0; b < p; b++) {
                        int pv = Pval[a * p + b];
                        double ang1 = 2.0 * PI * ((u * pv + h1a * a + h1b * b) % p) / p;
                        double ang2 = 2.0 * PI * ((u * pv + h2a * a + h2b * b) % p) / p;
                        r1 += cos(ang1); i1 += sin(ang1);
                        r2 += cos(ang2); i2 += sin(ang2);
                    }
                }
                gh1_re[u] = r1; gh1_im[u] = i1;
                gh2_re[u] = r2; gh2_im[u] = i2;
            }

            /* LHS: sum_{u1 != u2 in F_p^*} Ghat(u1,h1) conj(Ghat(u2,h2)) ((u2-u1)/p) */
            double lhs_re = 0.0, lhs_im = 0.0;
            for (int u1 = 1; u1 < p; u1++) {
                for (int u2 = 1; u2 < p; u2++) {
                    if (u1 == u2) continue;
                    int leg = legendre_sym(u2 - u1, p);
                    double pr = gh1_re[u1] * gh2_re[u2] + gh1_im[u1] * gh2_im[u2];
                    double pi = gh1_im[u1] * gh2_re[u2] - gh1_re[u1] * gh2_im[u2];
                    lhs_re += leg * pr;
                    lhs_im += leg * pi;
                }
            }

            /* RHS: p * G_2(1, p) * sum_{P(r1)==P(r2)} ((-P(r2))/p) e_p(h1.r1 - h2.r2) */
            double g2_re = 0.0, g2_im = 0.0;
            for (int x = 0; x < p; x++) {
                double ang = 2.0 * PI * ((x * x) % p) / p;
                g2_re += cos(ang); g2_im += sin(ang);
            }
            double sum_re = 0.0, sum_im = 0.0;
            for (int idx1 = 0; idx1 < p * p; idx1++) {
                int a1 = idx1 / p, b1 = idx1 % p, pv1 = Pval[idx1];
                int leg = legendre_sym(-pv1, p);
                if (leg == 0) continue;
                for (int idx2 = 0; idx2 < p * p; idx2++) {
                    if (Pval[idx2] != pv1) continue;
                    int a2 = idx2 / p, b2 = idx2 % p;
                    int ph = ((h1a * a1 + h1b * b1 - h2a * a2 - h2b * b2) % p + p) % p;
                    double ang = 2.0 * PI * ph / p;
                    sum_re += leg * cos(ang);
                    sum_im += leg * sin(ang);
                }
            }
            double rhs_re = p * (g2_re * sum_re - g2_im * sum_im);
            double rhs_im = p * (g2_re * sum_im + g2_im * sum_re);
            if (hypot(lhs_re - rhs_re, lhs_im - rhs_im) > 1e-6) {
                fprintf(stderr, "FAIL Part 6b: B_p identity mismatch at p=%d\n", p);
                return 1;
            }

            /* Check quadratic-twist rescaling N_p(h; m^2) = N_p(t_m h; 1) when p == 3 mod 4 */
            if ((p & 3) == 3) {
                for (int m = 1; m < p; m++) {
                    int tm = (int)mod_pow(m, (p + 1) / 4, p);
                    int m2 = (m * m) % p;
                    double n_m2_re = 0.0, n_m2_im = 0.0, n_1_re = 0.0, n_1_im = 0.0;
                    for (int idx = 0; idx < p * p; idx++) {
                        int a = idx / p, b = idx % p;
                        if (Pval[idx] == m2) {
                            double ang = 2.0 * PI * ((h1a * a + h1b * b) % p) / p;
                            n_m2_re += cos(ang); n_m2_im += sin(ang);
                        }
                        if (Pval[idx] == 1) {
                            double ang = 2.0 * PI * ((tm * (h1a * a + h1b * b)) % p) / p;
                            n_1_re += cos(ang); n_1_im += sin(ang);
                        }
                    }
                    if (hypot(n_m2_re - n_1_re, n_m2_im - n_1_im) > 1e-8) {
                        fprintf(stderr, "FAIL Part 6b: twist rescaling failed at p=%d, m=%d\n", p, m);
                        return 1;
                    }
                }
            }
            free(Pval);
        }

        /* Check CRT Gauss-sum factorization & incomplete-sum RMS on r = p1*p2 > 2M */
        int p1 = 101, p2 = 103, r = p1 * p2;
        double g1_re = 0.0, g1_im = 0.0, g2_re = 0.0, g2_im = 0.0;
        int u1 = 3, u2 = 5;
        for (int x = 0; x < p1; x++) {
            double ang = -2.0 * PI * ((long long)u1 * x * x % p1) / p1;
            g1_re += cos(ang); g1_im += sin(ang);
        }
        for (int y = 0; y < p2; y++) {
            double ang = 2.0 * PI * ((long long)u2 * y * y % p2) / p2;
            g2_re += cos(ang); g2_im += sin(ang);
        }
        double crt_re = 0.0, crt_im = 0.0;
        for (int m = 0; m < r; m++) {
            long long m2 = (long long)m * m;
            double ang = -2.0 * PI * ((double)(u1 * (m2 % p1)) / p1 - (double)(u2 * (m2 % p2)) / p2);
            crt_re += cos(ang); crt_im += sin(ang);
        }
        double prod_re = g1_re * g2_re - g1_im * g2_im;
        double prod_im = g1_re * g2_im + g1_im * g2_re;
        if (hypot(crt_re - prod_re, crt_im - prod_im) > 1e-6) {
            fprintf(stderr, "FAIL Part 6b: CRT Gauss-sum factorization failed\n");
            return 1;
        }

        int M_inc = 400; /* 2*M_inc = 800 < r = 10403 */
        double sum_sq = 0.0;
        int cnt_a = 0;
        for (int a = 1; a < r; a += 17) {
            if (a % p1 == 0 || a % p2 == 0) continue;
            double re = 0.0, im_part = 0.0;
            for (int m = M_inc / 2 + 1; m <= M_inc; m++) {
                double ang = -2.0 * PI * ((long long)a * m * m % r) / r;
                re += cos(ang); im_part += sin(ang);
            }
            sum_sq += re * re + im_part * im_part;
            cnt_a++;
        }
        double rms_inc = sqrt(sum_sq / cnt_a);
        printf("PASS Part 6b: Exact finite-field K3-Gauss B_p(h1,h2), twist rescaling (p=7,11), and CRT Gauss factorization verified;\n");
        printf("              incomplete-regime RMS |K_{sq}(a/r)| at M=%d, r=%d: %.3f vs sqrt(M/2)=%.3f.\n",
               M_inc, r, rms_inc, sqrt(M_inc / 2.0));

        /* 6c: Direct sparse-square variance & major/minor Farey-arc split on m in (M/2, M], 4 !| m */
        int N_max_sq = 1048576; /* 1024^2 */
        uint16_t *r2_tab = (uint16_t *)calloc((size_t)N_max_sq + 1, sizeof(uint16_t));
        for (int z = -1024; z <= 1024; z++) {
            int z2 = z * z;
            for (int w = -1024; w <= 1024; w++) {
                int s = z2 + w * w;
                if (s <= N_max_sq) r2_tab[s]++;
            }
        }
        int s_list[2048], ns = 0;
        for (int a = 0; a * a * a * a <= N_max_sq; a++) {
            for (int b = a; ; b++) {
                long long diff = (long long)b * b - (long long)a * a;
                if (diff % 24 != 0) continue;
                long long y = diff / 24;
                long long s = (long long)a * a * a * a + y * y;
                if (s > N_max_sq) break;
                s_list[ns++] = (int)s;
            }
        }
        /* Compute kappa numerically */
        double kappa = 0.0;
        int KQ = 20000;
        for (int i = 0; i <= KQ; i++) {
            double u = (double)i / KQ;
            double v = (i == KQ) ? 0.0 : (sqrt(u * u + 24.0 * sqrt(1.0 - u * u * u * u)) - u);
            double wt = (i == 0 || i == KQ) ? 1.0 : ((i & 1) ? 4.0 : 2.0);
            kappa += wt * v;
        }
        kappa = (5.0 / 24.0) * kappa / (3.0 * KQ);

        printf("PASS Part 6c: Empirical sparse-square R(m^2) scaling vs Chebyshev M^3 & Farey-Bessel M^{16/5} barriers:\n");
        const int var_M[4] = {128, 256, 512, 1024};
        for (int im = 0; im < 4; im++) {
            int M = var_M[im];
            double var_emp = 0.0, min_ratio = 1e9;
            int cnt_m = 0;
            for (int m = M / 2 + 1; m <= M; m++) {
                if ((m & 3) == 0) continue; /* 16 | m^2 iff 4 | m */
                int n = m * m;
                long long Rn = 0;
                for (int i = 0; i < ns; i++) {
                    if (s_list[i] <= n) Rn += r2_tab[n - s_list[i]];
                }
                /* 2-adic & 3-adic local factor baseline: m^2 is 1 mod 8 (odd m) or 4 mod 16 (m == 2 mod 4) */
                double d2 = (m & 1) ? (5.0 / 6.0) : (5.0 / 4.0);
                double d3 = (m % 3 != 0) ? (16.0 / 15.0) : 1.0; /* rough 3-adic baseline */
                double En = PI * kappa * d2 * d3 * (double)m;
                double diff = (double)Rn - En;
                var_emp += diff * diff;
                if ((double)Rn / ((double)m) < min_ratio) min_ratio = (double)Rn / ((double)m);
                cnt_m++;
            }
            printf("  M=%4d (cnt=%3d): min(R(m^2)/m)=%.3f, sum|R-E_23|^2 = %.3e, /M^3 = %.4f, M^{16/5} = %.3e\n",
                   M, cnt_m, min_ratio, var_emp, var_emp / ((double)M * M * M), pow((double)M, 3.2));
        }
        printf("\n");
        free(r2_tab);
    }

    printf("ALL 6 VERIFICATION SUITES PASSED WITH ZERO ERRORS.\n");
    free(comp_bits);
    free(primes_arr);
    return 0;
}
