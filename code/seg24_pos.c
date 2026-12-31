/* seg24_pos.c:
 * High-throughput zero-cofactor bit-packed segmented verification of strictly
 * positive four-square representations R^+(n) > 0 for Sun's 24-conjecture on
 * [lo, hi) (for 16 \nmid n, since R^+(16n) = R^+(n) for all n >= 1).
 *
 * Also includes --check-5sq to verify Theorem thm:five(ii): every n not in
 * E_5^+ = {0,1,2,3,4,6,7,9,10,12,15,18,25,30,33,42,57} is a sum of five
 * strictly positive squares x^2+y^2+z^2+w^2+v^2 with x and x+24y squares.
 *
 * Usage:
 *   gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror seg24_pos.c -o seg24_pos -lm
 *   ./seg24_pos --check-5sq
 *   ./seg24_pos 1 1000000000001
 *   ./seg24_pos 999991611393 1000000000001 --check-sieve
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef long long ll;
typedef unsigned long long ull;

#ifndef WIN_SHIFT
#define WIN_SHIFT 23
#endif

static int cmp_ll(const void *p, const void *q) {
    ll x = *(const ll *)p, y = *(const ll *)q;
    return (x > y) - (x < y);
}

static int *pr;
static int npr;
static int *pr3;
static int npr3;

typedef struct {
    int p;
    int per;
    int inv64;
    uint64_t *pat;
} SmallPat;

static uint64_t pat441[882];
static int inv64_441;
static SmallPat small_pats[4]; /* p = 11, 19, 23, 31 */

static int mod_inv64(int mod) {
    for (int x = 1; x < mod; x++) {
        if ((64 * x) % mod == 1) return x;
    }
    fprintf(stderr, "FATAL: gcd(64, %d) != 1\n", mod);
    exit(1);
}

static void init_word_patterns(void) {
    inv64_441 = mod_inv64(441);
    for (int j = 0; j < 882; j++) {
        uint64_t w = 0;
        for (int b = 0; b < 64; b++) {
            int r = (int)((64LL * j + b) % 441);
            int bad3 = (r % 3 == 0) && (r % 9 != 0);
            int bad7 = (r % 7 == 0) && (r % 49 != 0);
            if (bad3 || bad7) w |= 1ULL << b;
        }
        pat441[j] = w;
    }

    static const int sp_primes[4] = {11, 19, 23, 31};
    for (int s = 0; s < 4; s++) {
        int p = sp_primes[s];
        int per = p * p;
        small_pats[s].p = p;
        small_pats[s].per = per;
        small_pats[s].inv64 = mod_inv64(per);
        small_pats[s].pat = (uint64_t *)malloc(sizeof(uint64_t) * (size_t)(2 * per));
        for (int j = 0; j < 2 * per; j++) {
            uint64_t w = 0;
            for (int b = 0; b < 64; b++) {
                int r = (int)((64LL * j + b) % per);
                if ((r % p == 0) && (r != 0)) w |= 1ULL << b;
            }
            small_pats[s].pat[j] = w;
        }
    }
}

static void free_word_patterns(void) {
    for (int s = 0; s < 4; s++) {
        free(small_pats[s].pat);
        small_pats[s].pat = NULL;
    }
}

static inline void fill_pat441(uint64_t * restrict bad, ll nwords, ll A) {
    int cur = (int)(((A % 441) * (ll)inv64_441) % 441);
    const uint64_t * restrict pat = pat441 + cur;
    ll pos = 0;
    while (pos < nwords) {
        ll chunk = nwords - pos;
        if (chunk > 441) chunk = 441;
        memcpy(bad + pos, pat, sizeof(uint64_t) * (size_t)chunk);
        pos += chunk;
    }
}

static inline void apply_small_pat(uint64_t * restrict bad, ll nwords, ll A, const SmallPat *sp) {
    int per = sp->per;
    int cur = (int)(((A % per) * (ll)sp->inv64) % per);
    const uint64_t * restrict pat = sp->pat + cur;
    ll pos = 0;
    while (pos + per <= nwords) {
        for (int j = 0; j < per; j++) {
            bad[pos + j] |= pat[j];
        }
        pos += per;
    }
    ll rem = nwords - pos;
    for (ll j = 0; j < rem; j++) {
        bad[pos + j] |= pat[j];
    }
}

static inline void mark_prime_cubes(uint64_t *bad, ll A, ll w1, ll p) {
    ll p3 = p * p * p;
    if (p3 >= w1) return;
    ull up = (ull)p;
    ull up3 = (ull)p3;
    ull q0 = ((ull)A + up3 - 1ULL) / up3;
    if (q0 == 0) q0 = 1;
    for (ll m = (ll)(q0 * up3); m < w1; m += p3) {
        ull t = (ull)m / up3;
        int e = 3;
        while (t % up == 0) { t /= up; e++; }
        if (e & 1) {
            ll idx = m - A;
            bad[idx >> 6] |= 1ULL << (idx & 63);
        }
    }
}

static inline void convert_bad_to_good(uint64_t *buf, ll nwords, ll A) {
    int r0 = (int)(A & 63);
    uint64_t base_odd3_mask = 0;
    for (int b = 0; b < 64; b++) {
        int x = (r0 + b) & 63;
        if ((x & 31) != 0) {
            int odd_x = x >> __builtin_ctz((unsigned)x);
            if ((odd_x & 3) == 3) {
                base_odd3_mask |= 1ULL << b;
            }
        }
    }
    int b1 = (32 - (r0 & 31)) & 31;
    int b2 = b1 + 32;

    for (ll w = 0; w < nwords; w++) {
        ll M0 = A + (w << 6);
        uint64_t odd3 = base_odd3_mask;
        ll m1 = M0 + b1;
        if (m1 == 0 || ((((ull)m1 >> __builtin_ctzll((ull)m1)) & 3ULL) == 3ULL)) {
            odd3 |= 1ULL << b1;
        }
        ll m2 = M0 + b2;
        if ((((ull)m2 >> __builtin_ctzll((ull)m2)) & 3ULL) == 3ULL) {
            odd3 |= 1ULL << b2;
        }
        buf[w] = ~(buf[w] | odd3);
    }
    buf[nwords] = 0;
}

static int is_s2pp_slow(ull m) {
    if (m == 0) return 0;
    int e2 = __builtin_ctzll(m);
    m >>= e2;
    if ((m & 3) == 3) return 0;
    int has_1mod4 = 0;
    for (int i = 1; i < npr && (ull)pr[i] * pr[i] <= m; i++) {
        int p = pr[i];
        if (m % p) continue;
        int e = 0;
        do { m /= p; e++; } while (m % p == 0);
        if ((p & 3) == 3) {
            if (e & 1) return 0;
        } else {
            has_1mod4 = 1;
        }
    }
    if (m > 1) {
        if ((m & 3) == 3) return 0;
        has_1mod4 = 1;
    }
    return ((e2 & 1) || has_1mod4) ? 1 : 0;
}

static ll isqrt_ceil(ll x) {
    if (x <= 0) return 0;
    ll r = (ll)sqrt((double)x);
    while (r * r < x) r++;
    while (r > 0 && (r - 1) * (r - 1) >= x) r--;
    return r;
}

static double wall_time(void) {
#ifdef _OPENMP
    return omp_get_wtime();
#else
    return (double)clock() / CLOCKS_PER_SEC;
#endif
}

static int run_check_5sq(void) {
    const int LIM = 20000;
    static const int E5[17] = {0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 15, 18, 25, 30, 33, 42, 57};
    static const int F8_S[8] = {2, 5, 26, 32, 145, 260, 405, 641};
    uint8_t *s3pp = (uint8_t *)calloc(LIM + 1, 1);
    for (int z = 1; 3 * z * z <= LIM; z++)
        for (int w = z; z * z + 2 * w * w <= LIM; w++)
            for (int v = w; z * z + w * w + v * v <= LIM; v++)
                s3pp[z * z + w * w + v * v] = 1;

    int all_s[512], ns = 0;
    for (int a = 1; a * a * a * a <= LIM; a++) {
        for (int b = a + 1; ; b++) {
            int d = b * b - a * a;
            if (d % 24) continue;
            int y = d / 24;
            if (a * a * a * a + y * y > LIM) break;
            all_s[ns++] = a * a * a * a + y * y;
        }
    }

    for (int n = 0; n <= LIM; n++) {
        int in_e5 = 0;
        for (int i = 0; i < 17; i++) if (E5[i] == n) in_e5 = 1;
        int ok_all = 0, ok_f8 = 0;
        for (int i = 0; i < ns; i++) if (all_s[i] < n && s3pp[n - all_s[i]]) { ok_all = 1; break; }
        for (int i = 0; i < 8; i++) if (F8_S[i] < n && s3pp[n - F8_S[i]]) { ok_f8 = 1; break; }
        if (ok_all != (!in_e5) || ok_f8 != ok_all) {
            fprintf(stderr, "FAIL 5-square check at n=%d: all=%d f8=%d in_e5=%d\n",
                    n, ok_all, ok_f8, in_e5);
            free(s3pp);
            return 1;
        }
    }
    free(s3pp);
    printf("PASS strictly positive 5-square check on [0, %d]: exact 17 exceptions E_5^+ (max 57), F_8 suffices.\n", LIM);
    return 0;
}

static inline void check_scalar_n(
    ll n, ll A, ll M, const ll * restrict S, const uint64_t * restrict good,
    ll *checked, ll *fails, ll *fallbacks, ll *t_maxk, ll *t_argk
) {
    if ((n & 15) == 0) return;
    (*checked)++;
    int ok = 0;
    ll k;
    for (k = 0; k < M && S[k] < n; k++) {
        ll m = n - S[k];
        if (m >= A) {
            ll idx = m - A;
            if ((good[idx >> 6] >> (idx & 63)) & 1ULL) { ok = 1; break; }
        } else {
            (*fallbacks)++;
            ull odd_part = (ull)m >> __builtin_ctzll((ull)m);
            if ((odd_part & 3) == 3) continue;
            if (is_s2pp_slow((ull)m)) { ok = 1; break; }
        }
    }
    if (!ok) {
        (*fails)++;
#ifdef _OPENMP
        #pragma omp critical
#endif
        {
            printf("FAIL n=%lld\n", n);
            fflush(stdout);
        }
    } else if (k > *t_maxk || (k == *t_maxk && (*t_argk == 0 || n < *t_argk))) {
        *t_maxk = k;
        *t_argk = n;
    }
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--check-5sq") == 0) {
        return run_check_5sq();
    }
    if (argc < 3) {
        fprintf(stderr, "usage: %s lo hi [--check-sieve] | %s --check-5sq\n", argv[0], argv[0]);
        return 1;
    }
    double t0 = wall_time();
    ll lo = atoll(argv[1]), hi = atoll(argv[2]);
    int check_sieve = (argc >= 4 && strcmp(argv[3], "--check-sieve") == 0);
    if (lo < 1) lo = 1;

    const ll W = 1LL << WIN_SHIFT;
    const ll MARGIN = 1LL << 20;
    const ll WORDS = ((W + MARGIN) + 63) >> 6;

    init_word_patterns();

    ll P = (ll)sqrt((double)hi) + 4;
    if (P < 40) P = 40;
    uint8_t *comp = (uint8_t *)calloc((size_t)(P + 1), 1);
    uint8_t *only3 = (uint8_t *)malloc((size_t)(P + 1));
    memset(only3, 1, (size_t)(P + 1));

    pr = (int *)malloc(sizeof(int) * (size_t)(P / 2 + 16));
    pr3 = (int *)malloc(sizeof(int) * (size_t)(P / 4 + 16));
    npr = 0;
    npr3 = 0;

    for (ll i = 2; i <= P; i++) {
        if (!comp[i]) {
            pr[npr++] = (int)i;
            if ((i & 3) == 3) pr3[npr3++] = (int)i;
            if ((i & 3) == 1) {
                for (ll j = i; j <= P; j += i) only3[j] = 0;
            }
            if (i * i <= P) {
                for (ll j = i * i; j <= P; j += i) comp[j] = 1;
            }
        }
    }
    free(comp);

    ll cap = 1 << 18, M = 0;
    ll *S = (ll *)malloc(sizeof(ll) * (size_t)cap);
    for (ll a = 1; a * a * a * a <= hi; a++) {
        ll a4 = a * a * a * a;
        ll a2 = a * a;
        for (ll b = a + 1; ; b++) {
            ll d = b * b - a2;
            if (d % 24) continue;
            ll y = d / 24;
            ll y2 = y * y;
            if (y2 > hi - a4) break;
            ll s = a4 + y2;
            if (M == cap) { cap *= 2; S = (ll *)realloc(S, sizeof(ll) * (size_t)cap); }
            S[M++] = s;
        }
    }
    qsort(S, (size_t)M, sizeof(ll), cmp_ll);
    ll u = 0;
    for (ll i = 0; i < M; i++) {
        if (i == 0 || S[i] != S[i - 1]) S[u++] = S[i];
    }
    M = u;

    ll num_win = (hi > lo) ? ((hi - lo + W - 1) / W) : 0;
    ll fails = 0, fallbacks = 0, maxk = 0, argk = 0, checked = 0, sieve_disc = 0;

#ifdef _OPENMP
    #pragma omp parallel reduction(+:fails,fallbacks,checked,sieve_disc)
#endif
    {
        uint64_t *buf = (uint64_t *)malloc(sizeof(uint64_t) * (size_t)(WORDS + 2));
        ll t_maxk = 0, t_argk = 0;

#ifdef _OPENMP
        #pragma omp for schedule(dynamic, 1)
#endif
        for (ll wi = 0; wi < num_win; wi++) {
            ll w0 = lo + wi * W;
            ll w1 = (w0 + W < hi) ? (w0 + W) : hi;
            ll A = w0 - MARGIN;
            if (A < 0) A = 0;
            ll len = w1 - A;
            ll nwords = (len + 63) >> 6;

            int start_i = 0;
            if (w1 > 49) {
                fill_pat441(buf, nwords, A);
                mark_prime_cubes(buf, A, w1, 3);
                mark_prime_cubes(buf, A, w1, 7);
                for (int s = 0; s < 4; s++) {
                    if ((ll)small_pats[s].per >= w1) break;
                    apply_small_pat(buf, nwords, A, &small_pats[s]);
                    mark_prime_cubes(buf, A, w1, small_pats[s].p);
                }
                start_i = 6; /* pr3[6] == 43 */
            } else {
                memset(buf, 0, sizeof(uint64_t) * (size_t)nwords);
                start_i = 0;
            }

            for (int i = start_i; i < npr3; i++) {
                ll p = pr3[i];
                ll p2 = p * p;
                if (p2 >= w1) break;
                ull up = (ull)p;
                ull q0 = ((ull)A + up - 1ULL) / up;
                if (q0 == 0) q0 = 1;
                ll first = (ll)(q0 * up);
                ll rem = (ll)(q0 % up);
                ll idx = first - A;
                ll next_p2_idx = idx + ((rem == 0) ? 0 : (p - rem) * p);
                ull up2 = (ull)p2;
                while (idx < len) {
                    ll stop = (next_p2_idx < len) ? next_p2_idx : len;
                    for (; idx < stop; idx += p) {
                        buf[idx >> 6] |= 1ULL << (idx & 63);
                    }
                    if (idx < len) {
                        ull t = (ull)(A + idx) / up2;
                        int e = 2;
                        while (t % up == 0) { t /= up; e++; }
                        if (e & 1) buf[idx >> 6] |= 1ULL << (idx & 63);
                        idx += p;
                        next_p2_idx += p2;
                    }
                }
            }

            ll t_start = isqrt_ceil(A);
            for (ll t = t_start; t * t < w1; t++) {
                if (only3[t]) {
                    ll idx = t * t - A;
                    buf[idx >> 6] |= 1ULL << (idx & 63);
                }
            }

            convert_bad_to_good(buf, nwords, A);
            const uint64_t * restrict good = buf;

            if (check_sieve) {
                for (ll m = A; m < w1; m++) {
                    ll idx = m - A;
                    int s_val = (int)((good[idx >> 6] >> (idx & 63)) & 1ULL);
                    int ref = is_s2pp_slow((ull)m);
                    if (s_val != ref) {
#ifdef _OPENMP
                        #pragma omp critical
#endif
                        {
                            printf("SIEVE DISCREPANCY at m=%lld: sieve=%d slow=%d\n", m, s_val, ref);
                        }
                        sieve_disc++;
                    }
                }
            }

            uint64_t mult16_mask = 0x0001000100010001ULL << ((16 - (int)(w0 & 15)) & 15);
            uint64_t todo = ~mult16_mask;
            ll k_fast = 0;
            ll n0 = w0;

            for (; n0 + 64 <= w1; n0 += 64) {
                ll s_lim = (A > 0) ? (n0 - A) : (n0 - 1);
                while (k_fast < M && k_fast < 4096 && S[k_fast] <= s_lim) {
                    k_fast++;
                }

                uint64_t rem = todo;
                ll base0 = n0 - A;
                for (ll k = 0; k < k_fast; k++) {
                    ll off = base0 - S[k];
                    ll w_idx = off >> 6;
                    int sh = (int)(off & 63);
                    uint64_t g = sh
                        ? ((good[w_idx] >> sh) | (good[w_idx + 1] << (64 - sh)))
                        : good[w_idx];
                    uint64_t next_rem = rem & ~g;
                    if (next_rem == 0) {
                        int b = __builtin_ctzll(rem);
                        ll best_n = n0 + b;
                        if (k > t_maxk || (k == t_maxk && (t_argk == 0 || best_n < t_argk))) {
                            t_maxk = k;
                            t_argk = best_n;
                        }
                        checked += 60;
                        rem = 0;
                        break;
                    }
                    rem = next_rem;
                }

                if (rem != 0) {
                    for (ll n = n0; n < n0 + 64; n++) {
                        check_scalar_n(n, A, M, S, good, &checked, &fails, &fallbacks, &t_maxk, &t_argk);
                    }
                }
            }

            for (ll n = n0; n < w1; n++) {
                check_scalar_n(n, A, M, S, good, &checked, &fails, &fallbacks, &t_maxk, &t_argk);
            }
        }

#ifdef _OPENMP
        #pragma omp critical
#endif
        {
            if (t_maxk > maxk || (t_maxk == maxk && t_maxk > 0 && (argk == 0 || t_argk < argk))) {
                maxk = t_maxk;
                argk = t_argk;
            }
        }
        free(buf);
    }

    double elapsed = wall_time() - t0;
    printf("range [%lld,%lld): checked %lld (16!|n), distinct_S %lld, failures %lld, fallbacks %lld, max_k %lld at n=%lld (s=%lld), time %.3fs\n",
           lo, hi, checked, M, fails, fallbacks, maxk, argk, (M > 0 ? S[maxk] : -1LL), elapsed);
    if (check_sieve) {
        printf("check_sieve discrepancies: %lld\n", sieve_disc);
        if (sieve_disc != 0) return 1;
    }

    free(S);
    free(only3);
    free(pr);
    free(pr3);
    free_word_patterns();
    return 0;
}
