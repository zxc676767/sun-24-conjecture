// Segmented verification of the 24-conjecture for all n in [lo, hi) with 16 !| n.
// (Multiples of 16 follow from R(16n) = R(n).)
// n is OK iff exists admissible (a,b) with s = a^4 + ((b^2-a^2)/24)^2 <= n and n - s a sum of two squares.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef long long ll; typedef unsigned long long ull;
static int cmp(const void *p, const void *q) { ll x = *(ll *)p, y = *(ll *)q; return x < y ? -1 : x > y; }
static int *pr; static int npr;
static int is_s2(ull m) { // slow check by trial division
  if (m == 0) return 1;
  while (m % 2 == 0) m /= 2;
  for (int i = 1; i < npr && (ull)pr[i] * pr[i] <= m; i++) { int p = pr[i]; if (m % p) continue; int e = 0; while (m % p == 0) { m /= p; e++; } if ((p & 3) == 3 && (e & 1)) return 0; }
  if (m > 1 && (m & 3) == 3) return 0;
  return 1;
}
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s lo hi\n", argv[0]); return 1; }
  ll lo = atoll(argv[1]), hi = atoll(argv[2]);
  const ll W = 1LL << 23, MARGIN = 1LL << 23;
  ll P = (ll)sqrt((double)hi) + 2;
  char *c = calloc(P + 1, 1); pr = malloc(sizeof(int) * (P / 2 + 10)); npr = 0;
  for (ll i = 2; i <= P; i++) if (!c[i]) { pr[npr++] = (int)i; for (ll j = i * i; j <= P; j += i) c[j] = 1; }
  ll cap = 1 << 20, M = 0; ll *S = malloc(cap * 8);
  for (ll a = 0; a * a * a * a <= hi; a++) for (ll b = a;; b++) {
    ll d = b * b - a * a; if (d % 24) continue; ll y = d / 24; if (y * y > hi) break;
    ll s = a * a * a * a + y * y; if (s > hi) continue;
    if (M == cap) { cap *= 2; S = realloc(S, cap * 8); } S[M++] = s;
  }
  qsort(S, M, 8, cmp);
  ull *prod = malloc(sizeof(ull) * (W + MARGIN)); unsigned char *bad = malloc(W + MARGIN);
  ll fails = 0, fallbacks = 0, maxk = 0, argk = 0, checked = 0;
  for (ll w0 = lo; w0 < hi; w0 += W) {
    ll w1 = w0 + W < hi ? w0 + W : hi;
    ll A = w0 - MARGIN; if (A < 0) A = 0; ll len = w1 - A;
    for (ll j = 0; j < len; j++) { prod[j] = 1; bad[j] = 0; }
    for (ll j = 0; j < len; j++) { ull m = A + j; if (m) { int t = __builtin_ctzll(m); prod[j] = 1ULL << t; } }
    for (int i = 1; i < npr; i++) {
      ll p = pr[i]; if (p * p > w1) break;
      ll first = (A + p - 1) / p * p;
      for (ll m = first; m < w1; m += p) {
        if (m == 0) continue;
        ull t = m / p; ull pe = p; int e = 1; while (t % p == 0) { t /= p; pe *= p; e++; }
        prod[m - A] *= pe; if ((p & 3) == 3 && (e & 1)) bad[m - A] = 1;
      }
    }
    for (ll j = 0; j < len; j++) { ull m = A + j; if (!m) continue; ull cof = m / prod[j]; if (cof > 1 && (cof & 3) == 3) bad[j] = 1; }
    for (ll n = w0; n < w1; n++) {
      if (n % 16 == 0) continue;
      checked++;
      int ok = 0; ll k;
      for (k = 0; k < M && S[k] <= n; k++) {
        ll m = n - S[k];
        if (m >= A) { if (!bad[m - A]) { ok = 1; break; } }
        else { fallbacks++; if (is_s2((ull)m)) { ok = 1; break; } }
      }
      if (!ok) { fails++; printf("FAIL n=%lld\n", n); fflush(stdout); }
      else if (k > maxk) { maxk = k; argk = n; }
    }
  }
  printf("range [%lld,%lld): checked %lld (16!|n), failures %lld, fallbacks %lld, max candidate index %lld at n=%lld (s=%lld)\n",
         lo, hi, checked, fails, fallbacks, maxk, argk, S[maxk]);
  return 0;
}
