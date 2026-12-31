// Test BT*(C) extended to p in [z0, n/z0]:
// 1. Check C_crit*(rho=1/3, sigma) = 2 * int_1^{sigma/3} dt/sqrt(t(t-1)) / ln(sigma - 1)
// 2. Check true numerical C_true* on n = 10^9 + 7 for sigma = 4.0, 4.815, 5.5
// 3. Check what structured level rho' is needed if we apply semi-linear upper sieve on p <= sqrt(n)
//    and switch p > sqrt(n) to cofactor k = u/p < sqrt(n) with linear upper sieve!
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
int main(){
  double rho = 1.0/3.0;
  printf("--- C_crit vs C_crit* at rho = 1/3 ---\n");
  for(double sg = 3.2; sg <= 6.001; sg += 0.4){
    double s = rho * sg;
    double num = 2.0 * acosh(sqrt(s)); // (1/2) int = acosh(sqrt(s)), so int = 2 acosh(sqrt(s))
    double cc_old = num / log(sg / 2.0);
    double cc_new = 2.0 * num / log(sg - 1.0);
    printf("sigma=%.2f (s=%.3f): old C_crit=%.4f   new C_crit*=%.4f\n", sg, s, cc_old, cc_new);
  }
  // Check sieve realization of BT* when structured level is rho' (using symmetry p1 < p2:
  // Actually, counting 2 * #bad <= sum_{z0 <= p <= sqrt(n)} (weight 2 if cofactor also <= sqrt(n)? No!)
  // Let's check true numerical C_true* at n = 10^9 + 7 for sigma = 4.0 and 5.5:
  ll n = 1000000007LL;
  int lim = (int)sqrt((double)n) + 2;
  char *comp = calloc(lim+1, 1); int *pr = malloc(sizeof(int)*lim), np=0;
  for(int i=2;i<=lim;i++) if(!comp[i]){ pr[np++]=i; for(ll j=1LL*i*i;j<=lim;j+=i) comp[j]=1; }
  double sgs[] = {4.0, 4.815, 5.8};
  for(int is=0; is<3; is++){
    double sg = sgs[is], z0 = pow((double)n, 1.0/sg), zhi = (double)n / z0;
    ll sifted=0, c0=0, bad=0, lhs_old=0, lhs_new=0;
    for(ll a=0; a*a*a*a<=n; a++) for(ll b=a;; b++){
      ll dd = b*b - a*a; if(dd%24) continue; ll y = dd/24; if(y*y>n) break;
      ll s = a*a*a*a + y*y; if(s>=n) continue;
      ll u = n - s; while((u&1)==0) u>>=1; if((u&3)!=1) continue;
      if(u % 3 == 0) continue;
      ll r = u; int small=0, om3=0, co=0, cn=0;
      for(int i=2; i<np && 1LL*pr[i]*pr[i]<=r; i++){
        int p = pr[i]; if(r%p) continue;
        int e=0; while(r%p==0){ r/=p; e++; }
        if((p&3)==3){ om3+=e; if(p<z0) small=1;
          if(e&1){ if(p>=z0 && p<=lim) co++; if(p>=z0 && p<=zhi) cn++; }
        }
      }
      if(r>1 && (r&3)==3){ om3++; if(r<z0) small=1; if(r>=z0 && r<=lim) co++; if(r>=z0 && r<=zhi) cn++; }
      if(small) continue;
      sifted++; if(om3==0) c0++; else bad++;
      lhs_old += co; lhs_new += cn;
    }
    // Note: X V(z0) F(s) = (F(s)/1) * P0_true, where F(s) = 2*sqrt(exp(gam)/(pi*s))?
    // Wait: in parity2.c, X V(z0) ~ c0 (since as s->infty f,F->1, S(A,z0)_true ~ X V(z0), wait: P0 ~ X V(sqrt(n)) = X V(z0) sqrt(1/sigma * 2)?
    // Wait: V(z) = prod_{p<z, p=3(4)} (1-1/p) ~ c / sqrt(log z), so V(z0)/V(sqrt(n)) = sqrt((1/2)/(1/sigma)) = sqrt(sigma/2)!
    // Thus X V(z0) ~ c0 * sqrt(sigma / 2), and F(s) = 2 * sqrt(exp(gam)/(pi*s))? Wait: V(z) has e^{-gam/2}/sqrt(...)!
    // Simpler: S_sifted_true = X V(z0) * (1 + o(1))? No, for z0 = n^{1/sigma}, s_true = (1/2)*sigma? No, Sieve fundamental theorem: S(A, z0) ~ X V(z0) * 1 only if sigma -> infty; at finite sigma, Dickman-like half-sieve density!
    // Directly compute ratio (bad upper bound) / sifted_lower_bound:
    // Lower bound from sieve: S_low = S_sifted * (f(s) / true_sieve_factor). More directly, X V(z0) F(s) / S_low = F(s)/f(s)!
    // Let's compute X * V(z0) directly!
    printf("sigma=%.3f: sifted=%lld P0=%lld bad=%lld | lhs_old=%lld (lhs_old/bad=%.3f) | lhs_new=%lld (lhs_new/(2*bad)=%.3f)\n",
           sg, sifted, c0, bad, lhs_old, (double)lhs_old/bad, lhs_new, (double)lhs_new/(2.0*bad));
  }
  free(comp); free(pr);

  /* Residual BT_res* check on [n^{1/3}, n^{1-1/sigma}] for sigma in (3, 9] (s in (1, 3]):
   * On s in [1, 3], f_{1/2}(s)/C0 = acosh(sqrt(s)) / sqrt(s), while for s in [2, 3],
   * (sqrt(s) F_{1/2}(s)/C0)' = (1/(2 sqrt(s))) * (f_{1/2}(s-1)/C0). */
  int N_ODE = 2000;
  double ds = 1.0 / N_ODE, sF = sqrt(2.0) * (1.0 / sqrt(2.0)); /* sqrt(2) * (F(2)/C0) = 1.0 */
  double best_cres = 0.0, best_sig = 0.0;
  for (int i = 1; i <= N_ODE; i++) {
    double s0 = 2.0 + (i - 1) * ds, s1 = 2.0 + i * ds, sm = 0.5 * (s0 + s1);
    double fm_m1 = acosh(sqrt(sm - 1.0)) / sqrt(sm - 1.0);
    sF += ds * (0.5 / sqrt(sm)) * fm_m1;
    double F_over_C0 = sF / sqrt(s1);
    double f_over_C0 = acosh(sqrt(s1)) / sqrt(s1);
    double sig = 3.0 * s1;
    double cres = (2.0 * f_over_C0) / (F_over_C0 * log(3.0 * (1.0 - 1.0 / sig)));
    if (cres > best_cres) { best_cres = cres; best_sig = sig; }
  }
  printf("Residual BT_res* on [n^{1/3}, n^{1-1/sigma}]: peak C_res,crit* = %.6f > 2 at sigma = %.3f\n",
         best_cres, best_sig);
  return (best_cres > 2.03) ? 0 : 1;
}
