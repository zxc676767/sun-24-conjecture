// Compute vertical moments of Kl_{1,1,2}(1, 1, s; p) / p over s in F_p^x:
//   Kl_{1,1,2}(1,1,s; p) = sum_{w,t in F_p^x} e_p(t + w^2/t + s/w)
// Note: replacing (t, w) -> (t, -w) leaves t + w^2/t invariant and flips s/w -> -s/w,
// so Kl_{1,1,2}(1,1,s; p) is REAL! Let's check its moments m2, m4, m6, m8!
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(){
  int ps[] = {251, 503, 1009};
  for(int ip=0; ip<3; ip++){
    int p = ps[ip];
    int *inv = malloc(sizeof(int)*p);
    double *cs = malloc(sizeof(double)*p);
    inv[1]=1; for(int i=2;i<p;i++) inv[i]=(p-(p/i)*inv[p%i]%p)%p;
    for(int j=0;j<p;j++) cs[j]=cos(2*M_PI*j/p);
    // First precompute K(w) = sum_{t=1}^{p-1} cos(2*pi*(t + w^2*inv[t])/p)
    double *Kw = malloc(sizeof(double)*p);
    for(int w=1;w<p;w++){
      int w2 = w*w%p; double s=0;
      for(int t=1;t<p;t++) s += cs[(t + w2*inv[t])%p];
      Kw[w] = s;
    }
    double M[9]={0}; int cnt=0;
    for(int s=1;s<p;s++){
      double v=0;
      for(int w=1;w<p;w++) v += Kw[w] * cs[(s*inv[w])%p];
      v /= p; // normalize by p
      double pw=1; for(int e=1;e<=8;e++){ pw*=v; M[e]+=pw; }
      cnt++;
    }
    printf("p=%4d: m1=%+.3f m2=%.3f m4=%.3f m6=%.3f m8=%.3f\n",
           p, M[1]/cnt, M[2]/cnt, M[4]/cnt, M[6]/cnt, M[8]/cnt);
    free(inv); free(cs); free(Kw);
  }
  return 0;
}
