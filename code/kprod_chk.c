// Verify the exact algebraic identity:
//   sum_{w,t in F_p^x} e_p(a*t - a*w^2/t + gamma/w) == K(a, gamma; p) * K(a, -gamma; p)
// for odd primes p and all a, gamma in F_p^x!
#include <stdio.h>
#include <math.h>
int main(){
  int ps[] = {5, 7, 11, 13, 17, 23};
  double maxerr = 0;
  for(int ip=0; ip<6; ip++){
    int p = ps[ip], inv[30];
    inv[1]=1; for(int i=2;i<p;i++) inv[i]=(p-(p/i)*inv[p%i]%p)%p;
    for(int a=1; a<p; a++) for(int g=1; g<p; g++){
      double lhs=0, k1=0, k2=0;
      for(int t=1;t<p;t++){
        k1 += cos(2*M_PI*((a*t + g*inv[t])%p)/p);
        k2 += cos(2*M_PI*((a*t + (p-g)*inv[t])%p)/p);
        for(int w=1;w<p;w++){
          int ph = (a*t - a*(w*w%p)*inv[t]%p + p + g*inv[w]) % p;
          lhs += cos(2*M_PI*ph/p);
        }
      }
      double err = fabs(lhs - k1*k2);
      if(err > maxerr) maxerr = err;
    }
  }
  printf("Exact identity max error over all (p, a, gamma) = %g\n", maxerr);
  return 0;
}
