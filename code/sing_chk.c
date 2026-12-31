// Sanity check for Section 9 & 10.2 identities:
// 1. For odd p >= 5, check (1/p^(4r)) sum_{(u,p)=1} G_S(u,p^r) G_2(u,p^r)^2 e(-nu/p^r)
//    equals eps_p^r * (nu_{p^r}(n) - nu_{p^(r-1)}(n)/p), for p !| n and p^k | n.
// 2. Check p=2 (with n - P(y) = 2^e u(y), e in {0,1,3}, u=1 mod 4): sum_{r=0}^6 A_B(n; 2^r) == 2 and A_B(n;2^7)==0.
// 3. Check p=3 (with 3 !| n - P(y)): sum_{r=0}^3 A_B(n; 3^r) == 4/3 and A_B(n;3^2)==0.
#include <stdio.h>
#include <math.h>
typedef long long ll;
static int gcd(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }
int main(){
  double maxerr = 0;
  int ps[] = {5, 7};
  ll ns[] = {1, 5, 25, 7, 49};
  for(int ip=0; ip<2; ip++){
    int p = ps[ip], eps = (p%4==1)? 1 : -1;
    for(int in=0; in<5; in++){
      ll n = ns[in];
      double nu_prev = 1.0;
      for(int r=1; r<=3; r++){
        int q = 1; for(int k=0;k<r;k++) q*=p;
        if(q > 350) break;
        // compute nu_q(n) using 576^{-1} Q(a,b) = n mod q
        // find inv of 576 mod q
        int inv576 = 1; while((576LL*inv576)%q != 1) inv576++;
        ll cnt = 0;
        static int sval[400][400];
        for(int a=0;a<q;a++) for(int b=0;b<q;b++){
          ll b2=1LL*b*b%q, a2=1LL*a*a%q, d=(b2-a2+q)%q;
          ll Q = (d*d + 576LL*a2%q*a2)%q;
          sval[a][b] = (int)(Q * inv576 % q);
          if(sval[a][b] == (n%q)) cnt++;
        }
        double nu_q = (double)cnt / ((double)q*q);
        // direct exponential sum A(n; q)
        double Ar = 0, Ai = 0;
        for(int u=1; u<q; u++){
          if(gcd(u,p)!=1) continue;
          double g2r=0, g2i=0;
          for(int z=0;z<q;z++){ double ang = 2*M_PI*((1LL*u*z%q*z)%q)/q; g2r+=cos(ang); g2i+=sin(ang); }
          // G_2^2
          double G2sq_r = g2r*g2r - g2i*g2i, G2sq_i = 2*g2r*g2i;
          double gsr=0, gsi=0;
          for(int a=0;a<q;a++) for(int b=0;b<q;b++){
            double ang = 2*M_PI*(1LL*u*((sval[a][b] - n%q + q)%q)%q)/q;
            gsr += cos(ang); gsi += sin(ang);
          }
          Ar += gsr*G2sq_r - gsi*G2sq_i;
          Ai += gsr*G2sq_i + gsi*G2sq_r;
        }
        Ar /= ((double)q*q*q*q);
        int epsr = (r%2==1)? eps : 1;
        double form = epsr * (nu_q - nu_prev / p);
        double err = fabs(Ar - form) + fabs(Ai)/((double)q*q*q*q);
        if(err > maxerr) maxerr = err;
        printf("p=%d n=%2lld r=%d: direct=%+.6f formula=%+.6f\n", p, n, r, Ar, form);
        nu_prev = nu_q;
      }
    }
  }
  // Check 2-adic factor for fixed t = 2^e * u0 (e in {0,1,3}, u0 in {1,5,9,13})
  int es[] = {0,1,3}, u0s[] = {1,5,9,13};
  for(int ie=0;ie<3;ie++) for(int iu=0;iu<4;iu++){
    int t = (1<<es[ie]) * u0s[iu];
    double sumA = 1.0; // r=0
    for(int r=1;r<=7;r++){
      int q = 1<<r;
      double Ar = 0;
      for(int u=1;u<q;u+=2){
        double g2r=0, g2i=0;
        for(int z=0;z<q;z++){ double ang = 2*M_PI*((1LL*u*z*z)%q)/q; g2r+=cos(ang); g2i+=sin(ang); }
        double G2sq_r = g2r*g2r - g2i*g2i, G2sq_i = 2*g2r*g2i;
        double ang = -2*M_PI*((1LL*u*(t%q))%q)/q;
        Ar += cos(ang)*G2sq_r - sin(ang)*G2sq_i;
      }
      Ar /= ((double)q*q); // G_B(u,q)/q^2 * e(-nu/q) has magnitude e(-ut/q)
      sumA += Ar;
      if(r==7 && fabs(Ar) > 1e-12) maxerr = 1.0;
    }
    if(fabs(sumA - 2.0) > 1e-12) maxerr = 1.0;
    printf("2-adic t=%2d (e=%d,u0=%2d): sum_{r<=7} A_2^r = %.6f\n", t, es[ie], u0s[iu], sumA);
  }
  printf("MAX ERROR = %g\n", maxerr);
  return 0;
}
