// Test the newly derived identity for Nhat_d(h,k) for odd d with gcd(d, 6*h*k*n) = 1:
//   Nhat_d(h,k) = (1/d) sum_{lambda in (Z/d)^x} (lambda/d) *
//                 sum_{w,t in (Z/d)^x} e_d( n*t + inv4*B_lam*w^2*inv(t) + inv4*A_lam*inv(w) )
// where A_lam = h^2 + k^2*inv(lam), B_lam = 1 + 2*lam + 577*lam^2.
#include <stdio.h>
#include <math.h>
typedef long long ll;
static int gcd(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }
static int jacobi(int a, int n){ // odd n > 0
  a %= n; if(a < 0) a += n;
  int t = 1;
  while(a != 0){
    while((a & 1) == 0){ a >>= 1; int r = n & 7; if(r == 3 || r == 5) t = -t; }
    int tmp = a; a = n; n = tmp;
    if((a & 3) == 3 && (n & 3) == 3) t = -t;
    a %= n;
  }
  return (n == 1) ? t : 0;
}
int main(){
  int ds[] = {5, 7, 11, 13, 17, 25, 49, 121, 35, 77};
  int hs[][2] = {{1,1},{1,2},{2,3},{3,4}};
  ll n = 2;
  double maxerr = 0;
  for(int id=0; id<10; id++){
    int d = ds[id];
    if(gcd(d, 6) != 1 || gcd(d, (int)(n%d)) != 1) continue;
    static int inv[200];
    for(int x=0;x<d;x++){ inv[x]=0; if(gcd(x,d)==1){ for(int y=1;y<d;y++) if((x*y)%d==1){inv[x]=y;break;} } }
    int inv4 = inv[4%d];
    for(int ih=0; ih<4; ih++){
      int h = hs[ih][0], k = hs[ih][1];
      if(gcd(h,d)!=1 || gcd(k,d)!=1) continue;
      // Direct Nhat_d(h,k)
      double dir = 0;
      ll m = (576LL * n) % d;
      for(int a=0;a<d;a++) for(int b=0;b<d;b++){
        ll a2=1LL*a*a%d, b2=1LL*b*b%d, diff=(b2-a2+d)%d;
        ll Q = (diff*diff + 576LL*a2%d*a2)%d;
        if(Q == m) dir += cos(2*M_PI*((h*a + k*b)%d)/d);
      }
      // Formula
      double form_r = 0, form_i = 0;
      for(int lam=1; lam<d; lam++){
        if(!inv[lam]) continue;
        int jac = jacobi(lam, d);
        ll Alam = (1LL*h*h + 1LL*k*k*inv[lam]) % d;
        ll Blam = (1 + 2LL*lam + 577LL*lam*lam) % d;
        for(int w=1; w<d; w++){
          if(!inv[w]) continue;
          ll w2 = 1LL*w*w%d;
          ll term3 = inv4 * Alam % d * inv[w] % d;
          for(int t=1; t<d; t++){
            if(!inv[t]) continue;
            ll ph = (n%d * t + inv4 * Blam % d * w2 % d * inv[t] + term3) % d;
            double ang = 2*M_PI*ph/d;
            form_r += jac * cos(ang);
            form_i += jac * sin(ang);
          }
        }
      }
      form_r /= d; form_i /= d;
      double err = fabs(dir - form_r) + fabs(form_i);
      if(err > maxerr) maxerr = err;
      printf("d=%2d (h,k)=(%d,%d): direct=%+10.5f  formula=%+10.5f (im=%+.1e)  err=%.2e\n",
             d, h, k, dir, form_r, form_i, err);
    }
  }
  printf("MAX ERROR = %g\n", maxerr);
  return 0;
}
