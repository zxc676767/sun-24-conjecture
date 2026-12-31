// Vertical moments: fixed prime p, over all (h,k) with h,k != 0, of N_p(h,k)/sqrt(p)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
int main(int argc,char**argv){
  if(argc<2){ fprintf(stderr,"usage: %s p [n]\n",argv[0]); return 1; }
  ll p = atoll(argv[1]); ll n = argc>2? atoll(argv[2]) : 10000000019LL;
  int *sq=malloc(sizeof(int)*p); for(ll x=0;x<p;x++) sq[x]=-1; for(ll x=0;x<=p/2;x++) sq[x*x%p]=(int)x;
  double *cs=malloc(sizeof(double)*p); for(ll j=0;j<p;j++) cs[j]=cos(2*M_PI*(double)j/p);
  ll m=(576%p)*(n%p)%p;
  // list points
  ll *pa=malloc(sizeof(ll)*8*p), *pb=malloc(sizeof(ll)*8*p); ll np=0;
  for(ll a=0;a<p;a++){ ll A=a*a%p; ll D=((m-576*A%p*A)%p+p)%p; int s=sq[D]; if(s<0) continue;
    ll Bs[2]={(A+s)%p,(A-s+p)%p}; int nb=(s==0)?1:2;
    for(int t=0;t<nb;t++){ int r=sq[Bs[t]]; if(r<0) continue; ll bb[2]={r,(p-r)%p}; int nbb=(r==0)?1:2;
      for(int u=0;u<nbb;u++){ pa[np]=a; pb[np]=bb[u]; np++; } } }
  double M[9]={0}; ll cnt=0;
  for(ll h=1;h<p;h++) for(ll k=1;k<p;k++){
    double v=0; for(ll i=0;i<np;i++) v+=cs[(h*pa[i]+k*pb[i])%p];
    v/=sqrt((double)p); double w=1; for(int e=1;e<=8;e++){ w*=v; M[e]+=w; } cnt++; }
  printf("p=%lld points=%lld  moments:",p,np);
  for(int e=1;e<=8;e++) printf(" m%d=%.3f",e,M[e]/cnt);
  printf("\n");
  return 0;
}
