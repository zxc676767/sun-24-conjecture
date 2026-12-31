// Horizontal test: for primes p, compute
//  ours:  N_p(h,k) = sum_{Q(a,b)=m mod p} e((ha+kb)/p),  Q=b^4-2a^2b^2+577a^4, m=576n
//  bench: G_p(h,k) = sum_{x^2+y^2=n mod p} e((hx+ky)/p)  (should be (-1/p) K(n, r/4; p), r=h^2+k^2)
// normalized by sqrt(p); report moments and partial sums with/without chi4(p).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
static ll pw(ll b, ll e, ll m){ll r=1;b%=m;if(b<0)b+=m;while(e){if(e&1)r=r*b%m;b=b*b%m;e>>=1;}return r;}
#define NF 6
int main(int argc,char**argv){
  ll X = argc>1? atoll(argv[1]) : 40000;
  ll n = argc>2? atoll(argv[2]) : 10000000019LL;
  int hs[4][2]={{1,0},{1,1},{1,2},{3,5}};
  char *comp=calloc(X+1,1);
  for(ll i=2;i*i<=X;i++) if(!comp[i]) for(ll j=i*i;j<=X;j+=i) comp[j]=1;
  int *sq=malloc(sizeof(int)*(X+1));
  double *cs=malloc(sizeof(double)*(X+1));
  ll *inv=malloc(sizeof(ll)*(X+1));
  double S1[NF]={0},S2[NF]={0},S4[NF]={0},Sc[NF]={0},Su[NF]={0}; ll cnt=0;
  double maxdiff=0;
  for(ll p=5;p<=X;p++){
    if(comp[p]) continue;
    if(p==577 || n%p==0) continue;
    for(ll x=0;x<p;x++) sq[x]=-1;
    for(ll x=0;x<=p/2;x++) sq[x*x%p]=(int)x;
    for(ll j=0;j<p;j++) cs[j]=cos(2*M_PI*(double)j/p);
    ll m=(576%p)*(n%p)%p, nn=n%p;
    double v[NF]={0};
    // ours
    for(ll a=0;a<p;a++){
      ll A=a*a%p; ll D=((m-576*A%p*A)%p+p)%p; int s=sq[D]; if(s<0) continue;
      ll Bs[2]; int nb = (s==0)?1:2; Bs[0]=(A+s)%p; Bs[1]=(A-s+p)%p;
      for(int t=0;t<nb;t++){ int r=sq[Bs[t]]; if(r<0) continue;
        int nbb = (r==0)?1:2; ll bb[2]={r,(p-r)%p};
        for(int u=0;u<nbb;u++){ ll b=bb[u];
          for(int f=0;f<4;f++) v[f]+=cs[(hs[f][0]*a+hs[f][1]*b)%p];
          v[5]+=1.0; // point count
        }
      }
    }
    v[5]-=p; // count minus p
    // bench via Kloosterman formula, (h,k)=(1,2): r=5
    { ll r=5, i4=pw(4,p-2,p); ll c=r%p*i4%p; double K=0;
      inv[1]=1; for(ll t=2;t<p;t++) inv[t]=(p-(p/t)*inv[p%t]%p)%p;
      for(ll t=1;t<p;t++){ K+=cs[((nn*t+c*inv[t])%p)]; }
      int leg = (p%4==1)?1:-1; v[4]=leg*K;
      if(p<400){ // verify directly
        double G=0; for(ll x=0;x<p;x++) for(ll y=0;y<p;y++) if((x*x+y*y)%p==nn) G+=cs[(x+2*y)%p];
        if(fabs(G-v[4])>maxdiff) maxdiff=fabs(G-v[4]);
      }
    }
    int chi=(p%4==1)?1:-1; cnt++;
    for(int f=0;f<NF;f++){ double w=v[f]/sqrt((double)p); S1[f]+=w; S2[f]+=w*w; S4[f]+=w*w*w*w; Sc[f]+=chi*w; Su[f]+=w; }
    if(((cnt & (cnt-1))==0 && cnt>=256) || p+2>X){
      printf("p<=%lld #p=%lld\n",p,cnt);
      for(int f=0;f<NF;f++){
        double m2=S2[f]/cnt;
        printf("  f%d mean=%+.3f m2=%.3f kurt=%.3f  z(sum)=%+.2f z(chi4)=%+.2f\n",f,S1[f]/cnt,m2,(S4[f]/cnt)/(m2*m2),Su[f]/sqrt(S2[f]),Sc[f]/sqrt(S2[f]));
      }
    }
  }
  printf("bench identity max diff (p<400) = %g\n",maxdiff);
  return 0;
}
