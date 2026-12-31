// Compare error statistics over many n for three thin sets S in the (x,y)-plane:
//   disk  : x^2+y^2 <= sqrt(n)
//   box   : |x|,|y| <= n^{1/4}
//   random: fixed pseudo-random set of ~4 sqrt(N0) lattice points in the disk of radius sqrt(N0)
// count C_S(n) = sum_{(x,y) in S} r2(n - x^2 - y^2), main = |S| r4(n)/(pi n) (uniformity of beta on disk).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64;
static u64 st=88172645463325252ULL; static u64 rnd(){ st^=st<<13; st^=st>>7; st^=st<<17; return st; }
long sigma(long n){ long s=0; for(long d=1;d*d<=n;d++) if(n%d==0){ s+=d; if(d*d!=n) s+=n/d; } return s; }
int main(int argc,char**argv){
  if(argc<3){ fprintf(stderr,"usage: %s N0 K\n",argv[0]); return 1; }
  long N0 = atol(argv[1]); int K = atoi(argv[2]);
  long NM = N0 + 2*K + 10;
  int *r2 = calloc(NM+1,sizeof(int)); long R=(long)sqrt((double)NM)+1;
  for(long x=-R;x<=R;x++) for(long y=-R;y<=R;y++){ long s=x*x+y*y; if(s<=NM) r2[s]++; }
  long X=(long)pow((double)N0,0.25); long H=(long)sqrt((double)N0);
  // random set: same size as box
  long NS=(2*X+1)*(2*X+1); long *rs=malloc(sizeof(long)*NS); long got=0; double rad=sqrt((double)N0)*0.999;
  while(got<NS){ long x=(long)(rnd()%(2*(u64)rad+1))-(long)rad, y=(long)(rnd()%(2*(u64)rad+1))-(long)rad; if((double)(x*x+y*y)<=rad*rad) rs[got++]=x*x+y*y; }
  long ndisk=0; for(long x=-H;x<=H;x++) for(long y=-H;y<=H;y++) if(x*x+y*y<=H) ndisk++;
  double sd[3]={0},sm[3]={0},sr[3]={0}; int cnt=0;
  for(int k=0;k<K;k++){ long n=N0+2*k+1; // odd n
    double r4 = 8.0*sigma(n); // n odd: r4 = 8 sigma(n)
    double c[3]={0,0,0};
    for(long h=0;h<=H;h++) c[0]+= (double)r2[h]*r2[n-h];
    for(long x=-X;x<=X;x++) for(long y=-X;y<=X;y++) c[1]+=r2[n-x*x-y*y];
    for(long i=0;i<NS;i++) c[2]+=r2[n-rs[i]];
    double m[3]; m[0]=ndisk*r4/(M_PI*n); m[1]=NS*r4/(M_PI*n); m[2]=NS*r4/(M_PI*n);
    for(int j=0;j<3;j++){ double e=c[j]-m[j]; sd[j]+=e*e/m[j]; sm[j]+=e/m[j]; sr[j]+=(e/m[j])*(e/m[j]); }
    cnt++; }
  const char* nm[3]={"disk  ","box   ","random"};
  printf("N0=%ld #n=%d  X=n^1/4=%ld  |box|=%ld |disk|=%ld\n",N0,cnt,X,NS,ndisk);
  for(int j=0;j<3;j++) printf(" %s  rms(E/sqrt(M))=%.2f   mean(E/M)=%+.4f  rms(E/M)=%.4f\n",nm[j],sqrt(sd[j]/cnt),sm[j]/cnt,sqrt(sr[j]/cnt));
  return 0;
}
