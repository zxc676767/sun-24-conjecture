// Zonal (SO2xSO2-invariant) harmonic sums on S^3:
//   a_l(n) = sum_h r2(h) r2(n-h) P_l(1-2h/n)
// Compare |a_l| with sqrt(n) (Deligne scale) and with the random-model scale.
// Also test the tube count N(H)=sum_{h<=H} r2(h)r2(n-h) vs main r4(n)*H/n.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc,char**argv){
  long n = argc>1? atol(argv[1]) : 10000019;
  int L = argc>2? atoi(argv[2]) : 300;
  int *r2 = calloc(n+1,sizeof(int));
  for(long x=-(long)sqrt((double)n)-1;x<=(long)sqrt((double)n)+1;x++) for(long y=-(long)sqrt((double)n)-1;y<=(long)sqrt((double)n)+1;y++){ long s=x*x+y*y; if(s<=n) r2[s]++; }
  double *a = calloc(L+1,sizeof(double)); double rnd=0, r4=0;
  for(long h=0;h<=n;h++){ long w = (long)r2[h]*r2[n-h]; if(!w) continue;
    double u = 1.0-2.0*h/n, p0=1, p1=u; a[0]+=w; a[1]+=w*u;
    for(int l=2;l<=L;l++){ double p2=((2*l-1)*u*p1-(l-1)*p0)/l; a[l]+=w*p2; p0=p1; p1=p2; }
    rnd += (double)w*w; r4+=w; }
  printf("n=%ld r4=%.0f sqrt(n)=%.1f random-scale sqrt(sum w^2)=%.1f\n",n,r4,sqrt((double)n),sqrt(rnd));
  double s1=0, mx=0; int cnt=0;
  for(int l=1;l<=L;l++){ double z=a[l]/sqrt((double)n); if(l<=12||l%50==0) printf(" l=%3d a_l/sqrt(n)=%+8.3f\n",l,z); s1+=fabs(z); if(fabs(z)>mx) mx=fabs(z); cnt++; }
  printf("mean|a_l|/sqrt(n)=%.3f max=%.3f (l=1..%d)\n",s1/cnt,mx,L);
  // sign/size behaviour in blocks
  for(int b=0;b<L;b+=50){ double m2=0; for(int l=b+1;l<=b+50&&l<=L;l++) m2+=a[l]*a[l]/n; printf(" block %d-%d rms=%.3f\n",b+1,b+50,sqrt(m2/50)); }
  // tube counts
  double th[4]={0.45,0.5,0.55,0.6};
  for(int t=0;t<4;t++){ long H=(long)pow((double)n,th[t]); double N=0; for(long h=0;h<=H;h++) N+=(double)r2[h]*r2[n-h];
    double M=r4*(double)H/n; printf("H=n^%.2f=%ld  N(H)=%.0f  main=%.1f  (N-M)/sqrt(M)=%+.2f\n",th[t],H,N,M,(N-M)/sqrt(M)); }
  return 0;
}
