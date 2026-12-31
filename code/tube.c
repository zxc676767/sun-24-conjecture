// Tube count on S^3: N(H)=sum_{h<=H} r2(h) r2(n-h), main M=r4(n)*(H+1/2)/n.
// Print E=N-M normalized several ways, for H=n^theta on a grid, several n.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc,char**argv){
  long NMAX = argc>1? atol(argv[1]) : 200000;
  int K = argc>2? atoi(argv[2]) : 6;
  int *r2 = calloc(NMAX+1,sizeof(int)); long R=(long)sqrt((double)NMAX)+1;
  for(long x=-R;x<=R;x++) for(long y=-R;y<=R;y++){ long s=x*x+y*y; if(s<=NMAX) r2[s]++; }
  double th[]={0.40,0.45,0.50,0.55,0.60,0.70,0.80,0.90};
  printf("theta: ");
  for(int t=0;t<8;t++) printf("  %5.2f        ",th[t]);
  printf("\n");
  for(int k=0;k<K;k++){
    long n = NMAX - 1 - 2*k*7919; // assorted odd n
    double r4=0; for(long h=0;h<=n;h++) r4+=(double)r2[h]*r2[n-h];
    printf("n=%ld (n%%4=%ld) r4/8n=%.3f\n  E/sqrt(n): ",n,n%4,r4/(8.0*n));
    double cum=0; long h=0; double Es[8],Ms[8];
    for(int t=0;t<8;t++){ long H=(long)pow((double)n,th[t]); while(h<=H){ cum+=(double)r2[h]*r2[n-h]; h++; }
      double M=r4*(H+0.5)/n; Es[t]=cum-M; Ms[t]=M; printf(" %+7.3f",Es[t]/sqrt((double)n)); }
    printf("\n  E/sqrt(M): ");
    for(int t=0;t<8;t++) printf(" %+7.2f",Es[t]/sqrt(Ms[t]));
    printf("\n  E/M      : ");
    for(int t=0;t<8;t++) printf(" %+7.4f",Es[t]/Ms[t]);
    printf("\n");
  }
  free(r2);
  return 0;
}
