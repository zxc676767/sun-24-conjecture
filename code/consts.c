#include <stdio.h>
#include <math.h>
int main(){ int c=0; for(int a=0;a<24;a++) for(int b=0;b<24;b++) if((b*b-a*a)%24==0) c++;
  printf("admissible pairs mod 24: %d/576 = %.6f (5/24=%.6f)\n",c,c/576.0,5/24.0);
  int N=2000000; double s=0; for(int i=0;i<N;i++){ double u=(i+0.5)/N; s+=sqrt(u*u+24*sqrt(1-u*u*u*u))-u; } s/=N;
  printf("integral=%.6f  kappa=(5/24)*I=%.6f\n",s,5.0/24*s);
  // C_crit at rho=1/3, sigma=4.815
  double rho=1.0/3, sig=4.815, S=rho*sig; double I=0; // int_1^S dt/sqrt(t(t-1)) = 2 acosh(sqrt(S))
  I=2*acosh(sqrt(S)); printf("s=%.4f int=%.5f Ccrit=%.4f\n",S,I,I/log(sig/2));
  return 0; }
