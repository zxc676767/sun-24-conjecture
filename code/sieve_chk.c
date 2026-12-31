// Verify the half-dimensional sieve (kappa=1/2, beta=1) ODE system:
//   (sqrt(s) F(s))' = (1/2) s^(-1/2) f(s-1)
//   (sqrt(s) f(s))' = (1/2) s^(-1/2) F(s-1)
// with F(s) = 2*sqrt(exp(gamma)/(pi*s)) on (0,2] and f(s) = 0 on (0,1].
// Check whether F(s) -> 1 and f(s) -> 1 as s -> infinity.
#include <stdio.h>
#include <math.h>
int main(){
  const double gam = 0.5772156649015328606;
  const double C0 = 2.0 * sqrt(exp(gam) / M_PI);
  const int N = 10000; // steps per unit interval
  const int SMAX = 16;
  static double F[160005], f[160005]; // index i corresponds to s = i / (double)N
  for(int i=1;i<=2*N;i++){
    double s = (double)i / N;
    F[i] = C0 / sqrt(s);
    if(i <= N) f[i] = 0.0;
    else f[i] = (C0 / sqrt(s)) * acosh(sqrt(s)); // (1/2) int_1^s dt/sqrt(t(t-1)) = acosh(sqrt(s))
  }
  // integrate from i = 2*N to SMAX*N using trapezoidal rule on G(s)=sqrt(s)F(s), g(s)=sqrt(s)f(s)
  double G = sqrt(2.0)*F[2*N], g = sqrt(2.0)*f[2*N];
  for(int i=2*N;i<SMAX*N;i++){
    double s0 = (double)i/N, s1 = (double)(i+1)/N, h = 1.0/N;
    double dG0 = 0.5 * f[i-N] / sqrt(s0);
    double dg0 = 0.5 * F[i-N] / sqrt(s0);
    double dG1 = 0.5 * f[i+1-N] / sqrt(s1);
    double dg1 = 0.5 * F[i+1-N] / sqrt(s1);
    G += 0.5*h*(dG0 + dG1);
    g += 0.5*h*(dg0 + dg1);
    F[i+1] = G / sqrt(s1);
    f[i+1] = g / sqrt(s1);
  }
  for(int s=1;s<=SMAX;s++) printf("s=%2d: F(s)=%.8f  f(s)=%.8f\n", s, F[s*N], f[s*N]);
  return 0;
}
