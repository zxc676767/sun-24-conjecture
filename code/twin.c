// Twin problem: which n <= X are NOT a^4 + b^4 + z^2 + w^2 ?
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long X = argc>1? atol(argv[1]) : 10000000;
  char *s2 = calloc(X+1,1);     // sum of two squares
  for(long z=0;z*z<=X;z++) for(long w=z; z*z+w*w<=X; w++) s2[z*z+w*w]=1;
  char *ok = calloc(X+1,1);
  long q[200]; int nq=0; for(long a=0;a*a*a*a<=X;a++) q[nq++]=a*a*a*a;
  for(int i=0;i<nq;i++) for(int j=i;j<nq;j++){ long t=q[i]+q[j]; if(t>X) break;
    for(long n=t;n<=X;n++) if(s2[n-t]) ok[n]=1; }
  long cnt=0, last=0;
  for(long n=0;n<=X;n++) if(!ok[n]){ cnt++; last=n; if(cnt<=60) printf("%ld ",n); }
  printf("\n#exceptions<=%ld: %ld, largest %ld\n",X,cnt,last);
  // exceptions by 16-power-free part pattern
  return 0;
}
