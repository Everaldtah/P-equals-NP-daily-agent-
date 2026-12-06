// C port of tools/width_sat.py: width-w resolution saturation with forward subsumption for Cls(Ring k m) s t.
// usage: width_sat k m w s t   -> prints EMPTY (refutation exists) or SATURATED (no width-w refutation)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXW 8
typedef struct { short n; short l[MAXW]; } Cl;
Cl *C; int nc=0, cap=0;
int **occ; int *occn, *occc; int NL;
int K,Mm,W;
static int lit(int x,int b){return 2*x+(b?0:1);} // 2x = positive, 2x+1 = negative
static int neg(int l){return l^1;}
// hash set of clauses
#define HS (1<<24)
int *hs;
static unsigned hsh(const Cl*c){unsigned h=2166136261u;for(int i=0;i<c->n;i++){h^=c->l[i]+1;h*=16777619u;}h^=c->n;return h;}
static int eq(const Cl*a,const Cl*b){if(a->n!=b->n)return 0;for(int i=0;i<a->n;i++)if(a->l[i]!=b->l[i])return 0;return 1;}
static int subset(const Cl*d,const Cl*c){int i=0,j=0;while(i<d->n&&j<c->n){if(d->l[i]==c->l[j]){i++;j++;}else if(d->l[i]>c->l[j])j++;else return 0;}return i==d->n;}
static void occadd(int l,int id){if(occn[l]==occc[l]){occc[l]=occc[l]?occc[l]*2:16;occ[l]=realloc(occ[l],occc[l]*sizeof(int));}occ[l][occn[l]++]=id;}
static int add(Cl*c){
  unsigned h=hsh(c)&(HS-1);
  while(hs[h]>=0){if(eq(&C[hs[h]],c))return 0;h=(h+1)&(HS-1);}
  for(int i=0;i<c->n;i++){int l=c->l[i];for(int k=0;k<occn[l];k++){Cl*d=&C[occ[l][k]];if(d->n<=c->n&&subset(d,c))return 0;}}
  if(nc==cap){cap=cap?cap*2:1024;C=realloc(C,cap*sizeof(Cl));}
  C[nc]=*c; hs[h]=nc; for(int i=0;i<c->n;i++)occadd(c->l[i],nc); nc++; return 1;
}
static void sortc(Cl*c){for(int i=1;i<c->n;i++){short x=c->l[i];int j=i-1;while(j>=0&&c->l[j]>x){c->l[j+1]=c->l[j];j--;}c->l[j+1]=x;}
  int k=0;for(int i=0;i<c->n;i++)if(k==0||c->l[k-1]!=c->l[i])c->l[k++]=c->l[i];c->n=k;}
int main(int argc,char**argv){
  K=atoi(argv[1]);Mm=atoi(argv[2]);W=atoi(argv[3]);int s=atoi(argv[4]),t=atoi(argv[5]);
  int n=K*Mm; NL=2*n; occ=calloc(NL,sizeof(int*));occn=calloc(NL,sizeof(int));occc=calloc(NL,sizeof(int));
  hs=malloc(HS*sizeof(int));memset(hs,-1,HS*sizeof(int));
  Cl c; c.n=1;c.l[0]=lit(s,1);add(&c); c.n=1;c.l[0]=lit(t,0);add(&c);
  int nb[400][3],nn[400];
  for(int v=0;v<n;v++){nn[v]=0;nb[v][nn[v]++]=(v/Mm)*Mm+(v%Mm+1)%Mm;
    if((v%Mm)%2==0&&v/Mm+1<K)nb[v][nn[v]++]=v+Mm;
    if((v%Mm)%2==1&&1<=v/Mm)nb[v][nn[v]++]=v-Mm;}
  for(int v=0;v<n;v++){c.n=0;c.l[c.n++]=lit(v,0);for(int i=0;i<nn[v];i++)c.l[c.n++]=lit(nb[v][i],1);sortc(&c);add(&c);}
  for(int v=0;v<n;v++){c.n=0;c.l[c.n++]=lit(v,1);for(int i=0;i<nn[v];i++)c.l[c.n++]=lit(nb[v][i],0);sortc(&c);add(&c);}
  long qi=0; time_t t0=time(0);
  while(qi<nc){
    Cl a=C[qi++];
    for(int i=0;i<a.n;i++){int l=a.l[i],nl=neg(l);
      for(int k=0;k<occn[nl];k++){Cl b=C[occ[nl][k]]; Cl r; r.n=0; int bad=0;
        for(int x=0;x<a.n;x++)if(a.l[x]!=l)r.l[r.n++]=a.l[x];
        for(int x=0;x<b.n;x++)if(b.l[x]!=nl){ if(r.n>=MAXW){bad=1;break;} r.l[r.n++]=b.l[x];}
        if(bad)continue; sortc(&r); if(r.n>W)continue;
        for(int x=1;x<r.n;x++)if((r.l[x]^1)==r.l[x-1]){bad=1;break;} if(bad)continue;
        if(add(&r)&&r.n==0){printf("EMPTY after %d clauses, %ld s\n",nc,time(0)-t0);return 0;}
      }}
    if(qi%200000==0){fprintf(stderr,"%ld %d %ld s\n",qi,nc,time(0)-t0);}
  }
  printf("SATURATED without empty clause: %d clauses, %ld s\n",nc,time(0)-t0);
}
