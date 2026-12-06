// L-lib-26035: least decision tree (leaves) for "find an all-equal clause" over 17 vars.
// state = base-3 digits per var: 0 unassigned, 1 false, 2 true. L[idx] = min leaves (255 = impossible).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define NV 17
static int CL[18][3]={{1,3,4},{6,8,10},{13,14,8},{13,16,19},{13,21,23},{16,5,24},{27,11,15},{4,16,7},{29,18,1},{24,30,22},{25,15,3},{31,22,24},{19,15,17},{8,12,5},{27,9,32},{1,21,28},{32,11,26},{20,15,13}};
static uint8_t *L; static uint32_t P3[NV+1];
static int leafclause(const int *d, int *e){
  for(int c=0;c<18;c++){ int v0=-1,ok=1;
    for(int p=0;p<3;p++){ int code=CL[c][p], v=code/2, s=code%2; if(!d[v]){ok=0;break;} int val=(d[v]==2)^s; if(v0<0)v0=val; else if(val!=v0){ok=0;break;} }
    if(ok){ if(e)*e=v0; return c; } }
  return -1; }
int main(int argc,char**argv){
  P3[0]=1; for(int i=1;i<=NV;i++)P3[i]=P3[i-1]*3;
  uint32_t N=P3[NV]; L=malloc(N); if(!L)return 1;
  int d[NV];
  for(int64_t idx=N-1; idx>=0; idx--){
    uint32_t t=idx; for(int i=0;i<NV;i++){d[i]=t%3;t/=3;}
    if(leafclause(d,NULL)>=0){L[idx]=1;continue;}
    int best=255;
    for(int v=0;v<NV;v++) if(!d[v]){ int a=L[idx+P3[v]], b=L[idx+2*P3[v]]; if(a<255&&b<255&&a+b<best) best=a+b; }
    L[idx]=best;
  }
  printf("min leaves at root: %d\n", L[0]); fflush(stdout);
  // reconstruct tree: BFS order with children indices increasing; output nodes
  FILE*f=fopen(argc>1?argv[1]:"tree.txt","w");
  // iterative: queue of states
  uint32_t *q=malloc(sizeof(uint32_t)*4096); int qn=0,qh=0; q[qn++]=0;
  int next=1;
  while(qh<qn){ uint32_t idx=q[qh++]; uint32_t t=idx; for(int i=0;i<NV;i++){d[i]=t%3;t/=3;}
    int e; int c=leafclause(d,&e);
    if(c>=0){ fprintf(f,"L %d %d\n",c,e); continue; }
    int bv=-1,best=255; for(int v=0;v<NV;v++) if(!d[v]){ int a=L[idx+P3[v]], b=L[idx+2*P3[v]]; if(a<255&&b<255&&a+b<best){best=a+b;bv=v;} }
    fprintf(f,"N %d %d %d\n",bv,next,next+1); next+=2;
    q[qn++]=idx+P3[bv]; q[qn++]=idx+2*P3[bv];
  }
  fclose(f); printf("nodes %d\n",qn); return 0; }
