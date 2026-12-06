// count states needing an explicit lower bound >= 3 to certify L[root] >= 52 (requirement propagation)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define NV 17
static int CL[18][3]={{1,3,4},{6,8,10},{13,14,8},{13,16,19},{13,21,23},{16,5,24},{27,11,15},{4,16,7},{29,18,1},{24,30,22},{25,15,3},{31,22,24},{19,15,17},{8,12,5},{27,9,32},{1,21,28},{32,11,26},{20,15,13}};
static uint8_t *L,*R; static uint32_t P3[NV+1];
static int leaf(const int*d){for(int c=0;c<18;c++){int v0=-1,ok=1;for(int p=0;p<3;p++){int code=CL[c][p],v=code/2,s=code%2;if(!d[v]){ok=0;break;}int val=(d[v]==2)^s;if(v0<0)v0=val;else if(val!=v0){ok=0;break;}}if(ok)return 1;}return 0;}
int main(){P3[0]=1;for(int i=1;i<=NV;i++)P3[i]=P3[i-1]*3;uint32_t N=P3[NV];L=malloc(N);R=calloc(N,1);int d[NV];
 for(int64_t idx=N-1;idx>=0;idx--){uint32_t t=idx;for(int i=0;i<NV;i++){d[i]=t%3;t/=3;}
  if(leaf(d)){L[idx]=1;continue;}int best=255;for(int v=0;v<NV;v++)if(!d[v]){int a=L[idx+P3[v]],b=L[idx+2*P3[v]];if(a+b<best)best=a+b;}L[idx]=best;}
 R[0]=52; long cnt=0,cnt3=0;
 // requirements flow to larger indices: process ascending
 for(uint32_t idx=0;idx<N;idx++){int r=R[idx]; if(r<3)continue; cnt3++;
  uint32_t t=idx;for(int i=0;i<NV;i++){d[i]=t%3;t/=3;}
  for(int v=0;v<NV;v++)if(!d[v]){uint32_t a=idx+P3[v],b=idx+2*P3[v];int la=L[a],lb=L[b];
    int ra=la<r-1?la:r-1; int rb=r-ra; if(rb>lb){rb=lb;ra=r-rb;}
    if(R[a]<ra)R[a]=ra; if(R[b]<rb)R[b]=rb;}}
 printf("states needing explicit bound >=3: %ld\n",cnt3);return 0;}
