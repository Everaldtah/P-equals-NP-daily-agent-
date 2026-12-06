// backtracking: complete out-degree-3 digraph (one added arc per vertex) avoiding disjoint infinite walks from 3,5
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#define n 18
int N0[n][2]={{1,9},{2,11},{3,4},{4,12},{5,14},{6,7},{7,15},{0,8},{0,17},{1,10},{1,2},{2,3},{4,13},{4,5},{5,6},{7,16},{7,8},{0,1}};
int adj[n][4],deg[n];
long long nodes=0;
int lassoB(unsigned banned){ // can 5 reach a cycle avoiding banned
  unsigned alive=((1u<<n)-1)&~banned; int ch=1;
  while(ch){ch=0;for(int v=0;v<n;v++) if(alive>>v&1){int ok=0;for(int k=0;k<deg[v];k++) if(alive>>adj[v][k]&1){ok=1;break;} if(!ok){alive&=~(1u<<v);ch=1;}}}
  return alive>>5&1;
}
unsigned seenset[1<<16]; // tiny cache not used
int dfs(int v,unsigned onp){
  for(int k=0;k<deg[v];k++){int w=adj[v][k];
    if(onp>>w&1){ if(lassoB(onp)) return 1; }
    else if(w!=5){ if(dfs(w,onp|1u<<w)) return 1; }
  }
  return 0;
}
int order[n];
time_t t0;
void rec(int i){
  nodes++;
  if((nodes&0xfffff)==0){fprintf(stderr,"nodes %lld t=%ld depth %d\n",nodes,time(0)-t0,i);}
  if(dfs(3,1u<<3)) return;
  if(i==n){printf("CEX:");for(int v=0;v<n;v++)printf(" %d>%d",v,adj[v][2]);printf("\n");fflush(stdout);exit(0);}
  int v=order[i];
  for(int x=0;x<n;x++){ if(x==v||x==adj[v][0]||x==adj[v][1]) continue;
    adj[v][2]=x;deg[v]=3; rec(i+1); deg[v]=2;}
}
int main(int argc,char**argv){
  for(int v=0;v<n;v++){adj[v][0]=N0[v][0];adj[v][1]=N0[v][1];deg[v]=2;}
  for(int i=0;i<n;i++) order[i]=atoi(argv[1+i]);
  t0=time(0); rec(0); printf("NO CEX, nodes %lld, %ld s\n",nodes,time(0)-t0);
}
