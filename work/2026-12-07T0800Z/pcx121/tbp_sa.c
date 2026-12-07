// SA over read-once branching programs with R roots for PHP-like search problems.
// mode T: 3 roots (T_k states over b,c,d x 3 holes, 9 vars). mode F: full PHP 4->3, 1 root, 12 vars.
// usage: tbp_sa MODE N iters seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
int MODE, N, NV, R, A; int ax_pos[32], ax_neg[32]; // bitmasks
int npts; int pt[8192], proot[8192];
int q[64], ch[64][2]; // child: <N node, >=N sink (N+a)
int rootknown[3];
static unsigned long long rs;
static inline unsigned rnd(){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (unsigned)(rs >> 11); }
static inline int fals(int p, int a){ return ((p & ax_pos[a]) == 0) && ((p & ax_neg[a]) == ax_neg[a]); }
int lo(int v){ return v + 1 > R ? v + 1 : R; }
int cost(){
  int c = 0;
  for (int i = 0; i < npts; i++){
    int v = proot[i], p = pt[i];
    while (v < N){ v = ch[v][(p >> q[v]) & 1]; }
    if (!fals(p, v - N)) c += 1;
  }
  // read-once: anc sets
  int anc[64]; for (int v = 0; v < N; v++) anc[v] = (v < R) ? rootknown[v] : 0;
  int reach[64]; for (int v = 0; v < N; v++) reach[v] = v < R;
  for (int v = 0; v < N; v++){
    if (!reach[v]) continue;
    if (anc[v] >> q[v] & 1) c += 3;
    for (int b = 0; b < 2; b++){ int t = ch[v][b]; if (t < N){ anc[t] |= anc[v] | (1 << q[v]); reach[t] = 1; } }
  }
  return c;
}
int main(int argc, char **argv){
  MODE = argv[1][0]; N = atoi(argv[2]); long iters = atol(argv[3]); rs = 88172645463325252ULL ^ (unsigned long long)atol(argv[4]) * 2654435761ULL;
  int P, H = 3;
  if (MODE == 'T'){ P = 3; R = 3; } else { P = 4; R = 1; }
  NV = P * H; A = 0;
  for (int i = 0; i < P; i++){ ax_pos[A] = 0; ax_neg[A] = 0; for (int k = 0; k < H; k++) ax_pos[A] |= 1 << (i * H + k); A++; }
  for (int k = 0; k < H; k++) for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++){ ax_pos[A] = 0; ax_neg[A] = (1 << (i * H + k)) | (1 << (j * H + k)); A++; }
  npts = 0;
  if (MODE == 'T'){
    for (int k = 0; k < 3; k++){ rootknown[k] = 0; for (int i = 0; i < P; i++) rootknown[k] |= 1 << (i * H + k);
      for (int p = 0; p < (1 << NV); p++) if (!(p & rootknown[k])){ pt[npts] = p; proot[npts] = k; npts++; } }
  } else { rootknown[0] = 0; for (int p = 0; p < (1 << NV); p++){ pt[npts] = p; proot[npts] = 0; npts++; } }
  int ntarg;
  for (int v = 0; v < N; v++){ q[v] = rnd() % NV; for (int b = 0; b < 2; b++){ ntarg = N - lo(v) + A; int t = rnd() % ntarg; ch[v][b] = t < N - lo(v) ? lo(v) + t : N + (t - (N - lo(v))); } }
  int cur = cost(), best = cur; double T0 = 2.0, T1 = 0.05;
  for (long it = 0; it < iters; it++){
    double temp = T0 * pow(T1 / T0, (double)it / iters);
    int v = rnd() % N, kind = rnd() % 3, old;
    if (kind == 0){ old = q[v]; q[v] = rnd() % NV; int c2 = cost(); if (c2 <= cur || exp((cur - c2) / temp) * 4294967296.0 > (double)rnd()){ cur = c2; } else q[v] = old; }
    else { int b = kind - 1; old = ch[v][b]; ntarg = N - lo(v) + A; int t = rnd() % ntarg; ch[v][b] = t < N - lo(v) ? lo(v) + t : N + (t - (N - lo(v)));
      int c2 = cost(); if (c2 <= cur || exp((cur - c2) / temp) * 4294967296.0 > (double)rnd()){ cur = c2; } else ch[v][b] = old; }
    if (cur < best){ best = cur; fprintf(stderr, "it %ld best %d\n", it, best); }
    if (cur == 0){
      printf("FOUND N=%d\n", N);
      for (int u = 0; u < N; u++){ printf("n%d q%d", u, q[u]); for (int b = 0; b < 2; b++){ if (ch[u][b] < N) printf(" n%d", ch[u][b]); else printf(" s%d", ch[u][b] - N);} printf("\n"); }
      return 0;
    }
  }
  printf("NOTFOUND best %d\n", best); return 0;
}
