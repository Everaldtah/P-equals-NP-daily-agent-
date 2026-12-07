// SA over hole-rotation-invariant read-once BPs for the T-part (3 roots T_k: b_k=c_k=d_k=0, 9 vars b,c,d x 3 holes)
// O orbits of 3 nodes; node (o,r) = 3*o+r; roots = orbit 0. usage: tsym_sa O iters seed
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int O, N, A = 12; int ax_pos[12], ax_neg[12], axrot[12];
int pt[1024], proot[1024], npts;
int qo[32], co[32][2]; // orbit rep: query var, child code: 0..: (o'*3+r') node with o'>o ; >=1000: sink 1000+a
int q[96], ch[96][2], rootknown[3];
static unsigned long long rs;
static inline unsigned rnd(){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (unsigned)(rs >> 11); }
static inline int rotv(int v, int r){ return (v / 3) * 3 + (v % 3 + r) % 3; }
static inline int fals(int p, int a){ return ((p & ax_pos[a]) == 0) && ((p & ax_neg[a]) == ax_neg[a]); }
void build(){
  for (int o = 0; o < O; o++) for (int r = 0; r < 3; r++){
    int v = 3 * o + r; q[v] = rotv(qo[o], r);
    for (int b = 0; b < 2; b++){ int c = co[o][b];
      if (c >= 1000){ int a = c - 1000; for (int t = 0; t < r; t++) a = axrot[a]; ch[v][b] = N + a; }
      else ch[v][b] = (c / 3) * 3 + (c % 3 + r) % 3; }
  }
}
int cost(){
  build(); int c = 0;
  for (int i = 0; i < npts; i++){ int v = proot[i], p = pt[i]; while (v < N) v = ch[v][(p >> q[v]) & 1]; if (!fals(p, v - N)) c++; }
  int anc[96], reach[96];
  for (int v = 0; v < N; v++){ anc[v] = v < 3 ? rootknown[v] : 0; reach[v] = v < 3; }
  for (int v = 0; v < N; v++){ if (!reach[v]) continue; if (anc[v] >> q[v] & 1) c += 3;
    for (int b = 0; b < 2; b++){ int t = ch[v][b]; if (t < N){ anc[t] |= anc[v] | (1 << q[v]); reach[t] = 1; } } }
  return c;
}
int randchild(int o){ int nn = 3 * (O - o - 1); int t = rnd() % (nn + A); return t < nn ? 3 * (o + 1) + t : 1000 + (t - nn); }
int main(int argc, char **argv){
  O = atoi(argv[1]); N = 3 * O; long iters = atol(argv[2]); rs = 88172645463325252ULL ^ (unsigned long long)atol(argv[3]) * 2654435761ULL;
  int P = 3, H = 3, a = 0;
  for (int i = 0; i < P; i++){ ax_pos[a] = 0; ax_neg[a] = 0; for (int k = 0; k < H; k++) ax_pos[a] |= 1 << (i * H + k); axrot[a] = a; a++; }
  int hid[3][3][3];
  for (int k = 0; k < H; k++) for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++){ ax_pos[a] = 0; ax_neg[a] = (1 << (i * H + k)) | (1 << (j * H + k)); hid[k][i][j] = a; a++; }
  for (int k = 0; k < H; k++) for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) axrot[hid[k][i][j]] = hid[(k + 1) % 3][i][j];
  npts = 0;
  for (int k = 0; k < 3; k++){ rootknown[k] = 0; for (int i = 0; i < P; i++) rootknown[k] |= 1 << (i * H + k);
    for (int p = 0; p < 512; p++) if (!(p & rootknown[k])){ pt[npts] = p; proot[npts] = k; npts++; } }
  // root T_1 = node 0 (r=0); check rot maps T_1 known set to T_2: rot by 1 maps hole 0 -> hole 1. ok.
  for (int o = 0; o < O; o++){ qo[o] = rnd() % 9; co[o][0] = randchild(o); co[o][1] = randchild(o); }
  int cur = cost(), best = cur; double T0 = 3.0, T1 = 0.1;
  for (long it = 0; it < iters; it++){
    double temp = T0 * pow(T1 / T0, (double)it / iters);
    int o = rnd() % O, kind = rnd() % 3, old;
    int *slot = kind == 0 ? &qo[o] : &co[o][kind - 1]; old = *slot;
    *slot = kind == 0 ? (int)(rnd() % 9) : randchild(o);
    int c2 = cost();
    if (c2 <= cur || exp((cur - c2) / temp) * 4294967296.0 > (double)rnd()) cur = c2; else *slot = old;
    if (cur < best){ best = cur; fprintf(stderr, "it %ld best %d\n", it, best); }
    if (cur == 0){ build(); printf("FOUND O=%d\n", O);
      for (int v = 0; v < N; v++){ printf("n%d q%d", v, q[v]); for (int b = 0; b < 2; b++){ if (ch[v][b] < N) printf(" n%d", ch[v][b]); else printf(" s%d", ch[v][b] - N); } printf("\n"); }
      return 0; }
  }
  printf("NOTFOUND best %d\n", best); return 0;
}
