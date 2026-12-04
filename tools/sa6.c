// sa6.c: fast simulated-annealing search for a fan-in-2 AND/OR/NOT circuit of exactly S gates computing a
// 6-input truth table T (64-bit, input bit i of row k = (k>>i)&1, as tools/ge/cgp.py). Fitness = min over gates of
// Hamming distance to T (the output may be any gate; unused gates are fine: fewer active gates is still <= S).
// Usage: sa6 T S seconds seed [n]   (n inputs <= 6, default 6; n=12: six-by-six table mode, 36 points, as mn2_sat.py). Prints "SAT op a b;..." (only gates feeding the
// output, renumbered, output = last; gefile/synth format: wires 0..n-1 inputs, n.. gates) or "NOTFOUND best=d".
// sa6m variant (compile with -DTWO): sa6m T1 T2 S secs seed: one circuit with a wire for each table (fitness = sum of
// both min distances); prints "SAT2 i j gates" with ALL S gates (wires n..), i, j the wires of T1, T2.
// env FIXED="op a b;...": a kept prefix of gates (they become free wires; S counts the new gates only).
// Build: gcc -O2 -o /tmp/sa6 tools/sa6.c -lm
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef uint64_t u64;
static u64 rs;
static inline u64 rnd(void) { rs ^= rs >> 12; rs ^= rs << 25; rs ^= rs >> 27; return (rs * 2685821657736338717ULL) >> 16; }
static int n, S;
static u64 T, T2, MASK; static int o2g;
static int op[64], ia[64], ib[64];
static u64 w[80];
static int eval(int *outg) {
    int best = 99, bg = 0;
    for (int g = 0; g < S; g++) {
        u64 a = w[ia[g]], b = w[ib[g]], v;
        v = op[g] == 0 ? (a & b) : op[g] == 1 ? (a | b) : (~a & MASK);
        w[n + g] = v;
        int d = __builtin_popcountll((v ^ T) & MASK);
        if (d < best) { best = d; bg = g; }
    }
#ifdef TWO
    { int b2 = 99, g2 = 0; for (int g = 0; g < S; g++) { int d = __builtin_popcountll((w[n + g] ^ T2) & MASK); if (d < b2) { b2 = d; g2 = g; } } o2g = g2; best += b2; }
#endif
    *outg = bg; return best;
}
static void randgate(int g) {
    int lim = n + g;
    op[g] = rnd() % 3;
    ia[g] = rnd() % lim; ib[g] = rnd() % lim;
}
int main(int argc, char **argv) {
    T = strtoull(argv[1], 0, 0);
#ifdef TWO
    T2 = strtoull(argv[2], 0, 0); argv++; argc--;
#endif
    S = atoi(argv[2]); double secs = atof(argv[3]); rs = 88172645463325252ULL ^ (u64)atoll(argv[4]) * 2654435761ULL;
    n = argc > 5 ? atoi(argv[5]) : 6;
    if (n == 12) { // 6x6 mode: wires 0..5 rows, 6..11 cols; point 6i+j has row i and col j true; target bit 6i+j of T
        MASK = (1ULL << 36) - 1;
        for (int i = 0; i < 12; i++) { u64 v = 0; for (int p = 0; p < 36; p++) if ((i < 6 && p / 6 == i) || (i >= 6 && p % 6 == i - 6)) v |= 1ULL << p; w[i] = v; }
    } else {
    int P = 1 << n; MASK = P == 64 ? ~0ULL : ((1ULL << P) - 1);
    for (int i = 0; i < n; i++) { u64 v = 0; for (int k = 0; k < P; k++) if ((k >> i) & 1) v |= 1ULL << k; w[i] = v; }
    }
    { // env FIXED="op a b;..." : kept prefix gates (wires n..), become extra free input wires; S counts new gates only
      char *fx = getenv("FIXED");
      while (fx && *fx) {
        char opn[8]; int a = 0, b = 0, used = 0;
        if (sscanf(fx, " %7s %d %n", opn, &a, &used) < 2) break;
        fx += used; if (opn[0] != 'n') { sscanf(fx, "%d%n", &b, &used); fx += used; }
        w[n] = opn[0] == 'a' ? (w[a] & w[b]) : opn[0] == 'o' ? (w[a] | w[b]) : (~w[a] & MASK); n++;
        while (*fx == ' ' || *fx == ';') fx++;
      }
    }
    clock_t t0 = clock(); int gbest = 99; long it = 0;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
        for (int g = 0; g < S; g++) randgate(g);
        int og; int cur = eval(&og);
        double temp = 2.0; long steps = 2000000;
        for (long s = 0; s < steps; s++, it++) {
            int g = rnd() % S; int so = op[g], sa = ia[g], sb = ib[g];
            int r = rnd() % 3, lim = n + g;
            if (r == 0) op[g] = rnd() % 3; else if (r == 1) ia[g] = rnd() % lim; else ib[g] = rnd() % lim;
            int o2; int f = eval(&o2);
            double t = temp * (1.0 - (double)s / steps) + 0.05;
            if (f <= cur || exp((cur - f) / t) * 4294967296.0 > (double)(rnd() & 0xffffffffULL)) { cur = f; og = o2; }
            else { op[g] = so; ia[g] = sa; ib[g] = sb; }
            if (cur < gbest) gbest = cur;
            if (cur == 0) {
                eval(&og);
#ifdef TWO
                printf("SAT2 %d %d ", n + og, n + o2g);
                for (int h = 0; h < S; h++) { if (h) printf(";"); if (op[h] == 2) printf("not %d", ia[h]); else printf("%s %d %d", op[h] == 0 ? "and" : "or", ia[h], ib[h]); }
                printf("\n"); return 0;
#endif
                // collect active gates feeding og
                int act[64] = {0}, map[80]; act[og] = 1;
                for (int h = og; h >= 0; h--) if (act[h]) { if (ia[h] >= n) act[ia[h] - n] = 1; if (op[h] != 2 && ib[h] >= n) act[ib[h] - n] = 1; }
                for (int i = 0; i < n; i++) map[i] = i;
                int c = n; printf("SAT");
                int first = 1;
                for (int h = 0; h <= og; h++) if (act[h]) {
                    map[n + h] = c++;
                    printf("%s", first ? " " : ";"); first = 0;
                    if (op[h] == 2) printf("not %d", map[ia[h]]);
                    else printf("%s %d %d", op[h] == 0 ? "and" : "or", map[ia[h]], map[ib[h]]);
                }
                printf("\n# gates=%d iters=%ld\n", c - n, it); return 0;
            }
        }
    }
    printf("NOTFOUND best=%d iters=%ld\n", gbest, it); return 0;
}
