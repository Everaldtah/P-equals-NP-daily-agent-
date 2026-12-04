// sa66.c: simulated annealing for six-by-six tables over mn2-style nodes (as tools/v6b/mn2_sat.py):
// items = 12 inputs (0..5 rows, 6..11 cols) + earlier nodes; an OR-term is a nonempty item set (cost |t|-1);
// node kinds AND(t1,t2) cost |t1|+|t2|-1, NOT(t1) cost |t1|, OR(t1) cost |t1|-1. Output = last node. Total cost <= S.
// Point 6i+j: row i and col j true; target bit 6i+j of T.
// Usage: sa66 T S K seconds seed   Prints "SAT op a b;..." (fan-in-2 gates, wires 12.., output last; emit_anynot format)
// or "NOTFOUND best=e". Build: gcc -O2 -o /tmp/sa66 tools/sa66.c -lm
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
typedef uint64_t u64;
static u64 rs;
static inline u64 rnd(void) { rs ^= rs >> 12; rs ^= rs << 25; rs ^= rs >> 27; return (rs * 2685821657736338717ULL) >> 16; }
#define MAXK 16
static int K, S;
static u64 T, MASK = (1ULL << 36) - 1;
static int kind[MAXK]; static unsigned t1[MAXK], t2[MAXK];
static u64 w[12 + MAXK];
static inline u64 tv(unsigned m) { u64 v = 0; while (m) { int b = __builtin_ctz(m); v |= w[b]; m &= m - 1; } return v; }
static int cost(void) {
    int c = 0;
    for (int k = 0; k < K; k++) {
        int a = __builtin_popcount(t1[k]);
        if (kind[k] == 0) c += a + __builtin_popcount(t2[k]) - 1; else if (kind[k] == 1) c += a; else c += a - 1;
    }
    return c;
}
static int eval(void) {
    for (int k = 0; k < K; k++) {
        u64 a = tv(t1[k]), v;
        if (kind[k] == 0) v = a & tv(t2[k]); else if (kind[k] == 1) v = ~a & MASK; else v = a;
        w[12 + k] = v;
    }
    return __builtin_popcountll((w[12 + K - 1] ^ T) & MASK);
}
static unsigned randterm(int lim) { unsigned m = 0; int c = 1 + rnd() % 3; for (int i = 0; i < c; i++) m |= 1u << (rnd() % lim); return m; }
static int nw; static char buf[4096]; static int blen;
static int chain(unsigned m) { // emit OR chain of items in m, return wire
    int map_first = -1;
    for (int b = 0; b < 32; b++) if (m >> b & 1) {
        int x = b < 12 ? b : -1; (void)x;
        if (map_first < 0) map_first = b; else { blen += sprintf(buf + blen, "%sor %d %d", nw > 12 ? ";" : "", map_first, b); map_first = nw++; }
    }
    return map_first;
}
int main(int argc, char **argv) {
    T = strtoull(argv[1], 0, 0); S = atoi(argv[2]); K = atoi(argv[3]); double secs = atof(argv[4]);
    rs = 88172645463325252ULL ^ (u64)atoll(argv[5]) * 2654435761ULL;
    for (int i = 0; i < 12; i++) { u64 v = 0; for (int p = 0; p < 36; p++) if ((i < 6 && p / 6 == i) || (i >= 6 && p % 6 == i - 6)) v |= 1ULL << p; w[i] = v; }
    clock_t t0 = clock(); int gbest = 99; long it = 0;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
        for (int k = 0; k < K; k++) { kind[k] = rnd() % 3; t1[k] = randterm(12 + k); t2[k] = randterm(12 + k); }
        double cur; { int e = eval(), c = cost(); cur = e + 1.5 * (c > S ? c - S : 0); }
        long steps = 3000000; double temp = 1.5;
        for (long s = 0; s < steps; s++, it++) {
            int k = rnd() % K; int sk = kind[k]; unsigned s1 = t1[k], s2 = t2[k];
            int r = rnd() % 10, lim = 12 + k;
            if (r == 0) kind[k] = rnd() % 3;
            else if (r < 6) { t1[k] ^= 1u << (rnd() % lim); if (!t1[k]) t1[k] = s1; }
            else if (r < 9) { t2[k] ^= 1u << (rnd() % lim); if (!t2[k]) t2[k] = s2; }
            else { unsigned x = 1u << (rnd() % lim), y = 1u << (rnd() % lim); if (t1[k] & x) { t1[k] ^= x | y; if (!t1[k]) t1[k] = s1; } }
            int e = eval(), c = cost(); double f = e + 1.5 * (c > S ? c - S : 0);
            double t = temp * (1.0 - (double)s / steps) + 0.03;
            if (f <= cur || exp((cur - f) / t) * 4294967296.0 > (double)(rnd() & 0xffffffffULL)) cur = f;
            else { kind[k] = sk; t1[k] = s1; t2[k] = s2; }
            if (e < gbest && c <= S) gbest = e;
            if (cur == 0) {
                eval();
                // expand; node wires: map items >= 12 to emitted wires
                int nodew[MAXK]; nw = 12; blen = 0;
                for (int q = 0; q < K; q++) {
                    unsigned a = 0, b = 0; // remap item masks: inputs keep index, node items -> their wire (may exceed 32: use list)
                    int la[40], na = 0, lb[40], nb = 0;
                    for (int i = 0; i < 12 + q; i++) { if (t1[q] >> i & 1) la[na++] = i < 12 ? i : nodew[i - 12]; if (t2[q] >> i & 1) lb[nb++] = i < 12 ? i : nodew[i - 12]; }
                    (void)a; (void)b;
                    int wa = la[0]; for (int i = 1; i < na; i++) { blen += sprintf(buf + blen, "%sor %d %d", nw > 12 ? ";" : "", wa, la[i]); wa = nw++; }
                    if (kind[q] == 0) {
                        int wb = lb[0]; for (int i = 1; i < nb; i++) { blen += sprintf(buf + blen, "%sor %d %d", nw > 12 ? ";" : "", wb, lb[i]); wb = nw++; }
                        blen += sprintf(buf + blen, "%sand %d %d", nw > 12 ? ";" : "", wa, wb); nodew[q] = nw++;
                    } else if (kind[q] == 1) { blen += sprintf(buf + blen, "%snot %d", nw > 12 ? ";" : "", wa); nodew[q] = nw++; }
                    else nodew[q] = wa;
                }
                printf("SAT %s\n# gates=%d cost=%d iters=%ld\n", buf, nw - 12, cost(), it); return 0;
            }
        }
    }
    printf("NOTFOUND best=%d iters=%ld\n", gbest, it); return 0;
}
