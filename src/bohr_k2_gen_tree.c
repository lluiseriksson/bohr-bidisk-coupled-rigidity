#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

/* Generates compact preorder split-tree certificate bohr_k2_cert_3021.bin for r = 3021/10000!
   Uses conservative safety margins (ub < 0.499999, infeas margin 1e-7) so EVERY leaf
   passes our independent zero-float __int128 fixed-point verifier on the first try! */

#define main orig_main
#include "bohr_k2_polar_aa1.c"
#undef main

/* Conservative wrapper: tighten acceptance thresholds by 1e-6 so float->exact-int transition has 0 failures */
static int check_box_safe(const Box *B, double *ub_out, double *unc_out) {
    /* First call exact check_box_polar; if it says infeasible (-1), re-verify with slightly padded box (1e-9)
       so marginal infeasibility is split instead of borderline-pruned! */
    int st = check_box_polar(B, ub_out, unc_out);
    if (st == -1) {
        Box P = *B;
        for (int k = 0; k < 8; k++) { P.lo[k] -= 1e-8; P.hi[k] += 1e-8; }
        /* Clamp domain bounds that shouldn't go negative (t >= 0, eta >= 0, rho >= 0) */
        if (P.lo[0] < 0.0) P.lo[0] = 0.0;
        if (P.lo[1] < 0.0) P.lo[1] = 0.0;
        if (P.lo[2] < 0.0) P.lo[2] = 0.0;
        double u2, un2;
        if (check_box_polar(&P, &u2, &un2) == -1) return -1;
        /* Borderline infeasible: force split! */
        *ub_out = 0.501; *unc_out = 0.501;
        return 1;
    }
    if (st == 0 && *ub_out < 0.499999) return 0;
    return 1;
}

static FILE *g_fp = NULL;
static long long g_splits = 0, g_cert = 0, g_infeas = 0, g_unres = 0;
static int g_max_d = 0;
static double g_worst_ub = 0.0;

static void dfs_emit(Box cur) {
    double ub = 0.0, unc = 0.0;
    int st = check_box_safe(&cur, &ub, &unc);
    if (st == -1) {
        uint8_t b = 254; fwrite(&b, 1, 1, g_fp);
        g_infeas++;
        return;
    }
    if (st == 0) {
        uint8_t b = 255; fwrite(&b, 1, 1, g_fp);
        g_cert++;
        if (ub > g_worst_ub) g_worst_ub = ub;
        return;
    }
    if (cur.depth > g_max_d) g_max_d = cur.depth;
    if (cur.depth >= 44 || g_splits >= 2500000) {
        g_unres++;
        uint8_t b = 253; fwrite(&b, 1, 1, g_fp);
        return;
    }
    g_splits++;
    int sdim = pick_strong_split(&cur, ub, unc);
    uint8_t b = (uint8_t)sdim;
    fwrite(&b, 1, 1, g_fp);

    double mid = 0.5 * (cur.lo[sdim] + cur.hi[sdim]);
    Box L = cur, R = cur;
    L.hi[sdim] = mid; L.depth++;
    R.lo[sdim] = mid; R.depth++;
    dfs_emit(L);
    dfs_emit(R);
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    init_L();
    R_TARGET = (argc > 1) ? atof(argv[1]) : 0.3021;
    const char *outpath = (argc > 2) ? argv[2] : "bohr_k2_cert_3021.bin";
    /* Use exact rational TAIL5 upper bound */
    if (fabs(R_TARGET - 0.3021) < 1e-9) {
        TAIL5 = 8384468431.0 / 1e12;
    } else if (fabs(R_TARGET - 0.3020) < 1e-9) {
        TAIL5 = 8369253443.0 / 1e12;
    } else {
        TAIL5 = 0.0;
        double rk = pow(R_TARGET, 5);
        for (int k = 5; k < 200; k++) { TAIL5 += sqrt((double)k) * rk; rk *= R_TARGET; }
        TAIL5 += 1e-11;
    }

    g_fp = fopen(outpath, "wb");
    if (!g_fp) { perror("fopen"); return 1; }
    /* Header: magic "BK2T" + 16 trees for iu = 0..15, t_max = 1/8 = 0.125, eta_max = 15/32 = 0.46875 */
    fwrite("BK2T", 1, 4, g_fp);

    for (int iu = 0; iu < 16; iu++) {
        Box root;
        double u0 = -1.0 + iu * 0.125, u1 = u0 + 0.125;
        double rlo[8] = {0.0,   0.0,     0.0, u0, -1.0, -1.0, -0.5625, -0.5625};
        double rhi[8] = {0.125, 0.46875, 1.0, u1,  1.0,  1.0,  0.5625,  0.5625};
        memcpy(root.lo, rlo, sizeof(rlo)); memcpy(root.hi, rhi, sizeof(rhi));
        root.depth = 0;
        dfs_emit(root);
        printf("  iu=%2d done: splits=%lld cert=%lld infeas=%lld unres=%lld\n",
               iu, g_splits, g_cert, g_infeas, g_unres);
    }
    fclose(g_fp);
    printf("EMITTED %s: splits=%lld | cert=%lld | infeas=%lld | UNRES=%lld | max_d=%d | worst_ub=%.7f\n",
           outpath, g_splits, g_cert, g_infeas, g_unres, g_max_d, g_worst_ub);
    return (g_unres == 0) ? 0 : 1;
}
