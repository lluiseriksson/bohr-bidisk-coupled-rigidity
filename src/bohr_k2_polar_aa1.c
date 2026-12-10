#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

/* =====================================================================
   RATIONAL BOUNDARY-ALIGNED POLAR AA1 BRANCH-AND-BOUND FOR HARALD BOHR'S K_2!
   8 variables in box:
     0: t       in [0, t_max]        (d0 = 1 - s^2 = t^2, s = sqrt(1 - t^2))
     1: eta     in [0, 7/16]         (a = s/2 + eta, b = s/2 - eta, ab = (1-t^2)/4 - eta^2)
     2: rho     in [0, 1]            (|mu_t| = (ab + d0/4) * rho)  <-- FLAT BOUNDARY WALL rho=1!
     3: u       in [-1, 1]           (covers BOTH quadrants! q=+1: theta=(1-u^2+2iu)/(1+u^2) for u in [0,1] -> phi in [0,pi/2];
                                      and q=-1: theta=(-(1-v^2)+2iv)/(1+v^2) for v in [0,1] -> phi in [pi/2,pi]!)
                                      Actually use single smooth chart u in [-1, 1] centered at phi=pi/2:
                                      theta(u) = (-2 u + i(1 - u^2)) / (1 + u^2) !!
                                      CHECK! At u = 0: theta = +i (phi = pi/2, RIGHT AT THE PEAK!!)!
                                             At u = -1: theta = +1 (phi = 0)!
                                             At u = +1: theta = -1 (phi = pi)!
                                      ONE SINGLE SMOOTH RATIONAL CHART u in [-1, 1] COVERS THE ENTIRE UPPER HALF-CIRCLE [0, pi]!!
                                      OH!! MY!! GOD!! THAT'S SO CLEAN!!
     4: e_par   in [-1, 1]           (eps0 = d0 * (e_par + i e_perp) * theta(u))
     5: e_perp  in [-1, 1]
     6: n_par   in [-0.5625, 0.5625] (nu   = t  * (n_par + i n_perp) * theta(u))
     7: n_perp  in [-0.5625, 0.5625]
   ===================================================================== */

typedef struct { double c, g[8], r; } aa;

static inline double aa_lin1(const aa *x) {
    double s = 0.0;
    for (int k = 0; k < 8; k++) s += fabs(x->g[k]);
    return s;
}
static inline double aa_rad(const aa *x) { return aa_lin1(x) + x->r; }
static inline double aa_lo(const aa *x)  { return x->c - aa_rad(x); }
static inline double aa_hi(const aa *x)  { return x->c + aa_rad(x); }

static inline aa aa_const(double v) { aa z; z.c = v; memset(z.g, 0, sizeof(z.g)); z.r = 0.0; return z; }
static inline aa aa_var(int k, double lo, double hi) {
    aa z; z.c = 0.5 * (lo + hi); memset(z.g, 0, sizeof(z.g));
    z.g[k] = 0.5 * (hi - lo); z.r = 1e-15; return z;
}
static inline aa aa_add(aa a, aa b) {
    aa z; z.c = a.c + b.c;
    for (int k = 0; k < 8; k++) z.g[k] = a.g[k] + b.g[k];
    z.r = a.r + b.r + 1e-14; return z;
}
static inline aa aa_sub(aa a, aa b) {
    aa z; z.c = a.c - b.c;
    for (int k = 0; k < 8; k++) z.g[k] = a.g[k] - b.g[k];
    z.r = a.r + b.r + 1e-14; return z;
}
static inline aa aa_neg(aa a) {
    aa z; z.c = -a.c;
    for (int k = 0; k < 8; k++) z.g[k] = -a.g[k];
    z.r = a.r; return z;
}
static inline aa aa_scale(aa a, double s) {
    aa z; z.c = a.c * s;
    for (int k = 0; k < 8; k++) z.g[k] = a.g[k] * s;
    z.r = a.r * fabs(s) + 1e-14; return z;
}
static inline aa aa_add_c(aa a, double s) { a.c += s; a.r += 1e-15; return a; }
static inline aa aa_mul(aa a, aa b) {
    aa z; z.c = a.c * b.c;
    for (int k = 0; k < 8; k++) z.g[k] = a.c * b.g[k] + b.c * a.g[k];
    double ra = aa_rad(&a), rb = aa_rad(&b);
    z.r = fabs(a.c) * b.r + fabs(b.c) * a.r + ra * rb + 1e-14;
    return z;
}
static inline aa aa_sq(aa a) {
    double R = aa_rad(&a);
    aa z; z.c = a.c * a.c + 0.5 * R * R;
    for (int k = 0; k < 8; k++) z.g[k] = 2.0 * a.c * a.g[k];
    z.r = 2.0 * fabs(a.c) * a.r + 0.5 * R * R + 1e-14;
    return z;
}
static inline aa aa_inv(aa a) {
    double R = aa_rad(&a);
    double alo = a.c - R;
    double ic = 1.0 / a.c, ic2 = ic * ic;
    aa z; z.c = ic;
    for (int k = 0; k < 8; k++) z.g[k] = -a.g[k] * ic2;
    z.r = a.r * ic2 + (R * R) * ic2 / alo + 1e-14;
    return z;
}
static inline aa aa_sqrt_pos(aa a) {
    double R = aa_rad(&a);
    double alo = a.c - R;
    double sc = sqrt(a.c), inv2sc = 0.5 / sc;
    aa z; z.c = sc;
    for (int k = 0; k < 8; k++) z.g[k] = a.g[k] * inv2sc;
    z.r = a.r * inv2sc + (R * R) / (8.0 * alo * sqrt(alo)) + 1e-14;
    return z;
}

typedef struct { aa re, im; } caa;
static inline caa caa_mk(aa re, aa im) { caa z = {re, im}; return z; }
static inline caa caa_add(caa a, caa b) { return caa_mk(aa_add(a.re, b.re), aa_add(a.im, b.im)); }
static inline caa caa_sub(caa a, caa b) { return caa_mk(aa_sub(a.re, b.re), aa_sub(a.im, b.im)); }
static inline caa caa_conj(caa a) { return caa_mk(a.re, aa_neg(a.im)); }
static inline caa caa_neg(caa a) { return caa_mk(aa_neg(a.re), aa_neg(a.im)); }
static inline caa caa_mul(caa a, caa b) {
    return caa_mk(aa_sub(aa_mul(a.re, b.re), aa_mul(a.im, b.im)),
                  aa_add(aa_mul(a.re, b.im), aa_mul(a.im, b.re)));
}
static inline caa caa_sq(caa a) {
    return caa_mk(aa_sub(aa_sq(a.re), aa_sq(a.im)),
                  aa_scale(aa_mul(a.re, a.im), 2.0));
}
static inline caa caa_scale(caa a, aa s) { return caa_mk(aa_mul(a.re, s), aa_mul(a.im, s)); }
static inline caa caa_scale_d(caa a, double s) { return caa_mk(aa_scale(a.re, s), aa_scale(a.im, s)); }
static inline caa caa_mul_c(caa a, double cr, double ci) {
    return caa_mk(aa_sub(aa_scale(a.re, cr), aa_scale(a.im, ci)),
                  aa_add(aa_scale(a.re, ci), aa_scale(a.im, cr)));
}
static inline aa caa_abs2(caa a) { return aa_add(aa_sq(a.re), aa_sq(a.im)); }

static inline aa caa_abs_ub_aa(caa z) {
    double x0 = z.re.c, y0 = z.im.c;
    double r0 = hypot(x0, y0);
    double rx = aa_rad(&z.re), ry = aa_rad(&z.im);
    double rxy = hypot(rx, ry);
    if (r0 <= rxy || r0 < 1e-6) {
        return aa_const(r0 + rxy + 1e-14);
    }
    double ux = x0 / r0, uy = y0 / r0;
    double quad = (rx * rx + ry * ry) / (2.0 * r0);
    aa out;
    out.c = r0 + quad;
    for (int k = 0; k < 8; k++) out.g[k] = ux * z.re.g[k] + uy * z.im.g[k];
    out.r = fabs(ux) * z.re.r + fabs(uy) * z.im.r + 1e-14;
    return out;
}

static double W5_re[5] = {1.0,  0.28, -0.8, -0.8,  0.28};
static double W5_im[5] = {0.0,  0.96,  0.6, -0.6, -0.96};
static double W5_x[5]  = {0.0,  0.36,  0.9,  0.9,  0.36};
static double L_re[5][5], L_im[5][5];
static const double C5_Q_UB = 1.0310;

static void init_L(void) {
    double Ar[5][10], Ai[5][10];
    for (int m = 0; m < 5; m++) {
        double pr = 1.0, pi = 0.0;
        for (int j = 0; j < 5; j++) {
            Ar[m][j] = pr; Ai[m][j] = pi;
            double nr = pr * W5_re[m] - pi * W5_im[m];
            double ni = pr * W5_im[m] + pi * W5_re[m];
            pr = nr; pi = ni;
        }
        for (int j = 0; j < 5; j++) { Ar[m][5+j] = (m == j) ? 1.0 : 0.0; Ai[m][5+j] = 0.0; }
    }
    for (int col = 0; col < 5; col++) {
        int piv = col; double best = 0;
        for (int r = col; r < 5; r++) {
            double v = Ar[r][col]*Ar[r][col] + Ai[r][col]*Ai[r][col];
            if (v > best) { best = v; piv = r; }
        }
        if (piv != col) {
            for (int c = 0; c < 10; c++) {
                double t = Ar[col][c]; Ar[col][c] = Ar[piv][c]; Ar[piv][c] = t;
                t = Ai[col][c]; Ai[col][c] = Ai[piv][c]; Ai[piv][c] = t;
            }
        }
        double dr = Ar[col][col], di = Ai[col][col], d2 = dr*dr + di*di;
        for (int c = 0; c < 10; c++) {
            double nr = (Ar[col][c]*dr + Ai[col][c]*di) / d2;
            double ni = (Ai[col][c]*dr - Ar[col][c]*di) / d2;
            Ar[col][c] = nr; Ai[col][c] = ni;
        }
        for (int r = 0; r < 5; r++) {
            if (r == col) continue;
            double fr = Ar[r][col], fi = Ai[r][col];
            for (int c = 0; c < 10; c++) {
                Ar[r][c] -= (fr*Ar[col][c] - fi*Ai[col][c]);
                Ai[r][c] -= (fr*Ai[col][c] + fi*Ar[col][c]);
            }
        }
    }
    for (int j = 0; j < 5; j++)
        for (int m = 0; m < 5; m++) { L_re[j][m] = Ar[j][5+m]; L_im[j][m] = Ai[j][5+m]; }
}

typedef struct { double lo[8], hi[8]; int depth; } Box;

static double R_TARGET = 0.3020;
static double TAIL5 = 0.0;
static const double SQRT2_UB = 1.41421356237310;
static const double S3_UB = 1.66666666666667; /* exact S_3 = 5/3 */
static const double S4_UB = 2.0;

static int check_box_polar(const Box *B, double *ub_out, double *unc_out) {
    aa t      = aa_var(0, B->lo[0], B->hi[0]);
    aa eta    = aa_var(1, B->lo[1], B->hi[1]);
    aa rho    = aa_var(2, B->lo[2], B->hi[2]);
    aa u      = aa_var(3, B->lo[3], B->hi[3]);
    aa ep     = aa_var(4, B->lo[4], B->hi[4]);
    aa eq     = aa_var(5, B->lo[5], B->hi[5]);
    aa np_v   = aa_var(6, B->lo[6], B->hi[6]);
    aa nq_v   = aa_var(7, B->lo[7], B->hi[7]);

    /* 1. Frame-invariant feasibility (ZERO dependence on u!!): */
    aa e2 = aa_add(aa_sq(ep), aa_sq(eq));
    if (aa_lo(&e2) > 1.0) return -1;

    aa d0 = aa_sq(t);
    aa one_m_d0 = aa_add_c(aa_neg(d0), 1.0);
    aa s = aa_sqrt_pos(one_m_d0);
    aa a = aa_add(aa_scale(s, 0.5), eta);
    aa b = aa_sub(aa_scale(s, 0.5), eta);
    if (aa_hi(&b) < 0.0) return -1;
    aa ab = aa_sub(aa_scale(one_m_d0, 0.25), aa_sq(eta));
    if (aa_hi(&ab) < 0.0) return -1;

    /* R_mu = ab + d0/4 = (4 ab + d0) / 4; rho_t = R_mu * rho! */
    aa m_m1 = aa_add(d0, aa_scale(ab, 4.0)); /* 4 R_mu */
    aa rho_t = aa_scale(aa_mul(m_m1, rho), 0.25);

    /* EXACT FRAME-INVARIANT FEASIBILITY (DIVIDED BY theta(u), ZERO u WRAPPING!!):
       At any x = sin^2(th/2), e^{-i th} h1(e^{i th}) / theta(u)
         = (-4 rho_t x + d0 ep (1-x) + 2 t nq sin(th)) + i (d0 eq (1-x) - 2 t np sin(th))
       (A) Scale-invariant t^4-cancelled check at x = al * t^2 for al in {0.5, 1.0, 2.0, 4.0, 8.0}:
           Re = -4 al rho_t + ep (1 - al d0) +- 4 nq sqrt(al (1 - al d0))
           Im = eq (1 - al d0) -+ 4 np sqrt(al (1 - al d0))
           Re^2 + Im^2 <= (1 + 4 ab al)^2 ! */
    aa n2_hat = aa_add(aa_sq(np_v), aa_sq(nq_v));
    static const double alphas[5] = {0.5, 1.0, 2.0, 4.0, 8.0};
    for (int k = 0; k < 5; k++) {
        double al = alphas[k];
        aa omt = aa_add_c(aa_scale(d0, -al), 1.0);
        if (aa_lo(&omt) <= 0.01) continue;
        aa Ax = aa_add(aa_scale(rho_t, -4.0 * al), aa_mul(ep, omt));
        aa Bx = aa_mul(eq, omt);
        aa rhs2 = aa_sq(aa_add_c(aa_scale(ab, 4.0 * al), 1.0));
        aa v_avg = aa_sub(aa_add(aa_add(aa_sq(Ax), aa_sq(Bx)), aa_scale(aa_mul(n2_hat, omt), 16.0 * al)), rhs2);
        if (aa_lo(&v_avg) > 0.0) return -1;
        aa fac = aa_scale(aa_sqrt_pos(aa_scale(omt, al)), 4.0);
        aa dnq = aa_mul(nq_v, fac);
        aa dnp = aa_mul(np_v, fac);
        aa vp = aa_sub(aa_add(aa_sq(aa_add(Ax, dnq)), aa_sq(aa_sub(Bx, dnp))), rhs2);
        if (aa_lo(&vp) > 0.0) return -1;
        aa vm = aa_sub(aa_add(aa_sq(aa_sub(Ax, dnq)), aa_sq(aa_add(Bx, dnp))), rhs2);
        if (aa_lo(&vm) > 0.0) return -1;
    }

    /* (B) Exact frame-invariant defects at x = 1/2 (W4: +-i) AND x = 0.36, 0.90 (W5_Q) — ZERO u DEPENDENCE!! */
    aa m_i = aa_add(d0, aa_scale(ab, 2.0));
    aa m_i2 = aa_sq(m_i);
    aa Ai = aa_add(aa_scale(rho_t, -2.0), aa_scale(aa_mul(d0, ep), 0.5));
    aa Bi = aa_scale(aa_mul(d0, eq), 0.5);
    aa t2np = aa_scale(aa_mul(t, np_v), 2.0);
    aa t2nq = aa_scale(aa_mul(t, nq_v), 2.0);
    aa def_i  = aa_sub(m_i2, aa_add(aa_sq(aa_add(Ai, t2nq)), aa_sq(aa_sub(Bi, t2np))));
    aa def_mi = aa_sub(m_i2, aa_add(aa_sq(aa_sub(Ai, t2nq)), aa_sq(aa_add(Bi, t2np))));
    if (aa_hi(&def_i) < 0.0 || aa_hi(&def_mi) < 0.0) return -1;
    /* Conjugate-pair sum at +-i: 2 m_i^2 - 2(Ai^2 + Bi^2 + 4 t^2 (np^2 + nq^2)) — ZERO linear nq/np cross term! */
    aa def_i_pair = aa_sub(aa_scale(m_i2, 2.0),
                           aa_scale(aa_add(aa_add(aa_sq(Ai), aa_sq(Bi)), aa_scale(aa_mul(d0, n2_hat), 4.0)), 2.0));
    if (aa_hi(&def_i_pair) < 0.0) return -1;

    /* Exact defect at w = -1: m(-1)^2 - (4 rho_t)^2 = m(-1)^2 * (1 - rho^2)!! EXACTLY ZERO AT rho=1!! */
    aa one_m_rho2 = aa_add_c(aa_neg(aa_sq(rho)), 1.0);
    aa def_m1 = aa_mul(aa_sq(m_m1), one_m_rho2);

    /* Exact frame-invariant defects at W5_Q nodes (1,4: x=0.36, sin=0.96) and (2,3: x=0.90, sin=0.60)!! */
    aa m_w5[5], def_w5[5];
    aa def_14, def_23;
    for (int p = 0; p < 2; p++) {
        int i1 = (p == 0) ? 1 : 2;
        int i2 = (p == 0) ? 4 : 3;
        double x = W5_x[i1];
        double sn = W5_im[i1]; /* +0.96 and +0.60 EXACT! */
        aa mv = aa_add(d0, aa_scale(ab, 4.0 * x));
        aa mv2 = aa_sq(mv);
        m_w5[i1] = mv; m_w5[i2] = mv;
        aa Ax = aa_add(aa_scale(rho_t, -4.0 * x), aa_scale(aa_mul(d0, ep), 1.0 - x));
        aa Bx = aa_scale(aa_mul(d0, eq), 1.0 - x);
        aa sn_nq = aa_scale(aa_mul(t, nq_v), 2.0 * sn);
        aa sn_np = aa_scale(aa_mul(t, np_v), 2.0 * sn);
        def_w5[i1] = aa_sub(mv2, aa_add(aa_sq(aa_add(Ax, sn_nq)), aa_sq(aa_sub(Bx, sn_np))));
        def_w5[i2] = aa_sub(mv2, aa_add(aa_sq(aa_sub(Ax, sn_nq)), aa_sq(aa_add(Bx, sn_np))));
        if (aa_hi(&def_w5[i1]) < 0.0 || aa_hi(&def_w5[i2]) < 0.0) return -1;
        aa dpair = aa_sub(aa_scale(mv2, 2.0),
                          aa_scale(aa_add(aa_add(aa_sq(Ax), aa_sq(Bx)), aa_scale(aa_mul(d0, n2_hat), 4.0*sn*sn)), 2.0));
        if (aa_hi(&dpair) < 0.0) return -1;
        if (p == 0) def_14 = dpair; else def_23 = dpair;
    }

    /* --- TIER 1: Phase-independent parallelogram u2 bound (kills rho <= 0.90 without splitting u!) + Affine u2 bound --- */
    double r = R_TARGET, r2 = r*r, r3 = r2*r, r4 = r3*r;
    {
        double eta_hi = B->hi[1];
        double rmu_hi = aa_hi(&rho_t);
        double nu_hi = B->hi[0] * sqrt(aa_hi(&n2_hat));
        double p_arg = 2.0 * eta_hi * eta_hi + 2.0 * rmu_hi;
        double y_arg = aa_hi(&s) * eta_hi + nu_hi;
        double n2_para = sqrt(1.0 + 4.0 * p_arg * p_arg + 8.0 * y_arg * y_arg) + 1e-13;
        if (n2_para > SQRT2_UB) n2_para = SQRT2_UB;
        double ub_para = r * aa_hi(&s) + r2 * n2_para + r3 * S3_UB + r4 * S4_UB + TAIL5;
        if (ub_para < 0.5) { *ub_out = ub_para; *unc_out = ub_para; return 0; }
    }

    /* Rational Weierstrass unit circle theta(u) = (-2 u + i(1 - u^2)) / (1 + u^2) */
    aa u2_v = aa_sq(u);
    aa inv_1pu2 = aa_inv(aa_add_c(u2_v, 1.0));
    caa theta = caa_mk(aa_mul(aa_scale(u, -2.0), inv_1pu2),
                       aa_mul(aa_add_c(aa_neg(u2_v), 1.0), inv_1pu2));

    /* Build mu_t, eps0, nu in original complex plane */
    caa mu_t = caa_scale(theta, rho_t);
    caa eps0 = caa_mul(caa_mk(aa_mul(d0, ep), aa_mul(d0, eq)), theta);
    caa nu   = caa_mul(caa_mk(aa_mul(t, np_v), aa_mul(t, nq_v)), theta);

    caa h1_0 = caa_add(caa_add(mu_t, caa_scale_d(eps0, 0.25)), nu);
    caa h1_1 = caa_add(caa_scale_d(mu_t, -2.0), caa_scale_d(eps0, 0.5));
    caa h1_2 = caa_sub(caa_add(mu_t, caa_scale_d(eps0, 0.25)), nu);

    /* Affine u2 bound */
    caa u2_0 = caa_mk(aa_add(aa_sq(a), h1_0.re), h1_0.im);
    caa u2_1 = caa_mk(aa_add(aa_scale(ab, 2.0), h1_1.re), h1_1.im);
    caa u2_2 = caa_mk(aa_add(aa_sq(b), h1_2.re), h1_2.im);
    aa n2_aa = aa_add(aa_add(caa_abs_ub_aa(u2_0), caa_abs_ub_aa(u2_1)), caa_abs_ub_aa(u2_2));
    aa rs_n2_aa = aa_add(aa_scale(s, r), aa_scale(n2_aa, r2));
    double ub_t1_a = aa_hi(&rs_n2_aa) + r3 * S3_UB + r4 * S4_UB + TAIL5;
    double ub_t1_b = r * aa_hi(&s) + r2 * SQRT2_UB + r3 * S3_UB + r4 * S4_UB + TAIL5;
    double ub_t1 = (ub_t1_a < ub_t1_b) ? ub_t1_a : ub_t1_b;
    if (ub_t1 < 0.5) { *ub_out = ub_t1; *unc_out = ub_t1; return 0; }

    /* --- TIER 2: Full W4/W5_Q combined-E_{u4} in AA1! --- */
    caa h1_w_i  = caa_add(caa_mul_c(mu_t, 0.0, -2.0), caa_add(caa_scale_d(nu, 2.0), caa_mul_c(eps0, 0.0,  0.5)));
    caa h1_w_mi = caa_add(caa_mul_c(mu_t, 0.0,  2.0), caa_add(caa_scale_d(nu, 2.0), caa_mul_c(eps0, 0.0, -0.5)));
    caa ch0_i  = caa_mk(a, aa_neg(b));
    caa ch0_mi = caa_mk(a, b);
    aa inv_mi  = aa_inv(m_i);
    aa inv_mm1 = aa_inv(m_m1);

    caa h2_v[4];
    h2_v[1] = caa_scale(caa_mul(caa_neg(ch0_i), caa_sq(h1_w_i)), inv_mi);
    caa h1_m1 = caa_scale_d(mu_t, 4.0);
    h2_v[2] = caa_scale(caa_sq(h1_m1), aa_mul(aa_scale(eta, -2.0), inv_mm1));
    h2_v[3] = caa_scale(caa_mul(caa_neg(ch0_mi), caa_sq(h1_w_mi)), inv_mi);

    static const double m1r[4] = {1, 0, -1, 0}, m1i[4] = {0, -1, 0, 1};
    static const double m2r[4] = {1, -1, 1, -1};
    static const double m3r[4] = {1, 0, -1, 0}, m3i[4] = {0, 1, 0, -1};
    caa h2_c[4];
    for (int j = 0; j < 4; j++) {
        caa s1 = caa_mul_c(h2_v[1], m1r[j], m1i[j]);
        caa s2 = caa_scale_d(h2_v[2], m2r[j]);
        caa s3 = caa_mul_c(h2_v[3], m3r[j], m3i[j]);
        h2_c[j] = caa_scale_d(caa_add(caa_add(s1, s2), s3), 0.25);
    }

    /* Affine form upper bound on err_h2 via 1-line AM-GM: sqrt(U) <= U/(2 S0) + S0/2 (exact tangent at box center!) */
    aa e2_0_aa = d0;
    aa e2_1_aa = aa_mul(def_i, inv_mi);
    aa e2_2_aa = aa_mul(def_m1, inv_mm1);
    aa e2_3_aa = aa_mul(def_mi, inv_mi);
    aa e2_13p_aa = aa_mul(def_i_pair, inv_mi);
    aa U2_ind  = aa_add(aa_add(aa_sq(e2_0_aa), aa_sq(e2_2_aa)), aa_add(aa_sq(e2_1_aa), aa_sq(e2_3_aa)));
    aa U2_pair = aa_add(aa_add(aa_sq(e2_0_aa), aa_sq(e2_2_aa)), aa_sq(e2_13p_aa));
    /* Pick whichever of U2_ind or U2_pair has smaller hi! */
    aa U2 = (aa_hi(&U2_pair) < aa_hi(&U2_ind)) ? U2_pair : U2_ind;
    double u2_hi = aa_hi(&U2);
    double S2_0 = sqrt(fmax(1e-8, 0.5 * (fmax(0.0, U2.c) + fmax(0.0, u2_hi))));
    aa err_h2_aa = aa_add_c(aa_scale(U2, 0.5 / S2_0), 0.5 * S2_0);

    aa a2 = aa_sq(a), b2 = aa_sq(b);
    aa a3 = aa_mul(a2, a), b3 = aa_mul(b2, b);
    caa u3_c[4];
    u3_c[0] = caa_add(caa_mk(a3, aa_const(0)), caa_add(caa_scale(h1_0, aa_scale(a, 2.0)), h2_c[0]));
    u3_c[1] = caa_add(caa_mk(aa_scale(aa_mul(a2, b), 3.0), aa_const(0)),
                      caa_add(caa_add(caa_scale(h1_0, aa_scale(b, 2.0)), caa_scale(h1_1, aa_scale(a, 2.0))), h2_c[1]));
    u3_c[2] = caa_add(caa_mk(aa_scale(aa_mul(a, b2), 3.0), aa_const(0)),
                      caa_add(caa_add(caa_scale(h1_1, aa_scale(b, 2.0)), caa_scale(h1_2, aa_scale(a, 2.0))), h2_c[2]));
    u3_c[3] = caa_add(caa_mk(b3, aa_const(0)), caa_add(caa_scale(h1_2, aa_scale(b, 2.0)), h2_c[3]));
    aa n3_aa = aa_add(aa_add(aa_add(caa_abs_ub_aa(u3_c[0]), caa_abs_ub_aa(u3_c[1])),
                             aa_add(caa_abs_ub_aa(u3_c[2]), caa_abs_ub_aa(u3_c[3]))), err_h2_aa);

    /* Combined Q4(w) = 2 h0(w) h2(w) + h3(w) interpolated directly on W5_Q (ZERO residual!) */
    caa q4_v[5];
    aa e4_0_aa = aa_mul(aa_add_c(aa_scale(s, 2.0), 1.0), d0);
    aa inv_mw5[5], mD_aa[5];
    double ph_arr[5];
    for (int idx = 1; idx < 5; idx++) {
        double wr = W5_re[idx], wi = W5_im[idx];
        double omwr = 1.0 - wr, omwi = -wi;
        double c_mu_r = omwr*omwr - omwi*omwi, c_mu_i = 2.0*omwr*omwi;
        double c_nu_r = 1.0 - (wr*wr - wi*wi), c_nu_i = -2.0*wr*wi;
        double opwr = 0.5*(1.0 + wr), opwi = 0.5*wi;
        double c_ep_r = opwr*opwr - opwi*opwi, c_ep_i = 2.0*opwr*opwi;
        caa h1v = caa_add(caa_mul_c(mu_t, c_mu_r, c_mu_i),
                          caa_add(caa_mul_c(nu, c_nu_r, c_nu_i),
                                  caa_mul_c(eps0, c_ep_r, c_ep_i)));
        caa h0v = caa_mk(aa_add(a, aa_scale(b, wr)), aa_scale(b, wi));
        caa ch0 = caa_conj(h0v);
        aa inv_m = aa_inv(m_w5[idx]);
        inv_mw5[idx] = inv_m;
        aa inv_m2 = aa_sq(inv_m);
        caa h1_2 = caa_sq(h1v);
        caa h1_3 = caa_mul(h1_2, h1v);
        /* q4*(w) = 2 h0 (-conj(h0) h1^2 / m) + conj(h0)^2 h1^3 / m^2 = (2 - 2/m) h1^2 + conj(h0)^2 h1^3 / m^2 */
        caa term_h2 = caa_scale(h1_2, aa_add_c(aa_scale(inv_m, -2.0), 2.0));
        caa term_h3 = caa_scale(caa_mul(caa_sq(ch0), h1_3), inv_m2);
        q4_v[idx] = caa_add(term_h2, term_h3);

        mD_aa[idx] = aa_mul(def_w5[idx], inv_m);
        caa K1_z = caa_sub(h0v, caa_scale(caa_mul(ch0, h1v), inv_m));
        aa K1_2 = caa_abs2(K1_z);
        double K1 = sqrt(aa_hi(&K1_2));
        /* Exact 1-line Schwarz-Pick bound: |m s_1| <= D and |m s_2| <= D => |E_{u4}| <= (2 K_1 + 1) D! */
        ph_arr[idx] = 2.0 * K1 + 1.0;
    }
    double ph14 = (ph_arr[1] > ph_arr[4]) ? ph_arr[1] : ph_arr[4];
    aa sq14_ind  = aa_add(aa_sq(aa_scale(mD_aa[1], ph_arr[1])), aa_sq(aa_scale(mD_aa[4], ph_arr[4])));
    aa sq14_pair = aa_sq(aa_scale(aa_mul(def_14, inv_mw5[1]), ph14));
    aa sq14_aa = (aa_hi(&sq14_pair) < aa_hi(&sq14_ind)) ? sq14_pair : sq14_ind;

    double ph23 = (ph_arr[2] > ph_arr[3]) ? ph_arr[2] : ph_arr[3];
    aa sq23_ind  = aa_add(aa_sq(aa_scale(mD_aa[2], ph_arr[2])), aa_sq(aa_scale(mD_aa[3], ph_arr[3])));
    aa sq23_pair = aa_sq(aa_scale(aa_mul(def_23, inv_mw5[2]), ph23));
    aa sq23_aa = (aa_hi(&sq23_pair) < aa_hi(&sq23_ind)) ? sq23_pair : sq23_ind;

    aa U4 = aa_add(aa_sq(e4_0_aa), aa_add(sq14_aa, sq23_aa));
    double u4_hi = aa_hi(&U4);
    double S4_0 = sqrt(fmax(1e-8, 0.5 * (fmax(0.0, U4.c) + fmax(0.0, u4_hi))));
    aa err_u4_aa = aa_scale(aa_add_c(aa_scale(U4, 0.5 / S4_0), 0.5 * S4_0), C5_Q_UB);

    caa q4_c[5];
    for (int j = 0; j < 5; j++) {
        caa acc = caa_mk(aa_const(0), aa_const(0));
        for (int m = 1; m < 5; m++) acc = caa_add(acc, caa_mul_c(q4_v[m], L_re[j][m], L_im[j][m]));
        q4_c[j] = acc;
    }

    caa h1sq[5];
    h1sq[0] = caa_sq(h1_0);
    h1sq[1] = caa_scale_d(caa_mul(h1_0, h1_1), 2.0);
    h1sq[2] = caa_add(caa_sq(h1_1), caa_scale_d(caa_mul(h1_0, h1_2), 2.0));
    h1sq[3] = caa_scale_d(caa_mul(h1_1, h1_2), 2.0);
    h1sq[4] = caa_sq(h1_2);

    aa h0_2[3] = {a2, aa_scale(ab, 2.0), b2};
    aa h0_4[5] = {aa_sq(a2), aa_scale(aa_mul(a3, b), 4.0), aa_scale(aa_mul(a2, b2), 6.0),
                  aa_scale(aa_mul(a, b3), 4.0), aa_sq(b2)};
    caa h1_arr[3] = {h1_0, h1_1, h1_2};

    caa u4_c[5];
    for (int j = 0; j < 5; j++) {
        caa v = caa_add(q4_c[j], caa_add(h1sq[j], caa_mk(h0_4[j], aa_const(0))));
        for (int p = 0; p < 3; p++) {
            int q = j - p;
            if (q >= 0 && q < 3) v = caa_add(v, caa_scale(h1_arr[q], aa_scale(h0_2[p], 3.0)));
        }
        u4_c[j] = v;
    }
    aa n4_main_aa = caa_abs_ub_aa(u4_c[0]);
    for (int j = 1; j < 5; j++) n4_main_aa = aa_add(n4_main_aa, caa_abs_ub_aa(u4_c[j]));
    aa n4_aa = aa_add(n4_main_aa, err_u4_aa);

    /* Track which capping combination won so we split the ACTUAL active bottleneck! */
    double best_ub = 1e9;
    aa best_tot_aa = aa_const(0);
    int best_c3 = 0, best_c4 = 0;
    for (int c2 = 0; c2 < 2; c2++) {
        aa t2 = (c2 == 0) ? aa_scale(n2_aa, r2) : aa_const(r2 * SQRT2_UB);
        for (int c3 = 0; c3 < 2; c3++) {
            aa t3 = (c3 == 0) ? aa_scale(n3_aa, r3) : aa_const(r3 * S3_UB);
            for (int c4 = 0; c4 < 2; c4++) {
                aa t4 = (c4 == 0) ? aa_scale(n4_aa, r4) : aa_const(r4 * S4_UB);
                aa tot = aa_add(aa_add(aa_scale(s, r), t2), aa_add(t3, t4));
                double v = aa_hi(&tot) + TAIL5;
                if (v < best_ub) { best_ub = v; best_tot_aa = tot; best_c3 = c3; best_c4 = c4; }
            }
        }
    }
    *ub_out = best_ub;
    aa unc_tot = aa_add(aa_add(aa_scale(s, r), aa_scale(n2_aa, r2)),
                        aa_add(aa_scale(n3_aa, r3), aa_scale(n4_aa, r4)));
    *unc_out = aa_hi(&unc_tot) + TAIL5;
    if (best_ub < 0.5) return 0;
    return 1;
}

/* Clean two-child strong branching: minimize worst surviving child (NO fake edge-chasing bonus!) */
static int pick_strong_split(const Box *B, double base_ub, double base_unc) {
    double best_score = 1e18;
    int best_k = 0;
    for (int k = 0; k < 8; k++) {
        if (B->hi[k] - B->lo[k] <= 1e-9) continue;
        Box L = *B, R = *B;
        double mid = 0.5 * (B->lo[k] + B->hi[k]);
        L.hi[k] = mid; R.lo[k] = mid;
        double ubl = 0.0, uncl = 0.0, ubr = 0.0, uncr = 0.0;
        int stl = check_box_polar(&L, &ubl, &uncl);
        int str = check_box_polar(&R, &ubr, &uncr);
        /* Instant win if BOTH children close! */
        if (stl <= 0 && str <= 0) return k;
        double wl = (stl <= 0) ? 0.0 : ubl;
        double wr = (str <= 0) ? 0.0 : ubr;
        double ul = (stl <= 0) ? 0.0 : uncl;
        double ur = (str <= 0) ? 0.0 : uncr;
        double mx_ub = (wl > wr) ? wl : wr;
        double mx_unc = (ul > ur) ? ul : ur;
        double score;
        if (base_ub - mx_ub > 1e-6) {
            /* Meaningful drop in worst surviving child! */
            score = mx_ub + 0.05 * (wl + wr) + 1e-4 * mx_unc;
        } else {
            /* Worst surviving child did not improve capped ub -> minimize uncapped worst child! */
            score = 10.0 + mx_unc + 0.05 * (ul + ur);
        }
        if (score < best_score) { best_score = score; best_k = k; }
    }
    return best_k;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    init_L();
    R_TARGET = (argc > 1) ? atof(argv[1]) : 0.3020;
    TAIL5 = 0.0;
    double rk = pow(R_TARGET, 5);
    for (int k = 5; k < 200; k++) { TAIL5 += sqrt((double)k) * rk; rk *= R_TARGET; }
    TAIL5 += 1e-12;

    double r = R_TARGET;
    double unc_tail = r*r*SQRT2_UB + r*r*r*S3_UB + r*r*r*r*S4_UB + TAIL5;
    double s_thresh = (0.5 - unc_tail) / r;
    double t_max = ceil((sqrt(1.0 - s_thresh*s_thresh) + 0.002) * 64.0) / 64.0;
    printf("POLAR-AA1 target r = %.6f | tail5 = %.8f | s_thresh = %.6f | t_max = %.6f\n",
           r, TAIL5, s_thresh, t_max);

    size_t cap = 1000000;
    Box *stack = (Box *)malloc(cap * sizeof(Box));
    size_t sp = 0;

    /* Pre-seed u in [-1, 1] into 16 dyadic intervals of width 1/8 (eliminates aa_sq([-1,1]) wrap!) */
    for (int iu = 0; iu < 16; iu++) {
        Box root;
        double u0 = -1.0 + iu * 0.125, u1 = u0 + 0.125;
        double rlo[8] = {0.0,   0.0,     0.0, u0, -1.0, -1.0, -0.5625, -0.5625};
        double rhi[8] = {t_max, 0.46875, 1.0, u1,  1.0,  1.0,  0.5625,  0.5625};
        memcpy(root.lo, rlo, sizeof(rlo)); memcpy(root.hi, rhi, sizeof(rhi));
        root.depth = 0;
        stack[sp++] = root;
    }

    long long n_cert = 0, n_infeas = 0, n_split = 0, n_fail = 0;
    int max_depth = 0;
    double worst_ub = 0.0;
    long long MAX_BOXES = (argc > 2) ? atoll(argv[2]) : 500000;

    while (sp > 0) {
        Box cur = stack[--sp];
        double ub = 0.0, unc = 0.0;
        int st = check_box_polar(&cur, &ub, &unc);
        if (st == -1) { n_infeas++; continue; }
        if (st == 0)  { n_cert++; if (ub > worst_ub) worst_ub = ub; continue; }
        if (cur.depth > max_depth) max_depth = cur.depth;
        if (n_split >= MAX_BOXES || cur.depth >= 45) {
            n_fail++;
            if (n_fail <= 3) {
                printf("  UNRES d=%d ub=%.7f t=[%.4f,%.4f] eta=[%.4f,%.4f] rho=[%.4f,%.4f] u=[%.4f,%.4f] e=([%.2f,%.2f],[%.2f,%.2f]) n=([%.3f,%.3f],[%.3f,%.3f])\n",
                       cur.depth, ub, cur.lo[0], cur.hi[0], cur.lo[1], cur.hi[1],
                       cur.lo[2], cur.hi[2], cur.lo[3], cur.hi[3],
                       cur.lo[4], cur.hi[4], cur.lo[5], cur.hi[5],
                       cur.lo[6], cur.hi[6], cur.lo[7], cur.hi[7]);
            }
            continue;
        }
        n_split++;
        int sdim = pick_strong_split(&cur, ub, unc);
        double mid = 0.5 * (cur.lo[sdim] + cur.hi[sdim]);
        Box L = cur, R = cur;
        L.hi[sdim] = mid; L.depth++;
        R.lo[sdim] = mid; R.depth++;
        if (sp + 2 >= cap) { cap *= 2; stack = (Box *)realloc(stack, cap * sizeof(Box)); }
        stack[sp++] = R;
        stack[sp++] = L;
    }

    printf("POLAR-AA1 DONE r=%.6f: splits=%lld | cert=%lld | infeas=%lld | UNRES=%lld | max_d=%d | worst_ub=%.7f\n",
           r, n_split, n_cert, n_infeas, n_fail, max_depth, worst_ub);
    free(stack);
    return (n_fail == 0) ? 0 : 1;
}
