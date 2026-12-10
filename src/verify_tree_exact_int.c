#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* =====================================================================
   INDEPENDENT ZERO-FLOAT EXACT-INTEGER (__int128) VERIFIER FOR HARALD BOHR'S K_2!
   - ZERO double, ZERO float, ZERO math.h, ZERO libm!
   - Fixed-point scale B = 2^44 = 17,592,186,044,416 (precision ~5.68e-14).
   - Every operation computes a PROVABLY SOUND outward-rounded __int128 affine enclosure:
       x(xi) in [c + sum g[k] xi_k - r,  c + sum g[k] xi_k + r] / B   for all xi in [-1, 1]^8!
   - All rational constants (r = 3021/10000, C5 = 1031/1000, D_L = 77760, W5_Q,
     TAIL5 = 8384468431/10^12, SQRT2_UB = 14142135624/10^10, S3 = 5/3, S4 = 2)
     are converted with exact outward integer rounding!
   ===================================================================== */

typedef __int128 i128;
typedef unsigned __int128 u128;

#define SHIFT 44
static const i128 B = ((i128)1 << SHIFT);
static const i128 HALF_B = ((i128)1 << (SHIFT - 1));

static inline i128 iabs128(i128 x) { return (x < 0) ? -x : x; }
static inline i128 imax128(i128 a, i128 b) { return (a > b) ? a : b; }
static inline i128 imin128(i128 a, i128 b) { return (a < b) ? a : b; }

/* Exact floor(num / den) for den > 0 */
static inline i128 div_floor(i128 num, i128 den) {
    if (num >= 0) return num / den;
    return -(((-num) + den - 1) / den);
}
/* Exact ceil(num / den) for den > 0 */
static inline i128 div_ceil(i128 num, i128 den) {
    if (num >= 0) return (num + den - 1) / den;
    return -((-num) / den);
}
/* Exact nearest integer (rounding half up) + exact error <= 1/2 ulp; we always track rounding err += 1! */
static inline i128 div_near(i128 num, i128 den) {
    if (num >= 0) return (num + (den >> 1)) / den;
    return -(((-num) + (den >> 1)) / den);
}
static inline i128 shift_near(i128 x) {
    if (x >= 0) return (x + HALF_B) >> SHIFT;
    return -(((-x) + HALF_B) >> SHIFT);
}
static inline i128 shift_ceil_pos(i128 x) {
    if (x <= 0) return 0;
    return (x + B - 1) >> SHIFT;
}

/* Exact floor(sqrt(n)) for u128 n >= 0, verified by q*q <= n < (q+1)^2! */
static u128 isqrt_u128(u128 n) {
    if (n == 0) return 0;
    /* Find highest bit */
    int bits = 0;
    u128 tmp = n;
    while (tmp > 0) { tmp >>= 1; bits++; }
    u128 x = (u128)1 << ((bits + 1) / 2);
    for (;;) {
        u128 y = (x + n / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    while ((x + 1) * (x + 1) <= n) x++;
    while (x * x > n) x--;
    return x;
}

/* Fixed-point floor(sqrt(x_fp / B) * B) = floor(sqrt(x_fp * B)) for x_fp >= 0 */
static inline i128 fp_sqrt_floor(i128 x_fp) {
    if (x_fp <= 0) return 0;
    u128 prod = (u128)x_fp << SHIFT;
    return (i128)isqrt_u128(prod);
}
static inline i128 fp_sqrt_ceil(i128 x_fp) {
    if (x_fp <= 0) return 0;
    u128 prod = (u128)x_fp << SHIFT;
    u128 q = isqrt_u128(prod);
    if (q * q < prod) q++;
    return (i128)q;
}

/* Exact rational p/q -> fixed-point floor / ceil */
static inline i128 rat_floor(i128 p, i128 q) { return div_floor(p * B, q); }
static inline i128 rat_ceil(i128 p, i128 q)  { return div_ceil(p * B, q); }

/* =====================================================================
   Exact outward-rounded __int128 Affine Arithmetic (AA1):
     x(xi) in [c + sum_{k=0}^7 g[k] xi_k - r,  c + sum_{k=0}^7 g[k] xi_k + r] / B
   Rounding invariant: whenever any c or g[k] is rounded by <= 1 ulp (in fact <= 1/2 ulp),
   we add +1 to r (per rounded coeff), so the exact real value ALWAYS lies inside the enclosure!
   ===================================================================== */
typedef struct {
    i128 c;
    i128 g[8];
    i128 r; /* ALWAYS >= 0 */
} aa;

static inline i128 aa_lin1(const aa *x) {
    i128 s = 0;
    for (int k = 0; k < 8; k++) s += iabs128(x->g[k]);
    return s;
}
static inline i128 aa_rad(const aa *x) { return aa_lin1(x) + x->r; }
static inline i128 aa_lo(const aa *x)  { return x->c - aa_rad(x); }
static inline i128 aa_hi(const aa *x)  { return x->c + aa_rad(x); }

static inline aa aa_const(i128 v) {
    aa z; z.c = v; for (int k = 0; k < 8; k++) z.g[k] = 0; z.r = 0; return z;
}
static inline aa aa_const_iv(i128 lo, i128 hi) {
    /* Exact enclosure of any constant in [lo, hi]/B */
    i128 c = (lo + hi) >> 1;
    i128 r = imax128(hi - c, c - lo);
    aa z; z.c = c; for (int k = 0; k < 8; k++) z.g[k] = 0; z.r = r; return z;
}
static inline aa aa_var(int k, i128 lo, i128 hi) {
    /* For exact dyadic lo, hi with even (hi - lo), midpoint and half-width are EXACT!
       Still guard odd parity with +1 in r if needed. */
    i128 sum = lo + hi, diff = hi - lo;
    aa z; z.c = sum >> 1;
    for (int j = 0; j < 8; j++) z.g[j] = 0;
    z.g[k] = diff >> 1;
    z.r = ((sum & 1) || (diff & 1)) ? 2 : 0;
    return z;
}
static inline aa aa_add(aa a, aa b) {
    aa z; z.c = a.c + b.c;
    for (int k = 0; k < 8; k++) z.g[k] = a.g[k] + b.g[k];
    z.r = a.r + b.r;
    return z;
}
static inline aa aa_sub(aa a, aa b) {
    aa z; z.c = a.c - b.c;
    for (int k = 0; k < 8; k++) z.g[k] = a.g[k] - b.g[k];
    z.r = a.r + b.r;
    return z;
}
static inline aa aa_neg(aa a) {
    aa z; z.c = -a.c;
    for (int k = 0; k < 8; k++) z.g[k] = -a.g[k];
    z.r = a.r;
    return z;
}
static inline aa aa_add_c(aa a, i128 v) { a.c += v; return a; }

/* Exact scaling by rational num/den (den > 0) with exact outward rounding! */
static inline aa aa_scale_rat(aa a, i128 num, i128 den) {
    aa z;
    i128 err = 0;
    i128 cn = a.c * num;
    z.c = div_near(cn, den);
    if (z.c * den != cn) err += 1;
    for (int k = 0; k < 8; k++) {
        i128 gn = a.g[k] * num;
        z.g[k] = div_near(gn, den);
        if (z.g[k] * den != gn) err += 1;
    }
    z.r = div_ceil(a.r * iabs128(num), den) + err;
    return z;
}

/* Exact scaling by fixed-point s_fp / B */
static inline aa aa_scale_fp(aa a, i128 s_fp) {
    return aa_scale_rat(a, s_fp, B);
}

/* Exact multiplication of two AA1 forms */
static inline aa aa_mul(aa a, aa b) {
    aa z;
    i128 err = 0;
    i128 cc = a.c * b.c;
    z.c = shift_near(cc);
    if ((z.c << SHIFT) != cc) err += 1;
    for (int k = 0; k < 8; k++) {
        i128 gk = a.c * b.g[k] + b.c * a.g[k];
        z.g[k] = shift_near(gk);
        if ((z.g[k] << SHIFT) != gk) err += 1;
    }
    i128 ra = aa_rad(&a), rb = aa_rad(&b);
    i128 rem_num = iabs128(a.c) * b.r + iabs128(b.c) * a.r + ra * rb;
    z.r = shift_ceil_pos(rem_num) + err;
    return z;
}

/* Exact square of an AA1 form:
   (c + L + r)^2 = c^2 + 2 c L + 2 c r + (L + r)^2, where (L+r)^2 in [0, R^2]
   Shift center by +floor(R^2 / (2 B)), add ceil(R^2 / (2 B)) + 1 to radius! */
static inline aa aa_sq(aa a) {
    aa z;
    i128 err = 0;
    i128 R = aa_rad(&a);
    i128 half_R2 = div_ceil(R * R, (i128)2 * B);
    i128 cc = a.c * a.c;
    z.c = shift_near(cc) + half_R2;
    if ((shift_near(cc) << SHIFT) != cc) err += 1;
    for (int k = 0; k < 8; k++) {
        i128 gk = ((i128)2 * a.c) * a.g[k];
        z.g[k] = shift_near(gk);
        if ((z.g[k] << SHIFT) != gk) err += 1;
    }
    i128 rem_num = ((i128)2 * iabs128(a.c)) * a.r;
    z.r = shift_ceil_pos(rem_num) + half_R2 + err;
    return z;
}

/* Exact reciprocal 1/a for aa_lo(&a) > 0:
   1/(c + d) = 1/c - d/c^2 + d^2 / (c^2 (c + d)), error in [0, R^2 / (c^2 * a_lo)]
   In fixed-point (values = fp / B):
     c_new_fp = B^2 / c
     g_new_fp = -g * B^2 / c^2  (exact: -g * (B^2 / c) / c -> compute via ic_fp = B^2/c? Better directly!)
     Let ic_hi = ceil(B^2 / c), ic_lo = floor(B^2 / c); err in ic is <= 1!
     For -g * B^2 / c^2: note c_fp ~ 0.3..1.5 * B, so B^2 / c^2 ~ 0.4..11!
     Compute q2 = div_near(B * B, c) -> wait: B*B is 2^88, fits easily in i128 (max 2^127 - 1)!
     For g[k] * B^2 / c^2: |g[k]| <= B, so |g[k]| * B <= 2^88; divide by c first? Wait:
       (g[k] * B / c) * B / c: step 1 rounds by <= 1/2 ulp -> multiply by B/c gives <= ceil(B/c) error!
       Even cleaner: ic = div_near(B*B, c) (exact error <= 1/(2 B) in real value!).
       Then for ANY real t = c_real + d_real:
         1/t - (ic_real - d_real * ic2_real)
         = (1/c - ic_real) + d_real * (ic2_real - 1/c^2) + d^2 / (c^2 t) !
       Track ALL THREE errors rigorously!
       1. |1/c - ic/B| <= 1/B (exact since ic = div_near(B^2, c)!) -> +1 in r!
       2. ic2 = div_near(ic * ic, B) -> |ic^2/B^2 - ic2/B| <= 1/B, AND |1/c^2 - ic^2/B^2| <= (1/B)*(2*ic/B + 1/B)!
          Wait: compute ic2_exact = div_near(B * B / c * B, c)? No, B^3 = 2^132 > 2^127!
          Simply compute:
            ic_lo = (B * B) / c;  ic_hi = div_ceil(B * B, c);  (so 1/c_real in [ic_lo, ic_hi]/B!)
            ic2_lo = (ic_lo * ic_lo) / B;  ic2_hi = div_ceil(ic_hi * ic_hi, B); (so 1/c_real^2 in [ic2_lo, ic2_hi]/B!)
            ic2 = (ic2_lo + ic2_hi) >> 1;  dic2 = ic2_hi - ic2; (error in ic2 is <= dic2 / B!)
          Then for EVERY d with |d| <= R:
            |d * (1/c^2 - ic2/B)| <= R * dic2 / B^2 -> shift_ceil_pos(R * dic2) in fp!
            |d^2 / (c^2 * a_lo)| <= R^2 * ic2_hi / (B * a_lo) -> div_ceil(shift_ceil_pos(R * R) * ic2_hi, a_lo)!
          100% OVERFLOW-FREE, 100% SOUND, ZERO FLOATS!! */
static inline int aa_inv(aa a, aa *out) {
    i128 R = aa_rad(&a);
    i128 alo = a.c - R;
    if (alo <= 0) return 0; /* domain failure */
    i128 B2 = B * B; /* 2^88 < 2^127 */
    i128 ic_lo = B2 / a.c;
    i128 ic_hi = div_ceil(B2, a.c);
    i128 ic = (ic_lo + ic_hi) >> 1;
    i128 dic = imax128(ic_hi - ic, ic - ic_lo); /* <= 1 */

    i128 ic2_lo = (ic_lo * ic_lo) >> SHIFT;
    i128 ic2_hi = shift_ceil_pos(ic_hi * ic_hi);
    i128 ic2 = (ic2_lo + ic2_hi) >> 1;
    i128 dic2 = imax128(ic2_hi - ic2, ic2 - ic2_lo);

    aa z;
    z.c = ic;
    i128 err = dic;
    for (int k = 0; k < 8; k++) {
        i128 gk = -a.g[k] * ic2;
        z.g[k] = shift_near(gk);
        if ((z.g[k] << SHIFT) != gk) err += 1;
    }
    i128 r_lin = shift_ceil_pos(a.r * ic2_hi);
    i128 r_dic2 = shift_ceil_pos(R * dic2);
    i128 R2_fp = shift_ceil_pos(R * R); /* >= R^2 / B */
    i128 r_quad = div_ceil(R2_fp * ic2_hi, alo);
    z.r = r_lin + r_dic2 + r_quad + err;
    *out = z;
    return 1;
}

/* Exact square root sqrt(a) for aa_lo(&a) > 0:
   sqrt(c + d) = sqrt(c) + d/(2 sqrt(c)) - d^2 / (2 sqrt(c) (sqrt(c) + sqrt(c+d))^2)
   Error magnitude <= R^2 / (8 * a_lo * sqrt(a_lo))!
   Using exact integer bounds sc_lo = fp_sqrt_floor(c), sc_hi = fp_sqrt_ceil(c),
   s_lo = fp_sqrt_floor(a_lo) > 0! */
static inline int aa_sqrt_pos(aa a, aa *out) {
    i128 R = aa_rad(&a);
    i128 alo = a.c - R;
    if (alo <= 0) return 0;
    i128 sc_lo = fp_sqrt_floor(a.c);
    i128 sc_hi = fp_sqrt_ceil(a.c);
    if (sc_lo <= 0) return 0;
    i128 s_lo = fp_sqrt_floor(alo);
    if (s_lo <= 0) return 0;

    /* 1 / (2 sqrt(c)) in [inv2_lo, inv2_hi] / B */
    i128 B2 = B * B;
    i128 inv2_lo = B2 / ((i128)2 * sc_hi);
    i128 inv2_hi = div_ceil(B2, (i128)2 * sc_lo);
    i128 inv2 = (inv2_lo + inv2_hi) >> 1;
    i128 dinv2 = imax128(inv2_hi - inv2, inv2 - inv2_lo);

    aa z;
    z.c = sc_lo;
    i128 err = sc_hi - sc_lo; /* <= 1 */
    for (int k = 0; k < 8; k++) {
        i128 gk = a.g[k] * inv2;
        z.g[k] = shift_near(gk);
        if ((z.g[k] << SHIFT) != gk) err += 1;
    }
    i128 r_lin = shift_ceil_pos(a.r * inv2_hi);
    i128 r_dinv = shift_ceil_pos(R * dinv2);
    /* Quad term: R^2 / (8 * a_lo * sqrt(a_lo)) in fp:
       R_real^2 / (8 * alo_real * s_lo_real) * B = (R^2 * B) / (8 * alo * s_lo)
       Compute R2_fp = ceil(R^2 / B), then div_ceil(R2_fp * B, (8 * alo * s_lo) / B) ->
       Better: denom_fp = floor((8 * alo * s_lo) / B) > 0, then div_ceil(R2_fp * B, denom_fp)! */
    i128 R2_fp = shift_ceil_pos(R * R);
    i128 denom_fp = ((i128)8 * alo * s_lo) >> SHIFT;
    if (denom_fp <= 0) return 0;
    i128 r_quad = div_ceil(R2_fp * B, denom_fp);
    z.r = r_lin + r_dinv + r_quad + err;
    *out = z;
    return 1;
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
                  aa_scale_rat(aa_mul(a.re, a.im), 2, 1));
}
static inline caa caa_scale(caa a, aa s) { return caa_mk(aa_mul(a.re, s), aa_mul(a.im, s)); }
static inline caa caa_scale_rat(caa a, i128 num, i128 den) {
    return caa_mk(aa_scale_rat(a.re, num, den), aa_scale_rat(a.im, num, den));
}
static inline caa caa_mul_crat(caa a, i128 cr, i128 ci, i128 den) {
    return caa_mk(aa_sub(aa_scale_rat(a.re, cr, den), aa_scale_rat(a.im, ci, den)),
                  aa_add(aa_scale_rat(a.re, ci, den), aa_scale_rat(a.im, cr, den)));
}
static inline aa caa_abs2(caa a) { return aa_add(aa_sq(a.re), aa_sq(a.im)); }

/* Exact affine upper bound on |z| = sqrt(x^2 + y^2):
   By 1-line AM-GM: for ANY r0 > 0, |z| <= (|z|^2 + r0^2) / (2 r0)
     = r0 + (x0 dx + y0 dy) / r0 + (dx^2 + dy^2) / (2 r0)
   where x0 = z.re.c, y0 = z.im.c, r0_lo = floor(sqrt(x0^2 + y0^2)), r0_hi = ceil(sqrt(x0^2 + y0^2))!
   Wait: check exactness! For ANY chosen positive number r0_fp > 0 (say r0 = fp_sqrt_ceil(x0^2+y0^2)):
     |z|^2 + r0^2 = (x0^2 + y0^2 + r0^2) + 2(x0 dx + y0 dy) + (dx^2 + dy^2)
     Divide by 2 r0:
     |z| <= (x0^2 + y0^2 + r0^2) / (2 r0) + (x0/r0) dx + (y0/r0) dy + (dx^2 + dy^2) / (2 r0) !!
   NO APPROXIMATION TO sqrt(x0^2+y0^2) NEEDED — IT HOLDS FOR *ANY* POSITIVE RATIONAL r0!!
   (And if r0 <= hypot(rx, ry), fallback to scalar const ceil(sqrt((|x0|+rx)^2 + (|y0|+ry)^2))!) */
static inline aa caa_abs_ub_aa(caa z) {
    i128 x0 = z.re.c, y0 = z.im.c;
    i128 rx = aa_rad(&z.re), ry = aa_rad(&z.im);
    i128 z0_2_fp = shift_ceil_pos(x0 * x0 + y0 * y0);
    i128 r0 = fp_sqrt_ceil(z0_2_fp);
    i128 rxy2_fp = shift_ceil_pos(rx * rx + ry * ry);
    i128 rxy = fp_sqrt_ceil(rxy2_fp);
    if (r0 <= rxy || r0 < (B >> 18)) {
        i128 mx = iabs128(x0) + rx, my = iabs128(y0) + ry;
        i128 ub = fp_sqrt_ceil(shift_ceil_pos(mx * mx + my * my));
        return aa_const(ub);
    }
    /* Compute exact rational bounds for ux = x0/r0, uy = y0/r0 */
    /* Wait: for |z| <= (x0^2+y0^2+r0^2)/(2 r0) + (x0 dx + y0 dy)/r0 + (rx^2 + ry^2)/(2 r0):
       Every term divides cleanly by r0 or 2*r0 in i128! */
    i128 c_num = x0 * x0 + y0 * y0 + r0 * r0 + rx * rx + ry * ry;
    i128 c_ub = div_ceil(c_num, (i128)2 * r0);
    aa out;
    out.c = c_ub;
    i128 err = 0;
    for (int k = 0; k < 8; k++) {
        i128 gn = x0 * z.re.g[k] + y0 * z.im.g[k];
        out.g[k] = div_near(gn, r0);
        if (out.g[k] * r0 != gn) err += 1;
    }
    i128 r_rem = div_ceil(iabs128(x0) * z.re.r + iabs128(y0) * z.im.r, r0);
    out.r = r_rem + err;
    return out;
}

/* Exact rational constants for W5_Q and 77760 * L */
static const i128 W5_re_n[5] = {25,  7, -20, -20,   7};
static const i128 W5_im_n[5] = { 0, 24,  15, -15, -24};
static const i128 W5_4x_n[5] = {0, 36, 90, 90, 36}; /* 4 * x_m = W5_4x_n[m] / 25 EXACT */
static const i128 W5_1mx_n[5]= {50, 32, 5, 5, 32};  /* 1 - x_m = W5_1mx_n[m] / 50 EXACT */
static const i128 W5_2sn_n[5]= {0, 48, 30, -30, -48}; /* 2 * sin(theta_m) = W5_2sn_n[m] / 25 EXACT */

/* Exact integer matrix 77760 * L from compute_exact_L_and_cholesky.py! */
static const i128 D_L = 77760;
static const i128 L_re_i[5][5] = {
    { 15000,  15580,  15800,  15800,  15580},
    { 15600,   3848, -11648, -11648,   3848},
    { 16560, -12648,   4368,   4368, -12648},
    { 15600, -12280,   4480,   4480, -12280},
    { 15000,   5500, -13000, -13000,   5500}
};
static const i128 L_im_i[5][5] = {
    {     0,  -1185,    600,   -600,   1185},
    {     0, -15336,  -9936,   9936,  15336},
    {     0,  -8064,  14976, -14976,   8064},
    {     0,   9960, -14640,  14640,  -9960},
    {     0,  14625,   9000,  -9000, -14625}
};

/* Exact factored coeffs of (1-w)^2, (1-w^2), ((1+w)/2)^2 at W5_Q[1..4], all over denominator 625 (or 2500)! */
/* Check: w = (wr + i wi) / 25:
   (1 - w)^2 = ((25 - wr)^2 - wi^2 + i * (-2 (25-wr) wi)) / 625
   (1 - w^2) = (625 - wr^2 + wi^2 + i * (-2 wr wi)) / 625
   ((1 + w)/2)^2 = ((25 + wr)^2 - wi^2 + i * (2 (25+wr) wi)) / 2500 */
static i128 C_MU_R[5], C_MU_I[5], C_NU_R[5], C_NU_I[5], C_EP_R[5], C_EP_I[5];
static void init_exact_w5_coeffs(void) {
    for (int m = 1; m < 5; m++) {
        i128 wr = W5_re_n[m], wi = W5_im_n[m];
        i128 omr = 25 - wr, opr = 25 + wr;
        C_MU_R[m] = omr*omr - wi*wi;
        C_MU_I[m] = -2 * omr * wi;
        C_NU_R[m] = 625 - wr*wr + wi*wi;
        C_NU_I[m] = -2 * wr * wi;
        C_EP_R[m] = opr*opr - wi*wi;
        C_EP_I[m] =  2 * opr * wi;
    }
}

/* Exact rational problem parameters for r = 3021 / 10000 */
static i128 R1_FP, R2_FP, R3_FP, R4_FP;
static i128 R2_SQRT2_FP, R3_S3_FP, R4_S4_FP, TAIL5_FP;

static void init_params(i128 r_num, i128 r_den, i128 tail5_num, i128 tail5_den) {
    /* For r^k scaling of positive terms, we can use exact rational scaling inside aa_scale_rat,
       or upper-bound fixed point! Using exact r_num / r_den for r^1, r^2, r^3, r^4 is EVEN CLEANER:
       r = 3021 / 10^4, r^2 = 9126441 / 10^8, r^3 = 27570978261 / 10^12, r^4 = 83291925326481 / 10^16!
       Let's precompute upper-bound fixed-point constants (for nonnegative quantities s, n2, n3, n4):
       Wait: aa_scale_fp with Rk_FP = rat_ceil(r^k) is 100% sound if the affine form is >= 0!
       Better yet: use aa_scale_rat(x, r_num, r_den) directly for r^1, r^2, r^3, r^4 (ZERO bias!)! */
    R1_FP = rat_ceil(r_num, r_den);
    i128 r2n = r_num * r_num, r2d = r_den * r_den;
    i128 r3n = r2n * r_num, r3d = r2d * r_den;
    i128 r4n = r3n * r_num, r4d = r3d * r_den;
    R2_FP = rat_ceil(r2n, r2d);
    R3_FP = rat_ceil(r3n, r3d);
    R4_FP = rat_ceil(r4n, r4d);
    /* Exact upper bounds: sqrt(2) <= 14142135624/10^10, S_3 = 5/3, S_4 <= 2 */
    R2_SQRT2_FP = rat_ceil(r2n * (i128)14142135624LL, r2d * (i128)10000000000LL);
    R3_S3_FP    = rat_ceil(r3n * 5, r3d * 3);
    R4_S4_FP    = rat_ceil(r4n * 2, r4d);
    TAIL5_FP    = rat_ceil(tail5_num, tail5_den);
}

static i128 R_NUM = 3021, R_DEN = 10000;

/* Scale by r^k using exact rational r_num/r_den repeated k times (zero overflow, zero bias!) */
static inline aa scale_r1(aa x) { return aa_scale_rat(x, R_NUM, R_DEN); }
static inline aa scale_r2(aa x) { return scale_r1(scale_r1(x)); }
static inline aa scale_r3(aa x) { return scale_r1(scale_r2(x)); }
static inline aa scale_r4(aa x) { return scale_r2(scale_r2(x)); }

typedef struct { i128 lo[8], hi[8]; } IBox;

/* Exact zero-float __int128 verification of a single leaf box!
   Returns -1 if provably infeasible, 0 if provably < 1/2 (HALF_B), +1 if FAIL! */
static int verify_leaf_exact(const IBox *box, i128 *ub_out) {
    aa t    = aa_var(0, box->lo[0], box->hi[0]);
    aa eta  = aa_var(1, box->lo[1], box->hi[1]);
    aa rho  = aa_var(2, box->lo[2], box->hi[2]);
    aa u    = aa_var(3, box->lo[3], box->hi[3]);
    aa ep   = aa_var(4, box->lo[4], box->hi[4]);
    aa eq   = aa_var(5, box->lo[5], box->hi[5]);
    aa np_v = aa_var(6, box->lo[6], box->hi[6]);
    aa nq_v = aa_var(7, box->lo[7], box->hi[7]);

    /* 1. Basic feasibility: ep^2 + eq^2 <= 1 */
    aa e2 = aa_add(aa_sq(ep), aa_sq(eq));
    if (aa_lo(&e2) > B) return -1;

    aa d0 = aa_sq(t);
    aa one_m_d0 = aa_add_c(aa_neg(d0), B);
    aa s;
    if (!aa_sqrt_pos(one_m_d0, &s)) return 1;

    aa a = aa_add(aa_scale_rat(s, 1, 2), eta);
    aa b = aa_sub(aa_scale_rat(s, 1, 2), eta);
    if (aa_hi(&b) < 0) return -1;
    aa ab = aa_sub(aa_scale_rat(one_m_d0, 1, 4), aa_sq(eta));
    if (aa_hi(&ab) < 0) return -1;

    aa m_m1 = aa_add(d0, aa_scale_rat(ab, 4, 1));
    aa rho_t = aa_scale_rat(aa_mul(m_m1, rho), 1, 4);

    /* Scale-invariant t^4-cancelled feasibility at alpha in {1/2, 1, 2, 4, 8} */
    aa n2_hat = aa_add(aa_sq(np_v), aa_sq(nq_v));
    static const i128 al_n[5] = {1, 2, 4, 8, 16}; /* alpha = al_n[k] / 2 */
    for (int k = 0; k < 5; k++) {
        i128 an = al_n[k];
        aa omt = aa_add_c(aa_scale_rat(d0, -an, 2), B);
        if (aa_lo(&omt) <= (B / 100)) continue;
        aa Ax = aa_add(aa_scale_rat(rho_t, -2 * an, 1), aa_mul(ep, omt));
        aa Bx = aa_mul(eq, omt);
        aa rhs2 = aa_sq(aa_add_c(aa_scale_rat(ab, 2 * an, 1), B));
        aa v_avg = aa_sub(aa_add(aa_add(aa_sq(Ax), aa_sq(Bx)), aa_scale_rat(aa_mul(n2_hat, omt), 8 * an, 1)), rhs2);
        if (aa_lo(&v_avg) > 0) return -1;
        aa sq_arg = aa_scale_rat(omt, an, 2);
        aa sq_omt;
        if (!aa_sqrt_pos(sq_arg, &sq_omt)) continue;
        aa fac = aa_scale_rat(sq_omt, 4, 1);
        aa dnq = aa_mul(nq_v, fac);
        aa dnp = aa_mul(np_v, fac);
        aa vp = aa_sub(aa_add(aa_sq(aa_add(Ax, dnq)), aa_sq(aa_sub(Bx, dnp))), rhs2);
        if (aa_lo(&vp) > 0) return -1;
        aa vm = aa_sub(aa_add(aa_sq(aa_sub(Ax, dnq)), aa_sq(aa_add(Bx, dnp))), rhs2);
        if (aa_lo(&vm) > 0) return -1;
    }

    /* Frame-invariant defects at W4 (+-i) and W5_Q */
    aa m_i = aa_add(d0, aa_scale_rat(ab, 2, 1));
    aa m_i2 = aa_sq(m_i);
    aa Ai = aa_add(aa_scale_rat(rho_t, -2, 1), aa_scale_rat(aa_mul(d0, ep), 1, 2));
    aa Bi = aa_scale_rat(aa_mul(d0, eq), 1, 2);
    aa t2np = aa_scale_rat(aa_mul(t, np_v), 2, 1);
    aa t2nq = aa_scale_rat(aa_mul(t, nq_v), 2, 1);
    aa def_i  = aa_sub(m_i2, aa_add(aa_sq(aa_add(Ai, t2nq)), aa_sq(aa_sub(Bi, t2np))));
    aa def_mi = aa_sub(m_i2, aa_add(aa_sq(aa_sub(Ai, t2nq)), aa_sq(aa_add(Bi, t2np))));
    if (aa_hi(&def_i) < 0 || aa_hi(&def_mi) < 0) return -1;
    aa def_i_pair = aa_sub(aa_scale_rat(m_i2, 2, 1),
                           aa_scale_rat(aa_add(aa_add(aa_sq(Ai), aa_sq(Bi)), aa_scale_rat(aa_mul(d0, n2_hat), 4, 1)), 2, 1));
    if (aa_hi(&def_i_pair) < 0) return -1;

    aa one_m_rho2 = aa_add_c(aa_neg(aa_sq(rho)), B);
    aa def_m1 = aa_mul(aa_sq(m_m1), one_m_rho2);

    aa m_w5[5], def_w5[5], def_14, def_23;
    for (int p = 0; p < 2; p++) {
        int i1 = (p == 0) ? 1 : 2;
        int i2 = (p == 0) ? 4 : 3;
        aa mv = aa_add(d0, aa_scale_rat(ab, W5_4x_n[i1], 25));
        aa mv2 = aa_sq(mv);
        m_w5[i1] = mv; m_w5[i2] = mv;
        aa Ax = aa_add(aa_scale_rat(rho_t, -W5_4x_n[i1], 25), aa_scale_rat(aa_mul(d0, ep), W5_1mx_n[i1], 50));
        aa Bx = aa_scale_rat(aa_mul(d0, eq), W5_1mx_n[i1], 50);
        aa sn_nq = aa_scale_rat(aa_mul(t, nq_v), W5_2sn_n[i1], 25);
        aa sn_np = aa_scale_rat(aa_mul(t, np_v), W5_2sn_n[i1], 25);
        def_w5[i1] = aa_sub(mv2, aa_add(aa_sq(aa_add(Ax, sn_nq)), aa_sq(aa_sub(Bx, sn_np))));
        def_w5[i2] = aa_sub(mv2, aa_add(aa_sq(aa_sub(Ax, sn_nq)), aa_sq(aa_add(Bx, sn_np))));
        if (aa_hi(&def_w5[i1]) < 0 || aa_hi(&def_w5[i2]) < 0) return -1;
        /* 4 * sin^2 = (2 sin)^2 = W5_2sn_n^2 / 625 */
        i128 sn2_4 = W5_2sn_n[i1] * W5_2sn_n[i1];
        aa dpair = aa_sub(aa_scale_rat(mv2, 2, 1),
                          aa_scale_rat(aa_add(aa_add(aa_sq(Ax), aa_sq(Bx)), aa_scale_rat(aa_mul(d0, n2_hat), sn2_4, 625)), 2, 1));
        if (aa_hi(&dpair) < 0) return -1;
        if (p == 0) def_14 = dpair; else def_23 = dpair;
    }

    /* --- TIER 1A: Phase-independent parallelogram u2 bound --- */
    {
        i128 eta_hi = box->hi[1];
        i128 rmu_hi = imax128(0, aa_hi(&rho_t));
        i128 n2_hi = imax128(0, aa_hi(&n2_hat));
        i128 nu_hi = shift_ceil_pos(box->hi[0] * fp_sqrt_ceil(n2_hi));
        i128 p_arg = shift_ceil_pos((i128)2 * eta_hi * eta_hi) + (i128)2 * rmu_hi;
        i128 s_hi = imax128(0, aa_hi(&s));
        i128 y_arg = shift_ceil_pos(s_hi * eta_hi) + nu_hi;
        i128 arg_sq = B + shift_ceil_pos((i128)4 * p_arg * p_arg + (i128)8 * y_arg * y_arg);
        i128 n2_para = fp_sqrt_ceil(arg_sq);
        i128 r2_n2 = div_ceil(n2_para * (R_NUM * R_NUM), R_DEN * R_DEN);
        if (r2_n2 > R2_SQRT2_FP) r2_n2 = R2_SQRT2_FP;
        i128 r1_s = div_ceil(s_hi * R_NUM, R_DEN);
        i128 ub_p = r1_s + r2_n2 + R3_S3_FP + R4_S4_FP + TAIL5_FP;
        if (ub_p < HALF_B) { *ub_out = ub_p; return 0; }
    }

    /* Rational Weierstrass theta(u) = (-2 u + i(1 - u^2)) / (1 + u^2) */
    aa u2_v = aa_sq(u);
    aa inv_1pu2;
    if (!aa_inv(aa_add_c(u2_v, B), &inv_1pu2)) return 1;
    caa theta = caa_mk(aa_mul(aa_scale_rat(u, -2, 1), inv_1pu2),
                       aa_mul(aa_add_c(aa_neg(u2_v), B), inv_1pu2));

    caa mu_t = caa_scale(theta, rho_t);
    caa eps0 = caa_mul(caa_mk(aa_mul(d0, ep), aa_mul(d0, eq)), theta);
    caa nu   = caa_mul(caa_mk(aa_mul(t, np_v), aa_mul(t, nq_v)), theta);

    caa h1_0 = caa_add(caa_add(mu_t, caa_scale_rat(eps0, 1, 4)), nu);
    caa h1_1 = caa_add(caa_scale_rat(mu_t, -2, 1), caa_scale_rat(eps0, 1, 2));
    caa h1_2 = caa_sub(caa_add(mu_t, caa_scale_rat(eps0, 1, 4)), nu);

    /* --- TIER 1B: Affine u2 bound --- */
    caa u2_0 = caa_mk(aa_add(aa_sq(a), h1_0.re), h1_0.im);
    caa u2_1 = caa_mk(aa_add(aa_scale_rat(ab, 2, 1), h1_1.re), h1_1.im);
    caa u2_2 = caa_mk(aa_add(aa_sq(b), h1_2.re), h1_2.im);
    aa n2_aa = aa_add(aa_add(caa_abs_ub_aa(u2_0), caa_abs_ub_aa(u2_1)), caa_abs_ub_aa(u2_2));
    aa rs_n2 = aa_add(scale_r1(s), scale_r2(n2_aa));
    i128 ub_t1a = aa_hi(&rs_n2) + R3_S3_FP + R4_S4_FP + TAIL5_FP;
    i128 ub_t1b = aa_hi(&(aa){scale_r1(s).c, {scale_r1(s).g[0],scale_r1(s).g[1],scale_r1(s).g[2],scale_r1(s).g[3],scale_r1(s).g[4],scale_r1(s).g[5],scale_r1(s).g[6],scale_r1(s).g[7]}, scale_r1(s).r}) + R2_SQRT2_FP + R3_S3_FP + R4_S4_FP + TAIL5_FP;
    i128 ub_t1 = imin128(ub_t1a, ub_t1b);
    if (ub_t1 < HALF_B) { *ub_out = ub_t1; return 0; }

    /* --- TIER 2: Full W4/W5_Q combined-E_{u4} with exact AM-GM affine errors --- */
    caa h1_w_i  = caa_add(caa_mul_crat(mu_t, 0, -2, 1), caa_add(caa_scale_rat(nu, 2, 1), caa_mul_crat(eps0, 0,  1, 2)));
    caa h1_w_mi = caa_add(caa_mul_crat(mu_t, 0,  2, 1), caa_add(caa_scale_rat(nu, 2, 1), caa_mul_crat(eps0, 0, -1, 2)));
    caa ch0_i  = caa_mk(a, aa_neg(b));
    caa ch0_mi = caa_mk(a, b);
    aa inv_mi, inv_mm1;
    if (!aa_inv(m_i, &inv_mi) || !aa_inv(m_m1, &inv_mm1)) return 1;

    caa h2_v[4];
    h2_v[1] = caa_scale(caa_mul(caa_neg(ch0_i), caa_sq(h1_w_i)), inv_mi);
    caa h1_m1 = caa_scale_rat(mu_t, 4, 1);
    h2_v[2] = caa_scale(caa_sq(h1_m1), aa_mul(aa_scale_rat(eta, -2, 1), inv_mm1));
    h2_v[3] = caa_scale(caa_mul(caa_neg(ch0_mi), caa_sq(h1_w_mi)), inv_mi);

    static const i128 m1r[4] = {1, 0, -1, 0}, m1i[4] = {0, -1, 0, 1};
    static const i128 m2r[4] = {1, -1, 1, -1};
    static const i128 m3r[4] = {1, 0, -1, 0}, m3i[4] = {0, 1, 0, -1};
    caa h2_c[4];
    for (int j = 0; j < 4; j++) {
        caa s1 = caa_mul_crat(h2_v[1], m1r[j], m1i[j], 1);
        caa s2 = caa_scale_rat(h2_v[2], m2r[j], 1);
        caa s3 = caa_mul_crat(h2_v[3], m3r[j], m3i[j], 1);
        h2_c[j] = caa_scale_rat(caa_add(caa_add(s1, s2), s3), 1, 4);
    }

    aa e2_0_aa = d0;
    aa e2_1_aa = aa_mul(def_i, inv_mi);
    aa e2_2_aa = aa_mul(def_m1, inv_mm1);
    aa e2_3_aa = aa_mul(def_mi, inv_mi);
    aa e2_13p_aa = aa_mul(def_i_pair, inv_mi);
    aa U2_ind  = aa_add(aa_add(aa_sq(e2_0_aa), aa_sq(e2_2_aa)), aa_add(aa_sq(e2_1_aa), aa_sq(e2_3_aa)));
    aa U2_pair = aa_add(aa_add(aa_sq(e2_0_aa), aa_sq(e2_2_aa)), aa_sq(e2_13p_aa));
    aa U2 = (aa_hi(&U2_pair) < aa_hi(&U2_ind)) ? U2_pair : U2_ind;
    /* AM-GM: for ANY positive integer S2_0 > 0, sqrt(U) <= U/(2 S2_0) + S2_0/2! */
    i128 u2_mid = (imax128(0, U2.c) + imax128(0, aa_hi(&U2))) >> 1;
    i128 S2_0 = fp_sqrt_ceil(imax128(B >> 26, u2_mid));
    /* U/(2 S2_0) in fp = U * B / (2 S2_0) = aa_scale_rat(U, B, 2*S2_0)!
       Wait: a.c * B could be ~ B^2 = 2^88, fits easily in i128! */
    aa err_h2_aa = aa_add_c(aa_scale_rat(U2, B, (i128)2 * S2_0), div_ceil(S2_0, 2));

    aa a2 = aa_sq(a), b2 = aa_sq(b);
    aa a3 = aa_mul(a2, a), b3 = aa_mul(b2, b);
    caa u3_c[4];
    u3_c[0] = caa_add(caa_mk(a3, aa_const(0)), caa_add(caa_scale(h1_0, aa_scale_rat(a, 2, 1)), h2_c[0]));
    u3_c[1] = caa_add(caa_mk(aa_scale_rat(aa_mul(a2, b), 3, 1), aa_const(0)),
                      caa_add(caa_add(caa_scale(h1_0, aa_scale_rat(b, 2, 1)), caa_scale(h1_1, aa_scale_rat(a, 2, 1))), h2_c[1]));
    u3_c[2] = caa_add(caa_mk(aa_scale_rat(aa_mul(a, b2), 3, 1), aa_const(0)),
                      caa_add(caa_add(caa_scale(h1_1, aa_scale_rat(b, 2, 1)), caa_scale(h1_2, aa_scale_rat(a, 2, 1))), h2_c[2]));
    u3_c[3] = caa_add(caa_mk(b3, aa_const(0)), caa_add(caa_scale(h1_2, aa_scale_rat(b, 2, 1)), h2_c[3]));
    aa n3_aa = aa_add(aa_add(aa_add(caa_abs_ub_aa(u3_c[0]), caa_abs_ub_aa(u3_c[1])),
                             aa_add(caa_abs_ub_aa(u3_c[2]), caa_abs_ub_aa(u3_c[3]))), err_h2_aa);

    /* Combined Q4(w) = 2 h0(w) h2(w) + h3(w) interpolated directly on W5_Q (ZERO residual!) */
    caa q4_v[5];
    aa e4_0_aa = aa_mul(aa_add_c(aa_scale_rat(s, 2, 1), B), d0);
    aa inv_mw5[5], mD_aa[5];
    i128 ph_fp[5];
    for (int idx = 1; idx < 5; idx++) {
        caa h1v = caa_add(caa_mul_crat(mu_t, C_MU_R[idx], C_MU_I[idx], 625),
                          caa_add(caa_mul_crat(nu, C_NU_R[idx], C_NU_I[idx], 625),
                                  caa_mul_crat(eps0, C_EP_R[idx], C_EP_I[idx], 2500)));
        caa h0v = caa_mk(aa_add(a, aa_scale_rat(b, W5_re_n[idx], 25)), aa_scale_rat(b, W5_im_n[idx], 25));
        caa ch0 = caa_conj(h0v);
        aa inv_m;
        if (!aa_inv(m_w5[idx], &inv_m)) return 1;
        inv_mw5[idx] = inv_m;
        aa inv_m2 = aa_sq(inv_m);
        caa h1_2 = caa_sq(h1v);
        caa h1_3 = caa_mul(h1_2, h1v);
        /* q4*(w) = 2 h0 (-conj(h0) h1^2 / m) + conj(h0)^2 h1^3 / m^2 = (2 - 2/m) h1^2 + conj(h0)^2 h1^3 / m^2 */
        caa term_h2 = caa_scale(h1_2, aa_add_c(aa_scale_rat(inv_m, -2, 1), (i128)2 * B));
        caa term_h3 = caa_scale(caa_mul(caa_sq(ch0), h1_3), inv_m2);
        q4_v[idx] = caa_add(term_h2, term_h3);

        mD_aa[idx] = aa_mul(def_w5[idx], inv_m);
        caa K1_z = caa_sub(h0v, caa_scale(caa_mul(ch0, h1v), inv_m));
        aa K1_2 = caa_abs2(K1_z);
        i128 k1_2_hi = imax128(0, aa_hi(&K1_2));
        i128 K1 = fp_sqrt_ceil(k1_2_hi);
        /* Exact 1-line Schwarz-Pick bound: |m s_1| <= D and |m s_2| <= D => |E_{u4}| <= (2 K_1 + 1) D! */
        ph_fp[idx] = (i128)2 * K1 + B;
    }
    i128 ph14 = imax128(ph_fp[1], ph_fp[4]);
    aa sq14_ind  = aa_add(aa_sq(aa_scale_fp(mD_aa[1], ph_fp[1])), aa_sq(aa_scale_fp(mD_aa[4], ph_fp[4])));
    aa sq14_pair = aa_sq(aa_scale_fp(aa_mul(def_14, inv_mw5[1]), ph14));
    aa sq14_aa = (aa_hi(&sq14_pair) < aa_hi(&sq14_ind)) ? sq14_pair : sq14_ind;

    i128 ph23 = imax128(ph_fp[2], ph_fp[3]);
    aa sq23_ind  = aa_add(aa_sq(aa_scale_fp(mD_aa[2], ph_fp[2])), aa_sq(aa_scale_fp(mD_aa[3], ph_fp[3])));
    aa sq23_pair = aa_sq(aa_scale_fp(aa_mul(def_23, inv_mw5[2]), ph23));
    aa sq23_aa = (aa_hi(&sq23_pair) < aa_hi(&sq23_ind)) ? sq23_pair : sq23_ind;

    aa U4 = aa_add(aa_sq(e4_0_aa), aa_add(sq14_aa, sq23_aa));
    i128 u4_mid = (imax128(0, U4.c) + imax128(0, aa_hi(&U4))) >> 1;
    i128 S4_0 = fp_sqrt_ceil(imax128(B >> 26, u4_mid));
    aa err_u4_raw = aa_add_c(aa_scale_rat(U4, B, (i128)2 * S4_0), div_ceil(S4_0, 2));
    /* Multiply by exact spectral norm bound C5_Q = 1031 / 1000! */
    aa err_u4_aa = aa_scale_rat(err_u4_raw, 1031, 1000);

    /* Exact q4_c = L @ q4_v using exact integer matrix (L_re_i, L_im_i) / 77760! */
    caa q4_c[5];
    for (int j = 0; j < 5; j++) {
        caa acc = caa_mk(aa_const(0), aa_const(0));
        for (int m = 1; m < 5; m++) {
            acc = caa_add(acc, caa_mul_crat(q4_v[m], L_re_i[j][m], L_im_i[j][m], D_L));
        }
        q4_c[j] = acc;
    }

    caa h1sq[5];
    h1sq[0] = caa_sq(h1_0);
    h1sq[1] = caa_scale_rat(caa_mul(h1_0, h1_1), 2, 1);
    h1sq[2] = caa_add(caa_sq(h1_1), caa_scale_rat(caa_mul(h1_0, h1_2), 2, 1));
    h1sq[3] = caa_scale_rat(caa_mul(h1_1, h1_2), 2, 1);
    h1sq[4] = caa_sq(h1_2);

    aa h0_2[3] = {a2, aa_scale_rat(ab, 2, 1), b2};
    aa h0_4[5] = {aa_sq(a2), aa_scale_rat(aa_mul(a3, b), 4, 1), aa_scale_rat(aa_mul(a2, b2), 6, 1),
                  aa_scale_rat(aa_mul(a, b3), 4, 1), aa_sq(b2)};
    caa h1_arr[3] = {h1_0, h1_1, h1_2};

    caa u4_c[5];
    for (int j = 0; j < 5; j++) {
        caa v = caa_add(q4_c[j], caa_add(h1sq[j], caa_mk(h0_4[j], aa_const(0))));
        for (int p = 0; p < 3; p++) {
            int q = j - p;
            if (q >= 0 && q < 3) v = caa_add(v, caa_scale(h1_arr[q], aa_scale_rat(h0_2[p], 3, 1)));
        }
        u4_c[j] = v;
    }
    aa n4_main_aa = caa_abs_ub_aa(u4_c[0]);
    for (int j = 1; j < 5; j++) n4_main_aa = aa_add(n4_main_aa, caa_abs_ub_aa(u4_c[j]));
    aa n4_aa = aa_add(n4_main_aa, err_u4_aa);

    aa rs_aa = scale_r1(s);
    aa t2_0 = scale_r2(n2_aa), t2_1 = aa_const(R2_SQRT2_FP);
    aa t3_0 = scale_r3(n3_aa), t3_1 = aa_const(R3_S3_FP);
    aa t4_0 = scale_r4(n4_aa), t4_1 = aa_const(R4_S4_FP);

    i128 best_ub = B * 10;
    for (int c2 = 0; c2 < 2; c2++) {
        aa t2 = (c2 == 0) ? t2_0 : t2_1;
        for (int c3 = 0; c3 < 2; c3++) {
            aa t3 = (c3 == 0) ? t3_0 : t3_1;
            for (int c4 = 0; c4 < 2; c4++) {
                aa t4 = (c4 == 0) ? t4_0 : t4_1;
                aa tot = aa_add(aa_add(rs_aa, t2), aa_add(t3, t4));
                i128 v = aa_hi(&tot) + TAIL5_FP;
                if (v < best_ub) best_ub = v;
            }
        }
    }
    *ub_out = best_ub;
    return (best_ub < HALF_B) ? 0 : 1;
}

/* Preorder tree verifier */
static const uint8_t *g_buf = NULL;
static size_t g_pos = 0, g_len = 0;
static long long g_splits = 0, g_cert = 0, g_infeas = 0, g_fail = 0;
static i128 g_worst_ub = 0;

static void walk_verify(IBox box, int depth) {
    if (g_pos >= g_len) { fprintf(stderr, "ERROR: unexpected EOF!\n"); g_fail++; return; }
    uint8_t op = g_buf[g_pos++];
    if (op == 254 || op == 255) {
        i128 ub = 0;
        int st = verify_leaf_exact(&box, &ub);
        if (st == -1) {
            g_infeas++;
        } else if (st == 0) {
            g_cert++;
            if (ub > g_worst_ub) g_worst_ub = ub;
        } else {
            g_fail++;
            if (g_fail <= 5) {
                fprintf(stderr, "LEAF FAIL at depth=%d op=%u ub_excess=%lld\n",
                        depth, (unsigned)op, (long long)(ub - HALF_B));
            }
        }
        return;
    }
    if (op >= 8) { fprintf(stderr, "ERROR: invalid opcode %u!\n", (unsigned)op); g_fail++; return; }
    g_splits++;
    i128 lo = box.lo[op], hi = box.hi[op];
    if (((lo + hi) & 1) != 0) {
        fprintf(stderr, "ERROR: non-dyadic split at depth=%d dim=%u!\n", depth, (unsigned)op);
        g_fail++;
        return;
    }
    i128 mid = (lo + hi) >> 1;
    IBox L = box, R = box;
    L.hi[op] = mid;
    R.lo[op] = mid;
    walk_verify(L, depth + 1);
    walk_verify(R, depth + 1);
}

int main(int argc, char **argv) {
    const char *path = (argc > 1) ? argv[1] : "bohr_k2_cert_3021.bin";
    init_exact_w5_coeffs();
    init_params(3021, 10000, 8384468431LL, 1000000000000LL);

    FILE *fp = fopen(path, "rb");
    if (!fp) { perror("fopen"); return 1; }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { fprintf(stderr, "fread error\n"); return 1; }
    fclose(fp);
    if (sz < 4 || memcmp(buf, "BK2T", 4) != 0) { fprintf(stderr, "Bad magic\n"); return 1; }

    g_buf = buf; g_len = (size_t)sz; g_pos = 4;
    for (int iu = 0; iu < 16; iu++) {
        IBox root;
        /* Exact dyadic root bounds in fixed-point B = 2^44:
           t in [0, 1/8], eta in [0, 15/32], rho in [0, 1],
           u in [-1 + iu/8, -1 + (iu+1)/8], ep,eq in [-1, 1], np,nq in [-9/16, 9/16] */
        root.lo[0] = 0;                 root.hi[0] = B >> 3;
        root.lo[1] = 0;                 root.hi[1] = (15 * B) >> 5;
        root.lo[2] = 0;                 root.hi[2] = B;
        root.lo[3] = -B + ((i128)iu * (B >> 3));
        root.hi[3] = -B + ((i128)(iu + 1) * (B >> 3));
        root.lo[4] = -B;                root.hi[4] = B;
        root.lo[5] = -B;                root.hi[5] = B;
        root.lo[6] = -((9 * B) >> 4);   root.hi[6] = (9 * B) >> 4;
        root.lo[7] = -((9 * B) >> 4);   root.hi[7] = (9 * B) >> 4;
        walk_verify(root, 0);
    }

    if (g_pos != g_len) {
        fprintf(stderr, "ERROR: trailing bytes in certificate (%zu vs %zu)!\n", g_pos, g_len);
        g_fail++;
    }
    printf("EXACT-INT (__int128, ZERO-FLOAT, B=2^%d) VERIFICATION OF %s:\n", SHIFT, path);
    printf("  splits=%lld | certified=%lld | infeasible=%lld | FAILURES=%lld\n",
           g_splits, g_cert, g_infeas, g_fail);
    printf("  max leaf ub = %lld / %lld  (HALF_B = %lld, strictly < 1/2 by %lld ulps!)\n",
           (long long)g_worst_ub, (long long)B, (long long)HALF_B, (long long)(HALF_B - g_worst_ub));
    free(buf);
    return (g_fail == 0) ? 0 : 1;
}
