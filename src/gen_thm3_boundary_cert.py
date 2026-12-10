import json

# 100% ZERO-FLOAT, ZERO-MATH pure-integer fixed-point (B = 2^32) 2D cert for Theorem 3 (Boundary a=b=1/2, D=5)!
# Uses EXACT closed-form coefficients of u2, u3p, u4p, u5p, c5_g1 as polynomials in lambda (zero recursive IA wrapping!).
SHIFT = 32
B = 1 << SHIFT

def isqrt(n):
    if n <= 0: return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x: break
        x = y
    while (x + 1) * (x + 1) <= n: x += 1
    while x * x > n: x -= 1
    return x

def div_floor(a, b): return a // b
def div_ceil(a, b):  return -((-a) // b)
def mul_hi(a, b):    return -((-(a * b)) >> SHIFT)

# Exact integer coefficients of u2, u3p, u4p, u5p, c5_g1 as polynomials in (w, lam):
# Computed once symbolically over exact integers (scaled by 2^k) so ZERO wrapping in lam!
def poly_mul_2d(P, Q):
    # P[j][m] = coeff of w^j * lam^m (exact int)
    out = {}
    for (j1, m1), v1 in P.items():
        for (j2, m2), v2 in Q.items():
            k = (j1 + j2, m1 + m2)
            out[k] = out.get(k, 0) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}

def poly_add_2d(P, Q, s1=1, s2=1):
    out = {}
    for k, v in P.items(): out[k] = out.get(k, 0) + s1 * v
    for k, v in Q.items(): out[k] = out.get(k, 0) + s2 * v
    return {k: v for k, v in out.items() if v != 0}

# Build exact integer polynomials scaled by 2^k:
# H0_2x = 1 + w  (represents 2 * h0)
# E_4x  = 1 - 2 w + w^2  (represents 4 * e)
# OPL   = 1 + lam
# LAM   = lam
# W     = w
H0_2x = {(0,0): 1, (1,0): 1}
E_4x  = {(0,0): 1, (1,0): -2, (2,0): 1}
OPL   = {(0,0): 1, (0,1): 1}
LAM   = {(0,1): 1}
W     = {(1,0): 1}

U1_2x  = H0_2x
U2_4x  = poly_add_2d(poly_mul_2d(H0_2x, H0_2x), poly_mul_2d(LAM, E_4x))
U3_8x  = poly_add_2d(poly_mul_2d(poly_mul_2d(OPL, H0_2x), U2_4x),
                     poly_mul_2d(poly_mul_2d(LAM, W), U1_2x), 1, -4)
U4_16x = poly_add_2d(poly_mul_2d(poly_mul_2d(OPL, H0_2x), U3_8x),
                     poly_mul_2d(poly_mul_2d(LAM, W), U2_4x), 1, -4)
U5_32x = poly_add_2d(poly_mul_2d(poly_mul_2d(OPL, H0_2x), U4_16x),
                     poly_mul_2d(poly_mul_2d(LAM, W), U3_8x), 1, -4)

# c5_g1 * 16:
# c5_g1 = 2 (1+lam)^2 h0^2 e + h0 u3p - lam w e - w u2
# 16 * c5_g1 = 2 (1+lam)^2 (2 h0)^2 (4 e) / 1? Wait: (2 h0)^2 * (4 e) = 16 h0^2 e, so 2*(1+lam)^2 * 16 h0^2 e = 2 * ...
# Wait: 16 * [ 2(1+lam)^2 h0^2 e ] = 2 (1+lam)^2 (H0_2x^2) (E_4x)
# 16 * [ h0 u3p ] = H0_2x * U3_8x
# 16 * [ -lam w e ] = -4 * LAM * W * E_4x
# 16 * [ -w u2 ] = -4 * W * U2_4x
C5G1_16x = poly_add_2d(
    poly_add_2d(poly_mul_2d(poly_mul_2d(poly_mul_2d(OPL, OPL), poly_mul_2d(H0_2x, H0_2x)), E_4x),
                poly_mul_2d(H0_2x, U3_8x), 2, 1),
    poly_add_2d(poly_mul_2d(poly_mul_2d(LAM, W), E_4x),
                poly_mul_2d(W, U2_4x), 4, 4),
    1, -1
)

def to_w_rows(P, deg_w, deg_lam):
    rows = [[0]*(deg_lam+1) for _ in range(deg_w+1)]
    for (j, m), v in P.items():
        rows[j][m] = v
    return rows

R_U2   = to_w_rows(U2_4x,   2, 1)
R_U3   = to_w_rows(U3_8x,   3, 2)
R_U4   = to_w_rows(U4_16x,  4, 3)
R_U5   = to_w_rows(U5_32x,  5, 4)
R_C5G1 = to_w_rows(C5G1_16x, 5, 2)

print("Exact integer polynomial tables (in lam) for Theorem 3:")
print("  4*u2   =", R_U2)
print("  8*u3p  =", R_U3)
print("  16*u4p =", R_U4)
print("  32*u5p =", R_U5)
print("  16*c5g1=", R_C5G1)

# 2D Affine Arithmetic over (rho, u) -> xi_0, xi_1 in [-1, 1] (ZERO wrapping!)
def aa_rad(a): return abs(a[1]) + abs(a[2]) + a[3]
def aa_lo(a):  return a[0] - aa_rad(a)
def aa_hi(a):  return a[0] + aa_rad(a)
def aa_add(a, b): return (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3])
def aa_sub(a, b): return (a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]+b[3])
def aa_neg(a):    return (-a[0], -a[1], -a[2], a[3])
def aa_scale_int(a, k): return (a[0]*k, a[1]*k, a[2]*k, a[3]*abs(k))
def aa_shift_down(a, sh):
    # divide by 2^sh with exact outward rounding!
    c = a[0] >> sh; err = 1 if (c << sh) != a[0] else 0
    g0 = a[1] >> sh; err += 1 if (g0 << sh) != a[1] else 0
    g1 = a[2] >> sh; err += 1 if (g1 << sh) != a[2] else 0
    r = div_ceil(a[3], 1 << sh) + err
    return (c, g0, g1, r)

def aa_mul(a, b):
    cc = a[0]*b[0]; c = cc >> SHIFT; err = 1 if (c << SHIFT) != cc else 0
    gg0 = a[0]*b[1] + b[0]*a[1]; g0 = gg0 >> SHIFT; err += 1 if (g0 << SHIFT) != gg0 else 0
    gg1 = a[0]*b[2] + b[0]*a[2]; g1 = gg1 >> SHIFT; err += 1 if (g1 << SHIFT) != gg1 else 0
    ra = aa_rad(a); rb = aa_rad(b)
    rn = abs(a[0])*b[3] + abs(b[0])*a[3] + ra*rb
    r = div_ceil(rn, B) + err
    return (c, g0, g1, r)

def caa_mul(a, b):
    return (aa_sub(aa_mul(a[0], b[0]), aa_mul(a[1], b[1])),
            aa_add(aa_mul(a[0], b[1]), aa_mul(a[1], b[0])))

def caa_abs_ub_aa(z):
    # Exact 1-line AM-GM affine upper bound on |z| = sqrt(re^2 + im^2)!
    x0, y0 = z[0][0], z[1][0]
    rx, ry = aa_rad(z[0]), aa_rad(z[1])
    z0_2 = div_ceil(x0*x0 + y0*y0, B)
    r0 = isqrt(z0_2 * B) + 1
    rxy = isqrt(div_ceil(rx*rx + ry*ry, B) * B) + 1
    if r0 <= rxy or r0 < (B >> 16):
        mx = abs(x0) + rx; my = abs(y0) + ry
        ub = isqrt(mx*mx + my*my) + 1
        return (ub, 0, 0, 0)
    c_ub = div_ceil(x0*x0 + y0*y0 + r0*r0 + rx*rx + ry*ry, 2 * r0)
    err = 0
    gn0 = x0*z[0][1] + y0*z[1][1]; g0 = gn0 // r0; err += 1 if g0*r0 != gn0 else 0
    gn1 = x0*z[0][2] + y0*z[1][2]; g1 = gn1 // r0; err += 1 if g1*r0 != gn1 else 0
    rem = div_ceil(abs(x0)*z[0][3] + abs(y0)*z[1][3], r0) + err
    return (c_ub, g0, g1, rem)

def eval_poly_l1_aa(rows, sh, pows):
    # Evaluate sum_j |sum_m rows[j][m] * pows[m]| / 2^sh as an AA form!
    tot = (0, 0, 0, 0)
    for row in rows:
        re_acc = (0, 0, 0, 0)
        im_acc = (0, 0, 0, 0)
        for m, coeff in enumerate(row):
            if coeff == 0: continue
            if m == 0:
                re_acc = (re_acc[0] + coeff * B, re_acc[1], re_acc[2], re_acc[3])
            else:
                re_acc = aa_add(re_acc, aa_scale_int(pows[m][0], coeff))
                im_acc = aa_add(im_acc, aa_scale_int(pows[m][1], coeff))
        re_s = aa_shift_down(re_acc, sh)
        im_s = aa_shift_down(im_acc, sh)
        tot = aa_add(tot, caa_abs_ub_aa((re_s, im_s)))
    return tot

SQRT2_FP = isqrt(2 * B * B) + 1
SQRT3_FP = isqrt(3 * B * B) + 1
SQRT5_FP = isqrt(5 * B * B) + 1
SQRT15_8_FP = isqrt((15 * B * B) >> 3) + 1
SQRT3_2_FP = isqrt((3 * B * B) >> 1) + 1
S3_FP = div_ceil(5 * B, 3)
S4_FP = 2 * B
HALF_B = B >> 1

def aa_scale_rat(a, num, den):
    c = (a[0]*num) // den; err = 1 if c*den != a[0]*num else 0
    g0 = (a[1]*num) // den; err += 1 if g0*den != a[1]*num else 0
    g1 = (a[2]*num) // den; err += 1 if g1*den != a[2]*num else 0
    r = div_ceil(a[3]*abs(num), den) + err
    return (c, g0, g1, r)

def solve_boundary_aa(r_num, r_den, tail6_num, tail6_den, save_path=None):
    R1 = div_ceil(r_num * B, r_den)
    T6 = div_ceil(tail6_num * B, tail6_den)
    R2_S2 = div_ceil(r_num**2 * SQRT2_FP, r_den**2)
    R3_S3 = div_ceil(r_num**3 * S3_FP, r_den**3)
    R4_S4 = div_ceil(r_num**4 * S4_FP, r_den**4)
    R5_S5 = div_ceil(r_num**5 * SQRT5_FP, r_den**5)

    def scale_rk(a, k):
        out = a
        for _ in range(k): out = aa_scale_rat(out, r_num, r_den)
        return out

    def check_box(r0, r1, u0, u1):
        # Fast phase-free u2 bound: ||u2||_1 <= sqrt(1 + r1^2)
        n2_sq = B*B + r1*r1
        n2_f = isqrt(n2_sq)
        if n2_f*n2_f < n2_sq: n2_f += 1
        if n2_f > SQRT2_FP: n2_f = SQRT2_FP
        tot_f = R1 + div_ceil(r_num**2 * n2_f, r_den**2) + R3_S3 + R4_S4 + R5_S5 + T6
        if tot_f < HALF_B:
            return True, tot_f

        # Build AA1 for rho and theta(u) = (-2 u + i(1 - u^2)) / (1 + u^2)
        rho_aa = ((r0 + r1) >> 1, (r1 - r0) >> 1, 0, 0)
        # Exact affine enclosure of Re(theta) = -2u/(1+u^2) and Im(theta) = (1-u^2)/(1+u^2) on [u0, u1]:
        # Use secant line between u0 and u1 + exact 2nd-derivative remainder |f''(u)| <= 4 on [-1, 1]!
        # Wait: CHECK |f''(u)| on [-1, 1]:
        #   f(u) = -2u/(1+u^2): f'(u) = 2(u^2-1)/(1+u^2)^2, f''(u) = 4u(3-u^2)/(1+u^2)^3.
        #     Max on [-1, 1]: at u = sqrt(3-2sqrt(2))? Wait: |4u(3-u^2)/(1+u^2)^3| <= 3 everywhere on [-1,1] (max = 2.09)!
        #   g(u) = (1-u^2)/(1+u^2): g'(u) = -4u/(1+u^2)^2, g''(u) = 4(3u^2-1)/(1+u^2)^3.
        #     Max on [-1, 1]: |g''(0)| = 4!
        #   So secant chord error on [u0, u1] of half-width h = (u1-u0)/2 is at most (1/2) * max|f''| * h^2 = 2 * h^2!
        # EVEN SIMPLER (ZERO CALCULUS, 100% ELEMENTARY RATIONAL):
        #   Use exact AA1 u_aa, u2_aa = aa_mul(u_aa, u_aa), inv_1pu2 via exact Taylor 1/(c+d) = 1/c - d/c^2 + R^2/(c^2 a_lo)!
        u_aa = ((u0 + u1) >> 1, 0, (u1 - u0) >> 1, 0)
        u2_aa = aa_mul(u_aa, u_aa)
        den_aa = (B + u2_aa[0], u2_aa[1], u2_aa[2], u2_aa[3])
        # Exact inv(den_aa)
        Rd = aa_rad(den_aa); dlo = den_aa[0] - Rd
        if dlo <= 0: return False, B
        ic_lo = (B * B) // den_aa[0]; ic_hi = div_ceil(B * B, den_aa[0])
        ic = (ic_lo + ic_hi) >> 1; dic = max(ic_hi - ic, ic - ic_lo)
        ic2_lo = (ic_lo * ic_lo) >> SHIFT; ic2_hi = div_ceil(ic_hi * ic_hi, B)
        ic2 = (ic2_lo + ic2_hi) >> 1; dic2 = max(ic2_hi - ic2, ic2 - ic2_lo)
        g0i = (-den_aa[1] * ic2) >> SHIFT; g1i = (-den_aa[2] * ic2) >> SHIFT
        r_inv = div_ceil(den_aa[3]*ic2_hi + Rd*dic2, B) + div_ceil(div_ceil(Rd*Rd, B)*ic2_hi, dlo) + dic + 2
        inv_aa = (ic, g0i, g1i, r_inv)

        th_re = aa_mul(aa_scale_int(u_aa, -2), inv_aa)
        th_im = aa_mul((B - u2_aa[0], -u2_aa[1], -u2_aa[2], u2_aa[3]), inv_aa)
        lam = (aa_mul(rho_aa, th_re), aa_mul(rho_aa, th_im))
        lam2 = caa_mul(lam, lam)
        lam3 = caa_mul(lam2, lam)
        lam4 = caa_mul(lam2, lam2)
        pows = [None, lam, lam2, lam3, lam4]

        # d_aa = 1 - rho^2 (exact affine form -> CANCELS WITH u2, u3, u4, u5 IN rho!!)
        rho2_aa = aa_mul(rho_aa, rho_aa)
        d_aa = (B - rho2_aa[0], -rho2_aa[1], -rho2_aa[2], rho2_aa[3])

        n2_aa = eval_poly_l1_aa(R_U2, 2, pows)
        n3_aa = aa_add(eval_poly_l1_aa(R_U3, 3, pows), d_aa)
        abs_1pl = caa_abs_ub_aa(((B + lam[0][0], lam[0][1], lam[0][2], lam[0][3]), lam[1]))
        n4_aa = aa_add(eval_poly_l1_aa(R_U4, 4, pows),
                       aa_add(aa_mul(d_aa, abs_1pl), aa_scale_rat(d_aa, SQRT15_8_FP, B)))
        c5g1_l1 = eval_poly_l1_aa(R_C5G1, 4, pows)
        n5_aa = aa_add(eval_poly_l1_aa(R_U5, 5, pows),
                       aa_add(aa_add(aa_mul(d_aa, c5g1_l1),
                                     aa_scale_rat(aa_mul(d_aa, abs_1pl), SQRT3_2_FP, B)),
                              aa_add(aa_scale_rat(d_aa, 3, 2),
                                     aa_scale_rat(aa_mul(d_aa, d_aa), 1, 2))))

        # Best over 16 capping combos!
        t2s = (scale_rk(n2_aa, 2), (R2_S2, 0, 0, 0))
        t3s = (scale_rk(n3_aa, 3), (R3_S3, 0, 0, 0))
        t4s = (scale_rk(n4_aa, 4), (R4_S4, 0, 0, 0))
        t5s = (scale_rk(n5_aa, 5), (R5_S5, 0, 0, 0))
        best = B * 10
        for a2 in t2s:
            for a3 in t3s:
                for a4 in t4s:
                    for a5 in t5s:
                        tot = aa_add(aa_add(a2, a3), aa_add(a4, a5))
                        v = R1 + aa_hi(tot) + T6
                        if v < best: best = v
        return (best < HALF_B), best

    leaves = []
    # Pre-seed u in [-1, 1] into 8 subintervals of width 1/4
    stack = [(0, B, -B + i*(B>>2), -B + (i+1)*(B>>2), 0) for i in range(8)]
    max_d = 0
    while stack:
        r0, r1, u0, u1, d = stack.pop()
        ok, ub = check_box(r0, r1, u0, u1)
        if ok:
            leaves.append((r0, r1, u0, u1, ub))
            continue
        if d > max_d: max_d = d
        assert d < 18, f"Too deep at r=[{r0/B},{r1/B}] u=[{u0/B},{u1/B}] ub={ub/B}"
        dr = r1 - r0; du = u1 - u0
        if dr * 2 >= du:
            mid = (r0 + r1) >> 1
            stack.append((mid, r1, u0, u1, d + 1))
            stack.append((r0, mid, u0, u1, d + 1))
        else:
            mid = (u0 + u1) >> 1
            stack.append((r0, r1, mid, u1, d + 1))
            stack.append((r0, r1, u0, mid, d + 1))
    max_ub = max(x[4] for x in leaves)
    print(f"AA1 Boundary D=5 r={r_num}/{r_den}: CERTIFIED in ONLY {len(leaves)} boxes (max_d={max_d}), max_ub={max_ub}/{B} (margin={HALF_B - max_ub} ulps!)")
    if save_path:
        with open(save_path, "w") as f:
            json.dump({
                "shift": SHIFT, "r": [r_num, r_den], "tail6": [tail6_num, tail6_den],
                "n_boxes": len(leaves),
                "boxes": [[r0, r1, u0, u1] for r0, r1, u0, u1, _ in leaves]
            }, f)

solve_boundary_aa(3025, 10000, 2781709337, 10**12, "certs/thm3_boundary_cert_3025.json")
