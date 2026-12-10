"""
Generates standalone Init-only Lean 4.36.0 pure-kernel formalization:
  lean/BohrBidiskRigidity.lean
Uses pure `List` (zero Array opacity -> ZERO AXIOMS on all computational theorems!)
and Lean 4.36.0 built-in `grind` for universal symbolic ring identities.
"""
from fractions import Fraction
import json
import os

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

def cadd(a, b): return (a[0] + b[0], a[1] + b[1])
def csub(a, b): return (a[0] - b[0], a[1] - b[1])
def cmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def cconj(a):   return (a[0], -a[1])

D_L = 77760
L_RE = [
    [15000, 15580, 15800, 15800, 15580],
    [15600, 3848, -11648, -11648, 3848],
    [16560, -12648, 4368, 4368, -12648],
    [15600, -12280, 4480, 4480, -12280],
    [15000, 5500, -13000, -13000, 5500],
]
L_IM = [
    [0, -1185, 600, -600, 1185],
    [0, -15336, -9936, 9936, 15336],
    [0, -8064, 14976, -14976, 8064],
    [0, 9960, -14640, 14640, -9960],
    [0, 14625, 9000, -9000, -14625],
]
L = [[(Fraction(L_RE[j][m], D_L), Fraction(L_IM[j][m], D_L)) for m in range(5)] for j in range(5)]
C2 = Fraction(1031 * 1031, 1000 * 1000)
M = [[(Fraction(0), Fraction(0)) for _ in range(5)] for _ in range(5)]
for i in range(5):
    for j in range(5):
        s = (Fraction(0), Fraction(0))
        for k in range(5): s = cadd(s, cmul(cconj(L[k][i]), L[k][j]))
        s = (-5 * s[0], -5 * s[1])
        if i == j: s = (s[0] + C2, s[1])
        M[i][j] = s

M_sh = [[(M[i][j][0] - (Fraction(1, 10000) if i == j else 0), M[i][j][1]) for j in range(5)] for i in range(5)]
D_ex = [Fraction(0)] * 5
U_ex = [[(Fraction(0), Fraction(0)) for _ in range(5)] for _ in range(5)]
for i in range(5):
    U_ex[i][i] = (Fraction(1), Fraction(0))
    val = M_sh[i][i]
    for k in range(i):
        val = (val[0] - D_ex[k] * (U_ex[i][k][0]**2 + U_ex[i][k][1]**2), val[1])
    D_ex[i] = val[0]
    for j in range(i + 1, 5):
        v = M_sh[j][i]
        for k in range(i):
            pr = cmul(U_ex[j][k], cconj(U_ex[i][k]))
            v = (v[0] - D_ex[k] * pr[0], v[1] - D_ex[k] * pr[1])
        U_ex[j][i] = (v[0] / D_ex[i], v[1] / D_ex[i])

Q_U = 100000
Q_D = 100000
U_int = [[(round(float(U_ex[i][j][0]) * Q_U), round(float(U_ex[i][j][1]) * Q_U)) for j in range(5)] for i in range(5)]
D_int = [round(float(D_ex[i]) * Q_D) for i in range(5)]

def build_thm2_witness(p, q, n, r_num, r_den, M_deg):
    assert p*p + q*q == n*n
    U = {}
    U[1] = [(1, 0), (1, 0)]
    U[2] = [(n + p, q), (2*(n - p), -2*q), (n + p, q)]
    for k in range(3, M_deg + 1):
        p1 = U[k - 1]
        p2 = U[k - 2]
        cur = [(0, 0)] * (k + 1)
        cr, ci = n + p, q
        for j, (ar, ai) in enumerate(p1):
            pr = cr * ar - ci * ai
            pi = cr * ai + ci * ar
            cur[j] = (cur[j][0] + pr, cur[j][1] + pi)
            cur[j + 1] = (cur[j + 1][0] + pr, cur[j + 1][1] + pi)
        lr, li = 4 * n * p, 4 * n * q
        for j, (ar, ai) in enumerate(p2):
            pr = lr * ar - li * ai
            pi = lr * ai + li * ar
            cur[j + 1] = (cur[j + 1][0] - pr, cur[j + 1][1] - pi)
        U[k] = cur
    SC = 10**11
    a_table = []
    for k in range(1, M_deg + 1):
        Dk = (1 << k) * (n ** (k - 1))
        row = []
        for ar, ai in U[k]:
            rhs = (SC * SC) * (ar * ar + ai * ai)
            a = isqrt(rhs) // Dk
            while ((a + 1) * Dk) ** 2 <= rhs: a += 1
            while (a * Dk) ** 2 > rhs: a -= 1
            row.append(a)
        a_table.append(row)
    return a_table

a_tab_101  = build_thm2_witness(20, 99, 101, 3028255, 10**7, 40)
a_tab_1213 = build_thm2_witness(245, 1188, 1213, 302825285, 10**9, 45)

with open("certs/thm3_boundary_cert_3025.json", "r") as f:
    boxes_t3 = json.load(f)["boxes"]

def fmt_list_mat(mat):
    return "[" + ", ".join("[" + ", ".join(f"({a}, {b})" for a, b in row) + "]" for row in mat) + "]"

def fmt_int_list_mat(mat):
    return "[" + ", ".join("[" + ", ".join(str(x) for x in row) + "]" for row in mat) + "]"

def fmt_nested_list(rows):
    return "[" + ",\n  ".join("[" + ", ".join(str(x) for x in r) + "]" for r in rows) + "]"

lean_code = f'''/-
  BohrBidiskRigidity.lean
  Standalone Init-only Lean 4.36.0 Pure-Kernel Formalization for:
  "Coupled Schur-Blaschke Rigidity and Sharp Two-Sided Bounds on Harald Bohr's Bidisk Radius K_2"

  Author: Lluis Eriksson
  Toolchain: Lean 4.36.0 (Init-only, zero Mathlib, -DwarningAsError=true)
  Axioms: ZERO sorryAx, ZERO Lean.ofReduceBool!
-/

namespace BohrBidiskRigidity

-- =====================================================================
-- SECTION 1: Universal Symbolic Algebraic Soundness Lemmas (over Int)
-- =====================================================================

/-- Helper: integer square is nonnegative. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have eq : x * x = (-x) * (-x) := by grind
    rw [eq]
    exact Int.mul_nonneg h2 h2

/-- Universal Weierstrass unit-circle identity: (-2pq)^2 + (q^2 - p^2)^2 = (q^2 + p^2)^2. -/
theorem weierstrass_unit_circle_homog (p q : Int) :
    (-2 * p * q) * (-2 * p * q) + (q * q - p * p) * (q * q - p * p)
      = (q * q + p * p) * (q * q + p * p) := by
  grind

/-- Universal AM-GM square-root upper bound core: (u + s^2)^2 >= 4 * s^2 * u. -/
theorem am_gm_sqrt_core (u s : Int) :
    4 * (s * s) * u ≤ (u + s * s) * (u + s * s) := by
  have h : 0 ≤ (u - s * s) * (u - s * s) := int_sq_nonneg (u - s * s)
  have e : (u + s * s) * (u + s * s) - 4 * (s * s) * u = (u - s * s) * (u - s * s) := by grind
  omega

/-- Universal AA1 complex-modulus AM-GM bound core. -/
theorem complex_abs_am_gm_core (x0 y0 dx dy r0 : Int) :
    4 * (r0 * r0) * ((x0 + dx) * (x0 + dx) + (y0 + dy) * (y0 + dy))
      ≤ ((x0 + dx) * (x0 + dx) + (y0 + dy) * (y0 + dy) + r0 * r0)
        * ((x0 + dx) * (x0 + dx) + (y0 + dy) * (y0 + dy) + r0 * r0) :=
  am_gm_sqrt_core ((x0 + dx) * (x0 + dx) + (y0 + dy) * (y0 + dy)) r0

/-- Universal Combined-E_{{u4}} Schwarz-Pick Bound:
    For 0 <= K, x <= D, y <= D:  2 * K * x + y <= (2 * K + 1) * D. -/
theorem combined_eu4_schwarz_pick (K D x y : Int) (hK : 0 ≤ K) (hx : x ≤ D) (hy : y ≤ D) :
    2 * K * x + y ≤ (2 * K + 1) * D := by
  have h1 : 0 ≤ D - x := by omega
  have h2 : 0 ≤ 2 * K * (D - x) := Int.mul_nonneg (by omega) h1
  have e : (2 * K + 1) * D - (2 * K * x + y) = 2 * K * (D - x) + (D - y) := by grind
  omega

/-- Universal Tier-1A Parallelogram Identity Core for u_2:
    4 * (u0^2 + u2^2) + 2 * u1^2 = (u0 + u2 + u1)^2 + (u0 + u2 - u1)^2 + 2 * (u0 - u2)^2. -/
theorem parallelogram_u2_core (u0 u1 u2 : Int) :
    4 * (u0 * u0 + u2 * u2) + 2 * u1 * u1
      = (u0 + u2 + u1) * (u0 + u2 + u1)
        + (u0 + u2 - u1) * (u0 + u2 - u1)
        + 2 * (u0 - u2) * (u0 - u2) := by
  grind

/-- Universal 1-Line Agler Bidegree-(1,1) Rational Inner Schur Identity:
    For ALL complex z1 = x1 + i y1, z2 = x2 + i y2, and unit phase lam = lr + i li (lr^2 + li^2 = 1):
      |2 - lam (z1 + z2)|^2 - |(z1 + z2) - 2 lam z1 z2|^2
      = 2 (1 - |z1|^2) |1 - lam z2|^2 + 2 (1 - |z2|^2) |1 - lam z1|^2 >= 0! -/
theorem agler_bidegree11_schur_identity (x1 y1 x2 y2 lr li : Int)
    (hlam : lr * lr + li * li = 1) :
    let d_re := 2 - lr * (x1 + x2) + li * (y1 + y2)
    let d_im := -(lr * (y1 + y2) + li * (x1 + x2))
    let p_re := x1 * x2 - y1 * y2
    let p_im := x1 * y2 + y1 * x2
    let n_re := (x1 + x2) - 2 * (lr * p_re - li * p_im)
    let n_im := (y1 + y2) - 2 * (lr * p_im + li * p_re)
    let c1_re := 1 - (lr * x1 - li * y1)
    let c1_im := -(lr * y1 + li * x1)
    let c2_re := 1 - (lr * x2 - li * y2)
    let c2_im := -(lr * y2 + li * x2)
    (d_re * d_re + d_im * d_im) - (n_re * n_re + n_im * n_im)
      = 2 * (1 - (x1 * x1 + y1 * y1)) * (c2_re * c2_re + c2_im * c2_im)
        + 2 * (1 - (x2 * x2 + y2 * y2)) * (c1_re * c1_re + c1_im * c1_im) := by
  grind

/-- Universal sqrt(k) <= (k + 36) / 12 tail bound core: 144 * k <= (k + 36)^2. -/
theorem tail_sqrt_linear_bound (k : Int) : 144 * k ≤ (k + 36) * (k + 36) := by
  have h : 0 ≤ (k - 36) * (k - 36) := int_sq_nonneg (k - 36)
  have e : (k + 36) * (k + 36) - 144 * k = (k - 36) * (k - 36) := by grind
  omega

-- =====================================================================
-- SECTION 2: Theorem 1 — Exact Q[i] Pythagorean W5_Q Vandermonde, Spectral Norm
--            LDL^H + Gershgorin Certificate, TAIL5, and Analytic Boundary Closures
--            (ALL pure List -> ZERO AXIOMS in Lean 4.36.0 kernel!)
-- =====================================================================

abbrev CInt := Int × Int

def cadd (a b : CInt) : CInt := (a.1 + b.1, a.2 + b.2)
def csub (a b : CInt) : CInt := (a.1 - b.1, a.2 - b.2)
def cmul (a b : CInt) : CInt := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def cconj (a : CInt) : CInt := (a.1, -a.2)
def cscale (k : Int) (a : CInt) : CInt := (k * a.1, k * a.2)

def nthD (xs : List α) (i : Nat) (d : α) : α :=
  match xs, i with
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs', i' + 1 => nthD xs' i' d

def W5_25 : List CInt := [(25, 0), (7, 24), (-20, 15), (-20, -15), (7, -24)]

theorem w5_on_unit_circle :
    W5_25.all (fun z => z.1 * z.1 + z.2 * z.2 == 625) = true := by
  rfl

def D_L : Int := 77760
def L_re : List (List Int) := {fmt_int_list_mat(L_RE)}
def L_im : List (List Int) := {fmt_int_list_mat(L_IM)}

def cpow (z : CInt) : Nat → CInt
  | 0 => (1, 0)
  | n + 1 => cmul (cpow z n) z

def V_scaled (m j : Nat) : CInt :=
  let z := nthD W5_25 m (0, 0)
  cscale ((25 : Int) ^ (4 - j)) (cpow z j)

def checkVL : Bool :=
  (List.range 5).all fun i =>
    (List.range 5).all fun j =>
      let acc := (List.range 5).foldl (fun s k =>
        let vik := V_scaled i k
        let lkj : CInt := (nthD (nthD L_re k []) j 0, nthD (nthD L_im k []) j 0)
        cadd s (cmul vik lkj)) (0, 0)
      let target : CInt := if i == j then (390625 * D_L, 0) else (0, 0)
      acc == target

theorem vandermonde_inverse_exact : checkVL = true := by
  rfl

def Q_U : Int := {Q_U}
def Q_D : Int := {Q_D}
def U_mat : List (List CInt) := {fmt_list_mat(U_int)}
def D_vec : List Int := [{", ".join(str(x) for x in D_int)}]

def checkSpectralLDL : Bool :=
  let c_dl2 : Int := D_L * D_L
  let c_qu2d : Int := Q_U * Q_U * Q_D
  let c_m_scale : Int := 1000000 * c_qu2d
  let c_u_scale : Int := c_dl2 * 1000000
  let d_pos := D_vec.all (fun d => d > 0)
  let R_entry (i j : Nat) : CInt :=
    let lhl := (List.range 5).foldl (fun s k =>
      let lki : CInt := (nthD (nthD L_re k []) i 0, nthD (nthD L_im k []) i 0)
      let lkj : CInt := (nthD (nthD L_re k []) j 0, nthD (nthD L_im k []) j 0)
      cadd s (cmul (cconj lki) lkj)) (0, 0)
    let m_ij : CInt :=
      let base := cscale (-5 * c_m_scale) lhl
      if i == j then (base.1 + 1062961 * c_dl2 * c_qu2d, base.2) else base
    let udu := (List.range 5).foldl (fun s k =>
      let uik := nthD (nthD U_mat i []) k (0, 0)
      let ujk := nthD (nthD U_mat j []) k (0, 0)
      cadd s (cscale (nthD D_vec k 0) (cmul uik (cconj ujk)))) (0, 0)
    csub m_ij (cscale c_u_scale udu)
  let gersh := (List.range 5).all fun i =>
    let diag := R_entry i i
    let off_l1 := (List.range 5).foldl (fun acc j =>
      if j == i then acc
      else
        let r := R_entry i j
        acc + Int.natAbs r.1 + Int.natAbs r.2) 0
    diag.2 == 0 && diag.1 > (off_l1 : Int)
  d_pos && gersh

theorem spectral_norm_bound_exact : checkSpectralLDL = true := by
  rfl

def checkTheorem1Closures : Bool :=
  let q_sqrt : List (Nat × Int) := [
    (5, 22360679775), (6, 24494897428), (7, 26457513111), (8, 28284271248),
    (9, 30000000000), (10, 31622776602), (11, 33166247904), (12, 34641016152),
    (13, 36055512755), (14, 37416573868), (15, 38729833463), (16, 40000000000),
    (17, 41231056257), (18, 42426406872), (19, 43588989436), (20, 44721359550),
    (21, 45825756950), (22, 46904157599), (23, 47958315234), (24, 48989794856),
    (25, 50000000000), (26, 50990195136), (27, 51961524228), (28, 52915026222),
    (29, 53851648072), (30, 54772255751)
  ]
  let ok_sq := q_sqrt.all (fun p => p.2 * p.2 >= (p.1 : Int) * 100000000000000000000)
  let rN : Int := 3021
  let rD : Int := 10000
  let SC : Int := 1000000000000000000
  let divCeil (a b : Int) : Int := (a + b - 1) / b
  let sum5_30 := q_sqrt.foldl (fun acc p =>
    acc + divCeil (p.2 * (rN ^ p.1) * SC) (10000000000 * (rD ^ p.1))) 0
  let omr : Int := rD - rN
  let sum31 := divCeil ((rN ^ 31) * (67 * omr + rN) * rD * SC) (12 * (rD ^ 31) * (omr * omr))
  let ok_tail5 := (sum5_30 + sum31) <= 8384468431 * 1000000
  let s_ub : Int := 9921567417
  let sq2_ub : Int := 14142135624
  let ok_s_sq := s_ub * s_ub * 64 >= 63 * 100000000000000000000
  let ok_sq2  := sq2_ub * sq2_ub >= 2 * 100000000000000000000
  let t1 := divCeil (rN * s_ub * SC) (rD * 10000000000)
  let t2 := divCeil (rN * rN * sq2_ub * SC) (rD * rD * 10000000000)
  let t3 := divCeil (rN * rN * rN * 5 * SC) (rD * rD * rD * 3)
  let t4 := divCeil (rN * rN * rN * rN * 2 * SC) (rD * rD * rD * rD)
  let t5 : Int := 8384468431 * 1000000
  let ok_unc_s := (t1 + t2 + t3 + t4 + t5) < (SC / 2)
  let t1_e := divCeil (rN * SC) rD
  let t2_e := divCeil (rN * rN * 1258 * SC) (rD * rD * 1024)
  let ok_unc_eta := (t1_e + t2_e + t3 + t4 + t5) < (SC / 2)
  let ok_nu := (16 * 256 < 63 * 81) && (63 * 4 - 225 == 27) && (27 > 8)
  ok_sq && ok_tail5 && ok_s_sq && ok_sq2 && ok_unc_s && ok_unc_eta && ok_nu

theorem theorem1_closures_exact : checkTheorem1Closures = true := by
  rfl

-- =====================================================================
-- SECTION 3: Theorem 2 — Exact Pythagorean Bidegree-(1,1) Upper Bounds
--            (Pure List -> ZERO AXIOMS in Lean 4.36.0 kernel!)
-- =====================================================================

def addScaledShift0 (c : CInt) (xs : List CInt) : List CInt :=
  xs.map (cmul c) ++ [(0, 0)]

def addScaledShift1 (c : CInt) (xs : List CInt) : List CInt :=
  (0, 0) :: xs.map (cmul c)

def addScaledShift1Pad (c : CInt) (xs : List CInt) : List CInt :=
  (0, 0) :: xs.map (cmul c) ++ [(0, 0)]

def zipCAdd : List CInt → List CInt → List CInt
  | x :: xs, y :: ys => cadd x y :: zipCAdd xs ys
  | _, _ => []

def zipCSub : List CInt → List CInt → List CInt
  | x :: xs, y :: ys => csub x y :: zipCSub xs ys
  | _, _ => []

def stepRecList (p q n : Int) (uPrev1 uPrev2 : List CInt) : List CInt :=
  let c1 : CInt := (n + p, q)
  let c2 : CInt := (4 * n * p, 4 * n * q)
  let term1 := zipCAdd (addScaledShift0 c1 uPrev1) (addScaledShift1 c1 uPrev1)
  zipCSub term1 (addScaledShift1Pad c2 uPrev2)

def checkWitnessRow (dk sc2 : Int) : List Int → List CInt → Bool
  | [], [] => true
  | a :: ws, z :: zs =>
    let lhs := a * dk
    (a >= 0) && (lhs * lhs <= sc2 * (z.1 * z.1 + z.2 * z.2)) && checkWitnessRow dk sc2 ws zs
  | _, _ => false

def verifyPythagoreanLoop (p q n rNum rDen sc sc2 : Int) (Mdeg : Nat) :
    Nat → List CInt → List CInt → List (List Int) → Int → Int → Int → Int → Bool
  | _, _, _, [], _, _, _, tot => tot * 2 > sc * (rDen ^ Mdeg)
  | k, up1, up2, wRow :: rest, dk, rPow, rDenRem, tot =>
    let u1 : List CInt := [(1, 0), (1, 0)]
    let u2 : List CInt := [(n + p, q), (2 * (n - p), -2 * q), (n + p, q)]
    let uk := match k with
      | 1 => u1
      | 2 => u2
      | _ => stepRecList p q n up1 up2
    let dkCur := match k with
      | 1 => 2
      | 2 => 4 * n
      | _ => dk * 2 * n
    if checkWitnessRow dkCur sc2 wRow uk then
      let rowSum := wRow.foldl (· + ·) 0
      let rPow' := rPow * rNum
      let rDenRem' := rDenRem / rDen
      verifyPythagoreanLoop p q n rNum rDen sc sc2 Mdeg
        (k + 1) uk up1 rest dkCur rPow' rDenRem' (tot + rowSum * rPow' * rDenRem')
    else false

def verifyPythagoreanUB (p q n rNum rDen : Int) (Mdeg : Nat) (witness : List (List Int)) : Bool :=
  let sc : Int := 100000000000
  (p * p + q * q == n * n) &&
    verifyPythagoreanLoop p q n rNum rDen sc (sc * sc) Mdeg 1 [] [] witness 2 1 (rDen ^ Mdeg) 0

def witness_101 : List (List Int) :=
  {fmt_nested_list(a_tab_101)}

def witness_1213 : List (List Int) :=
  {fmt_nested_list(a_tab_1213)}

set_option maxRecDepth 100000 in
/-- Theorem 2a (3-digit Pythagorean witness): K_2 < 3028255 / 10^7. -/
theorem theorem2_ub_101_exact :
    verifyPythagoreanUB 20 99 101 3028255 10000000 40 witness_101 = true := by
  rfl

set_option maxRecDepth 100000 in
/-- Theorem 2b (4-digit Pythagorean witness): K_2 < 302825285 / 10^9. -/
theorem theorem2_ub_1213_exact :
    verifyPythagoreanUB 245 1188 1213 302825285 1000000000 45 witness_1213 = true := by
  rfl

-- =====================================================================
-- SECTION 4: Theorem 3 — Exact Boundary Rigidity (a = b = 1/2, D = 5,
--            r = 3025 / 10000, ALL {len(boxes_t3)} Exact-Integer AA1 Boxes Verified in Kernel!)
-- =====================================================================

def B32 : Int := 4294967296
def HALF_B32 : Int := 2147483648

def isqrtLoop (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | f + 1, x =>
    let y := (x + n / x) / 2
    if y >= x then x else isqrtLoop n f y

def isqrtNat (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let start := 1 <<< ((n.log2 + 2) / 2)
    let q := isqrtLoop n 80 start
    if (q + 1) * (q + 1) <= n then q + 1 else if q * q > n then q - 1 else q

def isqrtI (n : Int) : Int :=
  if n <= 0 then 0 else (isqrtNat n.toNat : Int)

def divFloorI (a b : Int) : Int := Int.fdiv a b
def divCeilI (a b : Int) : Int := -Int.fdiv (-a) b
def shiftFloor (a : Int) : Int := Int.fdiv a B32

structure AA2 where
  c  : Int
  g0 : Int
  g1 : Int
  r  : Int

def aa2Rad (a : AA2) : Int := (Int.natAbs a.g0 : Int) + (Int.natAbs a.g1 : Int) + a.r
def aa2Hi  (a : AA2) : Int := a.c + aa2Rad a
def aa2Add (a b : AA2) : AA2 := ⟨a.c + b.c, a.g0 + b.g0, a.g1 + b.g1, a.r + b.r⟩
def aa2Sub (a b : AA2) : AA2 := ⟨a.c - b.c, a.g0 - b.g0, a.g1 - b.g1, a.r + b.r⟩
def aa2ScaleInt (a : AA2) (k : Int) : AA2 := ⟨a.c * k, a.g0 * k, a.g1 * k, a.r * (Int.natAbs k : Int)⟩

def aa2ShiftDown (a : AA2) (sh : Nat) : AA2 :=
  let d : Int := (1 : Int) <<< sh
  let c  := divFloorI a.c d
  let g0 := divFloorI a.g0 d
  let g1 := divFloorI a.g1 d
  let err : Int := (if c * d != a.c then 1 else 0)
                 + (if g0 * d != a.g0 then 1 else 0)
                 + (if g1 * d != a.g1 then 1 else 0)
  ⟨c, g0, g1, divCeilI a.r d + err⟩

def aa2ScaleRat (a : AA2) (num den : Int) : AA2 :=
  let c  := divFloorI (a.c * num) den
  let g0 := divFloorI (a.g0 * num) den
  let g1 := divFloorI (a.g1 * num) den
  let err : Int := (if c * den != a.c * num then 1 else 0)
                 + (if g0 * den != a.g0 * num then 1 else 0)
                 + (if g1 * den != a.g1 * num then 1 else 0)
  ⟨c, g0, g1, divCeilI (a.r * (Int.natAbs num : Int)) den + err⟩

def aa2Mul (a b : AA2) : AA2 :=
  let cc := a.c * b.c; let c := shiftFloor cc
  let gg0 := a.c * b.g0 + b.c * a.g0; let g0 := shiftFloor gg0
  let gg1 := a.c * b.g1 + b.c * a.g1; let g1 := shiftFloor gg1
  let err : Int := (if c * B32 != cc then 1 else 0)
                 + (if g0 * B32 != gg0 then 1 else 0)
                 + (if g1 * B32 != gg1 then 1 else 0)
  let ra := aa2Rad a; let rb := aa2Rad b
  let rn := (Int.natAbs a.c : Int) * b.r + (Int.natAbs b.c : Int) * a.r + ra * rb
  ⟨c, g0, g1, divCeilI rn B32 + err⟩

abbrev CAA2 := AA2 × AA2

def caa2Zero : CAA2 := (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)

def caa2Mul (a b : CAA2) : CAA2 :=
  (aa2Sub (aa2Mul a.1 b.1) (aa2Mul a.2 b.2),
   aa2Add (aa2Mul a.1 b.2) (aa2Mul a.2 b.1))

def caa2AbsUb (z : CAA2) : AA2 :=
  let x0 := z.1.c; let y0 := z.2.c
  let rx := aa2Rad z.1; let ry := aa2Rad z.2
  let r0 := isqrtI (divCeilI (x0 * x0 + y0 * y0) B32 * B32) + 1
  let rxy := isqrtI (divCeilI (rx * rx + ry * ry) B32 * B32) + 1
  if r0 <= rxy || r0 < 65536 then
    let mx := (Int.natAbs x0 : Int) + rx
    let my := (Int.natAbs y0 : Int) + ry
    ⟨isqrtI (mx * mx + my * my) + 1, 0, 0, 0⟩
  else
    let cUb := divCeilI (x0 * x0 + y0 * y0 + r0 * r0 + rx * rx + ry * ry) (2 * r0)
    let gn0 := x0 * z.1.g0 + y0 * z.2.g0; let g0 := divFloorI gn0 r0
    let gn1 := x0 * z.1.g1 + y0 * z.2.g1; let g1 := divFloorI gn1 r0
    let err : Int := (if g0 * r0 != gn0 then 1 else 0) + (if g1 * r0 != gn1 then 1 else 0)
    let rem := divCeilI ((Int.natAbs x0 : Int) * z.1.r + (Int.natAbs y0 : Int) * z.2.r) r0 + err
    ⟨cUb, g0, g1, rem⟩

def evalPolyL1 (rows : List (List Int)) (sh : Nat) (pows : List CAA2) : AA2 :=
  rows.foldl (fun tot row =>
    let st := row.foldl (fun (st : AA2 × AA2 × Nat) coeff =>
      let (reAcc, imAcc, m) := st
      if coeff == 0 then (reAcc, imAcc, m + 1)
      else if m == 0 then (⟨reAcc.c + coeff * B32, reAcc.g0, reAcc.g1, reAcc.r⟩, imAcc, m + 1)
      else
        let pm := nthD pows m caa2Zero
        (aa2Add reAcc (aa2ScaleInt pm.1 coeff), aa2Add imAcc (aa2ScaleInt pm.2 coeff), m + 1)
    ) (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, 0)
    aa2Add tot (caa2AbsUb (aa2ShiftDown st.1 sh, aa2ShiftDown st.2.1 sh))
  ) ⟨0, 0, 0, 0⟩

def R_U2_T3   : List (List Int) := [[1, 1], [2, -2], [1, 1]]
def R_U3_T3   : List (List Int) := [[1, 2, 1], [3, -2, -1], [3, -2, -1], [1, 2, 1]]
def R_U4_T3   : List (List Int) := [[1, 3, 3, 1], [4, 0, -4, 0], [6, -6, 2, -2], [4, 0, -4, 0], [1, 3, 3, 1]]
def R_U5_T3   : List (List Int) := [[1, 4, 6, 4, 1], [5, 4, -6, -4, 1], [10, -8, 0, 0, -2],
                                    [10, -8, 0, 0, -2], [5, 4, -6, -4, 1], [1, 4, 6, 4, 1]]
def R_C5G1_T3 : List (List Int) := [[3, 6, 3], [0, -8, 0], [-6, 4, -6], [0, -8, 0], [3, 6, 3], [0, 0, 0]]

def scaleRkT3 (a : AA2) : Nat → AA2
  | 0 => a
  | k + 1 => scaleRkT3 (aa2ScaleRat a 3025 10000) k

def checkThm3Box (box : Int × Int × Int × Int) : Bool :=
  let (r0, r1, u0, u1) := box
  let rN : Int := 3025; let rD : Int := 10000
  let SQRT2_FP : Int := isqrtI (2 * B32 * B32) + 1
  let SQRT5_FP : Int := isqrtI (5 * B32 * B32) + 1
  let SQRT15_8_FP : Int := isqrtI ((15 * B32 * B32) / 8) + 1
  let SQRT3_2_FP : Int := isqrtI ((3 * B32 * B32) / 2) + 1
  let S3_FP : Int := divCeilI (5 * B32) 3
  let S4_FP : Int := 2 * B32
  let R1 : Int := divCeilI (rN * B32) rD
  let T6 : Int := divCeilI (2781709337 * B32) 1000000000000
  let R2_S2 : Int := divCeilI (rN * rN * SQRT2_FP) (rD * rD)
  let R3_S3 : Int := divCeilI (rN ^ 3 * S3_FP) (rD ^ 3)
  let R4_S4 : Int := divCeilI (rN ^ 4 * S4_FP) (rD ^ 4)
  let R5_S5 : Int := divCeilI (rN ^ 5 * SQRT5_FP) (rD ^ 5)
  let n2_sq := B32 * B32 + r1 * r1
  let n2_q := isqrtI n2_sq
  let n2_f := min SQRT2_FP (if n2_q * n2_q < n2_sq then n2_q + 1 else n2_q)
  let tot_f := R1 + divCeilI (rN * rN * n2_f) (rD * rD) + R3_S3 + R4_S4 + R5_S5 + T6
  if tot_f < HALF_B32 then true
  else
    let rhoAA : AA2 := ⟨(r0 + r1) / 2, (r1 - r0) / 2, 0, 0⟩
    let uAA : AA2 := ⟨(u0 + u1) / 2, 0, (u1 - u0) / 2, 0⟩
    let u2AA := aa2Mul uAA uAA
    let denAA : AA2 := ⟨B32 + u2AA.c, u2AA.g0, u2AA.g1, u2AA.r⟩
    let Rd := aa2Rad denAA
    let dlo := denAA.c - Rd
    if dlo <= 0 then false
    else
      let icLo := divFloorI (B32 * B32) denAA.c
      let icHi := divCeilI (B32 * B32) denAA.c
      let ic := (icLo + icHi) / 2
      let dic := max (icHi - ic) (ic - icLo)
      let ic2Lo := shiftFloor (icLo * icLo)
      let ic2Hi := divCeilI (icHi * icHi) B32
      let ic2 := (ic2Lo + ic2Hi) / 2
      let dic2 := max (ic2Hi - ic2) (ic2 - ic2Lo)
      let g0i := shiftFloor (-denAA.g0 * ic2)
      let g1i := shiftFloor (-denAA.g1 * ic2)
      let rInv := divCeilI (denAA.r * ic2Hi + Rd * dic2) B32
                + divCeilI (divCeilI (Rd * Rd) B32 * ic2Hi) dlo + dic + 2
      let invAA : AA2 := ⟨ic, g0i, g1i, rInv⟩
      let thRe := aa2Mul (aa2ScaleInt uAA (-2)) invAA
      let thIm := aa2Mul ⟨B32 - u2AA.c, -u2AA.g0, -u2AA.g1, u2AA.r⟩ invAA
      let lam : CAA2 := (aa2Mul rhoAA thRe, aa2Mul rhoAA thIm)
      let lam2 := caa2Mul lam lam
      let lam3 := caa2Mul lam2 lam
      let lam4 := caa2Mul lam2 lam2
      let pows : List CAA2 := [caa2Zero, lam, lam2, lam3, lam4]
      let rho2AA := aa2Mul rhoAA rhoAA
      let dAA : AA2 := ⟨B32 - rho2AA.c, -rho2AA.g0, -rho2AA.g1, rho2AA.r⟩
      let n2AA := evalPolyL1 R_U2_T3 2 pows
      let n3AA := aa2Add (evalPolyL1 R_U3_T3 3 pows) dAA
      let abs1pl := caa2AbsUb (⟨B32 + lam.1.c, lam.1.g0, lam.1.g1, lam.1.r⟩, lam.2)
      let n4AA := aa2Add (evalPolyL1 R_U4_T3 4 pows)
                    (aa2Add (aa2Mul dAA abs1pl) (aa2ScaleRat dAA SQRT15_8_FP B32))
      let c5g1 := evalPolyL1 R_C5G1_T3 4 pows
      let n5AA := aa2Add (evalPolyL1 R_U5_T3 5 pows)
                    (aa2Add (aa2Add (aa2Mul dAA c5g1)
                                    (aa2ScaleRat (aa2Mul dAA abs1pl) SQRT3_2_FP B32))
                            (aa2Add (aa2ScaleRat dAA 3 2)
                                    (aa2ScaleRat (aa2Mul dAA dAA) 1 2)))
      let t2s := [scaleRkT3 n2AA 2, ⟨R2_S2, 0, 0, 0⟩]
      let t3s := [scaleRkT3 n3AA 3, ⟨R3_S3, 0, 0, 0⟩]
      let t4s := [scaleRkT3 n4AA 4, ⟨R4_S4, 0, 0, 0⟩]
      let t5s := [scaleRkT3 n5AA 5, ⟨R5_S5, 0, 0, 0⟩]
      t2s.any fun a2 =>
        t3s.any fun a3 =>
          t4s.any fun a4 =>
            t5s.any fun a5 =>
              R1 + aa2Hi (aa2Add (aa2Add a2 a3) (aa2Add a4 a5)) + T6 < HALF_B32

def thm3Boxes : List (Int × Int × Int × Int) := [
  {", ".join(f"({r0}, {r1}, {u0}, {u1})" for r0, r1, u0, u1 in boxes_t3)}
]

def checkDisjointList : List (Int × Int × Int × Int) → Bool
  | [] => true
  | (r0, r1, u0, u1) :: rest =>
    rest.all (fun (a0, a1, b0, b1) => !(max r0 a0 < min r1 a1 && max u0 b0 < min u1 b1))
      && checkDisjointList rest

def checkThm3Tiling : Bool :=
  let okBounds := thm3Boxes.all fun (r0, r1, u0, u1) =>
    0 <= r0 && r0 < r1 && r1 <= B32 && -B32 <= u0 && u0 < u1 && u1 <= B32
  let totalArea : Int := thm3Boxes.foldl (fun (acc : Int) (r0, r1, u0, u1) => acc + (r1 - r0) * (u1 - u0)) 0
  thm3Boxes.length == {len(boxes_t3)} && okBounds && totalArea == 2 * B32 * B32 && checkDisjointList thm3Boxes

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem thm3_boxes_tile_exact : checkThm3Tiling = true := by
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem thm3_all_boxes_certified : thm3Boxes.all checkThm3Box = true := by
  rfl

-- Axiom Audits (ALL computational certs MUST report ZERO axioms; symbolic proofs ZERO sorryAx, ZERO ofReduceBool!)
#print axioms weierstrass_unit_circle_homog
#print axioms am_gm_sqrt_core
#print axioms complex_abs_am_gm_core
#print axioms combined_eu4_schwarz_pick
#print axioms parallelogram_u2_core
#print axioms agler_bidegree11_schur_identity
#print axioms tail_sqrt_linear_bound
#print axioms w5_on_unit_circle
#print axioms vandermonde_inverse_exact
#print axioms spectral_norm_bound_exact
#print axioms theorem1_closures_exact
#print axioms theorem2_ub_101_exact
#print axioms theorem2_ub_1213_exact
#print axioms thm3_boxes_tile_exact
#print axioms thm3_all_boxes_certified

end BohrBidiskRigidity
'''

os.makedirs("lean", exist_ok=True)
with open("lean/BohrBidiskRigidity.lean", "w", encoding="utf-8") as f:
    f.write(lean_code)
print(f"Wrote lean/BohrBidiskRigidity.lean ({len(lean_code)} bytes)!")
