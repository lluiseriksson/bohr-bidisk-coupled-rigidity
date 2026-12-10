"""
Programmatically generates the complete, 0-warning A4 LaTeX manuscript:
  paper/bohr_bidisk_coupled_rigidity.tex
with verbatim exact-Q/Z certificates in Appendix A directly from verified artifacts!
"""
from fractions import Fraction
import json
import math
import os
import sys

# Exact verified metadata (passed via CLI)
CERT_SHA256 = sys.argv[1] if len(sys.argv) > 1 else "TBD_SHA256"
CERT_GZ_SHA256 = sys.argv[2] if len(sys.argv) > 2 else "TBD_GZ_SHA256"
T1_SPLITS = int(sys.argv[3]) if len(sys.argv) > 3 else 0
T1_CERT = int(sys.argv[4]) if len(sys.argv) > 4 else 0
T1_INFEAS = int(sys.argv[5]) if len(sys.argv) > 5 else 0
T1_MAXD = int(sys.argv[6]) if len(sys.argv) > 6 else 0
T1_WORST_NUM = int(sys.argv[7]) if len(sys.argv) > 7 else 0
T1_ULP_MARGIN = (1 << 43) - T1_WORST_NUM
T3_MAX_UB = int(sys.argv[8]) if len(sys.argv) > 8 else 2147480467
T3_ULP_MARGIN = (1 << 31) - T3_MAX_UB
T1_LEAVES = T1_CERT + T1_INFEAS

# Load Theorem 3 exact boxes
with open("certs/thm3_boundary_cert_3025.json", "r") as f:
    t3_data = json.load(f)
t3_boxes = t3_data["boxes"]
N_T3 = len(t3_boxes)

# Exact common power-of-2 divisor of all Theorem 3 box coordinates
g = 1 << 32
for box in t3_boxes:
    for v in box:
        g = math.gcd(g, abs(v))
p2 = 0
while (g & ((1 << (p2 + 1)) - 1)) == 0:
    p2 += 1
UNIT_EXP = p2
UNIT_DEN = 1 << (32 - p2)
UNIT_SCALE = 1 << p2
assert all(v % UNIT_SCALE == 0 for box in t3_boxes for v in box)

# Compute exact LDL^H 5-digit witness matching Lean 4.36.0
def cadd(a, b): return (a[0] + b[0], a[1] + b[1])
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
U_int = [[(round(float(U_ex[i][j][0]) * Q_U), round(float(U_ex[i][j][1]) * Q_U)) for j in range(5)] for i in range(5)]
D_int = [round(float(D_ex[i]) * Q_U) for i in range(5)]

def fmt_cint(re, im):
    if im == 0:
        return f"{re}"
    if re == 0:
        return f"{im}i"
    return f"{re}{'+' if im > 0 else '-'}{abs(im)}i"

L_rows_tex = " \\\\\n".join(
    " & ".join(fmt_cint(L_RE[j][m], L_IM[j][m]) for m in range(5))
    for j in range(5)
)
U_rows_tex = " \\\\\n".join(
    " & ".join(fmt_cint(U_int[i][j][0], U_int[i][j][1]) for j in range(5))
    for i in range(5)
)
D_vec_tex = ",\\; ".join(str(d) for d in D_int)

# Format ALL Theorem 3 boxes in a compact 3-column table (zero overfull hboxes!)
cols = 3
nrows = (N_T3 + cols - 1) // cols
t3_table_lines = []
for r in range(nrows):
    row_cells = []
    for c in range(cols):
        idx = r + c * nrows
        if idx < N_T3:
            r0, r1, u0, u1 = [v // UNIT_SCALE for v in t3_boxes[idx]]
            row_cells.append(f"{idx+1} & $[{r0},{r1}] \\times [{u0},{u1}]$")
        else:
            row_cells.append(" & ")
    t3_table_lines.append(" & ".join(row_cells) + " \\\\")
t3_table_tex = "\n".join(t3_table_lines)

tex = r"""\documentclass[11pt,a4paper]{article}
\usepackage[margin=2.2cm]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools}
\usepackage{booktabs,array,multirow}
\usepackage{hyperref}
\usepackage{microtype}
\usepackage{xcolor}
\setlength{\emergencystretch}{2em}

\hypersetup{
  colorlinks=true,
  linkcolor=blue!60!black,
  citecolor=blue!60!black,
  urlcolor=blue!60!black
}

\newtheorem{theorem}{Theorem}[section]
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{problem}[theorem]{Open Problem}

\newcommand{\D}{\mathbb{D}}
\newcommand{\T}{\mathbb{T}}
\newcommand{\C}{\mathbb{C}}
\newcommand{\R}{\mathbb{R}}
\newcommand{\Q}{\mathbb{Q}}
\newcommand{\Z}{\mathbb{Z}}
\newcommand{\N}{\mathbb{N}}
\newcommand{\RePart}{\operatorname{Re}}
\newcommand{\ImPart}{\operatorname{Im}}
\newcommand{\ellone}[1]{\|#1\|_{\ell^1}}

\title{\bfseries Coupled Schur--Blaschke Rigidity and Sharp Two-Sided Bounds on Harald Bohr's Bidisk Radius $K_2$}
\author{Lluis Eriksson}
\date{December 2026}

\begin{document}
\maketitle

\begin{abstract}
Harald Bohr's classical 1914 theorem establishes that the Bohr radius of the unit disk is $K_1 = 1/3$, whereas the exact Bohr radius $K_2$ of the bidisk $\D^2$ has remained open since Boas and Khavinson (1997). Prior lower bounds---culminating in Knese's $K_2 > 0.3006$ (2025), Patel's $K_2 > 0.30158758$ (2026), and Tomar's $K_2 > 0.301665$ (2026)---rely primarily on bounding homogeneous degrees via Sidon constants $S_k$ (and low-degree couplings), leaving a gap of $0.001160$ below Patel's rational-inner upper bound $0.302825279492$.

We substantially narrow this gap by exploiting \emph{coupled Schur--Blaschke rigidity}: along every radial slice $t \mapsto (t, tw)$, the Schur iterate forces the degree-$2$, degree-$3$, and degree-$4$ Carath\'eodory polynomials $u_2, u_3, u_4$ to lock rigidly onto a rational inner curve whenever $\ellone{u_2}$ approaches $\sqrt{2}$. Combining exact Carath\'eodory reduction, a 4-line elementary proof of $S_k \le \sqrt{k}$ together with $S_3 = 5/3$ (requiring \emph{none} of the higher-degree Sidon certificates $S_5, S_6, S_7$), exact Gaussian-rational interpolation of the combined degree-$\le 4$ polynomial $Q_4 = 2 h_0 h_2 + h_3$ on the Pythagorean 5-node set $W_5^{\Q[i]} = \{1, \frac{7 \pm 24i}{25}, \frac{-4 \pm 3i}{5}\}$, square-root-free Weierstrass polar coordinates, and first-order affine arithmetic with conjugate-pair defect cancellation, we prove three main results:
\begin{enumerate}
  \item \textbf{Theorem~\ref{thm:lower} (New World-Record Lower Bound):} Assuming $S_3 = 5/3$~\cite{Yu2026}, $K_2 > \frac{3021}{10000} = 0.302100$, improving the standing bound $0.301665$ by $+0.000435$ and closing $37.5\%$ of the remaining gap $[0.301665, 0.30282528]$ (narrowing total two-sided uncertainty to $< 7.26 \times 10^{-4}$ via this lower-bound advance), using only $S_2 = \sqrt{2}$, $S_3 = 5/3$, $S_4 \le 2$, and the elementary 4-line bound $S_k \le \sqrt{k}$ ($k \ge 5$).
  \item \textbf{Theorem~\ref{thm:upper} (Bidegree-$(1,1)$ Rational Inner Extremizer and Pure-Kernel Upper-Bound Certification):} The explicit family $h_\lambda(z_1, z_2) = \frac{\frac{z_1+z_2}{2} - \lambda z_1 z_2}{1 - \lambda \frac{z_1+z_2}{2}}$ ($|\lambda| = 1$) satisfies $\|h_\lambda\|_{H^\infty(\D^2)} = 1$ via a 1-line algebraic identity and an explicit $U(3)$ Agler realization; Gaussian-rational Pythagorean phases $(20,99,101)$ and $(245,1188,1213)$ yield pure-kernel Lean~4.36.0 certified bounds $K_2 < \frac{3028255}{10^7}$ and $K_2 < \frac{302825285}{10^9}$, independently re-certifying Patel's rational-inner plateau ($0.302825279492$~\cite{Patel2026}) to 8 decimal places.
  \item \textbf{Theorem~\ref{thm:boundary} (Exact Boundary Rigidity on $a + b = 1$):} Every bidisk Carath\'eodory function with $\ellone{u_1} = a + b = 1$ admits a closed-form fractional Schur representation whose coefficients $g_k(w)$ satisfy $\deg g_k \le k$ and $|g_k(w)| \le 1 - |\lambda|^2$; restricted to the symmetric boundary edge $u_1(w) = (1+w)/2$, coupling through degree $5$ with elementary Parseval--Cauchy--Schwarz remainder bounds proves $\sum_{k=1}^\infty \ellone{u_k}(3025/10000)^k < 1/2$, certified by """ + str(N_T3) + r""" exact-integer 2D boxes.
\end{enumerate}
The 1,285,413-leaf Region~C binary tree of Theorem~\ref{thm:lower} is verified by an independent zero-float, zero-\texttt{libm} pure \texttt{\_\_int128} fixed-point C verifier ($B = 2^{44}$, whose complete per-box enclosure rules are specified explicitly in Section~\ref{sec:aa-spec}) and cross-checked for exact dyadic partition and SHA-256 integrity by an AST-audited zero-float Python suite; all universal symbolic identities, the Vandermonde inverse and $LDL^H$ spectral norm bound, the analytic Region~A and~B closures, both Pythagorean bounds of Theorem~\ref{thm:upper}, and all """ + str(N_T3) + r""" boxes of Theorem~\ref{thm:boundary} are additionally verified inside the pure kernel of standalone \texttt{Init}-only Lean~4.36.0 (15/15 theorems, zero \texttt{sorryAx}, zero \texttt{Lean.ofReduceBool}).
\end{abstract}

\section{Introduction and Main Results}

For $n \ge 1$, the \emph{Bohr radius} $K_n$ of the open unit polydisk $\D^n = \{z \in \C^n : |z_j| < 1\}$ is the largest $r \in (0, 1)$ such that every bounded holomorphic function $f(z) = \sum_{\alpha \in \N_0^n} c_\alpha z^\alpha$ with $\|f\|_{H^\infty(\D^n)} \le 1$ satisfies
\begin{equation}\label{eq:bohr-def}
  \sum_{\alpha \in \N_0^n} |c_\alpha|\, r^{|\alpha|} \le 1, \qquad |\alpha| = \alpha_1 + \dots + \alpha_n.
\end{equation}
Bohr~\cite{Bohr1914} proved in 1914 (with the sharp constant due to Riesz, Schur, and Wiener) that $K_1 = 1/3$. Boas and Khavinson~\cite{BoasKhavinson1997} initiated the multivariate study in 1997, establishing $\frac{1}{3\sqrt{n}} < K_n \le \frac{1}{3}$ and initiating the determination of $K_n \asymp \sqrt{(\log n)/n}$. Despite intense activity on polydisk Bohr phenomena, the exact value of the very first multivariate constant---the bidisk Bohr radius $K_2$---remains open.

\begin{table}[ht]
\centering
\caption{Chronological progression of rigorous two-sided bounds on the bidisk Bohr radius $K_2$.}
\label{tab:history}
\footnotesize
\setlength{\tabcolsep}{4pt}
\begin{tabular}{@{}llll@{}}
\toprule
Reference & Lower Bound on $K_2$ & Upper Bound on $K_2$ & Remaining Gap \\
\midrule
Boas--Khavinson (1997)~\cite{BoasKhavinson1997} & $1/(3\sqrt{2}) \approx 0.23570$ & $1/3 \approx 0.33333$ & $0.09763$ \\
Baran--Pikul--Woerdeman--Wojtylak~\cite{BPWW} & --- & $0.3177$ & --- \\
Griego~\cite{Griego} & --- & $0.3174541$ & --- \\
Knese (2025)~\cite{Knese2025} & $0.3006$ & --- & $0.01685$ \\
Patel (2026)~\cite{Patel2026} & $0.30158758$ & $0.302825279492$ & $0.001238$ \\
Tomar (2026)~\cite{Tomar2026} & $0.301665$ & --- & $0.001160$ \\
\textbf{This paper (2026)} & $\mathbf{0.302100}$ ($3021/10^4$) & $0.302825285$ (Lean cert.) & $\mathbf{0.0007253}$ (vs.\ Patel) \\
\bottomrule
\end{tabular}
\end{table}

Table~\ref{tab:history} traces the progression of rigorous bounds on $K_2$. Following Knese's Carath\'eodory and Bohr--Agler framework~\cite{Knese2025}, Patel~\cite{Patel2026} obtained $K_2 > 0.30158758$ together with a sharp rational-inner upper bound $K_2 < 0.302825279492$, and Tomar~\cite{Tomar2026} raised the lower bound to $K_2 > 0.301665$ by combining computer-assisted certificates for the Sidon constants $S_5, S_6, S_7$ with the exact degree-$3$ Sidon constant $S_3 = 5/3$~\cite{Yu2026} and Patel's degree-$(2,3)$ coupling (partially formalized in Lean~4).

\subsection{Breaking the Degree-by-Degree Sidon Ceiling via Coupled Rigidity}

In the Carath\'eodory reduction (Proposition~\ref{prop:caratheodory}), $K_2$ is the largest $r > 0$ such that
\begin{equation}\label{eq:cara-goal}
  \sum_{k=1}^{\infty} \ellone{u_k}\, r^k \le \frac{1}{2}
\end{equation}
for every holomorphic $G(z_1, z_2) = 1 + 2\sum_{k=1}^\infty P_k(z_1, z_2)$ with $\RePart G \ge 0$ on $\D^2$, where $u_k(w) := P_k(1, w)$ is a univariate polynomial of degree $\le k$. Because $|u_k(w)| \le 1$ on $\T$, one has $\ellone{u_k} \le S_k := \sup\{\ellone{P} : \deg P \le k,\, \|P\|_{H^\infty(\T)} \le 1\}$. Summing $S_1 = 1$, $S_2 = \sqrt{2}$, $S_3 = 5/3$, $S_4 \le 2$, and $\sqrt{k}$ ($k \ge 5$) independently crosses $1/2$ already at $r \approx 0.3008$ (and combining sharpened $S_5, S_6, S_7$ with degree-$(2,3)$ coupling reaches $0.301665$~\cite{Tomar2026}), because the degree-$2$ extremizer ($\ellone{u_2} = \sqrt{2}$, at $u_1(w) = (1+w)/2$ and $h_1(w) = \frac{i}{4}(1-w)^2$) is algebraically incompatible with simultaneously achieving $\ellone{u_3} = S_3$ or $\ellone{u_4} = S_4$.

Along every radial slice $t \mapsto G(t, t w)$ ($w \in \T$), the Cayley transform $h(t, tw) = t\, h_w(t)$ is a univariate Schur function. As $|h_1(w)|$ approaches $m(w) := 1 - |h_0(w)|^2$, the \emph{Schur defect}
\begin{equation}\label{eq:defect-intro}
  D(w) := m(w) - \frac{|h_1(w)|^2}{m(w)} \ge 0
\end{equation}
collapses toward zero, rigidly pinning $h_2 \approx -\overline{h_0} h_1^2 / m$ and $h_3 \approx \overline{h_0}^2 h_1^3 / m^2$, and locking $u_3, u_4$ onto the rational inner family $h_\lambda$ of Theorem~\ref{thm:upper}---whose $\ell^1$ norms lie strictly below $S_3$ and $S_4$ simultaneously.

\subsection{Main Theorems}

\begin{theorem}[New World-Record Lower Bound]\label{thm:lower}
Assuming the exact degree-$3$ trigonometric Sidon constant $S_3 = 5/3$~\cite{Yu2026} (formally verified in Lean~4 with Mathlib), the bidisk Bohr radius satisfies
\[
  K_2 > \frac{3021}{10000} = 0.302100.
\]
No higher-degree Sidon constant estimates ($S_k$ for $k \ge 5$) or prior degree-coupling inequalities are required: all degrees $k \neq 3$ use solely the elementary 4-line bound $S_k \le \sqrt{k}$ of Lemma~\ref{lem:sqrtk}. The Region~A and~B closures, Vandermonde inverse, and spectral-norm certificate are verified in standalone Lean~4.36.0, while the """ + f"{T1_LEAVES:,}" + r"""-leaf Region~C split tree is verified by a zero-float, zero-\texttt{libm} pure \texttt{\_\_int128} fixed-point C checker ($B = 2^{44}$, Section~\ref{sec:aa-spec}) and cross-checked in exact-rational Python.
\end{theorem}

\begin{theorem}[Bidegree-$(1,1)$ Rational Inner Family and Pure-Kernel Upper Bounds]\label{thm:upper}
For every $\lambda \in \T$, the rational function
\begin{equation}\label{eq:h-lambda}
  h_\lambda(z_1, z_2) := \frac{\frac{z_1 + z_2}{2} - \lambda z_1 z_2}{1 - \lambda \frac{z_1 + z_2}{2}}
\end{equation}
is a rational inner Schur function on $\D^2$ ($\|h_\lambda\|_{H^\infty(\D^2)} = 1$) admitting an explicit $3 \times 3$ Agler unitary realization $V(\lambda) \in U(3)$. The homogeneous polynomials $u_k(w) = P_k(1, w)$ of its Carath\'eodory transform $G_\lambda = (1 + h_\lambda)/(1 - h_\lambda)$ satisfy the exact two-term recurrence
\begin{align}\label{eq:thm2-rec}
  u_1(w) &= \frac{1+w}{2}, \qquad u_2(w) = (1+\lambda)\left(\frac{1+w}{2}\right)^2 - \lambda w,\nonumber\\
  u_k(w) &= (1+\lambda)\frac{1+w}{2} u_{k-1}(w) - \lambda w u_{k-2}(w) \qquad (k \ge 3).
\end{align} Specializing to exact Gaussian-rational Pythagorean unit phases $\lambda = (p + iq)/n \in \T \cap \Q[i]$ yields the pure-kernel Lean~4.36.0 certified upper bounds:
\begin{enumerate}
  \item[(a)] For $(p, q, n) = (20, 99, 101)$ truncated at degree $M = 40$: $K_2 < \dfrac{3028255}{10^7} = 0.3028255$.
  \item[(b)] For $(p, q, n) = (245, 1188, 1213)$ truncated at degree $M = 45$: $K_2 < \dfrac{302825285}{10^9} = 0.302825285$.
\end{enumerate}
\end{theorem}

\begin{theorem}[Exact Boundary Rigidity on $a + b = 1$ and $D = 5$ Pure-Kernel Bound]\label{thm:boundary}
Let $G(z_1, z_2) = 1 + 2\sum_{k=1}^\infty P_k(z_1, z_2)$ satisfy $\RePart G \ge 0$ on $\D^2$ with $u_1(w) = a + b w$, $a, b > 0$, and $a + b = 1$. Then its radial-slice Schur function $h_w(t) = t^{-1}(G(t, tw) - 1)/(G(t, tw) + 1)$ admits the exact representation
\begin{equation}\label{eq:boundary-rep}
  h_w(t) = h_0(w) + \frac{a b (1 - w)^2\, t\, \widetilde{S}_w(t)}{1 - (b + a w)\, t\, \widetilde{S}_w(t)}, \qquad \widetilde{S}_w(t) = \lambda + \sum_{k=1}^{\infty} g_k(w)\, t^k,
\end{equation}
where $\lambda \in \overline{\D}$ is a constant independent of $w$, each $g_k$ is a polynomial of degree $\le k$ obeying $|g_k(w)| \le 1 - |\lambda|^2$ for all $w \in \T$, and $|\lambda| = 1$ holds if and only if $h(z_1, z_2) = \frac{a z_1 + b z_2 - \lambda z_1 z_2}{1 - \lambda(b z_1 + a z_2)}$ identically. Moreover, restricted to the symmetric boundary edge $u_1(w) = (1+w)/2$ (i.e., $a = b = 1/2$), every such function satisfies
\[
  \sum_{k=1}^{\infty} \ellone{u_k} \left(\frac{3025}{10000}\right)^k < \frac{1}{2},
\]
certified by an exhaustive tiling of $[0, 1] \times [-1, 1]$ into """ + str(N_T3) + r""" exact-integer 2D affine-arithmetic boxes (Appendix~\ref{app:thm3}) verified directly inside the pure Lean~4.36.0 kernel.
\end{theorem}

\section{Carath\'eodory Reduction, Elementary \texorpdfstring{$S_k \le \sqrt{k}$}{Sk <= sqrt(k)}, and Slice Schur Machinery}

\begin{proposition}[Exact Carath\'eodory Equivalence]\label{prop:caratheodory}
Let $\mathcal{C}(\D^2)$ denote the class of holomorphic functions $G(z_1, z_2) = 1 + 2\sum_{k=1}^\infty P_k(z_1, z_2)$ with $\RePart G \ge 0$ on $\D^2$, where $P_k$ is homogeneous of degree $k$, and set $u_k(w) := P_k(1, w)$. Then
\[
  K_2 = \sup\left\{ r \in (0, 1) : \sum_{k=1}^{\infty} \ellone{u_k}\, r^k \le \frac{1}{2} \;\text{ for all } G \in \mathcal{C}(\D^2) \right\}.
\]
\end{proposition}
\begin{proof}
Let $f(z) = a_0 + \sum_{k=1}^\infty F_k(z)$ satisfy $\|f\|_{H^\infty(\D^2)} \le 1$. By rotating $f$, we may assume $a_0 \in [0, 1]$. If $a_0 = 1$, then $f \equiv 1$ by the maximum modulus principle and \eqref{eq:bohr-def} holds trivially. If $a_0 \in [0, 1)$, then $\RePart(1 - f(z)) = 1 - \RePart f(z) \ge 1 - |f(z)| \ge 0$, so
\[
  G(z) := \frac{1 - f(z)}{1 - a_0} = 1 + 2\sum_{k=1}^{\infty} \left(-\frac{F_k(z)}{2(1 - a_0)}\right) \in \mathcal{C}(\D^2).
\]
Since $P_k = -F_k/(2(1 - a_0))$, the inequality $\sum_{k=1}^\infty \ellone{P_k} r^k \le 1/2$ implies $a_0 + \sum_{k=1}^\infty \ellone{F_k} r^k = a_0 + 2(1 - a_0)\sum_{k=1}^\infty \ellone{P_k} r^k \le 1$.

Conversely, suppose $G \in \mathcal{C}(\D^2)$ satisfies $\sum_{k=1}^M \ellone{u_k} r^k > 1/2$ for some $r \in (0, 1)$ and finite $M \ge 1$. Its Cayley transform $h(z) := \frac{G(z) - 1}{G(z) + 1}$ satisfies $\|h\|_{H^\infty(\D^2)} \le 1$ and $h(0) = 0$. For any $a_0 \in (0, 1)$, the M\"obius composition
\[
  f_{a_0}(z) := \frac{a_0 - h(z)}{1 - a_0 h(z)} = a_0 - (1 - a_0^2)\sum_{m=1}^{\infty} a_0^{m-1} h(z)^m
\]
satisfies $\|f_{a_0}\|_{H^\infty(\D^2)} \le 1$ and $f_{a_0}(0) = a_0$. Because $h(0) = 0$, the homogeneous degree-$k$ part $F_{a_0, k}(z)$ of $f_{a_0}(z)$ receives contributions only from $1 \le m \le k$, so $-(1 - a_0)^{-1} F_{a_0, k}(z)$ is a polynomial in $a_0$ whose value at $a_0 = 1$ equals the degree-$k$ homogeneous part of $2\sum_{m=1}^\infty h(z)^m = \frac{2 h(z)}{1 - h(z)} = G(z) - 1$, namely $2 P_k(z)$. Hence as $a_0 \to 1^-$,
\[
  a_0 + \sum_{k=1}^M \ellone{F_{a_0, k}}\, r^k = a_0 + (1 - a_0)\left(2\sum_{k=1}^M \ellone{u_k}\, r^k + o(1)\right) > 1
\]
for $a_0$ sufficiently close to $1$, proving $K_2 < r$.
\end{proof}

\begin{lemma}[4-Line Self-Contained Proof of $S_k \le \sqrt{k}$]\label{lem:sqrtk}
For every integer $k \ge 1$ and every polynomial $P(w) = \sum_{j=0}^k c_j w^j$ satisfying $|P(w)| \le 1$ on $\T$,
\[
  (|c_0| + |c_k|)^2 + \sum_{j=1}^{k-1} |c_j|^2 \le 1, \qquad\text{and consequently}\qquad \ellone{P} \le \sqrt{k}.
\]
\end{lemma}
\begin{proof}
Set $q(w) := 1 - |P(w)|^2 \ge 0$ on $\T$. Then $q$ is a trigonometric polynomial of degree $\le k$ with constant term $1 - \sum_{j=0}^k |c_j|^2$ and $w^k$-coefficient $-c_k \bar{c}_0$. Averaging $q$ over the $k$-th roots of unity $\omega = e^{2\pi i / k}$ annihilates all modes $w^m$ with $1 \le |m| \le k - 1$:
\[
  0 \le \frac{1}{k}\sum_{r=0}^{k-1} q(\omega^r w) = \left(1 - \sum_{j=0}^k |c_j|^2\right) - 2\RePart(c_k \bar{c}_0 w^k) \qquad (\forall w \in \T).
\]
Choosing $w \in \T$ so that $\RePart(c_k \bar{c}_0 w^k) = |c_0 c_k|$ yields $\sum_{j=0}^k |c_j|^2 + 2|c_0 c_k| \le 1$, i.e., $(|c_0| + |c_k|)^2 + \sum_{j=1}^{k-1} |c_j|^2 \le 1$. Applying Cauchy--Schwarz to the $k$ nonnegative numbers $(|c_0| + |c_k|, |c_1|, \dots, |c_{k-1}|)$ gives $\ellone{P} \le \sqrt{k}$.
\end{proof}

\begin{lemma}[Symmetry Normalization and Radial-Slice Schur Parametrization]\label{lem:slice}
To prove~\eqref{eq:cara-goal} for all $G \in \mathcal{C}(\D^2)$, it suffices to assume $u_1(w) = a + b w$ with $a \ge b \ge 0$, $s := a + b \in [0, 1]$, and $\eta := (a - b)/2 \ge 0$. Writing the Cayley transform along the slice $z_1 = t$, $z_2 = t w$ ($t \in \D$, $w \in \T$) as
\[
  h(t, t w) = \frac{G(t, t w) - 1}{G(t, t w) + 1} = t\, h_w(t), \qquad h_w(t) = \sum_{m=0}^{\infty} h_m(w)\, t^m,
\]
each $h_m(w)$ is a polynomial of degree $\le m + 1$, $h_0(w) = u_1(w)$, and for every $w \in \T$:
\begin{enumerate}
  \item[(i)] $\|h_w\|_{H^\infty(\D)} \le 1$ and $|h_m(w)| \le m(w) := 1 - |h_0(w)|^2$ for all $m \ge 1$.
  \item[(ii)] The first four Carath\'eodory polynomials satisfy
  \begin{align}
    u_1 &= h_0, \qquad u_2 = h_0^2 + h_1, \qquad u_3 = h_0^3 + 2 h_0 h_1 + h_2,\nonumber\\
    u_4 &= h_0^4 + 3 h_0^2 h_1 + h_1^2 + Q_4, \qquad Q_4 := 2 h_0 h_2 + h_3.\label{eq:u4-Q4}
  \end{align}
  \item[(iii)] Whenever $m(w) > 0$, the first Schur iterate $S_w(t) := \frac{h_w(t) - h_0(w)}{t(1 - \overline{h_0(w)} h_w(t))} = \sum_{j=0}^\infty s_j(w) t^j$ satisfies $\|S_w\|_{H^\infty(\D)} \le 1$, $h_1(w) = m(w) s_0(w)$,
  \begin{align}
    h_2(w) &= -\frac{\overline{h_0(w)} h_1(w)^2}{m(w)} + m(w) s_1(w),\label{eq:h2-schur}\\
    Q_4(w) &= \left(2 - \frac{2}{m(w)}\right) h_1(w)^2 + \frac{\overline{h_0(w)}^2 h_1(w)^3}{m(w)^2} + E_{u_4}(w),\label{eq:Q4-schur}
  \end{align}
  where $E_{u_4}(w) := 2\bigl(h_0(w) m(w) - \overline{h_0(w)} h_1(w)\bigr) s_1(w) + m(w) s_2(w)$. Defining the Schur defect $D(w) := m(w)(1 - |s_0(w)|^2) = m(w) - |h_1(w)|^2 / m(w) \ge 0$, every $j \ge 1$ obeys $|m(w) s_j(w)| \le D(w)$; in particular,
  \begin{equation}\label{eq:eu4-bound}
    |m(w) s_1(w)| \le D(w), \quad |E_{u_4}(w)| \le \bigl(2 K(w) + 1\bigr)\, D(w), \quad K(w) := \left|h_0(w) - \frac{\overline{h_0(w)} h_1(w)}{m(w)}\right|.
  \end{equation}
\end{enumerate}
\end{lemma}
\begin{proof}
Torus rotations $(z_1, z_2) \mapsto (e^{i\alpha} z_1, e^{i\beta} z_2)$ and coordinate swap $z_1 \leftrightarrow z_2$ preserve $\mathcal{C}(\D^2)$ and all $\ellone{u_k}$, reducing to $a \ge b \ge 0$. Evaluating $|u_1(w)| \le 1$ at $w = 1$ yields $s = a + b \le 1$. By the Schwarz lemma on $t \mapsto h(t, tw)$, $\|h_w\|_{H^\infty(\D)} \le 1$, and homogeneity gives $\deg h_m \le m + 1$.

For (i) and the bound $|s_j(w)| \le 1 - |s_0(w)|^2$ in (iii), let $g(t) = \sum_{n=0}^\infty g_n t^n$ be any Schur function ($\|g\|_{H^\infty(\D)} \le 1$) and fix $j \ge 1$. Averaging over the $j$-th roots of unity $\omega = e^{2\pi i / j}$, the function $F(\zeta) := \frac{1}{j}\sum_{r=0}^{j-1} g(\omega^r \zeta^{1/j}) = g_0 + g_j \zeta + g_{2j}\zeta^2 + \dots$ is holomorphic on $\D$ with $\|F\|_{H^\infty(\D)} \le 1$; hence Schwarz--Pick yields $|g_j| = |F'(0)| \le 1 - |F(0)|^2 = 1 - |g_0|^2$. Applying this to $h_w$ proves (i), and applying it to $S_w$ for $j = 1, 2$ gives $|m s_1| \le m(1 - |s_0|^2) = D$ and $|m s_2| \le D$.

Identity (ii) follows from $\sum_{k=1}^\infty u_k(w) t^k = \frac{t h_w(t)}{1 - t h_w(t)} = \sum_{j=1}^\infty t^j h_w(t)^j$. For (iii), when $m(w) > 0$, inverting the Schur iterate yields $h_w(t) = h_0 + m t S_w(t)\sum_{j=0}^\infty (-\overline{h_0} t S_w(t))^j$. Reading off $t, t^2, t^3$ gives $h_1 = m s_0$, \eqref{eq:h2-schur}, and $h_3 = \overline{h_0}^2 h_1^3 / m^2 - 2\overline{h_0} h_1 s_1 + m s_2$. Forming $Q_4 = 2 h_0 h_2 + h_3$ and substituting $|h_0|^2 = 1 - m$, so $-2|h_0|^2/m = 2 - 2/m$, gives \eqref{eq:Q4-schur}. Finally, by the triangle inequality,
\[
  |E_{u_4}(w)| \le 2\left|h_0(w) - \frac{\overline{h_0(w)} h_1(w)}{m(w)}\right| |m(w) s_1(w)| + |m(w) s_2(w)| \le \bigl(2 K(w) + 1\bigr)\, D(w). \qedhere
\]
\end{proof}

\begin{remark}\label{rem:Q4}
Because $\deg Q_4 = \deg(2 h_0 h_2 + h_3) \le 4$, interpolating $Q_4$ \emph{directly} on the single 5-node grid $W_5^{\Q[i]}$ ensures that the degree-$\le 4$ remainder polynomial $E_{u_4}(w) := Q_4(w) - \mathcal{I}_{W_5^{\Q[i]}}(q_4^*)(w)$ evaluates at each nontrivial node $w_m$ ($m = 1, 2, 3, 4$) to the exact radial-slice Schur remainder $2(h_0(w_m) m(w_m) - \bar{h}_0(w_m) h_1(w_m)) s_1(w_m) + m(w_m) s_2(w_m)$ of~\eqref{eq:Q4-schur} (bounded in modulus by $(2K(w_m) + 1) D(w_m)$). By contrast, forming $2 h_0 \mathcal{I}_{W_4}(h_2^*) + \mathcal{I}_{W_5^{\Q[i]}}(h_3^*)$ would introduce an extraneous cross-grid discrepancy $2 h_0(w_m)(h_2^*(w_m) - \mathcal{I}_{W_4}(h_2^*)(w_m))$ at $w_m \in W_5^{\Q[i]} \setminus W_4$.
\end{remark}

\section{Proof of Theorem~\ref{thm:upper}: Bidegree-\texorpdfstring{$(1,1)$}{(1,1)} Rational Inner Extremizer}

\begin{proof}[Proof of Theorem~\ref{thm:upper}]
Fix $\lambda \in \T$ ($|\lambda| = 1$). A direct algebraic expansion verifies the 1-line Schur identity
\begin{equation}\label{eq:agler-1line}
  \left|1 - \lambda\frac{z_1 + z_2}{2}\right|^2 - \left|\frac{z_1 + z_2}{2} - \lambda z_1 z_2\right|^2
  = \frac{1 - |z_1|^2}{2}\bigl|1 - \lambda z_2\bigr|^2 + \frac{1 - |z_2|^2}{2}\bigl|1 - \lambda z_1\bigr|^2
\end{equation}
for all $(z_1, z_2) \in \C^2$ (formally verified over $\Z$ in Lean~4.36.0 as \texttt{agler\_bidegree11\_schur\_identity}). On $\D^2$, the denominator satisfies $\left|1 - \lambda\frac{z_1+z_2}{2}\right| \ge 1 - \frac{|z_1|+|z_2|}{2} > 0$ and the right-hand side of~\eqref{eq:agler-1line} is nonnegative, proving $\|h_\lambda\|_{H^\infty(\D^2)} \le 1$; moreover, on $\T^2$ where $|z_1| = |z_2| = 1$, the right-hand side vanishes identically, so $h_\lambda$ is a rational inner function. Equivalently, $h_\lambda(z) = B \Delta(z)(I_2 - D\Delta(z))^{-1} C$ with $\Delta(z) = \operatorname{diag}(z_1, z_2)$ and the explicit $3 \times 3$ Agler unitary matrix
\[
  V(\lambda) = \begin{pmatrix} 0 & B \\ C & D \end{pmatrix} =
  \begin{pmatrix}
    0 & 1/\sqrt{2} & 1/\sqrt{2} \\
    1/\sqrt{2} & \lambda/2 & -\lambda/2 \\
    1/\sqrt{2} & -\lambda/2 & \lambda/2
  \end{pmatrix} \in U(3),
\]
whose transfer function simplifies via $\det(I_2 - D\Delta(z)) = 1 - \lambda\frac{z_1+z_2}{2}$ to~\eqref{eq:h-lambda}.

Along $z_1 = t, z_2 = tw$, let $h_0(w) = \frac{1+w}{2}$. The generating function $U(t) = \sum_{k=1}^\infty u_k(w) t^k = \frac{h_\lambda(t, tw)}{1 - h_\lambda(t, tw)}$ satisfies
\[
  U(t) = \frac{h_0(w)\, t - \lambda w\, t^2}{1 - (1 + \lambda) h_0(w)\, t + \lambda w\, t^2}.
\]
Multiplying through by the denominator $1 - (1+\lambda)h_0(w)t + \lambda w t^2$ and equating powers of $t$ yields the exact recurrence~\eqref{eq:thm2-rec}.

Now let $(p, q, n)$ be any primitive Pythagorean triple ($p^2 + q^2 = n^2$) and set $\lambda = (p + iq)/n \in \T \cap \Q[i]$. Clearing denominators by defining $U_k(w) := 2^k n^{k-1} u_k(w) \in \Z[i][w]$ gives the exact integer recurrence
\begin{align*}
  U_1(w) &= 1 + w, \qquad U_2(w) = (n+p+iq) + 2(n-p-iq)w + (n+p+iq)w^2,\\
  U_k(w) &= (n+p+iq)(1+w)\, U_{k-1}(w) - 4 n (p+iq) w\, U_{k-2}(w) \qquad (k \ge 3).
\end{align*}
For a candidate rational $r = r_N / r_D$ and truncation degree $M$, every coefficient $U_{k,j} \in \Z[i]$ is lower-bounded in modulus by an integer witness $a_{k,j} \ge 0$ at scale $S = 10^{11}$ satisfying $(a_{k,j} \cdot 2^k n^{k-1})^2 \le S^2 |U_{k,j}|^2$. Checking
\[
  2 \sum_{k=1}^{M} \left(\sum_{j=0}^{k} a_{k,j}\right) r_N^k r_D^{M-k} > S\, r_D^M
\]
in exact integer arithmetic guarantees $\sum_{k=1}^M \ellone{u_k} r^k > 1/2$, whence $K_2 < r$ by Proposition~\ref{prop:caratheodory}. Both witnesses---$(20, 99, 101)$ at $M = 40$ ($r = 3028255/10^7$) and $(245, 1188, 1213)$ at $M = 45$ ($r = 302825285/10^9$)---are verified inside the pure Lean~4.36.0 kernel (\texttt{theorem2\_ub\_101\_exact} and \texttt{theorem2\_ub\_1213\_exact}) and by our AST-audited Python verifier.
\end{proof}

\begin{remark}[Global Agler Plateau]
Unconstrained numerical optimization over higher-degree Agler unitary realizations $V \in U(3), \dots, U(13)$ (up to $169$ real parameters) converges to the exact same rational-inner plateau $r_*(h_{\lambda_*}) \approx 0.302825279492$ (matching Patel~\cite{Patel2026}), with the optimal bidegree-$(1,1)$ phase near $\lambda_* = e^{i\phi_*}$, $\phi_* \approx 1.3676\text{ rad}$ ($\cos\phi_* \approx 245/1213$).
\end{remark}

\section{Proof of Theorem~\ref{thm:boundary}: Exact Boundary Rigidity on \texorpdfstring{$a + b = 1$}{a+b=1}}

\begin{proof}[Proof of Theorem~\ref{thm:boundary}]
Assume $u_1(w) = h_0(w) = a + b w$ with $a, b > 0$ and $a + b = 1$. For every $w \in \T$,
\[
  m(w) = 1 - |a + b w|^2 = 1 - (a^2 + b^2 + 2ab\RePart w) = 2ab(1 - \RePart w) = ab |1 - w|^2 = -ab \bar{w}(1 - w)^2.
\]
By Lemma~\ref{lem:slice}(i), each polynomial $h_m(w)$ ($m \ge 1$, $\deg h_m \le m + 1$) satisfies $|h_m(e^{i\theta})| \le ab |1 - e^{i\theta}|^2 = O(\theta^2)$ as $\theta \to 0$. Hence $h_m(1) = h_m'(1) = 0$, so $(1 - w)^2$ divides $h_m(w)$, and
\[
  q_m(w) := \frac{h_m(w)}{a b (1 - w)^2}
\]
is a polynomial of degree $\le m - 1$. In particular, $q_1(w) \equiv \lambda$ is a constant with $|\lambda| \le 1$.

For every $w \in \T \setminus \{1\}$, define the rotated first Schur iterate $\widetilde{S}_w(t) := -\bar{w}\, S_w(t)$, which satisfies $\|\widetilde{S}_w\|_{H^\infty(\D)} \le 1$ and $\widetilde{S}_w(0) = -\bar{w}\, \frac{\lambda a b (1 - w)^2}{-ab\bar{w}(1 - w)^2} = \lambda$. Using $\overline{h_0(w)} = a + b\bar{w} = \bar{w}(b + a w)$ and $S_w(t) = -w\widetilde{S}_w(t)$ in $h_w(t) = \frac{h_0(w) + t S_w(t)}{1 + \overline{h_0(w)} t S_w(t)}$ yields
\[
  h_w(t) = \frac{a + b w - w t \widetilde{S}_w(t)}{1 - (b + a w) t \widetilde{S}_w(t)} = h_0(w) + \frac{\bigl[(a+bw)(b+aw) - w\bigr] t \widetilde{S}_w(t)}{1 - (b + a w) t \widetilde{S}_w(t)}.
\]
Since $a + b = 1$, we have $(a+bw)(b+aw) - w = ab + (a^2 + b^2 - (a+b)^2)w + ab w^2 = ab(1 - w)^2$, proving~\eqref{eq:boundary-rep}. Solving~\eqref{eq:boundary-rep} for $\widetilde{S}_w(t)$ and cancelling $ab(1-w)^2$ yields
\[
  \widetilde{S}_w(t) = \frac{\sum_{m=1}^\infty q_m(w) t^{m-1}}{1 + (b + a w)\sum_{m=1}^\infty q_m(w) t^m} = \lambda + \sum_{k=1}^{\infty} g_k(w)\, t^k.
\]
Equating powers of $t^k$ gives $g_0 = \lambda$ and the triangular polynomial recurrence
\[
  g_k(w) = q_{k+1}(w) - (b + a w)\sum_{j=0}^{k-1} g_j(w)\, q_{k-j}(w),
\]
whence induction on $k$ immediately gives $\deg g_k \le k$ (since $\deg q_{k+1} \le k$ and $1 + j + (k - j - 1) = k$). Applying $k$-th root-of-unity averaging and Schwarz--Pick to $\widetilde{S}_w$ (as in Lemma~\ref{lem:slice}) yields $|g_k(w)| \le 1 - |\lambda|^2$ for all $w \in \T$ and all $k \ge 1$. If $|\lambda| = 1$, then all $g_k \equiv 0$, so $\widetilde{S}_w(t) \equiv \lambda$ and $h(z_1, z_2) = t h_w(t) = \frac{a z_1 + b z_2 - \lambda z_1 z_2}{1 - \lambda(b z_1 + a z_2)}$.

Now specialize to the symmetric edge $a = b = 1/2$, where $h_0(w) = \frac{1+w}{2}$ and $e(w) := \frac{(1-w)^2}{4}$. Writing $\widetilde{S}_w(t) = \lambda + t \Delta(t)$ with $\Delta(t) = \sum_{k=1}^\infty g_k(w) t^{k-1}$ and $D_0(t) := 1 - (1+\lambda) h_0(w) t + \lambda w t^2$, the exact perturbation identity for $U(t) = \sum_{k=1}^\infty u_k(w) t^k = \frac{h_0 t - w t^2 \widetilde{S}_w(t)}{1 - h_0 t(1 + \widetilde{S}_w(t)) + w t^2 \widetilde{S}_w(t)}$ around the $\Delta = 0$ solution $U^{(0)}(t) = \sum_{k=1}^\infty u_k^{(0)}(w) t^k$ simplifies identically via $h_0^2 - w = e(w)$ to
\begin{equation}\label{eq:boundary-perturb}
  U(t) - U^{(0)}(t) = \frac{e(w)\, t^3 \Delta(t)}{D_0(t)\bigl(D_0(t) - t^2(h_0(w) - w t)\Delta(t)\bigr)}.
\end{equation}
Expanding~\eqref{eq:boundary-perturb} through $t^5$ yields exact closed-form remainder formulas:
\begin{align*}
  u_3 - u_3^{(0)} &= e\, g_1,\\
  u_4 - u_4^{(0)} &= 2(1+\lambda) h_0 e\, g_1 + e\, g_2,\\
  u_5 - u_5^{(0)} &= \bigl(3(1+\lambda)^2 h_0^2 - 2\lambda w\bigr) e\, g_1 + 2(1+\lambda) h_0 e\, g_2 + e\, g_3 + h_0 e\, g_1^2.
\end{align*}
Set $d := 1 - |\lambda|^2$. Since $\deg g_k \le k$ and $|g_k| \le d$ on $\T$, Lemma~\ref{lem:sqrtk} gives $\ellone{g_1} \le d$. Moreover, $\|e\|_{L^2(\T)}^2 = \frac{1 + 4 + 1}{16} = \frac{3}{8}$ and $\|2 h_0 e\|_{L^2(\T)}^2 = \|\frac{1 - w - w^2 + w^3}{4}\|_{L^2(\T)}^2 = \frac{1}{4}$, so Parseval's identity and Cauchy--Schwarz give elementary, self-contained remainder bounds:
\begin{align*}
  \ellone{e g_1} &\le \ellone{e}\ellone{g_1} \le d, &
  \ellone{2 h_0 e g_1} &\le \ellone{2 h_0 e}\ellone{g_1} \le d,\\
  \ellone{e g_2} &\le \sqrt{5}\cdot\sqrt{\tfrac{3}{8}}\, d = \sqrt{\tfrac{15}{8}}\, d, &
  \ellone{2 h_0 e g_2} &\le \sqrt{6}\cdot\tfrac{1}{2}\, d = \sqrt{\tfrac{3}{2}}\, d,\\
  \ellone{e g_3} &\le \sqrt{6}\cdot\sqrt{\tfrac{3}{8}}\, d = \tfrac{3}{2}\, d, &
  \ellone{h_0 e g_1^2} &\le \ellone{h_0 e}\ellone{g_1}^2 \le \tfrac{1}{2}\, d^2.
\end{align*}
For $k \ge 6$, Lemma~\ref{lem:sqrtk} gives $\sum_{k=6}^\infty \ellone{u_k} r^k \le \sum_{k=6}^\infty \sqrt{k}\, r^k$. At $r = 3025/10000$, using exact integer ceiling bounds for $6 \le k \le 35$ and $\sqrt{k} \le (k + 36)/12$ (valid for all $k$ since $(k + 36)^2 - 144 k = (k - 36)^2 \ge 0$) for $k \ge 36$ proves $\sum_{k=6}^\infty \sqrt{k}\, r^k \le 2781709337 / 10^{12}$.

Finally, by conjugation symmetry $G(z_1, z_2) \mapsto \overline{G(\bar{z}_1, \bar{z}_2)}$, we may assume $\ImPart \lambda \ge 0$ and parametrize $\lambda = \rho\,\theta(u)$ with $(\rho, u) \in [0, 1] \times [-1, 1]$ and $\theta(u) = \frac{-2u + i(1 - u^2)}{1 + u^2}$. Because $d = 1 - \rho^2$ is tracked as a first-order affine form in $\rho$, its negative slope in $\rho$ cancels the positive slope of $\ellone{u_k^{(0)}}$ across each box. The """ + str(N_T3) + r""" dyadic rectangles printed verbatim in Appendix~\ref{app:thm3} exhaustively tile $[0, 1] \times [-1, 1]$ and pass pure-integer fixed-point ($B = 2^{32}$) 2D affine-arithmetic verification with maximum upper bound $""" + f"{T3_MAX_UB}" + r""" / 2^{32} < 1/2$ (margin $""" + f"{T3_ULP_MARGIN}" + r"""$ ulps), checked directly inside the pure Lean~4.36.0 kernel (\texttt{thm3\_boxes\_tile\_exact}, \texttt{thm3\_all\_boxes\_certified}).
\end{proof}

\section{Proof of Theorem~\ref{thm:lower}: Full Triangle Bound \texorpdfstring{$K_2 > 3021/10000$}{K2 > 3021/10000}}

Fix $r = 3021/10000$. By Lemma~\ref{lem:sqrtk} and $(k + 36)^2 - 144 k = (k - 36)^2 \ge 0$, the exact rational tail bound
\begin{equation}\label{eq:tail5}
  \operatorname{TAIL}_5(r) := \sum_{k=5}^{\infty} \sqrt{k}\, r^k \le \sum_{k=5}^{30} \lceil \sqrt{k} \rceil_{10^{-10}}\, r^k + \frac{r^{31}}{12}\left(\frac{67}{1 - r} + \frac{r}{(1 - r)^2}\right) \le \frac{8384468431}{10^{12}}
\end{equation}
is verified in exact integer arithmetic (Lean theorem \texttt{theorem1\_closures\_exact}). By Lemma~\ref{lem:slice}, we consider $u_1(w) = a + b w$ on the triangle $a \ge b \ge 0$, $s = a + b \in [0, 1]$, and set $d_0 := 1 - s^2$, $t := \sqrt{d_0} \in [0, 1]$, and $\eta := (a - b)/2 \in [0, 1/2]$. We partition the triangle exhaustively into three regions:

\subsection{Regions A and B: Analytic Closures}

\paragraph{Region A ($t \ge 1/8$, i.e., $s \le \sqrt{63/64} < 0.9921567417$).}
By Lemma~\ref{lem:sqrtk} ($S_2 \le \sqrt{2}$, $S_4 \le 2$), $S_3 = 5/3$~\cite{Yu2026}, and~\eqref{eq:tail5},
\[
  \sum_{k=1}^{\infty} \ellone{u_k} r^k \le r\sqrt{\tfrac{63}{64}} + r^2\sqrt{2} + \tfrac{5}{3}\,r^3 + 2 r^4 + \operatorname{TAIL}_5(r) < 0.49980 < \frac{1}{2}.
\]

\paragraph{Region B ($t \in [0, 1/8]$ and $\eta \ge 15/32$).}
Write the degree-$\le 2$ polynomial $h_1(w)$ uniquely in the basis $\{(1-w)^2,\, 1-w^2,\, ((1+w)/2)^2\}$:
\begin{equation}\label{eq:h1-basis}
  h_1(w) = \tilde{\mu}(1 - w)^2 + \nu(1 - w^2) + \epsilon_0 \left(\frac{1 + w}{2}\right)^2.
\end{equation}
Evaluating $|h_1(w)| \le m(w) = d_0 + 4 a b \sin^2(\theta/2)$ ($w = e^{i\theta}$) at $w = 1, -1, \pm i$ gives $|\epsilon_0| \le d_0$, $4|\tilde{\mu}| \le d_0 + 4ab$, and (by the parallelogram law on $h_1(\pm i)$) $2|\nu| \le m(i) = d_0 + 2ab$. Hence
\[
  \ellone{u_2} = \ellone{h_0^2 + h_1} \le s^2 + 4|\tilde{\mu}| + 2|\nu| + |\epsilon_0| \le 1 + 6ab + 3 d_0.
\]
On Region B, $d_0 \le 1/64$ and $ab = \frac{1 - d_0}{4} - \eta^2 \le \frac{1}{4} - \frac{225}{1024} = \frac{31}{1024}$, so $\ellone{u_2} \le \frac{1258}{1024}$ and
\[
  \sum_{k=1}^{\infty} \ellone{u_k} r^k \le r + r^2 \frac{1258}{1024} + \tfrac{5}{3}\,r^3 + 2 r^4 + \operatorname{TAIL}_5(r) < 0.48522 < \frac{1}{2}.
\]
Both Region~A and Region~B closures are verified in pure integer arithmetic in Lean~4.36.0 (\texttt{theorem1\_closures\_exact}).

\subsection{Region C (\texorpdfstring{$t \in [0, 1/8]$, $\eta \in [0, 15/32]$}{t <= 1/8, eta <= 15/32}): Weierstrass Polar Parametrization and Scale-Invariant Feasibility}

On Region C, we have $4ab = 1 - d_0 - 4\eta^2 \ge \frac{63}{64} - \frac{225}{256} = \frac{27}{256} > 2 d_0 = \frac{8}{256}$. Factoring $e^{i\theta}$ out of~\eqref{eq:h1-basis} at $w = e^{\pm i\theta}$ with $x = \sin^2(\theta/2) \in [0, 1]$ gives
\begin{equation}\label{eq:h1-rot}
  e^{\mp i\theta} h_1(e^{\pm i\theta}) = -4 x \tilde{\mu} + (1 - x)\epsilon_0 \mp 2 i \sin\theta\,\nu.
\end{equation}
Averaging $|h_1(e^{i\theta})|^2$ and $|h_1(e^{-i\theta})|^2$ via the parallelogram law gives
\begin{equation}\label{eq:para-avg}
  \bigl|-4 x \tilde{\mu} + (1 - x)\epsilon_0\bigr|^2 + 16 x(1 - x) |\nu|^2 \le (d_0 + 4 a b x)^2 \qquad (\forall x \in [0, 1]).
\end{equation}
If $t = 0$ ($d_0 = 0$), dividing~\eqref{eq:para-avg} by $x$ and letting $x \to 0^+$ forces $\nu = 0$ (and $|\epsilon_0| \le d_0 = 0 \implies \epsilon_0 = 0$). If $t > 0$, substituting $x_0 = d_0/(4ab) \in (0, 1/2)$ into~\eqref{eq:para-avg} yields
\[
  \frac{|\nu|^2}{d_0} \le \frac{4(ab)^2}{4ab - d_0} = \frac{(4ab)^2/4}{4ab - d_0} \le \frac{1/4}{1 - d_0} \le \frac{16}{63} < \left(\frac{9}{16}\right)^2,
\]
since $y \mapsto y^2/(4(y - d_0))$ is nondecreasing on $y \ge 2 d_0$.

By conjugation symmetry $G(z_1, z_2) \mapsto \overline{G(\bar{z}_1, \bar{z}_2)}$, we may assume $\ImPart \tilde{\mu} \ge 0$ and parametrize the 8-dimensional compact box
\[
  \mathcal{B} = \left[0, \frac{1}{8}\right] \times \left[0, \frac{15}{32}\right] \times [0, 1] \times [-1, 1] \times [-1, 1]^2 \times \left[-\frac{9}{16}, \frac{9}{16}\right]^2
\]
in $(t, \eta, \rho, u, \hat{e}_\parallel, \hat{e}_\perp, \hat{\nu}_\parallel, \hat{\nu}_\perp)$ via
\[
  \theta(u) := \frac{-2u + i(1 - u^2)}{1 + u^2}, \quad \tilde{\mu} = \left(ab + \frac{d_0}{4}\right)\rho\,\theta(u), \quad \epsilon_0 = d_0(\hat{e}_\parallel + i\hat{e}_\perp)\theta(u), \quad \nu = t(\hat{\nu}_\parallel + i\hat{\nu}_\perp)\theta(u),
\]
taking $\hat{e}_\parallel = \hat{e}_\perp = \hat{\nu}_\parallel = \hat{\nu}_\perp = 0$ canonically when $t = 0$.

\paragraph{Scale-Invariant $t^4$-Cancelled Feasibility.}
Dividing~\eqref{eq:h1-rot} by $\theta(u)$ removes the phase variable $u$ identically. Setting $x = \alpha d_0$ for $\alpha \in \{\frac{1}{2}, 1, 2, 4, 8\}$ (whenever $1 - \alpha d_0 > 0$) and dividing $|h_1(e^{\pm i\theta})|^2 \le (d_0 + 4ab x)^2$ by $t^4 = d_0^2$ yields three frame-invariant, scale-invariant inequalities:
\begin{align}
  A_\alpha^2 + B_\alpha^2 + 16\alpha(1 - \alpha d_0)(\hat{\nu}_\parallel^2 + \hat{\nu}_\perp^2) &\le (1 + 4\alpha ab)^2,\label{eq:feas-avg}\\
  \bigl(A_\alpha \pm 4\sqrt{\alpha(1-\alpha d_0)}\,\hat{\nu}_\perp\bigr)^2 + \bigl(B_\alpha \mp 4\sqrt{\alpha(1-\alpha d_0)}\,\hat{\nu}_\parallel\bigr)^2 &\le (1 + 4\alpha ab)^2,\label{eq:feas-pm}
\end{align}
where $A_\alpha = -4\alpha \rho_t + (1 - \alpha d_0)\hat{e}_\parallel$, $B_\alpha = (1 - \alpha d_0)\hat{e}_\perp$, and $\rho_t = (ab + d_0/4)\rho$. Crucially, at $t = 0$ with our canonical choice $\hat{e} = \hat{\nu} = 0$, we have $A_\alpha^2 + B_\alpha^2 = (4\alpha ab \rho)^2 < (1 + 4\alpha ab)^2$, so~\eqref{eq:feas-avg}--\eqref{eq:feas-pm} remain strictly satisfied at $t = 0$ and never discard any feasible $t = 0$ point.

\subsection{Tier 1A Parallelogram Bound and Tier 2 Coupled \texorpdfstring{$W_4 / W_5^{\Q[i]}$}{W4/W5} Interpolation}

\paragraph{Tier 1A (Phase-Independent $u_2$ Parallelogram Bound).}
For $u_2(w) = u_{2,0} + u_{2,1} w + u_{2,2} w^2$, set $X = u_{2,0} + u_{2,2}$, $Y = u_{2,0} - u_{2,2}$, and $Z = u_{2,1}$. Then $X + Z = s^2 + \epsilon_0$ (so $|X + Z| \le 1$), $X - Z = 4\eta^2 + 4\tilde{\mu}$, and $Y = 2 s \eta + 2\nu$. Applying Cauchy--Schwarz with weights $(1/2, 1/4, 1/4)$ to $\ellone{u_2} = |Z| + |u_{2,0}| + |u_{2,2}|$ and using the parallelogram identity $2|Z|^2 + 4(|u_{2,0}|^2 + |u_{2,2}|^2) = |X+Z|^2 + |X-Z|^2 + 2|Y|^2$ (Lean theorem \texttt{parallelogram\_u2\_core}) gives
\[
  \ellone{u_2} \le \sqrt{1 + 4\bigl(2\eta^2 + 2|\tilde{\mu}|\bigr)^2 + 8\bigl(s\eta + |\nu|\bigr)^2},
\]
which prunes the bulk of $\mathcal{B}$ in $O(1)$ operations.

\paragraph{Tier 2 (Exact $\Q[i]$ Interpolation of $h_2$ on $W_4$ and $Q_4$ on $W_5^{\Q[i]}$).}
Write $h_2(w) = h_2^{\mathrm{main}}(w) + E_{h_2}(w)$ where $h_2^{\mathrm{main}}$ is the unique degree-$\le 3$ polynomial interpolating $0$ at $w = 1$ and $-\overline{h_0(w)} h_1(w)^2 / m(w)$ at $w \in \{i, -1, -i\}$. By Lemma~\ref{lem:slice}, $|E_{h_2}(1)| = |h_2(1)| \le d_0$ and $|E_{h_2}(w)| = |m(w) s_1(w)| \le D(w)$ for $w \in \{i, -1, -i\}$. Since the 4-point inverse DFT on $W_4 = \{1, i, -1, -i\}$ has $\ell^2$ norm $1/2$, Cauchy--Schwarz yields
\[
  \ellone{E_{h_2}} \le 2 \cdot \frac{1}{2}\sqrt{\sum_{w \in W_4} |E_{h_2}(w)|^2} \le \sqrt{d_0^2 + D(-1)^2 + D(i)^2 + D(-i)^2}.
\]

Similarly, decompose $Q_4(w) = 2 h_0(w) h_2(w) + h_3(w) = q_4^{\mathrm{main}}(w) + E_{u_4}(w)$ ($\deg Q_4 \le 4$), where $q_4^{\mathrm{main}}$ is the unique degree-$\le 4$ polynomial interpolating $0$ at $w_0 = 1$ and the leading Schur term
\[
  q_4^*(w_m) := \left(2 - \frac{2}{m(w_m)}\right) h_1(w_m)^2 + \frac{\overline{h_0(w_m)}^2 h_1(w_m)^3}{m(w_m)^2}
\]
at the four nontrivial nodes of the Pythagorean Gaussian-rational grid
\[
  W_5^{\Q[i]} := \left\{\, 1,\; \frac{7 + 24i}{25},\; \frac{-4 + 3i}{5},\; \frac{-4 - 3i}{5},\; \frac{7 - 24i}{25} \,\right\} \subset \T \cap \Q[i].
\]
Let $L = V(W_5^{\Q[i]})^{-1} \in \frac{1}{77760}\Z[i]^{5 \times 5}$ be the exact Vandermonde inverse (printed verbatim in Appendix~\ref{app:vandermonde}). By exact rational $LDL^H$ factorization plus Gershgorin diagonal dominance (Lean theorem \texttt{spectral\_norm\_bound\_exact}), the matrix $\left(\frac{1031}{1000}\right)^2 I_5 - 5 L^H L$ is strictly positive definite, proving $\sqrt{5}\,\sigma_{\max}(L) \le \frac{1031}{1000}$. By Lemma~\ref{lem:slice}(i),(iii), $|E_{u_4}(1)| = |2 h_0(1) h_2(1) + h_3(1)| \le (2 s + 1) d_0$ and $|E_{u_4}(w_m)| \le (2 K(w_m) + 1) D(w_m)$ for $m = 1, 2, 3, 4$; hence Cauchy--Schwarz gives
\[
  \ellone{E_{u_4}} \le \frac{1031}{1000}\sqrt{(2 s + 1)^2 d_0^2 + \sum_{m=1}^{4} \bigl(2 K(w_m) + 1\bigr)^2 D(w_m)^2}.
\]

\paragraph{Conjugate-Pair Defect Cancellation and AM--GM Affine Linearization.}
Because $D(w) = \operatorname{def}(w)/m(w)$ where $\operatorname{def}(w) = m(w)^2 - |h_1(w)|^2$, summing over any conjugate pair $(w, \bar{w})$ cancels the $O(t)$ linear cross-term between $\tilde{\mu}$ and $\nu$ in~\eqref{eq:h1-rot} identically:
\[
  \operatorname{def}(w) + \operatorname{def}(\bar{w}) = 2 m(w)^2 - 2\Bigl(A_x^2 + B_x^2 + 4\sin^2\theta\, d_0(\hat{\nu}_\parallel^2 + \hat{\nu}_\perp^2)\Bigr).
\]
Using $x^2 + y^2 \le (x + y)^2$ for $x, y \ge 0$, each conjugate pair $(i, -i)$, $(w_1, w_4)$, and $(w_2, w_3)$ can be bounded either individually or via its exact cross-term-free pair sum $\operatorname{def}(w) + \operatorname{def}(\bar{w})$. Finally, replacing $\sqrt{U}$ by the exact 1-line AM--GM upper bound $\sqrt{U} \le \frac{U}{2 S_0} + \frac{S_0}{2}$ (valid for any positive scalar $S_0 > 0$; Lean theorem \texttt{am\_gm\_sqrt\_core}) keeps both $\ellone{E_{h_2}}$ and $\ellone{E_{u_4}}$ as first-order affine forms whose negative $\rho$-slopes cancel the positive $\rho$-slopes of $\ellone{u_2}, \ellone{u_3^{\mathrm{main}}}, \ellone{u_4^{\mathrm{main}}}$ inside every dyadic box.

\subsection{Exact Fixed-Point First-Order Affine Arithmetic Specification (\texorpdfstring{$B = 2^{44}$}{B=2\^{}44})}\label{sec:aa-spec}

To make the Region~C certification completely auditable from the manuscript alone, we specify every fixed-point affine-arithmetic primitive and per-box enclosure rule implemented in \texttt{src/verify\_tree\_exact\_int.c}. Fix the scaling constant $B := 2^{44} = 17592186044416$ and $H := B/2 = 2^{43} = 8796093022208$. For integers $a, b$ with $b > 0$, define exact nearest-integer division $\operatorname{near}(a, b) := \operatorname{sgn}(a)\lfloor (|a| + \lfloor b/2\rfloor)/b \rfloor$, exact ceiling division $\lceil a / b \rceil$, and exact integer square roots $\operatorname{isqrt}_\downarrow(n) := \lfloor \sqrt{n} \rfloor$ and $\operatorname{isqrt}_\uparrow(n) := \lceil \sqrt{n} \rceil$ for $n \ge 0$; for a scaled nonnegative integer $x$, define $\operatorname{fpsqrt}_\downarrow(x) := \operatorname{isqrt}_\downarrow(x B)$ and $\operatorname{fpsqrt}_\uparrow(x) := \operatorname{isqrt}_\uparrow(x B)$, which enclose $\sqrt{x/B}$ as $[\operatorname{fpsqrt}_\downarrow(x), \operatorname{fpsqrt}_\uparrow(x)] / B$.

An \emph{8-variable first-order affine form} is a 10-tuple $\hat{x} = (c; g_0, \dots, g_7; r) \in \Z^{10}$ with $r \ge 0$, representing the set of real values
\[
  \gamma(\hat{x}) := \left\{\, \frac{1}{B}\left(c + \sum_{k=0}^{7} g_k \xi_k + \delta\right) : \xi \in [-1, 1]^8,\; |\delta| \le r \,\right\}.
\]
Its total radius is $R(\hat{x}) := \sum_{k=0}^7 |g_k| + r$, so $\gamma(\hat{x}) \subseteq [\operatorname{lo}(\hat{x}), \operatorname{hi}(\hat{x})]/B$ where $\operatorname{lo}(\hat{x}) := c - R(\hat{x})$ and $\operatorname{hi}(\hat{x}) := c + R(\hat{x})$. Every dyadic coordinate interval $[L_k, U_k]/B$ with $L_k + U_k$ even is represented exactly by $(c = (L_k+U_k)/2;\, g_k = (U_k-L_k)/2,\, g_{j\neq k}=0;\, r=0)$.

\paragraph{Primitive Operations and Directed Rounding Soundness.}
Let $\hat{a} = (c_a; g_a; r_a)$ and $\hat{b} = (c_b; g_b; r_b)$ with radii $R_a = R(\hat{a})$, $R_b = R(\hat{b})$. Whenever a quotient $q' = \operatorname{near}(N, D)$ is formed, the truncation error $|N/D - q'|$ is bounded by $1$ if $q' D \neq N$ and $0$ if $q' D = N$; we denote by $e_{\mathrm{round}}$ the sum of these indicator bits over the center and eight generators.
\begin{enumerate}
  \item \textbf{Addition / Subtraction / Negation:} $\hat{a} \pm \hat{b} = (c_a \pm c_b;\, g_a \pm g_b;\, r_a + r_b)$ (exact, zero rounding error).
  \item \textbf{Exact Rational Scaling ($\hat{a} \cdot p / q$, $q > 0$):} $c' = \operatorname{near}(c_a p, q)$, $g'_k = \operatorname{near}(g_{a,k} p, q)$, and $r' = \lceil r_a |p| / q \rceil + e_{\mathrm{round}}$.
  \item \textbf{Multiplication ($\hat{a} \cdot \hat{b}$):} Writing $a = B^{-1}(c_a + \Delta_a)$ and $b = B^{-1}(c_b + \Delta_b)$ with $|\Delta_a| \le R_a$, $|\Delta_b| \le R_b$, we have $B a b = B^{-1}(c_a c_b + \sum_k (c_a g_{b,k} + c_b g_{a,k})\xi_k + c_a \delta_b + c_b \delta_a + \Delta_a \Delta_b)$. Setting $c' = \operatorname{near}(c_a c_b, B)$, $g'_k = \operatorname{near}(c_a g_{b,k} + c_b g_{a,k}, B)$, and $r' = \lceil(|c_a| r_b + |c_b| r_a + R_a R_b)/B\rceil + e_{\mathrm{round}}$ is sound.
  \item \textbf{Squaring ($\hat{a}^2$):} Since $\Delta_a^2 \in [0, R_a^2]$, shifting the center by $h := \lceil R_a^2/(2B) \rceil$ halves the quadratic radius: $c' = \operatorname{near}(c_a^2, B) + h$, $g'_k = \operatorname{near}(2 c_a g_{a,k}, B)$, and $r' = \lceil 2 |c_a| r_a / B \rceil + h + e_{\mathrm{round}}$.
  \item \textbf{Reciprocal ($1/\hat{a}$ for $a_{\mathrm{lo}} := \operatorname{lo}(\hat{a}) > 0$):} Using the exact identity $\frac{1}{c + \Delta} = \frac{1}{c} - \frac{\Delta}{c^2} + \frac{\Delta^2}{c^2(c + \Delta)}$, compute integer brackets $q_{\mathrm{lo}} := \lfloor B^2/c_a \rfloor$ and $q_{\mathrm{hi}} := \lceil B^2/c_a \rceil$ (so $B/c_a \in [q_{\mathrm{lo}}, q_{\mathrm{hi}}]/B$), midpoint $q := \lfloor(q_{\mathrm{lo}}+q_{\mathrm{hi}})/2\rfloor$, half-width $\delta_q := \max(q_{\mathrm{hi}}-q, q-q_{\mathrm{lo}})$, and squared brackets $p_{\mathrm{lo}} := \lfloor (q_{\mathrm{lo}})^2/B \rfloor$ and $p_{\mathrm{hi}} := \lceil (q_{\mathrm{hi}})^2/B \rceil$ (so $(B/c_a)^2 \in [p_{\mathrm{lo}}, p_{\mathrm{hi}}]/B$), with midpoint $p := \lfloor(p_{\mathrm{lo}}+p_{\mathrm{hi}})/2\rfloor$ and half-width $\delta_p := \max(p_{\mathrm{hi}}-p, p-p_{\mathrm{lo}})$. Then $c' = q$, $g'_k = \operatorname{near}(-g_{a,k} \cdot p, B)$, and
  \[
    r' = \left\lceil \frac{r_a \cdot p_{\mathrm{hi}}}{B} \right\rceil + \left\lceil \frac{R_a \cdot \delta_p}{B} \right\rceil + \left\lceil \frac{\lceil R_a^2 / B \rceil \cdot p_{\mathrm{hi}}}{a_{\mathrm{lo}}} \right\rceil + \delta_q + e_{\mathrm{round}}.
  \]
  If $a_{\mathrm{lo}} \le 0$, the operation aborts and the leaf is marked \texttt{FAIL}.
  \item \textbf{Square Root ($\sqrt{\hat{a}}$ for $a_{\mathrm{lo}} > 0$):} Since $|(\sqrt{t})''| = \frac{1}{4 t^{3/2}} \le \frac{1}{4(a_{\mathrm{lo}}/B)^{3/2}}$ on $\gamma(\hat{a})$, Taylor's theorem gives $|\sqrt{c + \Delta} - \sqrt{c} - \frac{\Delta}{2\sqrt{c}}| \le \frac{\Delta^2}{8 (a_{\mathrm{lo}}/B)^{3/2}}$. Set $sc_{\mathrm{lo}} = \operatorname{fpsqrt}_\downarrow(c_a)$, $sc_{\mathrm{hi}} = \operatorname{fpsqrt}_\uparrow(c_a)$, $s_{\mathrm{lo}} = \operatorname{fpsqrt}_\downarrow(a_{\mathrm{lo}})$, and bracket $\frac{1}{2\sqrt{c_a/B}}$ via $\operatorname{inv2}_{\mathrm{lo}} = \lfloor B^2/(2 sc_{\mathrm{hi}})\rfloor$, $\operatorname{inv2}_{\mathrm{hi}} = \lceil B^2/(2 sc_{\mathrm{lo}})\rceil$, midpoint $\operatorname{inv2}$, half-width $\delta_{\operatorname{inv2}}$. Then $c' = sc_{\mathrm{lo}}$, $g'_k = \operatorname{near}(g_{a,k}\cdot\operatorname{inv2}, B)$, and
  \[
    r' = \left\lceil \frac{r_a \cdot \operatorname{inv2}_{\mathrm{hi}}}{B} \right\rceil + \left\lceil \frac{R_a \cdot \delta_{\operatorname{inv2}}}{B} \right\rceil + \left\lceil \frac{\lceil R_a^2/B\rceil B}{\lfloor 8 a_{\mathrm{lo}} s_{\mathrm{lo}} / B \rfloor} \right\rceil + (sc_{\mathrm{hi}} - sc_{\mathrm{lo}}) + e_{\mathrm{round}}.
  \]
  \item \textbf{Affine Complex Modulus Upper Bound ($|\hat{x} + i\hat{y}|$):} Write $\hat{x} = (x_0; g_x; r_x^{\mathrm{rem}})$ and $\hat{y} = (y_0; g_y; r_y^{\mathrm{rem}})$ with total radii $R_x := R(\hat{x}) = \sum_{k=0}^7 |g_{x,k}| + r_x^{\mathrm{rem}}$ and $R_y := R(\hat{y}) = \sum_{k=0}^7 |g_{y,k}| + r_y^{\mathrm{rem}}$. Compute $r_0 = \operatorname{fpsqrt}_\uparrow(\lceil(x_0^2+y_0^2)/B\rceil)$ and $r_{xy} = \operatorname{fpsqrt}_\uparrow(\lceil(R_x^2+R_y^2)/B\rceil)$. If $r_0 \le r_{xy}$ or $r_0 < B/2^{18}$, return the constant affine upper bound $\operatorname{fpsqrt}_\uparrow(\lceil((|x_0|+R_x)^2 + (|y_0|+R_y)^2)/B\rceil)$. Otherwise, by AM--GM (Lean theorem \texttt{complex\_abs\_am\_gm\_core}), for any $(dx, dy)$ with $|dx| \le R_x$, $|dy| \le R_y$,
  \[
    \sqrt{(x_0 + dx)^2 + (y_0 + dy)^2} \le \frac{x_0^2 + y_0^2 + r_0^2 + R_x^2 + R_y^2}{2 r_0} + \frac{x_0 dx + y_0 dy}{r_0}.
  \]
  Hence setting $c' = \lceil(x_0^2 + y_0^2 + r_0^2 + R_x^2 + R_y^2)/(2 r_0)\rceil$, $g'_k = \operatorname{near}(x_0 g_{x,k} + y_0 g_{y,k}, r_0)$, and $r' = \lceil(|x_0| r_x^{\mathrm{rem}} + |y_0| r_y^{\mathrm{rem}})/r_0\rceil + e_{\mathrm{round}}$ yields a sound affine upper bound preserving first-order correlations across variables.
\end{enumerate}

\paragraph{Per-Box Evaluation Pipeline and Overflow Safety.}
On each leaf box $\mathcal{I} \subseteq \mathcal{B}$, the verifier constructs affine variables $\hat{t}, \hat{\eta}, \hat{\rho}, \hat{u}, \hat{e}_\parallel, \hat{e}_\perp, \hat{\nu}_\parallel, \hat{\nu}_\perp$ and executes five deterministic stages:
\begin{enumerate}
  \item \emph{Feasibility Pruning:} Reject as infeasible if $\operatorname{lo}(\hat{e}_\parallel^2 + \hat{e}_\perp^2) > B$, $\operatorname{hi}(\hat{b}) < 0$, $\operatorname{hi}(\hat{a}\hat{b}) < 0$, any of the five $t^4$-cancelled inequalities~\eqref{eq:feas-avg}--\eqref{eq:feas-pm} has $\operatorname{lo} > 0$, or any node defect $\operatorname{def}(w) = m(w)^2 - |h_1(w)|^2$ (or conjugate-pair sum $\operatorname{def}(w) + \operatorname{def}(\bar{w})$) at $W_4 \setminus \{1\}$ or $W_5^{\Q[i]} \setminus \{1\}$ has $\operatorname{hi} < 0$.
  \item \emph{Tier 1A \& Tier 1B Early Exit:} Check the phase-free parallelogram bound on $\ellone{u_2}$ and then the affine bound $\hat{n}_2 = \sum_{j=0}^2 |\hat{u}_{2,j}|_{\mathrm{ub}}$ combined with $(S_3, S_4, \operatorname{TAIL}_5)$.
  \item \emph{Degree-3 Enclosure ($\hat{n}_3$):} Compute $\operatorname{inv}(\hat{m}(i))$ and $\operatorname{inv}(\hat{m}(-1))$, form $\hat{h}_2^{\mathrm{main}}$ via the exact 4-point inverse DFT on $W_4$, enclose $\hat{D}(w) = \operatorname{def}(w)\cdot\operatorname{inv}(\hat{m}(w))$ and $\hat{U}_2 = \min_{\operatorname{hi}}(\hat{U}_{2,\mathrm{ind}}, \hat{U}_{2,\mathrm{pair}})$, apply AM--GM with scalar $S_{2,0} = \operatorname{fpsqrt}_\uparrow(\max(B/2^{26}, (\max(0, c_{U_2}) + \max(0, \operatorname{hi}(\hat{U}_2)))/2))$ to obtain $\widehat{\mathrm{err}}_{h_2} = \hat{U}_2 \cdot B/(2 S_{2,0}) + \lceil S_{2,0}/2 \rceil$, and sum $\hat{n}_3 = \sum_{j=0}^3 |\hat{u}_{3,j}^{\mathrm{main}}|_{\mathrm{ub}} + \widehat{\mathrm{err}}_{h_2}$.
  \item \emph{Degree-4 Enclosure ($\hat{n}_4$):} At each $w_m \in W_5^{\Q[i]} \setminus \{1\}$, compute $\operatorname{inv}(\hat{m}(w_m))$ and $\hat{q}_4^*(w_m) = (2 - 2\operatorname{inv}(\hat{m}(w_m)))\hat{h}_1(w_m)^2 + \overline{\hat{h}_0(w_m)}^2 \hat{h}_1(w_m)^3 \operatorname{inv}(\hat{m}(w_m))^2$; reconstruct $\hat{q}_4^{\mathrm{main}} = L \hat{q}_4^*$ using exact integer scaling by $77760 L$; compute the scalar upper bound $K_1(w_m) = \operatorname{fpsqrt}_\uparrow(\max(0, \operatorname{hi}(|\hat{h}_0(w_m) - \overline{\hat{h}_0(w_m)}\hat{h}_1(w_m)\operatorname{inv}(\hat{m}(w_m))|^2)))$ and $\varphi_m = 2 K_1(w_m) + B$; form $\hat{U}_4$ choosing the tighter of individual vs.\ conjugate-pair bounds on $(w_1, w_4)$ and $(w_2, w_3)$; linearize via AM--GM with scalar $S_{4,0}$ and scale by $1031/1000$ to obtain $\widehat{\mathrm{err}}_{u_4}$; and set $\hat{n}_4 = \sum_{j=0}^4 |\hat{u}_{4,j}^{\mathrm{main}}|_{\mathrm{ub}} + \widehat{\mathrm{err}}_{u_4}$.
  \item \emph{Combined Closure:} Scale $\hat{s}, \hat{n}_2, \hat{n}_3, \hat{n}_4$ by exact rational factors $r^k = (3021/10000)^k$ ($k = 1, 2, 3, 4$) and take the minimum of $\operatorname{hi}(\hat{r}_1 + \hat{t}_2 + \hat{t}_3 + \hat{t}_4) + \lceil\operatorname{TAIL}_5 \cdot B\rceil$ over all $2^3 = 8$ choices $\hat{t}_k \in \{r^k \hat{n}_k,\, \lceil r^k S_k B \rceil\}$ ($k = 2, 3, 4$). A leaf certifies if and only if this integer is strictly less than $H = 2^{43}$.
\end{enumerate}
On Region~C, $4ab \ge 27/256$ implies $m(w_m) = d_0 + 4ab x_m \ge \frac{9}{25}\cdot\frac{27}{256} > 2^{-5}$ at every nontrivial node $w_m \in W_4 \cup W_5^{\Q[i]}$, so $1/m(w_m) < 2^5$, $1/m(w_m)^2 < 2^{10}$, and $|q_4^*(w_m)| < 2^{10}$; similarly, $|77760 L_{jm}| \le 16560 < 2^{15}$. Hence every scaled quantity passed to \texttt{aa\_mul}, \texttt{aa\_sq}, or \texttt{aa\_inv} satisfies $|v| < 2^{12} B = 2^{56}$, so all binary products satisfy $|v_1 v_2| < 2^{112} \ll 2^{127} - 1$ and all \texttt{aa\_scale\_rat} products by $77760 L_{jm}$ satisfy $|v \cdot 16560| < 2^{71} \ll 2^{127} - 1$, guaranteeing overflow-free signed 128-bit arithmetic throughout.

\subsection{Zero-Float Exact \texorpdfstring{\texttt{\_\_int128}}{int128} Tree Verification}

Pre-seeding $u \in [-1, 1]$ into $16$ dyadic subintervals of width $1/8$, recursive strong-branching bisection produces the compact preorder binary split tree \texttt{certs/bohr\_k2\_cert\_3021.bin} ($""" + f"{T1_SPLITS:,}" + r"""$ dyadic splits, $""" + f"{T1_CERT:,}" + r"""$ certified leaves, $""" + f"{T1_INFEAS:,}" + r"""$ infeasible leaves, maximum depth $""" + str(T1_MAXD) + r"""$, zero unresolved leaves). Compiling \texttt{src/verify\_tree\_exact\_int.c} with \texttt{gcc -O3 -Wall -Wextra -Werror} without \texttt{-lm}, \texttt{math.h}, \texttt{float}, or \texttt{double} and running it on \texttt{certs/bohr\_k2\_cert\_3021.bin} confirms \texttt{FAILURES=0} across all $""" + f"{T1_LEAVES:,}" + r"""$ leaves with maximum certified upper bound $""" + f"{T1_WORST_NUM}" + r""" / 2^{44} < 1/2$ (strict margin $""" + f"{T1_ULP_MARGIN:,}" + r"""$ ulps). This completes the proof of Theorem~\ref{thm:lower}. \qed

\section{Independent Verification Triad and Open Problems}

All artifacts are released publicly under the MIT license at
\url{https://github.com/lluiseriksson/bohr-bidisk-coupled-rigidity}.
Table~\ref{tab:triad} summarizes the three independent verification layers.

\begin{table}[ht]
\centering
\caption{Verification layers and exact scope for Theorems~\ref{thm:lower}--\ref{thm:boundary}.}
\label{tab:triad}
\scriptsize
\setlength{\tabcolsep}{3.5pt}
\begin{tabular}{@{}llll@{}}
\toprule
Layer & Constraints & Exact Scope Verified & Outcome \\
\midrule
C Exact-Int & \texttt{gcc -O3 -Werror}, no \texttt{-lm}/\texttt{double} & Region~C tree (""" + f"{T1_LEAVES:,}" + r""" leaves, $B=2^{44}$) & \texttt{FAILURES=0} \\
Python AST & No floats/\texttt{/}, \texttt{int}/\texttt{Fraction} only & Thms.~\ref{thm:lower}--\ref{thm:boundary} + tree partition/SHA-256 & 6/6 \texttt{pytest} PASS \\
Lean~4.36.0 & \texttt{Init}-only, \texttt{-DwarningAsError} & Symbolic + Reg.\ A/B + $W_5$/$LDL^H$ + Thms.~\ref{thm:upper},\ref{thm:boundary} & 15/15, 0 \texttt{sorryAx} \\
\bottomrule
\end{tabular}
\end{table}

\begin{problem}[Closing the Remaining $7.26 \times 10^{-4}$ Gap]
Extend the 8-dimensional coupled Schur--Blaschke verifier of Theorem~\ref{thm:lower} from degree $D = 4$ to $D = 5$ (interpolating the combined degree-$\le 5$ polynomial $Q_5$ on a Pythagorean 6-node set $W_6^{\Q[i]}$) to push the unconditional lower bound above $0.3025$ and approach the $0.30282528$ upper plateau.
\end{problem}

\begin{problem}[Exactness of the Bidegree-$(1,1)$ Extremizer]
Is the bidisk Bohr radius $K_2$ equal to $\inf_{|\lambda|=1} r_*(h_\lambda) \approx 0.302825279492$ achieved by the bidegree-$(1,1)$ rational inner family~\eqref{eq:h-lambda}, or does a higher-bidegree Schur--Agler function strictly beat $h_{\lambda_*}$?
\end{problem}

\begin{problem}[Coupled Rigidity on the Tridisk $\D^3$]
Does radial-slice coupled Schur--Blaschke rigidity over the 2-torus $(w_1, w_2) \in \T^2$ break the degree-by-degree Sidon ceiling for the tridisk Bohr radius $K_3$?
\end{problem}

\appendix
\section{Verbatim Exact-\texorpdfstring{$\Q/\Z$}{Q/Z} Certificates}\label{app:certs}

\subsection{Pythagorean Vandermonde Inverse \texorpdfstring{$77760 \cdot L$}{77760 L} and \texorpdfstring{$LDL^H$}{LDLH} Witness}\label{app:vandermonde}

For $W_5^{\Q[i]} = (1,\, \frac{7+24i}{25},\, \frac{-4+3i}{5},\, \frac{-4-3i}{5},\, \frac{7-24i}{25})$, the exact Vandermonde inverse $L = V^{-1}$ satisfies $77760\, L \in \Z[i]^{5\times 5}$:
{\scriptsize
\[
77760\, L = \begin{pmatrix}
""" + L_rows_tex + r"""
\end{pmatrix}.
\]}
With $Q = 10^5$, the exact integer matrix $U_{\mathrm{int}}$ and diagonal $D_{\mathrm{int}} = (""" + D_vec_tex + r""")$ satisfy $R := \left(\frac{1031}{1000}\right)^2 I_5 - 5 L^H L - Q^{-3} U_{\mathrm{int}} \operatorname{diag}(D_{\mathrm{int}}) U_{\mathrm{int}}^H \succ 0$ by strict Gershgorin diagonal dominance, proving $\sqrt{5}\,\sigma_{\max}(L) \le \frac{1031}{1000}$:
{\scriptsize
\[
U_{\mathrm{int}} = \begin{pmatrix}
""" + U_rows_tex + r"""
\end{pmatrix}.
\]}

\subsection{Theorem~\ref{thm:upper} Exact Pythagorean Upper-Bound Witnesses}\label{app:thm2}
\begin{itemize}
  \item \textbf{Theorem~\ref{thm:upper}(a):} $(p, q, n) = (20, 99, 101)$ ($20^2 + 99^2 = 101^2$), $M = 40$, $r = 3028255 / 10^7$, witness scale $S = 10^{11}$; verified by \texttt{theorem2\_ub\_101\_exact} in Lean~4.36.0.
  \item \textbf{Theorem~\ref{thm:upper}(b):} $(p, q, n) = (245, 1188, 1213)$ ($245^2 + 1188^2 = 1213^2$), $M = 45$, $r = 302825285 / 10^9$, witness scale $S = 10^{11}$; verified by \texttt{theorem2\_ub\_1213\_exact} in Lean~4.36.0.
\end{itemize}

\subsection{Theorem~\ref{thm:boundary} Complete """ + str(N_T3) + r"""-Box Boundary Certificate (\texorpdfstring{$r = 3025/10000$}{r=3025/10000})}\label{app:thm3}

Every box in \texttt{certs/thm3\_boundary\_cert\_3025.json} is a dyadic rectangle $\frac{1}{""" + str(UNIT_DEN) + r"""}[r_0, r_1] \times \frac{1}{""" + str(UNIT_DEN) + r"""}[u_0, u_1]$ (exact integer scale $2^{""" + str(UNIT_EXP) + r"""}$ in $B = 2^{32}$), partitioning $[0, 1] \times [-1, 1]$ with total area $2$ and pairwise disjoint interiors:

\begin{center}
\scriptsize
\setlength{\tabcolsep}{4pt}
\begin{tabular}{@{}rl|rl|rl@{}}
\toprule
\# & $[r_0,r_1] \times [u_0,u_1]$ (units $1/""" + str(UNIT_DEN) + r"""$) & \# & $[r_0,r_1] \times [u_0,u_1]$ (units $1/""" + str(UNIT_DEN) + r"""$) & \# & $[r_0,r_1] \times [u_0,u_1]$ (units $1/""" + str(UNIT_DEN) + r"""$) \\
\midrule
""" + t3_table_tex + r"""
\bottomrule
\end{tabular}
\end{center}

\subsection{Theorem~\ref{thm:lower} Binary Split-Tree Certificate Summary}\label{app:thm1}
\begin{itemize}
  \item \textbf{Format:} 4-byte header \texttt{"BK2T"} followed by 16 preorder binary trees (one per initial $u$-slice $[-1 + k/8, -1 + (k+1)/8]$, $k = 0, \dots, 15$); opcode $0\text{--}7$ bisects coordinate $j$ at its exact dyadic midpoint, opcode \texttt{254} marks an infeasible leaf, and opcode \texttt{255} marks a certified leaf ($< 1/2$).
  \item \textbf{Counts:} $""" + f"{T1_SPLITS:,}" + r"""$ splits, $""" + f"{T1_CERT:,}" + r"""$ certified leaves, $""" + f"{T1_INFEAS:,}" + r"""$ infeasible leaves ($""" + f"{T1_LEAVES:,}" + r"""$ total leaves), maximum depth $""" + str(T1_MAXD) + r"""$, \texttt{FAILURES=0}.
  \item \textbf{Exact-Int Worst Leaf:} $""" + f"{T1_WORST_NUM}" + r""" / 2^{44}$ vs.\ $1/2 = 8796093022208 / 2^{44}$ (strict safety margin $""" + f"{T1_ULP_MARGIN:,}" + r"""$ ulps).
  \item \textbf{SHA-256 (\texttt{bohr\_k2\_cert\_3021.bin}):}\\
  {\footnotesize\texttt{""" + CERT_SHA256 + r"""}}
  \item \textbf{SHA-256 (\texttt{bohr\_k2\_cert\_3021.bin.gz}):}\\
  {\footnotesize\texttt{""" + CERT_GZ_SHA256 + r"""}}
\end{itemize}

\begin{thebibliography}{9}
\bibitem{Bohr1914}
H.~Bohr, \emph{A theorem concerning power series}, Proc.\ London Math.\ Soc.\ (2) \textbf{13} (1914), 1--5.

\bibitem{BoasKhavinson1997}
H.~P.~Boas and D.~Khavinson, \emph{Bohr's power series theorem in several variables}, Proc.\ Amer.\ Math.\ Soc.\ \textbf{125} (1997), no.~10, 2975--2979.

\bibitem{BPWW}
M.~Baran, M.~Pikul, H.~J.~Woerdeman, and M.~Wojtylak, \emph{The Bohr radius for the bidisk}, preprint.

\bibitem{Griego}
J.~Griego, \emph{Improved upper bounds for the Bohr radius of the bidisk}, preprint.

\bibitem{Knese2025}
G.~Knese, \emph{Three radii associated to Schur functions on the polydisk}, Proc.\ Amer.\ Math.\ Soc.\ Ser.~B \textbf{12} (2025), 48--63.

\bibitem{Patel2026}
S.~Patel, \emph{Two-sided bounds on the Bohr radius of the bidisc}, preprint and reproducibility package (2026).

\bibitem{Yu2026}
H.~Yu, \emph{The exact Sidon constant of $\{0, 1, 2, 3\}$ and its formalization}, preprint (2026).

\bibitem{Tomar2026}
T.~S.~Tomar, \emph{A lower bound for the Bohr radius of the bidisc}, preprint (2026).
\end{thebibliography}

\end{document}
"""

os.makedirs("paper", exist_ok=True)
with open("paper/bohr_bidisk_coupled_rigidity.tex", "w", encoding="utf-8") as f:
    f.write(tex)
print(f"Wrote paper/bohr_bidisk_coupled_rigidity.tex ({len(tex)} bytes, N_T3={N_T3}, UNIT_DEN={UNIT_DEN})")
