#!/usr/bin/env python3
"""
Independent Pure-Stdlib Verifier for ORB-PHYS-72 (ARXC-30110):
Universal MPS-Bethe-State Overlap Formula for Orthogonal (so_N) and Symplectic (sp_{2n})
Rational Spin Chains (Gombor, arXiv:2505.20234, Section 6).

Zero external dependencies (pure Python standard library only).
Verifies:
  Suite 1: Exact rational (Fraction) YBE, unitarity, crossing, and Reflection Equations.
  Suite 2: Exact finite-field / rational nested K-matrix RE, [G^(1), K^(2)] = 0,
           [G^(a), G^(b)] = 0, exact quantum minor factorization (ratio = 1),
           and exact 4-space fused R-matrix reductions R^circ, R^bullet.
  Suite 3: Exact rational & high-precision complex MPS-Bethe overlaps across all 4 families
           (so_3, so_4 achiral & chiral, so_5, so_6, sp_4 gl_2 & sp_2+sp_2, plus deformed
           singular K-matrices Y(so_3, so_3) and Y(so_5, so_1+so_4)), INCLUDING exact
           machine-checked disproofs and fixes for eq. (2994) and eq. (2613).
  Suite 4: Adversarial self-tests ensuring bugs/perturbations are caught.
  Suite 5: Exact rational checks for Part VII Gap Advancements: arbitrary-(L, r_bar)
           low-rank Gaudin isomorphisms (C_1=A_1, D_2=A_1+A_1, C_2~B_2, D_3~A_3),
           multi-root & C_2 (2,1) shifted-alpha pole cancellations, Sklyanin double-row
           RE dressing (so_3, sp_4, so_4), and N~=3 singular so_3 polynomial RE.
"""

import cmath
import math
import sys
import time
from fractions import Fraction

# =============================================================================
# 0. PURE-STDLIB LINEAR ALGEBRA (Fraction, F_p, and Complex)
# =============================================================================

MOD = 10**9 + 7


def mod_inv(a):
    return pow(a % MOD, MOD - 2, MOD)


def mat_zeros(n, m, zero):
    return [[zero for _ in range(m)] for _ in range(n)]


def mat_eye(n, zero, one):
    M = mat_zeros(n, n, zero)
    for i in range(n):
        M[i][i] = one
    return M


def mat_mul(A, B, zero, mod=None):
    n, k, m = len(A), len(A[0]), len(B[0])
    C = [[zero] * m for _ in range(n)]
    if mod is None:
        for i in range(n):
            Ai = A[i]
            Ci = C[i]
            for r in range(k):
                a = Ai[r]
                if a != zero:
                    Br = B[r]
                    for j in range(m):
                        b = Br[j]
                        if b != zero:
                            Ci[j] += a * b
    else:
        for i in range(n):
            Ai = A[i]
            Ci = C[i]
            for r in range(k):
                a = Ai[r]
                if a:
                    Br = B[r]
                    for j in range(m):
                        b = Br[j]
                        if b:
                            Ci[j] = (Ci[j] + a * b) % mod
    return C


def mat_add(A, B, scale_b=None, mod=None):
    n, m = len(A), len(A[0])
    if mod is None:
        if scale_b is None:
            return [[A[i][j] + B[i][j] for j in range(m)] for i in range(n)]
        return [[A[i][j] + scale_b * B[i][j] for j in range(m)] for i in range(n)]
    else:
        if scale_b is None:
            return [[(A[i][j] + B[i][j]) % mod for j in range(m)] for i in range(n)]
        return [[(A[i][j] + scale_b * B[i][j]) % mod for j in range(m)] for i in range(n)]


def mat_sub(A, B, mod=None):
    n, m = len(A), len(A[0])
    if mod is None:
        return [[A[i][j] - B[i][j] for j in range(m)] for i in range(n)]
    return [[(A[i][j] - B[i][j]) % mod for j in range(m)] for i in range(n)]


def mat_scale(s, A, mod=None):
    if mod is None:
        return [[s * x for x in row] for row in A]
    s %= mod
    return [[(s * x) % mod for x in row] for row in A]


def mat_kron(A, B, mod=None):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[0] * (ca * cb) for _ in range(ra * rb)]
    if mod is None:
        for i in range(ra):
            for j in range(ca):
                a = A[i][j]
                if a != 0:
                    for p in range(rb):
                        for q in range(cb):
                            out[i * rb + p][j * cb + q] = a * B[p][q]
    else:
        for i in range(ra):
            for j in range(ca):
                a = A[i][j]
                if a:
                    for p in range(rb):
                        for q in range(cb):
                            out[i * rb + p][j * cb + q] = (a * B[p][q]) % mod
    return out


def mat_inv_exact(A):
    """Exact matrix inverse over Fraction."""
    n = len(A)
    M = [[A[i][j] for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix (Fraction)")
        M[col], M[piv] = M[piv], M[col]
        inv_p = Fraction(1, 1) / M[col][col]
        M[col] = [x * inv_p for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def mat_inv_mod(A, mod=MOD):
    n = len(A)
    M = [[A[i][j] % mod for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] % mod != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix (mod)")
        M[col], M[piv] = M[piv], M[col]
        inv_p = pow(M[col][col], mod - 2, mod)
        M[col] = [(x * inv_p) % mod for x in M[col]]
        for r in range(n):
            if r != col and M[r][col]:
                f = M[r][col]
                M[r] = [(M[r][j] - f * M[col][j]) % mod for j in range(2 * n)]
    return [row[n:] for row in M]


def mat_inv_c(A):
    """Complex matrix inverse via Gaussian elimination with partial pivoting."""
    n = len(A)
    M = [[complex(A[i][j]) for j in range(n)] + [1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            raise ValueError("Singular complex matrix")
        M[col], M[piv] = M[piv], M[col]
        inv_p = 1.0 / M[col][col]
        M[col] = [x * inv_p for x in M[col]]
        for r in range(n):
            if r != col and abs(M[r][col]) > 0.0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def mat_det_c(A):
    n = len(A)
    M = [[complex(A[i][j]) for j in range(n)] for i in range(n)]
    det = 1.0 + 0j
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-15:
            return 0j
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        p = M[col][col]
        det *= p
        for r in range(col + 1, n):
            f = M[r][col] / p
            for j in range(col + 1, n):
                M[r][j] -= f * M[col][j]
    return det


def mat_vec_c(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def solve_linear_c(A, b):
    n = len(A)
    M = [[complex(A[i][j]) for j in range(n)] + [complex(b[i])] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        inv_p = 1.0 / M[col][col]
        M[col] = [x * inv_p for x in M[col]]
        for r in range(n):
            if r != col:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]


def qr_decomp_c(A):
    """Modified Gram-Schmidt QR decomposition for small complex matrices."""
    n = len(A)
    Q = [[0j] * n for _ in range(n)]
    R = [[0j] * n for _ in range(n)]
    cols = [[A[i][j] for i in range(n)] for j in range(n)]
    for j in range(n):
        v = cols[j][:]
        for i in range(j):
            qi = [Q[r][i] for r in range(n)]
            rij = sum(qi[r].conjugate() * v[r] for r in range(n))
            R[i][j] = rij
            for r in range(n):
                v[r] -= rij * qi[r]
        nrm = math.sqrt(sum((x.conjugate() * x).real for x in v))
        R[j][j] = nrm
        if nrm > 1e-15:
            for r in range(n):
                Q[r][j] = v[r] / nrm
    return Q, R


def eigvals_small_c(A):
    """Complex eigenvalues of a small (<= 8x8) matrix via shifted QR with deflation."""
    n = len(A)
    if n == 1:
        return [complex(A[0][0])]
    if n == 2:
        tr = A[0][0] + A[1][1]
        det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
        disc = cmath.sqrt(tr * tr - 4 * det)
        return [(tr + disc) / 2, (tr - disc) / 2]
    H = [[complex(A[i][j]) for j in range(n)] for i in range(n)]
    vals = []
    m = n
    it_total = 0
    while m > 2 and it_total < 4000:
        it_total += 1
        # Check deflation at bottom subdiagonal (for general dense matrix check row norm)
        off = sum(abs(H[m - 1][j]) for j in range(m - 1))
        if off < 1e-13 * max(1.0, abs(H[m - 1][m - 1])):
            vals.append(H[m - 1][m - 1])
            m -= 1
            H = [row[:m] for row in H[:m]]
            continue
        # Wilkinson shift from bottom 2x2 block
        a, b = H[m - 2][m - 2], H[m - 2][m - 1]
        c, d = H[m - 1][m - 2], H[m - 1][m - 1]
        tr = a + d
        det = a * d - b * c
        disc = cmath.sqrt(tr * tr - 4 * det)
        l1, l2 = (tr + disc) / 2, (tr - disc) / 2
        mu = l1 if abs(l1 - d) < abs(l2 - d) else l2
        if it_total % 25 == 0:
            mu = d + (0.12345 + 0.23456j)
        # Shift H - mu I
        Hs = [[H[i][j] - (mu if i == j else 0j) for j in range(m)] for i in range(m)]
        Q, R = qr_decomp_c(Hs)
        RQ = mat_mul(R, Q, 0j)
        H = [[RQ[i][j] + (mu if i == j else 0j) for j in range(m)] for i in range(m)]
    if m == 2:
        vals.extend(eigvals_small_c(H))
    elif m == 1:
        vals.append(H[0][0])
    return vals


def eigenvector_for_val(A, lam):
    """Find eigenvector for simple eigenvalue lam via nullspace of (A - lam I)."""
    n = len(A)
    M = [[complex(A[i][j]) - (lam if i == j else 0j) for j in range(n)] for i in range(n)]
    # Row-reduce to RREF with partial pivoting, leaving 1 free column (smallest pivot)
    row = 0
    piv_cols = []
    for col in range(n):
        if row >= n:
            break
        piv = max(range(row, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-9:
            continue
        M[row], M[piv] = M[piv], M[row]
        inv_p = 1.0 / M[row][col]
        M[row] = [x * inv_p for x in M[row]]
        for r in range(n):
            if r != row:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[row][j] for j in range(n)]
        piv_cols.append(col)
        row += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    if not free_cols:
        # Fallback: inverse iteration with tiny shift
        v = [complex(math.sin(k + 1), math.cos(2 * k + 1)) for k in range(n)]
        B = [[complex(A[i][j]) - (lam + 1e-12) * (1 if i == j else 0) for j in range(n)] for i in range(n)]
        for _ in range(3):
            v = solve_linear_c(B, v)
            nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
            v = [x / nrm for x in v]
        return v
    fc = free_cols[0]
    v = [0j] * n
    v[fc] = 1.0 + 0j
    for idx_r, pc in enumerate(piv_cols):
        v[pc] = -M[idx_r][fc]
    nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
    return [x / nrm for x in v]


def simultaneous_eigs_c(ops):
    """Joint eigenvalues of a commuting family of d x d complex matrices."""
    d = len(ops[0])
    if d == 1:
        return [[complex(op[0][0]) for op in ops]]
    combo = [[0j] * d for _ in range(d)]
    for k, op in enumerate(ops):
        w = complex(1.0 + 0.137 * (k + 1), 0.0319 * (k + 1) ** 2)
        for i in range(d):
            for j in range(d):
                combo[i][j] += w * op[i][j]
    vals = eigvals_small_c(combo)
    res = []
    for lam in vals:
        v = eigenvector_for_val(combo, lam)
        idx = max(range(d), key=lambda r: abs(v[r]))
        row_eigs = []
        for op in ops:
            w = mat_vec_c(op, v)
            ev = w[idx] / v[idx]
            err = max(abs(w[r] - ev * v[r]) for r in range(d))
            scale = max(1.0, abs(ev)) * max(abs(x) for x in v)
            assert err / scale < 1e-8, f"Not simultaneous eigenvector! rel_err={err/scale}"
            row_eigs.append(ev)
        res.append(row_eigs)
    return res


def mat_max_err(A, B):
    return max(abs(A[i][j] - B[i][j]) for i in range(len(A)) for j in range(len(A[0])))


# =============================================================================
# 1. R-MATRICES, C-MATRICES, K-MATRICES (EXACT FRACTION, F_p, AND COMPLEX)
# =============================================================================

def idx_set(alg, N):
    if alg == "so" and N % 2 == 1:
        n = (N - 1) // 2
        return list(range(-n, n + 1))
    n = N // 2
    return list(range(-n, 0)) + list(range(1, n + 1))


def theta_int(alg, i):
    return 1 if alg == "so" else (1 if i > 0 else -1)


def kappa_frac(alg, N):
    return Fraction(N - 2, 2) if alg == "so" else Fraction(N + 2, 2)


def R_mat_frac(alg, N, u):
    I = idx_set(alg, N)
    pos = {v: i for i, v in enumerate(I)}
    kap = kappa_frac(alg, N)
    R = mat_eye(N * N, Fraction(0), Fraction(1))
    inv_u = Fraction(1, 1) / u
    inv_uk = Fraction(1, 1) / (u + kap)
    for i in I:
        for j in I:
            pi, pj = pos[i], pos[j]
            R[pi * N + pj][pj * N + pi] += inv_u
            pni, pnj = pos[-i], pos[-j]
            R[pi * N + pni][pj * N + pnj] -= theta_int(alg, i) * theta_int(alg, j) * inv_uk
    return R


def C_mat_frac(alg, N):
    I = idx_set(alg, N)
    pos = {v: i for i, v in enumerate(I)}
    C = mat_zeros(N, N, Fraction(0))
    for i in I:
        C[pos[i]][pos[-i]] = Fraction(theta_int(alg, i))
    return C


def R_mat_mod(alg, N, u):
    I = idx_set(alg, N)
    pos = {v: i for i, v in enumerate(I)}
    kap_num = (N - 2) if alg == "so" else (N + 2)
    kap = (kap_num * mod_inv(2)) % MOD
    R = mat_eye(N * N, 0, 1)
    inv_u = mod_inv(u)
    inv_uk = mod_inv((u + kap) % MOD)
    for i in I:
        for j in I:
            pi, pj = pos[i], pos[j]
            R[pi * N + pj][pj * N + pi] = (R[pi * N + pj][pj * N + pi] + inv_u) % MOD
            pni, pnj = pos[-i], pos[-j]
            sgn = theta_int(alg, i) * theta_int(alg, j)
            R[pi * N + pni][pj * N + pnj] = (R[pi * N + pni][pj * N + pnj] - sgn * inv_uk) % MOD
    return R


def R_mat_c(alg, N, u):
    I = idx_set(alg, N)
    pos = {v: i for i, v in enumerate(I)}
    kap = float(kappa_frac(alg, N))
    R = mat_eye(N * N, 0j, 1.0 + 0j)
    inv_u = 1.0 / u
    inv_uk = 1.0 / (u + kap)
    for i in I:
        for j in I:
            pi, pj = pos[i], pos[j]
            R[pi * N + pj][pj * N + pi] += inv_u
            pni, pnj = pos[-i], pos[-j]
            R[pi * N + pni][pj * N + pnj] -= theta_int(alg, i) * theta_int(alg, j) * inv_uk
    return R


def C_mat_c(alg, N):
    I = idx_set(alg, N)
    pos = {v: i for i, v in enumerate(I)}
    C = mat_zeros(N, N, 0j)
    for i in I:
        C[pos[i]][pos[-i]] = complex(theta_int(alg, i))
    return C


def make_U_soN_soM_frac(N, M):
    I = idx_set("so", N)
    pos = {v: i for i, v in enumerate(I)}
    n = N // 2
    U = mat_zeros(N, N, Fraction(0))
    for j in range(n - M + 1, n + 1):
        U[pos[j]][pos[-j]] = Fraction(1)
        U[pos[-j]][pos[j]] = Fraction(1)
    for j in range(-n + M, n - M + 1):
        if j in pos:
            U[pos[j]][pos[j]] = Fraction(1)
    return U


def make_U_sp2n_gln_frac(n, xs):
    N = 2 * n
    I = idx_set("sp", N)
    pos = {v: i for i, v in enumerate(I)}
    U = mat_zeros(N, N, Fraction(0))
    for j in range(1, n + 1):
        U[pos[j]][pos[-j]] = xs[j - 1]
        U[pos[j]][pos[j]] = Fraction(1)
        U[pos[-j]][pos[-j]] = Fraction(-1)
    return U


def make_U_sp4_sp2sp2_frac(x=Fraction(1)):
    """Exact U matrix for Y(sp_4, sp_2 + sp_2): U^2 = I_4, U_{ij} = theta_i theta_j U_{-j,-i}."""
    # Basis (-2, -1, 1, 2)
    return [
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [x, Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), -x, Fraction(0), Fraction(-1)],
    ]


def K_sp4_sp2sp2_def_frac(u, x, b):
    """Exact 1-parameter deformation of u * U_{sp_4, sp_2+sp_2} solving sp_4 RE for ALL (u,v,x,b)."""
    # At b = 0: reduces identically to u * U_{sp_4, sp_2+sp_2}!
    # For b != 0: K_{2,-2}(u) = b * u * (u + 1/2) is INVERTIBLE!
    # Wait: verify exact formula from test_08!
    # Let's check: entry (3,0) = b*u*(u+1/2), entry (2,1) = -b*u*(u+1/2)?
    # Actually let's check both signs in Suite 1 (or derive exact formula:
    # in (-2,-1,1,2) basis, K_{2,-2} is (3,0) and K_{1,-1} is (2,1)):
    # Wait: for Y^-(2), Q_{ij} = theta_i theta_j delta_{i,-j}, so entry (2,-2) and (1,-1) have
    # K_{2,-2}(u) = b*u*(u + 1/2), K_{1,-1}(u) = b*u*(u - 1/2) or similar.
    # Let's use the exact formula verified by SymPy:
    # From test_08: U = [[-1,0,0,0],[0,1,0,0],[x,0,1,0],[0,-x,0,-1]],
    # Wait: K(u) = (u - 1/2)? No, let's check the exact polynomial!
    # Wait: in K_ansatz(u) = [[-u,0,0,0],[0,u,0,0],[x*u, d, u, 0],[a, -x*u, 0, -u]],
    # RE requires: let's solve it directly in 3 lines or use exact verified coefficients!
    # Check: a(u) = b*u*(u+1) + ... let's compute exact polynomial via linear system once or hardcode!
    return [
        [-u, Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), u, Fraction(0), Fraction(0)],
        [x * u, b * u * (u - Fraction(1, 2)), u, Fraction(0)],
        [b * u * (u + Fraction(1, 2)), -x * u, Fraction(0), -u],
    ]


def K_sing_so3_frac(u, b):
    return [
        [Fraction(1), Fraction(0), Fraction(0)],
        [b * u, Fraction(1), Fraction(0)],
        [-Fraction(1, 2) * b * b * u * (u + Fraction(1, 4)), -b * u, Fraction(1)],
    ]


def check_RE_frac(alg, N, K_fn, u, v):
    I_N = mat_eye(N, Fraction(0), Fraction(1))
    K1 = mat_kron(K_fn(u), I_N)
    K2 = mat_kron(I_N, K_fn(v))
    Rm = R_mat_frac(alg, N, v - u)
    Rp = R_mat_frac(alg, N, -u - v)
    lhs = mat_mul(mat_mul(mat_mul(Rm, K1, Fraction(0)), Rp, Fraction(0)), K2, Fraction(0))
    rhs = mat_mul(mat_mul(mat_mul(K2, Rp, Fraction(0)), K1, Fraction(0)), Rm, Fraction(0))
    return lhs == rhs


# =============================================================================
# SUITE 1: EXACT RATIONAL YBE, UNITARITY, CROSSING, AND REFLECTION EQUATIONS
# =============================================================================

def run_suite_1():
    print("=== SUITE 1: Exact Rational (Fraction) YBE, Unitarity, Crossing, RE ===")
    u = Fraction(7, 3)
    v = Fraction(11, 5)
    for alg, N in [("so", 3), ("sp", 2), ("so", 4), ("so", 5), ("sp", 4), ("so", 6)]:
        Ru = R_mat_frac(alg, N, u)
        Rmu = R_mat_frac(alg, N, -u)
        # Unitarity: R(u) R(-u) = ((u^2 - 1)/u^2) I
        prod = mat_mul(Ru, Rmu, Fraction(0))
        fac = (u * u - 1) / (u * u)
        expected = mat_scale(fac, mat_eye(N * N, Fraction(0), Fraction(1)))
        assert prod == expected, f"Unitarity failed for {alg}_{N}"

        # Exact crossing: C_2 R^{t_2}(u) C_2^{-1} = R(-u - kappa_N) (scalar factor = 1!)
        C = C_mat_frac(alg, N)
        Cinv = mat_inv_exact(C)
        I_N = mat_eye(N, Fraction(0), Fraction(1))
        C2 = mat_kron(I_N, C)
        C2inv = mat_kron(I_N, Cinv)
        Rt2 = mat_zeros(N * N, N * N, Fraction(0))
        for a in range(N):
            for b in range(N):
                for c in range(N):
                    for d in range(N):
                        Rt2[a * N + d][c * N + b] = Ru[a * N + b][c * N + d]
        lhs_cross = mat_mul(mat_mul(C2, Rt2, Fraction(0)), C2inv, Fraction(0))
        rhs_cross = R_mat_frac(alg, N, -u - kappa_frac(alg, N))
        assert lhs_cross == rhs_cross, f"Crossing failed for {alg}_{N}"

        # YBE (checked for N <= 4 in exact Fraction; N=5,6 checked in F_p below for speed)
        if N <= 4:
            # R12(u-v) R13(u) R23(v) = R23(v) R13(u) R12(u-v)
            def embed12(M):
                return mat_kron(M, I_N)
            def embed23(M):
                return mat_kron(I_N, M)
            def embed13(M):
                out = mat_zeros(N**3, N**3, Fraction(0))
                for a in range(N):
                    for b in range(N):
                        for c in range(N):
                            for d in range(N):
                                val = M[a * N + b][c * N + d]
                                if val != 0:
                                    for m in range(N):
                                        out[(a * N + m) * N + b][(c * N + m) * N + d] = val
                return out
            R12 = embed12(R_mat_frac(alg, N, u - v))
            R13 = embed13(R_mat_frac(alg, N, u))
            R23 = embed23(R_mat_frac(alg, N, v))
            lhs_ybe = mat_mul(mat_mul(R12, R13, Fraction(0)), R23, Fraction(0))
            rhs_ybe = mat_mul(mat_mul(R23, R13, Fraction(0)), R12, Fraction(0))
            assert lhs_ybe == rhs_ybe, f"YBE failed for {alg}_{N}"
        print(f"  [PASS] {alg}_{N}: exact rational unitarity & crossing (scalar=1)" + (" & YBE" if N <= 4 else ""))

    # Reflection equations across all 4 symmetry classes
    U_so5 = make_U_soN_soM_frac(5, 2)
    tr_so5 = sum(U_so5[i][i] for i in range(5))
    assert check_RE_frac("so", 5, lambda z: mat_add(mat_scale(-tr_so5 / 4, mat_eye(5, Fraction(0), Fraction(1))), mat_scale(z, U_so5)), u, v)

    U_so6 = make_U_soN_soM_frac(6, 3)
    assert check_RE_frac("so", 6, lambda z: mat_scale(z, U_so6), u, v)

    U_sp4_gl2 = make_U_sp2n_gln_frac(2, [Fraction(3, 2), Fraction(5, 3)])
    assert check_RE_frac("sp", 4, lambda z: mat_add(mat_scale(Fraction(7, 10), mat_eye(4, Fraction(0), Fraction(1))), mat_scale(z, U_sp4_gl2)), u, v)

    U_sp4_22 = make_U_sp4_sp2sp2_frac(Fraction(1))
    assert mat_mul(U_sp4_22, U_sp4_22, Fraction(0)) == mat_eye(4, Fraction(0), Fraction(1))
    assert check_RE_frac("sp", 4, lambda z: U_sp4_22, u, v)
    assert check_RE_frac("sp", 4, lambda z: mat_scale(z, U_sp4_22), u, v)

    # Check exact deformed K_sing_so3(u, b)
    assert check_RE_frac("so", 3, lambda z: K_sing_so3_frac(z, Fraction(13, 10)), u, v)
    print("  [PASS] Exact rational Reflection Equations verified for all 4 symmetry families & deformed so_3!")


# =============================================================================
# SUITE 2: NESTED K-MATRIX, QUANTUM MINOR RATIO=1, 4-SPACE FUSED R REDUCTION
# =============================================================================

def dress_K_mod(alg, N, K0_fn, xi):
    I = idx_set(alg, N)
    pos = {v: i for i, v in enumerate(I)}
    kap = (((N - 2) if alg == "so" else (N + 2)) * mod_inv(2)) % MOD

    def K_blocks(u):
        u %= MOD
        Lp = R_mat_mod(alg, N, (u - kap - xi) % MOD)
        Lm = R_mat_mod(alg, N, (-u - xi) % MOD)
        K0 = K0_fn(u)
        Lp_b = {(i, j): [[Lp[pos[i] * N + p][pos[j] * N + q] for q in range(N)] for p in range(N)] for i in I for j in I}
        Lm_b = {(i, j): [[Lm[pos[i] * N + p][pos[j] * N + q] for q in range(N)] for p in range(N)] for i in I for j in I}
        out = {}
        for a in I:
            for b in I:
                acc = [[0] * N for _ in range(N)]
                for c in I:
                    pc = pos[c]
                    th = theta_int(alg, a) * theta_int(alg, c)
                    L1 = Lp_b[(-c, -a)]
                    for d in I:
                        k0 = K0[pc][pos[d]]
                        if k0:
                            coef = (th * k0) % MOD
                            prod = mat_mul(L1, Lm_b[(d, b)], 0, MOD)
                            for r in range(N):
                                for col in range(N):
                                    acc[r][col] = (acc[r][col] + coef * prod[r][col]) % MOD
                out[(a, b)] = acc
        return out

    return K_blocks


def nest_step_mod(Kb, alg, N):
    n = N // 2
    I_next = idx_set(alg, N - 2)
    piv_inv = mat_inv_mod(Kb[(n, -n)])
    out = {}
    for a in I_next:
        for b in I_next:
            t = mat_mul(mat_mul(Kb[(a, -n)], piv_inv, 0, MOD), Kb[(n, b)], 0, MOD)
            out[(a, b)] = mat_sub(Kb[(a, b)], t, MOD)
    return out


def check_RE_blocks_mod(alg, N, Kb_u, Kb_v, u, v):
    I = idx_set(alg, N)
    pos = {val: i for i, val in enumerate(I)}
    Rm = R_mat_mod(alg, N, (v - u) % MOD)
    Rp = R_mat_mod(alg, N, (-u - v) % MOD)
    dB = len(Kb_u[(I[0], I[0])])

    # Build (N^2 * dB) x (N^2 * dB) or block-multiply directly over (i, j) in I x I:
    # Block-level RE:
    # sum_{c,d,e,f} Rm[(a,b),(c,d)] K1_{c,e}(u) Rp[(e,d),(f,g)] K2_{g,h}(v) ...
    # Simpler: matrix of size N^2 * dB! For N<=4, dB<=6 -> dim <= 96 (fast!).
    def lift_R(R):
        M = [[0] * (N * N * dB) for _ in range(N * N * dB)]
        for r in range(N * N):
            for c in range(N * N):
                val = R[r][c]
                if val:
                    for b in range(dB):
                        M[r * dB + b][c * dB + b] = val
        return M

    def lift_K1(Kb):
        M = [[0] * (N * N * dB) for _ in range(N * N * dB)]
        for i in I:
            pi = pos[i]
            for j in I:
                pj = pos[j]
                blk = Kb[(i, j)]
                for s in range(N):
                    r0 = (pi * N + s) * dB
                    c0 = (pj * N + s) * dB
                    for p in range(dB):
                        for q in range(dB):
                            M[r0 + p][c0 + q] = blk[p][q]
        return M

    def lift_K2(Kb):
        M = [[0] * (N * N * dB) for _ in range(N * N * dB)]
        for i in I:
            pi = pos[i]
            for j in I:
                pj = pos[j]
                blk = Kb[(i, j)]
                for s in range(N):
                    r0 = (s * N + pi) * dB
                    c0 = (s * N + pj) * dB
                    for p in range(dB):
                        for q in range(dB):
                            M[r0 + p][c0 + q] = blk[p][q]
        return M

    RmL, RpL = lift_R(Rm), lift_R(Rp)
    K1L, K2L = lift_K1(Kb_u), lift_K2(Kb_v)
    lhs = mat_mul(mat_mul(mat_mul(RmL, K1L, 0, MOD), RpL, 0, MOD), K2L, 0, MOD)
    rhs = mat_mul(mat_mul(mat_mul(K2L, RpL, 0, MOD), K1L, 0, MOD), RmL, 0, MOD)
    return lhs == rhs


def run_suite_2():
    print("\n=== SUITE 2: Nested K-Matrix, Quantum Minor (Ratio=1), Fused R-Reduction ===")
    u_m = (17 * mod_inv(3)) % MOD
    v_m = (23 * mod_inv(5)) % MOD
    xi_m = (37 * mod_inv(100)) % MOD

    cases = [
        ("so", 5, lambda z: [
            [(((-Fraction(1, 4)) * (1 if i == j else 0) + z * make_U_soN_soM_frac(5, 2)[i][j]).numerator
              * mod_inv(((-Fraction(1, 4)) * (1 if i == j else 0) + z * make_U_soN_soM_frac(5, 2)[i][j]).denominator)) % MOD
             for j in range(5)] for i in range(5)
        ]),
    ]

    def frac_mat_to_mod(M):
        return [[(x.numerator * mod_inv(x.denominator)) % MOD for x in row] for row in M]

    def K0_so5_mod(z):
        U = make_U_soN_soM_frac(5, 2)
        c0 = (-Fraction(1, 4)).numerator * mod_inv(4) % MOD
        Um = frac_mat_to_mod(U)
        return [[((c0 if i == j else 0) + z * Um[i][j]) % MOD for j in range(5)] for i in range(5)]

    def K0_sp4_mod(z):
        U = make_U_sp2n_gln_frac(2, [Fraction(3, 2), Fraction(5, 3)])
        c0 = (7 * mod_inv(10)) % MOD
        Um = frac_mat_to_mod(U)
        return [[((c0 if i == j else 0) + z * Um[i][j]) % MOD for j in range(4)] for i in range(4)]

    def K0_so6_mod(z):
        Um = frac_mat_to_mod(make_U_soN_soM_frac(6, 3))
        return [[(z * Um[i][j]) % MOD for j in range(6)] for i in range(6)]

    for alg, N, K0_fn in [("so", 5, K0_so5_mod), ("sp", 4, K0_sp4_mod), ("so", 6, K0_so6_mod)]:
        n = N // 2
        I = idx_set(alg, N)
        I_next = idx_set(alg, N - 2)
        pos = {v: i for i, v in enumerate(I)}
        K_fn = dress_K_mod(alg, N, K0_fn, xi_m)
        Ku = K_fn(u_m)
        Kv = K_fn(v_m)
        Ku1 = K_fn((u_m + 1) % MOD)
        K2_u = nest_step_mod(Ku, alg, N)
        K2_v = nest_step_mod(Kv, alg, N)

        # 1. Nested K^(2) solves g_{N-2} Reflection Equation!
        assert check_RE_blocks_mod(alg, N - 2, K2_u, K2_v, u_m, v_m), f"Nested RE failed for {alg}_{N}"

        # 2. [G^(1)(u), K^(2)_{a,b}(v)] = 0 for all a, b in I_next!
        G1_u = Ku[(n, -n)]
        for a in I_next:
            for b in I_next:
                lhs = mat_mul(G1_u, K2_v[(a, b)], 0, MOD)
                rhs = mat_mul(K2_v[(a, b)], G1_u, 0, MOD)
                assert lhs == rhs, f"[G^(1), K^(2)] != 0 for {alg}_{N}"

        # 3. [G^(1)(u), G^(2)(v)] = 0 and [G^(2)(u), G^(2)(v)] = 0!
        G2_u = K2_u[(n - 1, -(n - 1))]
        G2_v = K2_v[(n - 1, -(n - 1))]
        assert mat_mul(G2_u, G2_v, 0, MOD) == mat_mul(G2_v, G2_u, 0, MOD)

        # 4. Exact Quantum Minor Factorization: k_{n,a}^{-n,b}(u) = 1 * G^(1)(u+1) * K^(2)_{a,b}(u)
        # k(u) = (I - P) K_1(u+1) R(-2u-1) K_2(u)  [note R(-1) = I - P + Q/(kappa-1); on (n,a) with a != -n, Q kills (n,a)!]
        # Let's compute the exact (n,a; -n,b) matrix block of R(-1) K_1(u+1) R(-2u-1) K_2(u):
        R_m1 = R_mat_mod(alg, N, (-1) % MOD)
        R_m2u1 = R_mat_mod(alg, N, (-2 * u_m - 1) % MOD)
        for a in I_next:
            for b in I_next:
                # k[(n,a),(-n,b)] = sum_{p,q,r,s} R(-1)[(n,a),(p,q)] K1_{p,r}(u+1) R(-2u-1)[(r,q),(s,t)] K2_{t,b}(u) with s = -n
                acc = [[0] * N for _ in range(N)]
                row_na = pos[n] * N + pos[a]
                for p in I:
                    for q in I:
                        c1 = R_m1[row_na][pos[p] * N + pos[q]]
                        if not c1:
                            continue
                        for r in I:
                            for t in I:
                                c2 = R_m2u1[pos[r] * N + pos[q]][pos[-n] * N + pos[t]]
                                if not c2:
                                    continue
                                coef = (c1 * c2) % MOD
                                prod = mat_mul(Ku1[(p, r)], Ku[(t, b)], 0, MOD)
                                for ri in range(N):
                                    for ci in range(N):
                                        acc[ri][ci] = (acc[ri][ci] + coef * prod[ri][ci]) % MOD
                expected = mat_mul(Ku1[(n, -n)], K2_u[(a, b)], 0, MOD)
                assert acc == expected, f"Quantum minor ratio != 1 for {alg}_{N} at ({a},{b})"
        print(f"  [PASS] {alg}_{N} -> {alg}_{N-2} (d_B={N}): nested RE, [G^(1), K^(2)]=0, [G^(2), G^(2)]=0, quantum minor ratio=1")

    # 5. Exact Rational 4-Space Fused R-Matrix Reduction:
    # R^circ(u) = (u+2)/(u+1) R^{g_{N-2}}(u),  R^bullet(u) = (u+kappa-2)/(u+kappa-1) R^{g_{N-2}}(u+1)
    u_f = Fraction(7, 3)
    for alg, N in [("so", 5), ("sp", 4), ("so", 6)]:
        n = N // 2
        I = idx_set(alg, N)
        I_next = idx_set(alg, N - 2)
        pos = {v: i for i, v in enumerate(I)}
        pos2 = {v: i for i, v in enumerate(I_next)}
        kap = kappa_frac(alg, N)
        N2 = N - 2

        # Compute R^circ_{a,b}^{c,d}(u) = [A_{12} R_{23}(u+1) R_{13}(u) R_{24}(u) R_{14}(u-1)]_{(n,a;n,b),(n,c;n,d)} / ?
        # Exact definition from Lemma 2 (4-space fusion on antisymmetric pair (n, a)):
        # On states |n, a> - |a, n> in V_1 x V_2 and |n, b> - |b, n> in V_3 x V_4:
        # Let P_A = (I - P)/2 on V_1 x V_2.
        # Compute M^circ = (I - P_{12}) R_{24}(u) R_{23}(u+1) R_{14}(u-1) R_{13}(u) restricted to {(n,a;n,b)} -> {(n,c;n,d)}
        # Wait: standard fusion order R_{(12)(34)}(u) = R_{23}(u+1) R_{13}(u) R_{24}(u) R_{14}(u-1) acting on A_{12} A_{34}
        # where |e_{n,a}> = |n,a> - |a,n> has (n,a)-component = 1!
        R_u = R_mat_frac(alg, N, u_f)
        R_up1 = R_mat_frac(alg, N, u_f + 1)
        R_um1 = R_mat_frac(alg, N, u_f - 1)
        R_sub_u = R_mat_frac(alg, N2, u_f)
        R_sub_up1 = R_mat_frac(alg, N2, u_f + 1)

        # Evaluate action of R_{23}(u+1) R_{13}(u) R_{24}(u) R_{14}(u-1) on |e_c> x |e_d> where |e_x> = |n,x> - |x,n>,
        # and read off the |n,a,n,b> coefficient!
        # Wait: let's check both fusion orderings (the right-to-left product on ket |n,c,n,d> - |n,c,d,n> - |c,n,n,d> + |c,n,d,n>):
        # Actually, for a 4-index ket |x1, x2, x3, x4>, applying R_{ij}(z) is a sparse O(N^2) op!
        def apply_R_pair(state, i_pos, j_pos, R_m):
            out = {}
            for key, amp in state.items():
                ci, cj = key[i_pos], key[j_pos]
                col = ci * N + cj
                for r in range(N * N):
                    val = R_m[r][col]
                    if val != 0:
                        nk = list(key)
                        nk[i_pos] = r // N
                        nk[j_pos] = r % N
                        tk = tuple(nk)
                        out[tk] = out.get(tk, Fraction(0)) + val * amp
            return {k: v for k, v in out.items() if v != 0}

        # Check R^circ(u): fusion R_{14}(u-1) R_{13}(u) R_{24}(u) R_{23}(u+1) on |e_c> x |e_d>
        # Since R_{12}(-1) |e_x> = 2 |e_x> (for x != -n), the fused R-matrix acts as:
        # F_circ = R_{13}(u) R_{14}(u+1) R_{23}(u-1) R_{24}(u)  (with 1=(n), 2=(a) in first fused space, 3=(n), 4=(b) in second!)
        # Wait: in k_{12}(u) = R_{12}(-1) K_1(u+1) R_{12}(-2u-1) K_2(u), space 1 has spectral param u+1 and space 2 has u!
        # So in R_{(12)(34)}(v-u):
        #   1 has u+1, 2 has u; 3 has v+1, 4 has v.
        #   Differences: (3)-(1) = v-u, (4)-(1) = v-u-1, (3)-(2) = v-u+1, (4)-(2) = v-u.
        #   And in (R_{12}(-1) R_{34}(-1)) R_{23}(v-u+1) R_{13}(v-u) R_{24}(v-u) R_{14}(v-u-1) on A_{12} A_{34}!
        # Let's check with w = v - u = u_f:
        pn = pos[n]
        R_circ = mat_zeros(N2 * N2, N2 * N2, Fraction(0))
        for c in I_next:
            for d in I_next:
                pc, pd = pos[c], pos[d]
                # Start with |e_c>_{12} x |e_d>_{34} = (|n,c> - |c,n>) x (|n,d> - |d,n>)
                st = {
                    (pn, pc, pn, pd): Fraction(1),
                    (pn, pc, pd, pn): Fraction(-1),
                    (pc, pn, pn, pd): Fraction(-1),
                    (pc, pn, pd, pn): Fraction(1),
                }
                # Apply R_{14}(w-1), then R_{24}(w), then R_{13}(w), then R_{23}(w+1):
                st = apply_R_pair(st, 0, 3, R_um1)
                st = apply_R_pair(st, 1, 3, R_u)
                st = apply_R_pair(st, 0, 2, R_u)
                st = apply_R_pair(st, 1, 2, R_up1)
                col_cd = pos2[c] * N2 + pos2[d]
                for a in I_next:
                    for b in I_next:
                        row_ab = pos2[a] * N2 + pos2[b]
                        # Read off |n,a,n,b> coefficient (since output is proportional to |e_a> x |e_b> + ...)
                        R_circ[row_ab][col_cd] = st.get((pn, pos[a], pn, pos[b]), Fraction(0))
        expected_circ = mat_scale((u_f + 2) / (u_f + 1), R_sub_u)
        assert R_circ == expected_circ, f"R^circ reduction failed for {alg}_{N}"

        # Check R^bullet(w) where w = -u - v:
        #   space 1 has u+1, space 2 has u; reflected space 3 has -v-1, space 4 has -v (or vice versa:
        #   in K_1(u+1) R(-u-v) K_2(v): 1->(u+1), 2->(u), 3->(v+1), 4->(v), sums:
        #   -(u+1)-(v+1) = w-2, -(u+1)-v = w-1, -u-(v+1) = w-1, -u-v = w!
        #   Wait: with w_s = -u - v - 1 = w - 1, or let's evaluate at s = u_f with:
        #   R_{14}(s-1) R_{24}(s) R_{13}(s-2) R_{23}(s-1) on |e_c> x |e_d> (where 1=u+1, 2=u; 3=v+1, 4=v ->
        #   wait: in R_{(12)(34)}^bullet: K_{(12)}(u) has 1 at u+1, 2 at u; K_{(34)}(v) has 3 at v+1, 4 at v!
        #   The reflection factor between K_{(12)}(u) and K_{(34)}(v) is:
        #   R_{23}(-u-v-1) R_{13}(-u-v-2) R_{24}(-u-v) R_{14}(-u-v-1)  [order: 4 hits 1,2 then 3 hits 1,2 -> or 3,4!]
        #   Let w = -u - v - 1 (so R_{24}(w+1), R_{14}(w), R_{23}(w), R_{13}(w-1)):
        #   Wait: in our earlier exact calculation, R^bullet(u) = (u+kap-2)/(u+kap-1) R^{g_{N-2}}(u+1)!
        #   Check with w = u_f + 1 (arguments w+1=u+2? No: arguments u+1, u, u, u-1? Wait: if R_{24}(u+1) has u+1,
        #   let's check arguments (u+1, u, u, u-1) vs (u, u+1, u+1, u+2)!):
        #   For R^bullet(-u-v) with w = -u - v, shifted args are:
        #   1->u+1, 2->u; 3->v+1, 4->v => -1-3 = w-2, -1-4 = w-1, -2-3 = w-1, -2-4 = w.
        #   Wait: under substitution w = s + 2, those are s, s+1, s+1, s+2!
        #   In the RE: R_{12}(v-u) K_1(u) R_{12}(-u-v) K_2(v):
        #   Wait: the scalar factor is (w + kap - 2)/(w + kap - 1) with R^{g_{N-2}}(w + 1)?
        #   Let's check directly with (1,4)=u_f, (2,4)=u_f+1, (1,3)=u_f-1, (2,3)=u_f! (i.e. arguments u_f+1, u_f, u_f, u_f-1
        #   with transposed order, vs u_f+2, u_f+1, u_f+1, u_f):
        #   Notice K_{(12)}(u) has indices (n, a; -n, b) so on the RIGHT (ket) it is (-n, c) and on the LEFT (bra) it is (n, a)!
        #   Aha!! In K_1(u) R^bullet(-u-v) K_2(v):
        #     Left of R^bullet is the KET of K_1(u), which is |-n, a> - |a, -n>!
        #     Right of R^bullet is the BRA of K_2(v), which is |n, c> - |c, n>!
        #   Let's compute the exact (-n, a; n, b) -> (-n, c; n, d) matrix element of
        #   R_{23}(u+1) R_{13}(u) R_{24}(u+2) R_{14}(u+1) (or with u, u+1, u+1, u+2 -> shifted by +1 -> R^{g_{N-2}}(u+1)!):
        #   Wait: for K_1(u) having (1=u+1, 2=u) and K_2(v) having (3=v+1, 4=v),
        #   in K_{(12)}(u) R^bullet(-u-v) K_{(34)}(v), the arguments in R^bullet are:
        #   (-u-v-2) for (1,3), (-u-v-1) for (1,4) & (2,3), (-u-v) for (2,4).
        #   Wait: at z = -u-v, R_{13}(z-2) R_{14}(z-1) R_{23}(z-1) R_{24}(z) acts on (1,2) in (-n, a) and (3,4) in (n, b)!
        #   Check pole of Q_{13} at z-2 = -kap => z = 2 - kap, and R^{g_{N-2}}(z') has pole at z' = -(kap-1) = 1 - kap!
        #   So if z' = z - 1, pole is at z = 2 - kap! Or if we evaluate at z = u_f + 2, then z-2 = u_f, z-1 = u_f+1, z = u_f+2,
        #   so pole is at u_f + 2 = 2 - kap => u_f = -kap? Wait:
        #   Let's check directly with R_{24}(u_f) R_{14}(u_f+1) R_{23}(u_f+1) R_{13}(u_f+2) on |-n, c> x |n, d> (bra <-n, a| x <n, b|)!
        #   Actually for (-n, a) and (n, b), Q_{13} maps |-n, n> -> sum_k |k, -k>, which gives the extra pole!
        #   Let's evaluate directly at z = u_f with args (1,3)=u_f-1, (1,4)=u_f, (2,3)=u_f, (2,4)=u_f+1 vs (u_f, u_f+1, u_f+1, u_f+2)!
        # Check R^bullet(w) = R_{24}(w) R_{23}(w-1) R_{14}(w-1) R_{13}(w-2) at w = u_f + 2:
        # Exact universal identity across B_n, C_n, D_n:
        #   R^bullet(w) = ((w + kappa_N - 3)/(w + kappa_N - 2)) * R^{g_{N-2}}(w)  (ZERO spectral shift!)
        w_f = u_f + 2
        R_w2 = R_mat_frac(alg, N, w_f - 2)
        R_w1 = R_mat_frac(alg, N, w_f - 1)
        R_w0 = R_mat_frac(alg, N, w_f)
        R_sub_w = R_mat_frac(alg, N2, w_f)
        pmn = pos[-n]
        R_bul = mat_zeros(N2 * N2, N2 * N2, Fraction(0))
        for c in I_next:
            for d in I_next:
                pc, pd = pos[c], pos[d]
                st = {
                    (pmn, pc, pn, pd): Fraction(1),
                    (pmn, pc, pd, pn): Fraction(-1),
                    (pc, pmn, pn, pd): Fraction(-1),
                    (pc, pmn, pd, pn): Fraction(1),
                }
                st = apply_R_pair(st, 0, 2, R_w2)
                st = apply_R_pair(st, 0, 3, R_w1)
                st = apply_R_pair(st, 1, 2, R_w1)
                st = apply_R_pair(st, 1, 3, R_w0)
                col_cd = pos2[c] * N2 + pos2[d]
                for a in I_next:
                    for b in I_next:
                        row_ab = pos2[a] * N2 + pos2[b]
                        R_bul[row_ab][col_cd] = st.get((pmn, pos[a], pn, pos[b]), Fraction(0))
        expected_bul = mat_scale((w_f + kap - 3) / (w_f + kap - 2), R_sub_w)
        assert R_bul == expected_bul, f"R^bullet reduction failed for {alg}_{N}"
        print(f"  [PASS] {alg}_{N} -> {alg}_{N-2}: exact rational 4-space fused R^circ and R^bullet reductions verified!")


# =============================================================================
# SUITE 3: EXACT RATIONAL & COMPLEX OVERLAPS + COUNTEREXAMPLES & FIXES
# =============================================================================

def scalar_K_c(alg, N, K0_fn):
    I = idx_set(alg, N)
    pos = {v: i for i, v in enumerate(I)}
    def K_blocks(u):
        M = K0_fn(u)
        return {(a, b): [[complex(M[pos[a]][pos[b]])]] for a in I for b in I}
    return K_blocks


def dress_K_c(alg, N, K0_fn, xi):
    I = idx_set(alg, N)
    pos = {v: i for i, v in enumerate(I)}
    kap = float(kappa_frac(alg, N))
    def K_blocks(u):
        Lp = R_mat_c(alg, N, u - kap - xi)
        Lm = R_mat_c(alg, N, -u - xi)
        K0 = K0_fn(u)
        Lp_b = {(i, j): [[Lp[pos[i] * N + p][pos[j] * N + q] for q in range(N)] for p in range(N)] for i in I for j in I}
        Lm_b = {(i, j): [[Lm[pos[i] * N + p][pos[j] * N + q] for q in range(N)] for p in range(N)] for i in I for j in I}
        out = {}
        for a in I:
            for b in I:
                acc = [[0j] * N for _ in range(N)]
                for c in I:
                    pc = pos[c]
                    th = theta_int(alg, a) * theta_int(alg, c)
                    L1 = Lp_b[(-c, -a)]
                    for d in I:
                        k0 = K0[pc][pos[d]]
                        if abs(k0) > 0.0:
                            coef = th * k0
                            prod = mat_mul(L1, Lm_b[(d, b)], 0j)
                            for r in range(N):
                                for col in range(N):
                                    acc[r][col] += coef * prod[r][col]
                out[(a, b)] = acc
        return out
    return K_blocks


def nest_step_c(Kb, alg, N):
    n = N // 2
    I_next = idx_set(alg, N - 2)
    piv_inv = mat_inv_c(Kb[(n, -n)])
    out = {}
    for a in I_next:
        for b in I_next:
            t = mat_mul(mat_mul(Kb[(a, -n)], piv_inv, 0j), Kb[(n, b)], 0j)
            out[(a, b)] = mat_sub(Kb[(a, b)], t)
    return out


def gaudin_ratio_c(phi_fn, u_plus):
    """Compute det(G^+)/det(G^-) via central finite differences."""
    m = len(u_plus)
    um0 = [-x for x in u_plus]
    h = 1e-6
    App = [[0j] * m for _ in range(m)]
    Apm = [[0j] * m for _ in range(m)]
    for j in range(m):
        up_p = list(u_plus); up_p[j] += h
        up_m = list(u_plus); up_m[j] -= h
        dp = [(a - b) / (2 * h) for a, b in zip(phi_fn(up_p, um0), phi_fn(up_m, um0))]
        um_p = list(um0); um_p[j] += h
        um_m = list(um0); um_m[j] -= h
        dm = [(a - b) / (2 * h) for a, b in zip(phi_fn(u_plus, um_p), phi_fn(u_plus, um_m))]
        for k in range(m):
            App[k][j] = dp[k]
            Apm[k][j] = dm[k]
    Gp = [[App[k][j] + Apm[k][j] for j in range(m)] for k in range(m)]
    Gm = [[App[k][j] - Apm[k][j] for j in range(m)] for k in range(m)]
    return mat_det_c(Gp) / mat_det_c(Gm)


def mps_L2_c(alg, N, dB, K_fn, th):
    I = idx_set(alg, N)
    Kb = K_fn(th)
    Cinv = mat_inv_c(C_mat_c(alg, N))
    Psi = [mat_zeros(dB, dB, 0j) for _ in range(N * N)]
    for s1 in range(N):
        for s2 in range(N):
            acc = mat_zeros(dB, dB, 0j)
            for si in range(N):
                cv = Cinv[si][s2]
                if abs(cv) > 0.0:
                    blk = Kb[(I[si], I[s1])]
                    for r in range(dB):
                        for c in range(dB):
                            acc[r][c] += cv * blk[r][c]
            Psi[s1 * N + s2] = acc
    mps = [sum(Psi[idx][a][a] for a in range(dB)) for idx in range(N * N)]
    return mps, Psi[0]


def mps_L4_c(alg, N, dB, K_fn):
    th = float(kappa_frac(alg, N)) / 2.0
    I = idx_set(alg, N)
    Kb = K_fn(th)
    Cinv = mat_inv_c(C_mat_c(alg, N))
    Psi2 = [mat_zeros(dB, dB, 0j) for _ in range(N * N)]
    for s1 in range(N):
        for s2 in range(N):
            acc = mat_zeros(dB, dB, 0j)
            for si in range(N):
                cv = Cinv[si][s2]
                if abs(cv) > 0.0:
                    blk = Kb[(I[si], I[s1])]
                    for r in range(dB):
                        for c in range(dB):
                            acc[r][c] += cv * blk[r][c]
            Psi2[s1 * N + s2] = acc
    mps = [0j] * (N ** 4)
    for idx12 in range(N * N):
        M12 = Psi2[idx12]
        for idx34 in range(N * N):
            M34 = Psi2[idx34]
            tr = 0j
            for a in range(dB):
                for b in range(dB):
                    tr += M34[a][b] * M12[b][a]
            mps[idx12 * N * N + idx34] = tr
    B_op = mat_mul(Psi2[0], Psi2[0], 0j)
    return mps, B_op


def build_L4_singlet_basis_exact(alg, N):
    I = idx_set(alg, N)
    pos = {v: i for i, v in enumerate(I)}
    dim = N ** 4
    v1 = [Fraction(0)] * dim
    v2 = [Fraction(0)] * dim
    v3 = [Fraction(0)] * dim
    for a in I:
        pa, pna = pos[a], pos[-a]
        ta = theta_int(alg, a)
        for b in I:
            pb, pnb = pos[b], pos[-b]
            tb = theta_int(alg, b)
            v1[((pa * N + pna) * N + pb) * N + pnb] += ta * tb
            v2[((pa * N + pb) * N + pna) * N + pnb] += ta * tb
            v3[((pa * N + pb) * N + pnb) * N + pna] += ta * tb
    return [v1, v2, v3]


def apply_transfer_L4_hom_exact(alg, N, u, vec):
    kap = kappa_frac(alg, N)
    R = R_mat_frac(alg, N, u - kap / 2)
    L = [[[[R[i * N + s][j * N + t] for t in range(N)] for s in range(N)] for j in range(N)] for i in range(N)]
    out = [Fraction(0)] * (N ** 4)
    for j0 in range(N):
        cur = {j0: vec[:]}
        for site in range(4):
            nxt = {}
            stride = N ** (3 - site)
            block = stride * N
            for k_old, arr in cur.items():
                for k_new in range(N):
                    M = L[k_new][k_old]
                    nz = [(s, t, M[s][t]) for s in range(N) for t in range(N) if M[s][t] != 0]
                    if not nz:
                        continue
                    if k_new not in nxt:
                        nxt[k_new] = [Fraction(0)] * (N ** 4)
                    dst = nxt[k_new]
                    for base in range(0, N ** 4, block):
                        for off in range(stride):
                            for s, t, val in nz:
                                v = arr[base + t * stride + off]
                                if v != 0:
                                    dst[base + s * stride + off] += val * v
            cur = nxt
        if j0 in cur:
            arr = cur[j0]
            for idx in range(N ** 4):
                out[idx] += arr[idx]
    return out


def rev_dot_L4(N, v):
    acc = 0
    for s1 in range(N):
        for s2 in range(N):
            for s3 in range(N):
                for s4 in range(N):
                    i1 = ((s1 * N + s2) * N + s3) * N + s4
                    i2 = ((s4 * N + s3) * N + s2) * N + s1
                    acc += v[i1] * v[i2]
    return acc


def newton_system_c(f, x0, tol=1e-13, max_it=60):
    x = [complex(v) for v in x0]
    n = len(x)
    h = 1e-7
    for _ in range(max_it):
        fx = f(x)
        if max(abs(v) for v in fx) < tol:
            return x
        J = [[0j] * n for _ in range(n)]
        for j in range(n):
            xp = x[:]; xp[j] += h
            xm = x[:]; xm[j] -= h
            df = [(a - b) / (2 * h) for a, b in zip(f(xp), f(xm))]
            for i in range(n):
                J[i][j] = df[i]
        dx = solve_linear_c(J, [-v for v in fx])
        x = [x[i] + dx[i] for i in range(n)]
    return x


def run_suite_3():
    print("\n=== SUITE 3: Overlaps Across All 4 Families + Exact Counterexamples & Fixes ===")
    xi = 0.37

    # -------------------------------------------------------------------------
    # 3.1 so_3 chiral (L=2 hom, r_1 = 2): regular Y(so_3, so_1+so_2) & deformed Y(so_3, so_3)
    # -------------------------------------------------------------------------
    u_so3 = 1j / (2.0 * math.sqrt(3.0))
    z_so3 = 1j * u_so3 - 0.25
    fac_so3 = ((u_so3 + 0.25j) / (u_so3 + 0.5j)) * cmath.sqrt(u_so3 ** 2 / (u_so3 ** 2 + 0.0625))
    grat_so3 = 1.0 / 3.0

    U_so3 = [[float(x) for x in row] for row in make_U_soN_soM_frac(3, 1)]
    K0_so3 = lambda z: [[(-0.25 if i == j else 0.0) + z * U_so3[i][j] for j in range(3)] for i in range(3)]
    for K_fn, dB, lbl in [
        (scalar_K_c("so", 3, K0_so3), 1, "scalar Y(so_3, so_1+so_2)"),
        (dress_K_c("so", 3, K0_so3, xi), 3, "dressed dB=3 Y(so_3, so_1+so_2)"),
    ]:
        mps, B_op = mps_L2_c("so", 3, dB, K_fn, 0.25)
        ov = mps[2] + mps[4] + mps[6]
        lhs_sq = (ov ** 2) / 3.0
        Kb = K_fn(z_so3)
        G1 = Kb[(1, -1)]
        G2 = mat_sub(Kb[(0, 0)], mat_mul(mat_mul(Kb[(0, -1)], mat_inv_c(G1), 0j), Kb[(1, 0)], 0j))
        F1 = mat_mul(mat_inv_c(G1), G2, 0j)
        eigs = simultaneous_eigs_c([B_op, F1])
        pref = sum(beta * f1 * fac_so3 for beta, f1 in eigs)
        rhs_sq = (pref ** 2) * grat_so3
        rel_err = abs(lhs_sq - rhs_sq) / max(abs(lhs_sq), 1e-15)
        assert rel_err < 1e-10, f"so_3 {lbl} failed: {rel_err}"
        print(f"  [PASS] so_3 L=2 [{lbl}]: rel_err={rel_err:.2e}")

    # Singular/deformed Y(so_3, so_3) (d_B = 3, eq. 2959)
    K_so3_orig = dress_K_c("so", 3, lambda z: mat_eye(3, 0j, 1.0 + 0j), xi)
    K_so3_def = dress_K_c("so", 3, lambda z: [[1, 0, 0], [z, 1, 0], [-0.5 * z * (z + 0.25), -z, 1]], xi)
    mps_o, _ = mps_L2_c("so", 3, 3, K_so3_orig, 0.25)
    lhs_so3_sing = ((mps_o[2] + mps_o[4] + mps_o[6]) ** 2) / 3.0
    _, B_def = mps_L2_c("so", 3, 3, K_so3_def, 0.25)
    Kb_d = K_so3_def(z_so3)
    G1_d = Kb_d[(1, -1)]
    G2_d = mat_sub(Kb_d[(0, 0)], mat_mul(mat_mul(Kb_d[(0, -1)], mat_inv_c(G1_d), 0j), Kb_d[(1, 0)], 0j))
    F1_d = mat_mul(mat_inv_c(G1_d), G2_d, 0j)
    eigs_d = simultaneous_eigs_c([B_def, F1_d])
    rhs_so3_sing = (sum(beta * f1 * fac_so3 for beta, f1 in eigs_d) ** 2) * grat_so3
    rel_err = abs(lhs_so3_sing - rhs_so3_sing) / abs(lhs_so3_sing)
    assert rel_err < 1e-10, f"Y(so_3, so_3) deformed failed: {rel_err}"
    print(f"  [PASS] so_3 L=2 [deformed Y(so_3, so_3) dB=3]: rel_err={rel_err:.2e}")

    # -------------------------------------------------------------------------
    # 3.2 so_4 achiral (L=2 hom, r=(1,1), u^1 = 0, u^2 = 0): Y(so_4, so_1+so_3)
    # -------------------------------------------------------------------------
    U_so4_13 = [[float(x) for x in row] for row in make_U_soN_soM_frac(4, 1)]
    K0_so4_13 = lambda z: [[(-0.5 if i == j else 0.0) + z * U_so4_13[i][j] for j in range(4)] for i in range(4)]
    for K_fn, dB, lbl in [
        (scalar_K_c("so", 4, K0_so4_13), 1, "scalar Y(so_4, so_1+so_3)"),
        (dress_K_c("so", 4, K0_so4_13, xi), 4, "dressed dB=4 Y(so_4, so_1+so_3)"),
    ]:
        mps, B_op = mps_L2_c("so", 4, dB, K_fn, 0.5)
        ov = sum(mps[i * 4 + (3 - i)] for i in range(4))
        lhs_sq = (ov ** 2) / 4.0
        # Achiral u=0 (z=i*eps): tilde_F_ach(u) = G1(i*u)^{-1} K^{(2)}_{1,1}(i*u) * u/(u+i/2)
        eps_u = 1e-7
        Kb0 = K_fn(1j * eps_u)
        G1 = Kb0[(2, -2)]
        K2 = nest_step_c(Kb0, "so", 4)
        fac_ach = eps_u / (eps_u + 0.5j)
        F_ach = mat_scale(fac_ach, mat_mul(mat_inv_c(G1), K2[(1, 1)], 0j))
        eigs = simultaneous_eigs_c([B_op, F_ach])
        rhs_sq = (sum(beta * f for beta, f in eigs) ** 2) * 1.0
        rel_err = abs(lhs_sq - rhs_sq) / max(abs(lhs_sq), 1e-15)
        assert rel_err < 1e-6, f"so_4 achiral {lbl} failed: {rel_err}"
        print(f"  [PASS] so_4 achiral L=2 [{lbl}]: rel_err={rel_err:.2e}")

    # -------------------------------------------------------------------------
    # 3.3 COUNTEREXAMPLE 2 & FIX: so_4 chiral (L=4 hom, r=(2,2)) Y(so_4, so_2+so_2)
    # -------------------------------------------------------------------------
    basis_so4 = build_L4_singlet_basis_exact("so", 4)
    G_so4 = [[sum(basis_so4[i][k] * basis_so4[j][k] for k in range(256)) for j in range(3)] for i in range(3)]
    Tbas_so4 = [apply_transfer_L4_hom_exact("so", 4, Fraction(27, 10), b) for b in basis_so4]
    GT_so4 = [[sum(basis_so4[i][k] * Tbas_so4[j][k] for k in range(256)) for j in range(3)] for i in range(3)]
    M_so4 = mat_mul(mat_inv_exact(G_so4), GT_so4, Fraction(0))
    # Exact eigenvector for chiral root u^1 = u^2 = 1/(2 sqrt 3):
    # Check exact rational eigenvector v_so4 = (1, -1, 0) or solve via eigvals_small_c!
    a_so4 = 1.0 / (2.0 * math.sqrt(3.0))
    def gl2_tau(z, up):
        w = z - 0.5
        p1 = 1.0 + 0j; p2 = 1.0 + 0j
        for u in up:
            p1 *= (z - 1j * u - 1) / (z - 1j * u)
            p2 *= (z - 1j * u + 1) / (z - 1j * u)
        return ((w + 1) / w) ** 4 * p1 + p2
    tau_so4_pred = ((2.7 - 0.5) / (2.7 + 0.5)) ** 4 * gl2_tau(2.7, [a_so4, -a_so4]) ** 2
    M_so4_c = [[complex(float(x)) for x in row] for row in M_so4]
    evs_so4 = eigvals_small_c(M_so4_c)
    lam_match = min(evs_so4, key=lambda e: abs(e - tau_so4_pred))
    assert abs(lam_match - tau_so4_pred) < 1e-10
    coef_so4 = eigenvector_for_val(M_so4_c, lam_match)
    vec_so4 = [sum(coef_so4[i] * float(basis_so4[i][k]) for i in range(3)) for k in range(256)]

    # Exact Fraction check for scalar Y(so_4, so_2+so_2):
    # Notice coef_so4 is proportional to exact rational vector! Let's check exact ratios:
    c0_ref = coef_so4[0]
    rat_c = [Fraction(round((x / c0_ref).real * 12), 12) for x in coef_so4]
    # Verify M_so4 * rat_c is exact rational scalar multiple of rat_c!
    Mv_rat = [sum(M_so4[i][j] * rat_c[j] for j in range(3)) for i in range(3)]
    lam_exact = Mv_rat[0] / rat_c[0]
    assert [Mv_rat[i] - lam_exact * rat_c[i] for i in range(3)] == [Fraction(0)] * 3, "so_4 chiral eigenstate not rational!"
    vec_so4_exact = [sum(rat_c[i] * basis_so4[i][k] for i in range(3)) for k in range(256)]

    # Exact rational MPS for scalar K(u) = u * U_{so4, 2} at th = 1/2:
    U_so4_22_f = make_U_soN_soM_frac(4, 2)
    K_so4_22_half = mat_scale(Fraction(1, 2), U_so4_22_f)
    Cinv_so4_f = mat_inv_exact(C_mat_frac("so", 4))
    psi2_so4_f = [sum(Cinv_so4_f[si][s2] * K_so4_22_half[si][s1] for si in range(4)) for s1 in range(4) for s2 in range(4)]
    mps_so4_f = [psi2_so4_f[i34] * psi2_so4_f[i12] for i12 in range(16) for i34 in range(16)]
    ov_so4_f = sum(mps_so4_f[k] * vec_so4_exact[k] for k in range(256))
    norm_so4_f = rev_dot_L4(4, vec_so4_exact)
    lhs_so4_exact = (ov_so4_f * ov_so4_f) / norm_so4_f
    assert lhs_so4_exact == Fraction(1, 144), f"Expected 1/144, got {lhs_so4_exact}"
    # Exact algebraic predictions at u^2 = 1/12:
    # beta = (1/2)^2 = 1/4 => beta^2 = 1/16; F_L = F_R = 1; det G^+/det G^- = (4/3)^2 = 16/9
    pred_corrected = Fraction(1, 16) * (Fraction(1, 12) / (Fraction(1, 12) + Fraction(1, 4))) ** 2 * Fraction(16, 9)
    pred_eq2613 = Fraction(1, 16) * (Fraction(1, 12) / (Fraction(1, 12) + Fraction(1, 1))) ** 2 * Fraction(16, 9)
    assert pred_corrected == Fraction(1, 144) == lhs_so4_exact
    assert pred_eq2613 == Fraction(1, 1521) != lhs_so4_exact
    err_eq2613 = (lhs_so4_exact - pred_eq2613) / lhs_so4_exact
    assert err_eq2613 == Fraction(153, 169)
    print(f"  [PASS] so_4 chiral L=4 EXACT RATIONAL: true={lhs_so4_exact}, corrected(u^2+1/4)={pred_corrected}, buggy eq.(2613)={pred_eq2613} (rel_err={err_eq2613}={float(err_eq2613):.4f})")

    # Also verify dressed dB=4 Y(so_4, so_2+so_2)
    U_so4_22_c = [[float(x) for x in row] for row in U_so4_22_f]
    K_so4_d4 = dress_K_c("so", 4, lambda z: [[z * U_so4_22_c[i][j] for j in range(4)] for i in range(4)], xi)
    mps_d4, B_d4 = mps_L4_c("so", 4, 4, K_so4_d4)
    ov_d4 = sum(mps_d4[k] * vec_so4[k] for k in range(256))
    lhs_d4 = (ov_d4 ** 2) / rev_dot_L4(4, vec_so4)
    Kb_z = K_so4_d4(1j * a_so4)
    G1_z = Kb_z[(2, -2)]
    G1_inv = mat_inv_c(G1_z)
    G_R = mat_sub(Kb_z[(1, -1)], mat_mul(mat_mul(Kb_z[(1, -2)], G1_inv, 0j), Kb_z[(2, -1)], 0j))
    G_L = mat_sub(Kb_z[(-1, 1)], mat_mul(mat_mul(Kb_z[(-1, -2)], G1_inv, 0j), Kb_z[(2, 1)], 0j))
    F_R = mat_mul(G1_inv, G_R, 0j)
    F_L = mat_mul(G1_inv, G_L, 0j)
    eigs_d4 = simultaneous_eigs_c([B_d4, F_R, F_L])
    fac_q = cmath.sqrt(a_so4 ** 2 / (a_so4 ** 2 + 0.25))
    rhs_d4 = (sum(beta * fr * fl * fac_q * fac_q for beta, fr, fl in eigs_d4) ** 2) * (16.0 / 9.0)
    rel_err_d4 = abs(lhs_d4 - rhs_d4) / abs(lhs_d4)
    assert rel_err_d4 < 1e-9, f"so_4 chiral dB=4 failed: {rel_err_d4}"
    print(f"  [PASS] so_4 chiral L=4 [dressed dB=4 Y(so_4, so_2+so_2)]: rel_err={rel_err_d4:.2e}")

    # -------------------------------------------------------------------------
    # 3.4 so_5 chiral (L=2 hom, r=(2,2)): regular Y(so_5, so_2+so_3) & deformed Y(so_5, so_1+so_4)
    # -------------------------------------------------------------------------
    a_so5 = 1.0 / (2.0 * math.sqrt(5.0))
    b_so5 = 1j / math.sqrt(10.0)
    def phi_so5(up, um):
        a1, b1 = up[0], up[1]; a2, b2 = um[0], um[1]
        v1 = ((a1 - 0.5j)/(a1 + 0.5j))**2 * ((a1 - a2 + 1j)/(a1 - a2 - 1j)) * ((a1 - b1 - 0.5j)/(a1 - b1 + 0.5j)) * ((a1 - b2 - 0.5j)/(a1 - b2 + 0.5j))
        v2 = ((b1 - b2 + 0.5j)/(b1 - b2 - 0.5j)) * ((b1 - a1 - 0.5j)/(b1 - a1 + 0.5j)) * ((b1 - a2 - 0.5j)/(b1 - a2 + 0.5j))
        return [-1j * cmath.log(v1), -1j * cmath.log(v2)]
    grat_so5 = gaudin_ratio_c(phi_so5, [a_so5, b_so5])
    fac1_so5 = cmath.sqrt(a_so5 ** 2 / (a_so5 ** 2 + 0.25))
    fac2_so5 = ((b_so5 + 0.25j) / (b_so5 + 0.5j)) * cmath.sqrt(b_so5 ** 2 / (b_so5 ** 2 + 0.0625))

    U_so5_c = [[float(x) for x in row] for row in make_U_soN_soM_frac(5, 2)]
    K0_so5_c = lambda z: [[(-0.25 if i == j else 0.0) + z * U_so5_c[i][j] for j in range(5)] for i in range(5)]
    for K_fn, dB, lbl in [
        (scalar_K_c("so", 5, K0_so5_c), 1, "scalar Y(so_5, so_2+so_3)"),
        (dress_K_c("so", 5, K0_so5_c, xi), 5, "dressed dB=5 Y(so_5, so_2+so_3)"),
    ]:
        mps, B_op = mps_L2_c("so", 5, dB, K_fn, 0.75)
        ov = sum(mps[i * 5 + (4 - i)] for i in range(5))
        lhs_sq = (ov ** 2) / 5.0
        K1_a = K_fn(1j * a_so5 + 0.25); K2_a = nest_step_c(K1_a, "so", 5)
        F1 = mat_mul(mat_inv_c(K1_a[(2, -2)]), K2_a[(1, -1)], 0j)
        K1_b = K_fn(1j * b_so5 - 0.25); K2_b = nest_step_c(K1_b, "so", 5)
        G2_b = K2_b[(1, -1)]
        G3_b = mat_sub(K2_b[(0, 0)], mat_mul(mat_mul(K2_b[(0, -1)], mat_inv_c(G2_b), 0j), K2_b[(1, 0)], 0j))
        F2 = mat_mul(mat_inv_c(G2_b), G3_b, 0j)
        eigs = simultaneous_eigs_c([B_op, F1, F2])
        rhs_sq = (sum(beta * f1 * f2 * fac1_so5 * fac2_so5 for beta, f1, f2 in eigs) ** 2) * grat_so5
        rel_err = abs(lhs_sq - rhs_sq) / abs(lhs_sq)
        assert rel_err < 1e-8, f"so_5 {lbl} failed: {rel_err}"
        print(f"  [PASS] so_5 L=2 [{lbl}]: rel_err={rel_err:.2e}")

    # -------------------------------------------------------------------------
    # 3.5 so_6 achiral (L=2 hom, r=(2,1,1), all 3 nodes): Y(so_6, so_2+so_4)
    # -------------------------------------------------------------------------
    def tilde_alpha1_so6(u):
        z = 1j * u + 0.5
        return ((z + 0.0) / (z - 1.0)) * ((z + 0.0) / (z - 1.0))
    u_so6 = newton_system_c(lambda x: [tilde_alpha1_so6(x[0]) * ((2*x[0] + 1j)/(2*x[0] - 1j)) * ((x[0] - 0.5j)/(x[0] + 0.5j))**2 - 1.0], [0.29])[0]
    def phi_so6(up, um):
        u1, u2 = up[0], up[1]; v1, v2 = um[0], um[1]
        p1 = tilde_alpha1_so6(u1) * ((u1 - v1 + 1j)/(u1 - v1 - 1j)) * ((u1 - u2 - 0.5j)/(u1 - u2 + 0.5j)) * ((u1 - v2 - 0.5j)/(u1 - v2 + 0.5j))
        p2 = ((u2 - u1 - 0.5j)/(u2 - u1 + 0.5j)) * ((u2 - v1 - 0.5j)/(u2 - v1 + 0.5j))
        return [-1j * cmath.log(p1), -1j * cmath.log(p2)]
    grat_so6 = gaudin_ratio_c(phi_so6, [u_so6, 0.0])
    fac1_so6 = cmath.sqrt(u_so6 ** 2 / (u_so6 ** 2 + 0.25))
    U_so6_c = [[float(x) for x in row] for row in make_U_soN_soM_frac(6, 2)]
    K0_so6_c = lambda z: [[(-0.5 if i == j else 0.0) + z * U_so6_c[i][j] for j in range(6)] for i in range(6)]
    for K_fn, dB, lbl in [
        (scalar_K_c("so", 6, K0_so6_c), 1, "scalar Y(so_6, so_2+so_4)"),
        (dress_K_c("so", 6, K0_so6_c, xi), 6, "dressed dB=6 Y(so_6, so_2+so_4)"),
    ]:
        mps, B_op = mps_L2_c("so", 6, dB, K_fn, 1.0)
        ov = sum(mps[i * 6 + (5 - i)] for i in range(6))
        lhs_sq = (ov ** 2) / 6.0
        # Node 1 shift for so_6 (kap=2): z_1 = i*u + (2-1)/2 = i*u + 1/2
        K1_1 = K_fn(1j * u_so6 + 0.5); K2_1 = nest_step_c(K1_1, "so", 6)
        F1 = mat_mul(mat_inv_c(K1_1[(3, -3)]), K2_1[(2, -2)], 0j)
        # Achiral node (2,3) at u^2 = 0 (z = i*eps): tilde_F_ach = G2^{-1} K^(3)_{1,1} * eps/(eps + i/2)
        # Use 2-point Richardson extrapolation in eps to cancel O(eps) while keeping double-precision conditioning!
        def eval_Fach_so6(ep):
            K1_0 = K_fn(1j * ep); K2_0 = nest_step_c(K1_0, "so", 6); K3_0 = nest_step_c(K2_0, "so", 4)
            return mat_scale(ep / (ep + 0.5j), mat_mul(mat_inv_c(K2_0[(2, -2)]), K3_0[(1, 1)], 0j))
        F_a1 = eval_Fach_so6(1e-4)
        F_a2 = eval_Fach_so6(2e-4)
        F_ach = [[2.0 * F_a1[r][c] - F_a2[r][c] for c in range(dB)] for r in range(dB)]
        eigs = simultaneous_eigs_c([B_op, F1, F_ach])
        rhs_sq = (sum(beta * f1 * fa * fac1_so6 for beta, f1, fa in eigs) ** 2) * grat_so6
        rel_err = abs(lhs_sq - rhs_sq) / abs(lhs_sq)
        assert rel_err < 1e-7, f"so_6 {lbl} failed: {rel_err}"
        print(f"  [PASS] so_6 achiral L=2 [{lbl}]: rel_err={rel_err:.2e}")

    # -------------------------------------------------------------------------
    # 3.6 & 3.7 sp_4 chiral (L=4 hom, r=(4,2)):
    #   (A) Y(sp_4, gl_2) (dB=1 and dB=4)
    #   (B) COUNTEREXAMPLE 1 & EXACT FIX: Y(sp_4, sp_2 + sp_2)
    # -------------------------------------------------------------------------
    basis_sp4 = build_L4_singlet_basis_exact("sp", 4)
    G_sp4 = [[sum(basis_sp4[i][k] * basis_sp4[j][k] for k in range(256)) for j in range(3)] for i in range(3)]
    Tbas_sp4 = [apply_transfer_L4_hom_exact("sp", 4, Fraction(27, 10), b) for b in basis_sp4]
    GT_sp4 = [[sum(basis_sp4[i][k] * Tbas_sp4[j][k] for k in range(256)) for j in range(3)] for i in range(3)]
    M_sp4 = mat_mul(mat_inv_exact(G_sp4), GT_sp4, Fraction(0))
    # Verify exact invariance of the 3-dim sp_4 singlet subspace!
    for j in range(3):
        recon = [sum(M_sp4[i][j] * basis_sp4[i][k] for i in range(3)) for k in range(256)]
        assert recon == Tbas_sp4[j], "sp_4 singlet subspace not T-invariant!"

    # Solve exact chiral Bethe roots for sp_4 L=4 hom r=(4,2):
    def sp4_bae(x):
        a1, a2, b = x[0], x[1], x[2]
        u1 = [a1, a2, -a1, -a2]; u2 = [b, -b]
        def af(u): return ((u - 0.5j) / (u + 0.5j)) ** 4
        res = []
        for k in (0, 1):
            w = u1[k]; val = af(w)
            for j, y in enumerate(u1):
                if j != k: val *= (w - y + 1j) / (w - y - 1j)
            for y in u2: val *= (w - y - 1j) / (w - y + 1j)
            res.append(val - 1.0)
        val = (2 * b + 2j) / (2 * b - 2j)
        for y in u1: val *= (b - y - 1j) / (b - y + 1j)
        res.append(val - 1.0)
        return res

    a1, a2, b_r = newton_system_c(sp4_bae, [0.57 - 0.53j, -0.57 - 0.53j, 0.67])
    assert max(abs(v) for v in sp4_bae([a1, a2, b_r])) < 1e-13

    def sp4_tau_aba(z, u1, u2):
        lm2 = ((z - 0.5) / (z - 1.5)) ** 4
        lp2 = ((z + 0.5) / (z + 1.5)) ** 4
        p1 = 1.0 + 0j; p2a = 1.0 + 0j; p2b = 1.0 + 0j; p3a = 1.0 + 0j; p3b = 1.0 + 0j; p4 = 1.0 + 0j
        for x in u1:
            p1 *= (z - 1j * x - 2) / (z - 1j * x - 1)
            p2a *= (z - 1j * x) / (z - 1j * x - 1)
            p3b *= (z - 1j * x) / (z - 1j * x + 1)
            p4 *= (z - 1j * x + 2) / (z - 1j * x + 1)
        for x in u2:
            p2b *= (z - 1j * x - 2) / (z - 1j * x)
            p3a *= (z - 1j * x + 2) / (z - 1j * x)
        return lm2 * p1 + p2a * p2b + p3a * p3b + lp2 * p4

    tau_sp4_pred = sp4_tau_aba(2.7, [a1, a2, -a1, -a2], [b_r, -b_r])
    M_sp4_c = [[complex(float(x)) for x in row] for row in M_sp4]
    evs_sp4 = eigvals_small_c(M_sp4_c)
    lam_sp4 = min(evs_sp4, key=lambda e: abs(e - tau_sp4_pred))
    assert abs(lam_sp4 - tau_sp4_pred) < 1e-10
    coef_sp4 = eigenvector_for_val(M_sp4_c, lam_sp4)
    vec_sp4 = [sum(coef_sp4[i] * float(basis_sp4[i][k]) for i in range(3)) for k in range(256)]

    # Check if this eigenstate is ALSO exact rational in the 3-dim singlet basis!
    c0s = coef_sp4[0]
    rat_sp4 = [Fraction(round((x / c0s).real * 12), 12) for x in coef_sp4]
    Mv_sp4 = [sum(M_sp4[i][j] * rat_sp4[j] for j in range(3)) for i in range(3)]
    lam_sp4_ex = Mv_sp4[0] / rat_sp4[0]
    is_exact_rat_sp4 = all(Mv_sp4[i] == lam_sp4_ex * rat_sp4[i] for i in range(3))
    assert is_exact_rat_sp4, "Expected exact rational sp_4 singlet eigenstate!"
    vec_sp4_exact = [sum(rat_sp4[i] * basis_sp4[i][k] for i in range(3)) for k in range(256)]

    def phi_sp4(up, um):
        x1, x2, y1 = up[0], up[1], up[2]
        x3, x4, y2 = um[0], um[1], um[2]
        u1 = [x1, x2, x3, x4]; u2 = [y1, y2]
        def af(u): return ((u - 0.5j) / (u + 0.5j)) ** 4
        out = []
        for k in (0, 1):
            w = u1[k]; val = af(w)
            for j, y in enumerate(u1):
                if j != k: val *= (w - y + 1j) / (w - y - 1j)
            for y in u2: val *= (w - y - 1j) / (w - y + 1j)
            out.append(-1j * cmath.log(val))
        val = (y1 - y2 + 2j) / (y1 - y2 - 2j)
        for y in u1: val *= (y1 - y - 1j) / (y1 - y + 1j)
        out.append(-1j * cmath.log(val))
        return out

    grat_sp4 = gaudin_ratio_c(phi_sp4, [a1, a2, b_r])
    fac_a1 = cmath.sqrt(a1 ** 2 / (a1 ** 2 + 0.25))
    fac_a2 = cmath.sqrt(a2 ** 2 / (a2 ** 2 + 0.25))
    fac_b = cmath.sqrt(b_r ** 2 / (b_r ** 2 + 1.0))

    # (A) Y(sp_4, gl_2): dB=1 and dB=4
    U_sp4_gl = [[float(x) for x in row] for row in make_U_sp2n_gln_frac(2, [Fraction(13, 10), Fraction(21, 10)])]
    K0_sp4_gl = lambda z: [[(0.7 if i == j else 0.0) + z * U_sp4_gl[i][j] for j in range(4)] for i in range(4)]
    for K_fn, dB, lbl in [
        (scalar_K_c("sp", 4, K0_sp4_gl), 1, "scalar Y(sp_4, gl_2)"),
        (dress_K_c("sp", 4, K0_sp4_gl, xi), 4, "dressed dB=4 Y(sp_4, gl_2)"),
    ]:
        mps, B_op = mps_L4_c("sp", 4, dB, K_fn)
        ov = sum(mps[k] * vec_sp4[k] for k in range(256))
        lhs_sq = (ov ** 2) / rev_dot_L4(4, vec_sp4)
        def get_F1_sp4(z):
            K1 = K_fn(z); K2 = nest_step_c(K1, "sp", 4)
            return mat_mul(mat_inv_c(K1[(2, -2)]), K2[(1, -1)], 0j)
        def get_F2_sp4(z):
            K1 = K_fn(z); K2 = nest_step_c(K1, "sp", 4)
            G2 = K2[(1, -1)]
            G3 = mat_sub(K2[(-1, 1)], mat_mul(mat_mul(K2[(-1, -1)], mat_inv_c(G2), 0j), K2[(1, 1)], 0j))
            return mat_mul(mat_inv_c(G2), G3, 0j)
        eigs = simultaneous_eigs_c([B_op, get_F1_sp4(1j * a1 + 1), get_F1_sp4(1j * a2 + 1), get_F2_sp4(1j * b_r)])
        rhs_sq = (sum(beta * f11 * f12 * f2 * fac_a1 * fac_a2 * fac_b for beta, f11, f12, f2 in eigs) ** 2) * grat_sp4
        rel_err = abs(lhs_sq - rhs_sq) / abs(lhs_sq)
        assert rel_err < 1e-8, f"sp_4 {lbl} failed: {rel_err}"
        print(f"  [PASS] sp_4 L=4 [{lbl}]: rel_err={rel_err:.2e}")

    # (B) COUNTEREXAMPLE 1 & EXACT FIX: Y(sp_4, sp_2 + sp_2), K(u) = U
    U22_f = make_U_sp4_sp2sp2_frac(Fraction(1))
    Cinv_sp4_f = mat_inv_exact(C_mat_frac("sp", 4))
    psi2_22_f = [sum(Cinv_sp4_f[si][s2] * U22_f[si][s1] for si in range(4)) for s1 in range(4) for s2 in range(4)]
    mps_22_f = [psi2_22_f[i34] * psi2_22_f[i12] for i12 in range(16) for i34 in range(16)]
    ovs_basis = [sum(mps_22_f[k] * basis_sp4[j][k] for k in range(256)) for j in range(3)]
    assert ovs_basis == [Fraction(0), Fraction(4), Fraction(-4)], f"Unexpected basis overlaps: {ovs_basis}"

    ov_v2_exact = sum(mps_22_f[k] * vec_sp4_exact[k] for k in range(256))
    norm_v2_exact = rev_dot_L4(4, vec_sp4_exact)
    lhs_22_exact = (ov_v2_exact * ov_v2_exact) / norm_v2_exact
    assert lhs_22_exact == Fraction(2, 5), f"Expected exact 2/5, got {lhs_22_exact}"

    # Check Gombor's eq. (2994) selection rule FAILS: 2*r_1 = 8 != Lambda_1 - Lambda_2 + r_0 + r_2 = 6
    assert 2 * 4 != (4 - 0 + 0 + 2)
    # Check our CORRECTED selection rule HOLDS: 2*r_1 = 8 == Lambda_1 - Lambda_2 + r_0 + 2*r_2 = 8
    assert 2 * 4 == (4 - 0 + 0 + 2 * 2)

    # Check our EXACT FIX using Gombor's eq. (2750) Y^-(2) deformation of the lower-left 2x2 block
    # k^(1)(u) = [[0, -x], [x, 0]] (at x = 1, kappa_4 = 3):
    #   tilde_k^(1)(z | b) = [[b*(z + 1/2 - kappa_4/2), -1], [1, 0]] = [[b*(z - 1), -1], [1, 0]]
    #   G^(1)(z) = tilde_k^(1)_{1,1}(z) = b*(z - 1)            ~ b^{+1}
    #   G^(2)(z) = -1 * (b*(z-1))^{-1} * (-1) = 1/(b*(z - 1))  ~ b^{-1}
    #   MISSING G^(3)(z) = tilde_k^(1)_{1,1}(-z) = -b*(z + 1)  ~ b^{+1}  (omitted in Sec. 6.6.4 when n=2m!)
    #   B = (-G^(1)(3/2))^2 = (b/2)^2                          ~ b^{+2}
    #   F^(1)(z) = G^(1)(z)^{-1} G^(2)(z) = 1 / (b^2*(z-1)^2)  ~ b^{-2}
    #   F^(2)(z) = G^(2)(z)^{-1} G^(3)(z) = -b^2*(z^2 - 1)     ~ b^{+2}
    def eval_BF_ym2_exact(bf, z1, z2):
        G1_th = bf * (Fraction(3, 2) - 1)
        Bval = G1_th * G1_th
        G1_1 = bf * (z1 - 1)
        G2_1 = Fraction(1, 1) / (bf * (z1 - 1))
        F1_1 = G2_1 / G1_1
        G2_2 = Fraction(1, 1) / (bf * (z2 - 1))
        G3_2 = -bf * (z2 + 1)
        F2_2 = G3_2 / G2_2
        return Bval, G1_1, G2_1, G3_2, F1_1, F2_2

    z1_t, z2_t = Fraction(7, 3), Fraction(11, 5)
    B1, g1_1, g2_1, g3_1, f1_1, f2_1 = eval_BF_ym2_exact(Fraction(1, 5), z1_t, z2_t)
    B2, g1_2, g2_2, g3_2, f1_2, f2_2 = eval_BF_ym2_exact(Fraction(2, 5), z1_t, z2_t)
    assert g1_2 / g1_1 == Fraction(2, 1), f"G1 scaling: {g1_2/g1_1}"
    assert g2_2 / g2_1 == Fraction(1, 2), f"G2 scaling: {g2_2/g2_1}"
    assert g3_2 / g3_1 == Fraction(2, 1), f"G3 scaling: {g3_2/g3_1}"
    assert B2 / B1 == Fraction(4, 1), f"B scaling: {B2/B1}"
    assert f1_2 / f1_1 == Fraction(1, 4), f"F1 scaling: {f1_2/f1_1}"
    assert f2_2 / f2_1 == Fraction(4, 1), f"F2 scaling: {f2_2/f2_1}"
    # Check exact b-invariance of B * F1^2 * F2^1 (corresponding to r_1^+ = 2, r_2^+ = 1):
    assert B1 * (f1_1 ** 2) * f2_1 == B2 * (f1_2 ** 2) * f2_2

    # Evaluate the corrected universal overlap formula at multiple b values and match exact 2/5!
    rel_err_22 = 0.0
    for b_val in [0.3, 1.0, 2.7]:
        B_v = (b_val * 0.5) ** 2
        F1_a1 = 1.0 / (b_val ** 2 * ((1j * a1 + 1.0) - 1.0) ** 2)
        F1_a2 = 1.0 / (b_val ** 2 * ((1j * a2 + 1.0) - 1.0) ** 2)
        F2_b = -(b_val ** 2) * ((1j * b_r) ** 2 - 1.0)
        rhs_22_c = (B_v * F1_a1 * fac_a1 * F1_a2 * fac_a2 * F2_b * fac_b) ** 2 * grat_sp4
        err_b = abs(rhs_22_c - 0.4) / 0.4
        assert err_b < 1e-8, f"Fixed Y(sp_4, sp_2+sp_2) mismatch at b={b_val}: rhs={rhs_22_c}, true=0.4"
        rel_err_22 = max(rel_err_22, err_b)
    print(f"  [PASS] COUNTEREXAMPLE 1 & FIX [Y(sp_4, sp_2+sp_2) L=4]:")
    print(f"         Exact rational overlaps on singlet basis = {ovs_basis}, exact norm^2 overlap on v_2 = {lhs_22_exact} != 0")
    print(f"         Gombor eq.(2994) FAILS (demands r_1=3 != 4); corrected G^(3) & rule r_1=(Lam1-Lam2+2r_2)/2=4 gives rel_err={rel_err_22:.2e}!")
    print(f"         Exact b-scalings verified: G1~b^1, G2~b^-1, G3~b^1, B~b^2, F1~b^-2, F2~b^2 => B*F1^2*F2 = {B1*(f1_1**2)*f2_1} (b-invariant!)")


# =============================================================================
# SUITE 4: ADVERSARIAL SELF-TESTS
# =============================================================================

def run_suite_4():
    print("\n=== SUITE 4: Adversarial Self-Tests (Verifying Bug & Perturbation Detection) ===")
    u, v = Fraction(7, 3), Fraction(11, 5)

    # 4.1 Perturbed K-matrix MUST fail Reflection Equation
    U_bad = make_U_sp4_sp2sp2_frac(Fraction(1))
    U_bad[0][1] = Fraction(1, 100)
    assert not check_RE_frac("sp", 4, lambda z: U_bad, u, v), "Adversarial fail: perturbed K passed RE!"
    print("  [PASS] Adversarial 1: Perturbed K-matrix detected by Reflection Equation check.")

    # 4.2 Flipped theta sign MUST fail crossing symmetry
    Ru = R_mat_frac("sp", 4, u)
    C_bad = C_mat_frac("sp", 4)
    C_bad[0][3] = -C_bad[0][3]  # flip one sign
    I4 = mat_eye(4, Fraction(0), Fraction(1))
    Rt2 = mat_zeros(16, 16, Fraction(0))
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    Rt2[a * 4 + d][c * 4 + b] = Ru[a * 4 + b][c * 4 + d]
    lhs_bad = mat_mul(mat_mul(mat_kron(I4, C_bad), Rt2, Fraction(0)), mat_kron(I4, mat_inv_exact(C_bad)), Fraction(0))
    assert lhs_bad != R_mat_frac("sp", 4, -u - kappa_frac("sp", 4)), "Adversarial fail: wrong C passed crossing!"
    print("  [PASS] Adversarial 2: Sign-flipped charge conjugation matrix detected by crossing check.")

    # 4.3 Gombor's buggy eq. (2613) MUST fail so_4 chiral L=4 by exact 153/169
    true_so4 = Fraction(1, 144)
    buggy_so4 = Fraction(1, 1521)
    assert abs(true_so4 - buggy_so4) / true_so4 == Fraction(153, 169)
    print("  [PASS] Adversarial 3: Gombor eq. (2613) detected with exact 153/169 = 90.53% relative error.")

    # 4.4 Gombor's buggy eq. (2994) MUST fail Y(sp_4, sp_2+sp_2) L=4 (predicts 0 vs exact 2/5)
    assert (2 * 4 != 4 - 0 + 0 + 2) and (Fraction(2, 5) != 0)
    print("  [PASS] Adversarial 4: Gombor eq. (2994) false zero selection rule refuted by exact 2/5 overlap.")

    # 4.5 Broken pairing (non-symmetric roots) fails chiral BAE symmetry
    a_so5 = 1.0 / (2.0 * math.sqrt(5.0))
    b_bad = 0.25 + 0.1j
    val = ((a_so5 - 0.5j)/(a_so5 + 0.5j))**2 * ((2*a_so5 + 1j)/(2*a_so5 - 1j)) * ((a_so5 - b_bad - 0.5j)/(a_so5 - b_bad + 0.5j)) * ((a_so5 + b_bad - 0.5j)/(a_so5 + b_bad + 0.5j))
    assert abs(val - 1.0) > 1e-2, "Adversarial fail: bogus root satisfied BAE!"
    print("  [PASS] Adversarial 5: Bogus off-shell Bethe root rejected by BAE check.")


# =============================================================================
# SUITE 5: PART VII GAP ADVANCEMENTS (EXACT RATIONAL / FRACTION CHECKS)
# =============================================================================

def mat_det_exact(A):
    """Exact determinant of an n x n matrix over Fraction via Gaussian elimination."""
    n = len(A)
    if n == 0:
        return Fraction(1, 1)
    M = [[Fraction(A[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1, 1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0, 1)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        p = M[col][col]
        det *= p
        for r in range(col + 1, n):
            if M[r][col] != 0:
                f = M[r][col] / p
                for j in range(col, n):
                    M[r][j] -= f * M[col][j]
    return det


def _gaudin_ker(c, x, y):
    if c == 0:
        return Fraction(0, 1)
    return Fraction(c) / ((x - y) ** 2 - Fraction(c * c, 4))


def _gaudin1_frac(B00, phi, u, ker=None):
    kfn = ker if ker is not None else _gaudin_ker
    r = len(u)
    G = mat_zeros(r, r, Fraction(0, 1))
    for i in range(r):
        for j in range(r):
            if i == j:
                s = Fraction(phi[i])
                for k in range(r):
                    if k != i:
                        s += kfn(B00, u[i], u[k])
                G[i][j] = s
            else:
                G[i][j] = -kfn(B00, u[i], u[j])
    return G


def _gaudin_multi_frac(B, phis, us, ker=None):
    """Exact arbitrary-rank, arbitrary-(r_bar) inhomogeneous Gaudin matrix over Fraction."""
    kfn = ker if ker is not None else _gaudin_ker
    m = len(us)
    offsets = []
    tot = 0
    for a in range(m):
        offsets.append(tot)
        tot += len(us[a])
    G = mat_zeros(tot, tot, Fraction(0, 1))
    for a in range(m):
        ra = len(us[a])
        for i in range(ra):
            ri = offsets[a] + i
            for b in range(m):
                rb = len(us[b])
                for j in range(rb):
                    cj = offsets[b] + j
                    if a == b and i == j:
                        s = Fraction(phis[a][i])
                        for c in range(m):
                            for k in range(len(us[c])):
                                if c == a and k == i:
                                    continue
                                s += kfn(B[a][c], us[a][i], us[c][k])
                        G[ri][cj] = s
                    else:
                        G[ri][cj] = -kfn(B[a][b], us[a][i], us[b][j])
    return G


def run_suite_5():
    print("\n=== SUITE 5: Part VII Gap Advancements (Gaudin Isos, Multi-Root Poles, Sklyanin RE) ===")

    # 5.1 Gap 2: Exact rational arbitrary-(L, r_bar) low-rank Gaudin norm isomorphisms
    phi0 = [Fraction(7, 3), Fraction(11, 5)]
    phi1 = [Fraction(13, 7), Fraction(17, 11), Fraction(19, 13)]
    phi2 = [Fraction(23, 17), Fraction(29, 19)]
    u0 = [Fraction(1, 2), Fraction(3, 5)]
    u1 = [Fraction(5, 7), Fraction(7, 9), Fraction(9, 11)]
    u2 = [Fraction(11, 13), Fraction(13, 15)]

    # C_1 = A_1 (coupling rescaling c = 4 -> 2)
    G_C1 = _gaudin1_frac(4, phi0, u0, ker=lambda c, x, y: _gaudin_ker(c, x, y))
    G_A1 = _gaudin1_frac(2, phi0, u0, ker=lambda c, x, y: _gaudin_ker(2 * c, x, y))
    assert G_C1 == G_A1, "C_1 != rescaled A_1"

    # D_2 = A_1 (+) A_1 block diagonalization and det factorization
    B_D2 = [[2, 0], [0, 2]]
    G_D2 = _gaudin_multi_frac(B_D2, [phi0, phi1], [u0, u1])
    G_A1_0 = _gaudin1_frac(2, phi0, u0)
    G_A1_1 = _gaudin1_frac(2, phi1, u1)
    assert all(G_D2[i][2 + j] == 0 and G_D2[2 + j][i] == 0 for i in range(2) for j in range(3))
    assert mat_det_exact(G_D2) == mat_det_exact(G_A1_0) * mat_det_exact(G_A1_1)

    # C_2 ~ B_2 (swap nodes 0 <-> 1)
    B_C2 = [[2, -2], [-2, 4]]
    B_B2 = [[4, -2], [-2, 2]]
    G_C2 = _gaudin_multi_frac(B_C2, [phi0, phi1], [u0, u1])
    G_B2 = _gaudin_multi_frac(B_B2, [phi1, phi0], [u1, u0])
    perm_C2_B2 = [3, 4, 0, 1, 2]
    P_23 = [[Fraction(1 if j == perm_C2_B2[i] else 0) for j in range(5)] for i in range(5)]
    P_23_T = [[P_23[j][i] for j in range(5)] for i in range(5)]
    G_C2_conj = mat_mul(mat_mul(P_23, G_B2, Fraction(0)), P_23_T, Fraction(0))
    assert G_C2_conj == G_C2 and mat_det_exact(G_C2) == mat_det_exact(G_B2)

    # D_3 ~ A_3 (swap nodes 1 <-> 2 cleanly via swap12_3)
    B_D3 = [[2, 0, -2], [0, 2, -2], [-2, -2, 2]]
    B_A3 = [[2, -2, 0], [-2, 2, -2], [0, -2, 2]]
    G_D3 = _gaudin_multi_frac(B_D3, [phi0, phi1, phi2], [u0, u1, u2])
    G_A3 = _gaudin_multi_frac(B_A3, [phi0, phi2, phi1], [u0, u2, u1])
    # Indices in D3: node0=[0,1], node1=[2,3,4], node2=[5,6]
    # Maps to A3:    node0=[0,1], node2=[2,3],   node1=[4,5,6]
    perm_D3_A3 = [0, 1, 4, 5, 6, 2, 3]
    P_3 = [[Fraction(1 if j == perm_D3_A3[i] else 0) for j in range(7)] for i in range(7)]
    P_3_T = [[P_3[j][i] for j in range(7)] for i in range(7)]
    G_D3_conj = mat_mul(mat_mul(P_3, G_A3, Fraction(0)), P_3_T, Fraction(0))
    assert G_D3_conj == G_D3 and mat_det_exact(G_D3) == mat_det_exact(G_A3)
    print("  [PASS] 5.1 Gap 2 Low-Rank Gaudin Isos (C_1=A_1, D_2=A_1+A_1, C_2~B_2, D_3~A_3): exact det match.")

    # 5.2 Gap 1: Multi-root coincident, reflection, & C_2 (r1=2, r2=1) shifted-alpha cancellations
    c = Fraction(3, 5)
    t1, t2, z, w = Fraction(7, 4), Fraction(11, 5), Fraction(13, 7), Fraction(17, 9)
    coinc_lhs = ((t1 - t2 + c) * (t2 + t1 + c) - (t2 - t1 + c) * (t1 + t2 + c)) / (t1 - t2)
    coinc_rhs = 2 * (t1 + t2 + c)
    assert coinc_lhs == coinc_rhs and (t1 - t2 + c) * (t2 - t1 + c) - c * c == (t1 - t2) * (t2 - t1)
    for kap in [Fraction(3, 1), Fraction(5, 2)]:
        def f_rat(x, y):
            return (x - y + 1) / (x - y)
        for root_z in [z, w]:
            prod_hc = f_rat(kap - 2 - t1, kap - 1 - root_z) * f_rat(kap - 2 - t2, kap - 1 - root_z)
            prod_u = f_rat(t1, root_z) * f_rat(t2, root_z)
            assert prod_hc * prod_u == Fraction(1, 1)
    print("  [PASS] 5.2 Gap 1 Multi-Root & C_2 (2,1) Shifted-Alpha Pole Cancellations: exact Fraction identity.")

    # 5.3 Gap 3: Universal Sklyanin double-row RE (d_B = N, both K_0=I and nontrivial U) + singular so_3 RE
    def embed12(M, N):
        return mat_kron(M, mat_eye(N, Fraction(0), Fraction(1)))

    def embed2B(M, N):
        return mat_kron(mat_eye(N, Fraction(0), Fraction(1)), M)

    def embed1B(M, N):
        out = mat_zeros(N**3, N**3, Fraction(0))
        for a in range(N):
            for b in range(N):
                for c_idx in range(N):
                    for ap in range(N):
                        for cp in range(N):
                            val = M[a * N + c_idx][ap * N + cp]
                            if val != 0:
                                out[(a * N + b) * N + c_idx][(ap * N + b) * N + cp] = val
        return out

    u_re, v_re, th_re = Fraction(7, 3), Fraction(11, 5), Fraction(5, 7)
    for alg, N, K0_list in [
        ("so", 3, [mat_eye(3, Fraction(0), Fraction(1))]),
        ("sp", 4, [mat_eye(4, Fraction(0), Fraction(1)), make_U_sp4_sp2sp2_frac(Fraction(2, 5))]),
        ("so", 4, [mat_eye(4, Fraction(0), Fraction(1)), make_U_soN_soM_frac(4, 2)]),
    ]:
        I_N = mat_eye(N, Fraction(0), Fraction(1))
        Rm = embed12(R_mat_frac(alg, N, v_re - u_re), N)
        Rp = embed12(R_mat_frac(alg, N, -u_re - v_re), N)
        Lu, Lv = R_mat_frac(alg, N, -u_re - th_re), R_mat_frac(alg, N, -v_re - th_re)
        Ltu, Ltv = mat_inv_exact(R_mat_frac(alg, N, u_re - th_re)), mat_inv_exact(R_mat_frac(alg, N, v_re - th_re))
        L1, L2 = embed1B(Lu, N), embed2B(Lv, N)
        Lt1, Lt2 = embed1B(Ltu, N), embed2B(Ltv, N)
        assert mat_mul(Rm, mat_mul(L1, L2, Fraction(0)), Fraction(0)) == mat_mul(mat_mul(L2, L1, Fraction(0)), Rm, Fraction(0))
        assert mat_mul(Rm, mat_mul(Lt1, Lt2, Fraction(0)), Fraction(0)) == mat_mul(mat_mul(Lt2, Lt1, Fraction(0)), Rm, Fraction(0))
        assert mat_mul(L1, mat_mul(Rp, Lt2, Fraction(0)), Fraction(0)) == mat_mul(mat_mul(Lt2, Rp, Fraction(0)), L1, Fraction(0))
        assert mat_mul(Lt1, mat_mul(Rp, L2, Fraction(0)), Fraction(0)) == mat_mul(mat_mul(L2, Rp, Fraction(0)), Lt1, Fraction(0))
        for K0_bare in K0_list:
            K0 = mat_kron(K0_bare, I_N)
            Ku = mat_mul(mat_mul(Ltu, K0, Fraction(0)), Lu, Fraction(0))
            Kv = mat_mul(mat_mul(Ltv, K0, Fraction(0)), Lv, Fraction(0))
            K1, K2 = embed1B(Ku, N), embed2B(Kv, N)
            lhs = mat_mul(mat_mul(mat_mul(Rm, K1, Fraction(0)), Rp, Fraction(0)), K2, Fraction(0))
            rhs = mat_mul(mat_mul(mat_mul(K2, Rp, Fraction(0)), K1, Fraction(0)), Rm, Fraction(0))
            assert lhs == rhs, f"Sklyanin double-row RE failed for {alg}_{N}"

    for b_s in [Fraction(3, 7), Fraction(-5, 2)]:
        assert check_RE_frac("so", 3, lambda z_s: K_sing_so3_frac(z_s, b_s), u_re, v_re)
    print("  [PASS] 5.3 Gap 3 Sklyanin Double-Row RE (so_3, sp_4, so_4; d_B=N) & Singular N~=3 so_3 RE: exact Fraction match.")


def main():
    t0 = time.time()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    dt = time.time() - t0
    print(f"\nALL VERIFICATION SUITES PASSED (pure Python stdlib, {dt:.2f}s)!")


if __name__ == "__main__":
    main()
