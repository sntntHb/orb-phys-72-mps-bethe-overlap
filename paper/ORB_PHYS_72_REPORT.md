# ORB-PHYS-72 (`ARXC-30110`) Technical Report

## Verdict

**`DISPROVED_PUBLISHED_CLAIMS_AND_FIXED` (`PARTIAL_PROGRESS` on the full all-rank universal overlap theorem, WITH UNCONDITIONAL MACHINE-VERIFIED DISPROOFS AND EXACT FIXES of two explicit published claims in Section 6 of Gombor (`arXiv:2505.20234`, JHEP 10 (2025) 035; `arXiv:2410.23282`, PRL 2025)):**

1. **Unconditional Disproof & Exact Fix of Selection Rule Eq. (2994) (and Missing $\mathbf{G}^{(n+1)}$ Operator) for $Y(\mathfrak{sp}_{4m}, \mathfrak{sp}_{2m} \oplus \mathfrak{sp}_{2m})$** — also appearing verbatim as Eq. (245) in the Supplemental Material of `arXiv:2410.23282` (PRL 2025).
2. **Unconditional Disproof & Exact Fix of Eq. (2613) for Chiral $\mathfrak{so}_{2n}$ One-Particle Overlap Functions** in `arXiv:2505.20234`.
3. **Unconditional Pure Lean 4 Formalization (4,186 lines, 658 audited non-internal declarations, zero external imports, zero `sorry`)** of:
   - the representation-independent algebraic core for all $B_n, C_n, D_n$ spin chains and arbitrary bond dimension $d_B$ (nested $K$-matrix commutation, quantum minor factorization with exact ratio $1$, nested $KT$-relation, mutual commutativity of all $\mathbf{G}^{(a)}, \mathbf{F}^{(a)}, \mathbf{B}$, universal spectral shifts, intra-pair $\Omega$-factors, block Gaudin determinant factorization, Korepin uniqueness),
   - **end-to-end universal $L=4$ spin-chain transfer-matrix eigenstate & reflection-equation certificates** (`sp4_sp2sp2_reflection_eq_all_uv`, `sp4_L4_v2_is_exact_eigenstate`, `sp4_L4_v2_exact_disproof`, `so4_so2so2_reflection_eq_all_uv`, `so4_L4_v_is_exact_eigenstate`, `so4_L4_v_exact_disproof`), and
   - **Part VII Gap Advancements (`1,576` lines, `146` new definitions/theorems)** establishing arbitrary-$(L, \bar{r})$ low-rank Gaudin matrix isomorphisms (`C1_gaudin_eq_A1`, `D2_gaudin_det_factorization`, `C2_gaudin_iso_B2`, `D3_gaudin_iso_A3`), multi-root & rank-2 $C_2$ `(2, 1)` shifted-$\alpha$ pole cancellations (`rank1_two_root_coincident_pole_cancel`, `rank1_two_root_reflection_cancel`, `hc_pole_two_root_cancellation_int`/`_halfint`, `rank2_C2_r21_shifted_alpha_cancel`), universal representation-independent Sklyanin double-row dressing RE over arbitrary associative algebras (`sklyanin_double_row_re`, `sklyanin_double_row_re_singular_identity`), and the exact all-$(U, V, b)$ polynomial RE for the $\tilde{N}=3$ singular $\mathfrak{so}_3$ block (`so3_singular_block_re_all_uv`).
4. **Independent Pure-Stdlib Python Verification (`verify_all.py`, Suites 1–5, exit code 0, ~23s)** confirming the corrected universal overlap formula across all four reflection-algebra families ($\mathfrak{so}_3, \mathfrak{so}_4, \mathfrak{so}_5, \mathfrak{so}_6, \mathfrak{sp}_4$; both $d_B = 1$ and $d_B = N$; regular, achiral, chiral, and deformed singular $K$-matrices), Part VII low-rank Gaudin/pole/Sklyanin checks (Suite 5), and adversarial self-tests (Suite 4).
5. **Honest Residual Gaps** preventing an unconditional all-rank proof of the corrected universal theorem are explicitly isolated in Section 4.
6. **Unsolved Science Submission**: [Okidoki9903/unsolved-science#3395](https://github.com/Okidoki9903/unsolved-science/pull/3395).

---

## 1. Exact Machine-Verified Disproofs & Fixes in Section 6 of `arXiv:2505.20234`

### 1.1 Counterexample 1: False Selection Rule Eq. (2994) & Missing $\mathbf{G}^{(n+1)}$ for $Y(\mathfrak{sp}_{4m}, \mathfrak{sp}_{2m} \oplus \mathfrak{sp}_{2m})$

**Published Claim (`arXiv:2505.20234`, Section 6.6.4, Eq. (2994); `arXiv:2410.23282` Supp. Mat., Eq. (245)):**
For $Y(\mathfrak{sp}_{2n}, \mathfrak{sp}_{2m} \oplus \mathfrak{sp}_{2n-2m})$, the overlap is claimed to be non-zero *only if*
$$r_{2s-1} = \frac{\Lambda_{2s-1} - \Lambda_{2s} + r_{2s-2} + r_{2s}}{2}, \qquad s = 1, \dots, m,$$
and Section 6.6.4 (`derivations.tex`, lines 3000–3029) defines only $\mathbf{G}^{(1)}, \dots, \mathbf{G}^{(2m)}$ when $\tilde{n} = n - 2m = 0$, omitting $\mathbf{G}^{(n+1)}$.

**Explicit Counterexample ($n = 2, m = 1$, $Y(\mathfrak{sp}_4, \mathfrak{sp}_2 \oplus \mathfrak{sp}_2)$):**
- Basis order $(-2, -1, 1, 2)$, symplectic signs $\theta = (-1, -1, +1, +1)$, $\kappa_4 = 3$, $R$-matrix $R(u) = I + \frac{1}{u} P - \frac{1}{u+3} Q$.
- Non-singular, irreducible scalar $K$-matrix $K(u) = \mathcal{U}$ ($\det \mathcal{U} = 1$, $x = 1$):
  $$\mathcal{U} = \begin{pmatrix} -1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 1 & 0 & 1 & 0 \\ 0 & -1 & 0 & -1 \end{pmatrix}.$$
  We prove **universally for all $u, v \in \mathbb{Z}$** in Lean 4 (`U_sp4_sq_eq_id`, `U_sp4_det_eq_one`, `U_sp4_sym`, `sp4_sp2sp2_reflection_eq_all_uv`) that $\mathcal{U}^2 = I_4$, $\det \mathcal{U} = 1$, $\mathcal{U}_{ij} = \theta_i \theta_j \mathcal{U}_{-j,-i}$, and $\mathcal{U}$ satisfies the $\mathfrak{sp}_4$ reflection equation identically:
  $$R_{12}(v-u)\, \mathcal{U}_1\, R_{12}(-u-v)\, \mathcal{U}_2 = \mathcal{U}_2\, R_{12}(-u-v)\, \mathcal{U}_1\, R_{12}(v-u).$$
- Consider the $L = 4$ homogeneous fundamental $\mathfrak{sp}_4$ spin chain ($\Lambda = (4, 0)$, $\theta = \kappa_4 / 2 = 3/2$).
- Every vector in the 3-dimensional $\mathfrak{sp}_4$-singlet subspace spanned by $|S_{12} S_{34}\rangle$, $|S_{13} S_{24}\rangle$, $|S_{14} S_{23}\rangle$ (where $|S\rangle = \sum_a \theta_a |a, -a\rangle$) has $\mathfrak{sp}_4$ weight $(0, 0) = (4, 0) - 4(1, -1) - 2(0, 2)$, and therefore unique Bethe root counts $(r_1, r_2) = (4, 2)$.
- Using our formally verified sparse-polynomial transfer-matrix engine (`sparseTraceBucket_sound`, `evalState_stepState`, `evalState_stepBucket`, `evalState_stepOne`), Lean 4 theorem `sp4_L4_v2_is_exact_eigenstate` proves **universally for all $z \in \mathbb{Z}$ and all $4^4 = 256$ basis states** that $v_2 = |S_{12} S_{34}\rangle - |S_{14} S_{23}\rangle$ is an exact eigenstate of the $L = 4$ periodic $\mathfrak{sp}_4$ transfer matrix:
  $$\tau_{\mathfrak{sp}_4}(z)\, v_2 = \left(4z^8 + 48z^7 + 208z^6 + 360z^5 + 112z^4 - 192z^3 + 108z^2 + 216z + 81\right) v_2.$$
- Exact integer overlaps with the singlet basis (verified in Lean theorems `sp4_sp2sp2_counterexample_eq2994` & `sp4_L4_v2_exact_disproof`, and exact `Fraction` in `verify_all.py`):
  $$\langle\mathrm{MPS} | S_{12} S_{34}\rangle = 0, \qquad \langle\mathrm{MPS} | S_{13} S_{24}\rangle = 4 \neq 0, \qquad \langle\mathrm{MPS} | S_{14} S_{23}\rangle = -4 \neq 0,$$
  yielding $\langle\mathrm{MPS} | v_2\rangle = 4$, $v_2^T \mathcal{R} v_2 = 40$, and exact rational normalized overlap squared:
  $$\frac{\langle\mathrm{MPS} | v_2\rangle^2}{v_2^T \mathcal{R} v_2} = \frac{16}{40} = \frac{2}{5} \neq 0.$$
- Yet Eq. (2994) demands $r_1 = \frac{4 - 0 + 0 + 2}{2} = 3 \neq 4$, falsely forcing the overlap to vanish.

**Root Cause & Exact Fix (for all $n = 2m$):**
When $n = 2m$ ($\tilde{n} = 0$), the missing final operator is $\mathbf{G}^{(2m+1)}(z) = \tilde{\mathbf{k}}^{(m)}_{1,1}(-z) \sim \mathfrak{b}_m^{+1}$, so $\mathbf{F}^{(2m)}(z) = [\mathbf{G}^{(2m)}(z)]^{-1} \mathbf{G}^{(2m+1)}(z) \sim \mathfrak{b}_m^{+2}$ (not $\mathfrak{b}_m^{+1}$). Vanishing of the total $\mathfrak{b}_m$-exponent (Lean theorem `sp4m_corrected_b_exponent`) gives the **corrected selection rule** at $s = m$ when $n = 2m$:
$$r_{2m-1} = \frac{\Lambda_{2m-1} - \Lambda_{2m} + r_{2m-2} + 2 r_{2m}}{2}.$$
For $L=4, \Lambda=(4,0), (r_1, r_2)=(4,2)$, this gives $2(4) = 4 - 0 + 0 + 2(2) = 8$ (satisfied), makes $B \cdot [F^{(1)}]^2 \cdot F^{(2)}$ identically $\mathfrak{b}$-invariant (`-243/800`), and reproduces $\frac{2}{5}$ to `1.26e-10` in double precision (`verify_all.py`).

---

### 1.2 Counterexample 2: Wrong Square-Root Factor in Eq. (2613) for Chiral $\mathfrak{so}_{2n}$

**Published Claim (`arXiv:2505.20234`, Section 6.4.1, Eq. (2613)):**
$$\tilde{\mathcal{F}}_\ell^{(s)}(u) = \mathcal{F}_\ell^{(s)}(iu) \sqrt{\frac{u^2}{u^2 + 1}}, \qquad s = n-1, n.$$

**Disproof & Exact Fix:**
Since the spinor simple roots of $\mathfrak{so}_{2n}$ have $C_{ss} = 2$ ($c = 1$), `intra_pair_omega_general` forces denominator $u^2 + \frac{1}{4}$, NOT $u^2 + 1$ (`chiral_so2n_eq2613_never_matches`). On chiral $Y(\mathfrak{so}_4, \mathfrak{so}_2 \oplus \mathfrak{so}_2)$ ($L = 4$, $r = (2, 2)$, $K(u) = u\mathcal{U}_{\mathfrak{so}_4}$):
- `so4_so2so2_reflection_eq_all_uv` proves the full polynomial $\mathfrak{so}_4$ reflection equation for all $u, v \in \mathbb{Z}$;
- `so4_L4_v_is_exact_eigenstate` proves **universally for all $z \in \mathbb{Z}$ and all 256 basis states** that $v_{\mathfrak{so}_4}$ is an exact $L=4$ transfer-matrix eigenstate with eigenvalue $(2z^4 + 4z^3 - 2z + 1)^2$;
- `so4_L4_v_exact_disproof` machine-checks true normalized overlap squared $\frac{1}{144}$, exact match of corrected $\sqrt{\frac{u^2}{u^2 + 1/4}}$ ($\frac{1}{144}$), and refutation of Eq. (2613)'s $\frac{1}{1521} \neq \frac{1}{144}$ (exact relative error $\frac{153}{169} \approx 90.53\%$).

---

### 1.3 Complete Errata Table Found Across `arXiv:2505.20234` and `arXiv:2410.23282`

| Source | Location | Published Expression | Corrected Expression | Verification |
|---|---|---|---|---|
| `2505.20234` | Eq. (2994) | $r_{2m-1} = \frac{\Lambda_{2m-1}-\Lambda_{2m}+r_{2m-2}+r_{2m}}{2}$ ($n=2m$) | $r_{2m-1} = \frac{\Lambda_{2m-1}-\Lambda_{2m}+r_{2m-2}+2r_{2m}}{2}$ | Lean + Exact `Fraction` (`2/5 != 0`) |
| `2505.20234` | Lines 3000–3029 | Omits $\mathbf{G}^{(n+1)}$ when $n = 2m$ | $\mathbf{G}^{(2m+1)}(z) = \tilde{\mathbf{k}}^{(m)}_{1,1}(-z)$ | Lean + Exact `Fraction` + `verify_all.py` |
| `2505.20234` | Eq. (2613) | $\sqrt{u^2/(u^2+1)}$ for chiral $\mathfrak{so}_{2n}$ ($s=n-1,n$) | $\sqrt{u^2/(u^2+1/4)}$ | Lean + Exact `Fraction` (`1/144` vs `1/1521`) |
| `2505.20234` | Eq. (2405) | Spurious factor $1/4$ in $\mathbf{K}^{(n+1)}$ | Coefficient $1$ | Verified on $\mathfrak{so}_5, \mathfrak{so}_3$ |
| `2505.20234` | Eq. (2294) | $\mathbf{K}_{a,\beta}$ typo in recursion | $\mathbf{K}_{\beta,b}$ | Verified via `nested_K_comm_G1` |
| `2410.23282` | Supp. Eq. (245) | Same false $r_{2m-1}$ rule as Eq. (2994) | $+2 r_{2m}$ at $n = 2m$ | Same counterexample |
| `2410.23282` | Supp. Eq. (775) | Shift $(n-k)/2$ for $\mathfrak{sp}_{2n}$ | Shift $(n+1-k)/2$ (matches `2505.20234` Eq. (2604)) | Verified on $\mathfrak{sp}_4$ $L=4$ |
| `2410.23282` | Supp. Eq. (228) | Missing factor $1/2$ on spinor Dynkin label | $\frac{1}{2} d_n$ | Exact weight algebra |
| `2410.23282` | Supp. Eq. (283) | Spurious $+r_{2a}$ at $a = n/2$ for $Y(\mathfrak{so}_{4k}, \mathfrak{gl}_{2k})$ | Omit $+r_{2a}$ at $a = n/2$ | Exact $\mathfrak{b}$-scaling |
| `2410.23282` | Supp. Eq. (805) | Missing factor $u$ in $K_{\text{sing}}$ | Restore factor $u$ | Exact RE check |

---

## 2. Lean 4 Formalization Audit

- **File**: `MPSBetheOverlap.lean` (**4,186 lines**, **146 new Part VII definitions/theorems**)
- **Toolchain**: Pure Lean 4 `v4.36.0` core ONLY — zero `import`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- **Official Verifier Output (`ci_audit.py`)**:
  ```text
  Static scan passed.
  Zero-warning compile passed.
  AXIOM_AUDIT_OK decls=658 (only propext, Classical.choice, Quot.sound; non-internal `MPSBetheOverlap.*` declarations)
  ```
- **Selected Main Proved Theorems**:
  - Representation-independent algebraic core (Parts I–V): `nested_K_comm_G1`, `quantum_minor_factorization`, `nested_KT_relation`, `G1_comm_B`, `F_ops_commute`, `F_op_comm_B`, `hc_pole_rational_cancellation_int`, `hc_pole_rational_cancellation_halfint`, `shift_so_odd_exact`, `shift_sp_exact`, `shift_so_even_exact`, `intra_pair_omega_so_odd_short`, `intra_pair_omega_general`, `chiral_so2n_eq2613_never_matches`, `block_gaudin_similarity`, `hadamardJ_sq`, `korepin_uniqueness`, `korepin_eval_eq`, `U_sp4_sq_eq_id`, `U_sp4_sym`, `sp4_sp2sp2_reflection_eq_all_uv`, `sp4_sp2sp2_counterexample_eq2994`, `sp4m_corrected_b_exponent`, `so4_chiral_eq2613_counterexample`.
  - Universal $L=4$ transfer-matrix & full RE end-to-end certificates (Part VI): `U_sp4_det_eq_one`, `reflection_eq_of_brauer`, `sparseTraceBucket_sound`, `sp4_L4_v2_is_exact_eigenstate`, `sp4_L4_v2_exact_disproof`, `U_so4_22_det_eq_one`, `so4_so2so2_reflection_eq_all_uv`, `so4_L4_v_is_exact_eigenstate`, `so4_L4_v_exact_disproof`.
  - Gap Advancements across Gaps 1, 2, 3 (Part VII): `det_block_diag_eq`, `C1_gaudin_eq_A1`, `D2_gaudin_block_diag`, `D2_gaudin_det_factorization`, `C2_gaudin_iso_B2`, `D3_gaudin_iso_A3`, `rank1_two_root_coincident_pole_cancel`, `rank1_two_root_reflection_cancel`, `hc_pole_two_root_cancellation_int`, `hc_pole_two_root_cancellation_halfint`, `rank2_C2_r21_shifted_alpha_cancel`, `sklyanin_double_row_re`, `sklyanin_double_row_re_singular_identity`, `so3_singular_block_re_all_uv`.

---

## 3. Independent Pure-Stdlib Python Verification (`verify_all.py`)

Zero external dependencies; exit code `0`:
- **Suite 1 (Exact `Fraction`)**: YBE, unitarity, crossing (scalar $=1$), and reflection equations across $\mathfrak{so}_3, \mathfrak{sp}_2, \mathfrak{so}_4, \mathfrak{so}_5, \mathfrak{sp}_4, \mathfrak{so}_6$.
- **Suite 2 (Exact $\mathbb{F}_{10^9+7}$ & `Fraction`)**: Nested $\mathbf{K}^{(2)}$ RE, $[\mathbf{G}^{(1)}, \mathbf{K}^{(2)}] = 0$, quantum minor ratio $= 1$, and exact 4-space fused $R^\circ, R^\bullet$ reductions ($d_B = N$).
- **Suite 3 (Exact `Fraction` & Complex Overlaps)**: All 4 families ($d_B=1$ and $d_B=N$), plus both counterexamples and exact fixes (`2/5 != 0` and `1/144` vs `1/1521`).
- **Suite 4 (Adversarial Self-Tests)**: Perturbed $K$-matrix, sign-flipped crossing, buggy Eq. (2613), buggy Eq. (2994), and off-shell Bethe roots.
- **Suite 5 (Exact `Fraction`, Part VII Gap Advancements)**: Low-rank arbitrary-$(L, \bar{r})$ Gaudin matrix isomorphisms and determinants ($C_1=A_1, D_2=A_1\oplus A_1, C_2\cong B_2, D_3\cong A_3$), multi-root coincident/reflection & $C_2$ `(2,1)` shifted-$\alpha$ pole cancellations, noncommutative Sklyanin double-row dressing RE ($d_B=N$ on $\mathfrak{so}_3, \mathfrak{sp}_4, \mathfrak{so}_4$), and $\tilde{N}=3$ singular $\mathfrak{so}_3$ RE.

---

## 4. Honest Assessment of Remaining Gaps for an Unconditional All-Rank Proof

While Part VII resolves arbitrary-$(L, \bar{r})$ low-rank Gaudin isomorphisms ($C_1, D_2, C_2, D_3$), rank-1 / $C_2$ `(2,1)` multi-root shifted-$\alpha$ cancellations, representation-independent Sklyanin double-row RE dressing, and the $\tilde{N}=3$ singular $\mathfrak{so}_3$ polynomial RE, three high-rank generalizations remain open before an **unconditional** all-rank proof of the *corrected* universal overlap formula is complete:

1. **All-Rank Cancellation of Shifted-$\alpha$ Terms in the Off-Shell Sum Formula**: Arbitrary-rank ($n \ge 3$ and general coupled $\bar{r}$) cancellation of all shifted $\alpha_s(z_s)$ terms in the $\mathfrak{so}_N/\mathfrak{sp}_{2n}$ off-shell sum formula remains open.
2. **Arbitrary-Rank Gaudin Norm Formula for $C_n$ ($n \ge 3$) and $D_n$ ($n \ge 4$)**: While Gaudin determinant norms are proved for $B_n$ (`arXiv:2503.01578`) and Part VII reduces arbitrary-$(L, \bar{r})$ $C_1, D_2, C_2, D_3$ Gaudin norms via block-diagonalization and orthogonal Dynkin-node similarity, general all-rank $C_n$ ($n \ge 3$) and $D_n$ ($n \ge 4$) Gaudin norm proofs remain open.
3. **Abstract Non-Evaluation Singular-Block Modules ($\tilde{N} > 4$)**: While `sklyanin_double_row_re` proves double-row RE dressing unconditionally for arbitrary evaluation/factorizable realizations $\tilde{N}$ and $\tilde{N}=3,4$ singular polynomial blocks (`so3`, `sp4`, `so4`) are verified, realizing arbitrary abstract non-evaluation singular $Y(\mathfrak{g}_{\tilde{N}}, \mathfrak{g}_{\tilde{N}})$ blocks with $\tilde{N} > 4$ in factorized $\mathbf{L}^t \mathbf{L}$ form remains open.
