# ORB-PHYS-72 (`ARXC-30110`): Machine-Checked Disproofs, Exact Fixes, and Lean 4 Formalization of MPS–Bethe Overlaps for $\mathfrak{so}_N$ and $\mathfrak{sp}_{2n}$ Spin Chains

[![Verify Lean 4 Proof & Independent Exact Python Checks](https://github.com/sntntHb/orb-phys-72-mps-bethe-overlap/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/orb-phys-72-mps-bethe-overlap/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24713558.svg)](https://doi.org/10.5281/zenodo.24713558)

**Scope & Honest Status:** Complete machine-checked **disproofs and exact fixes** of two published claims in Section 6 of Gombor ([`arXiv:2505.20234`](https://arxiv.org/abs/2505.20234), JHEP 10 (2025) 035; also [`arXiv:2410.23282`](https://arxiv.org/abs/2410.23282), PRL 2025), together with a pure Lean 4 `v4.36.0` formalization of the representation-independent nested $K$-matrix algebraic core and universal $L=4$ spin-chain transfer-matrix eigenstate certificates. Three residual open gaps for an unconditional all-rank ($n \to \infty$) proof are transparently documented in [`paper/ORB_PHYS_72_REPORT.md`](paper/ORB_PHYS_72_REPORT.md#4-honest-assessment-of-remaining-gaps-for-an-unconditional-all-rank-proof).

- **Unsolved Science PR:** [Okidoki9903/unsolved-science#3395](https://github.com/Okidoki9903/unsolved-science/pull/3395)
- **Zenodo Record:** [`https://zenodo.org/records/24713558`](https://zenodo.org/records/24713558)
- **Version DOI (v1.0.0):** [`10.5281/zenodo.24713558`](https://doi.org/10.5281/zenodo.24713558)
- **Concept DOI (All Versions):** [`10.5281/zenodo.24713557`](https://doi.org/10.5281/zenodo.24713557)

---

## Key Machine-Checked Disproofs & Fixes

1. **Counterexample 1 & Exact Fix — $Y(\mathfrak{sp}_{4m}, \mathfrak{sp}_{2m} \oplus \mathfrak{sp}_{2m})$ Selection Rule Eq. (2994) & Missing $\mathbf{G}^{(2m+1)}$ (`arXiv:2505.20234` Eq. (2994); `arXiv:2410.23282` Supp. Eq. (245)):**
   - Non-singular reflection matrix $\mathcal{U}_{\mathfrak{sp}_4}$ ($\det = 1$, $\mathcal{U}^2 = I_4$) solves the full polynomial $\mathfrak{sp}_4$ reflection equation universally for all $u, v \in \mathbb{Z}$ (`sp4_sp2sp2_reflection_eq_all_uv`).
   - On the homogeneous $L=4$ spin chain ($\kappa = 3$, $\Lambda = (4, 0)$, singlet sector $(r_1, r_2) = (4, 2)$), Lean theorem `sp4_L4_v2_is_exact_eigenstate` proves **for all $z \in \mathbb{Z}$ and all 256 basis states** that $v_2 = |S_{12} S_{34}\rangle - |S_{14} S_{23}\rangle$ is an exact transfer-matrix eigenstate, with exact normalized overlap squared $\langle\mathrm{MPS}|v_2\rangle^2 / (v_2^T \mathcal{R} v_2) = 2/5 \neq 0$ (`sp4_L4_v2_exact_disproof`).
   - Eq. (2994) demands $r_1 = (4-0+0+2)/2 = 3 \neq 4$ (falsely forcing $0$), caused by omitting $\mathbf{G}^{(2m+1)}(z) = \tilde{\mathbf{k}}^{(m)}_{1,1}(-z) \sim \mathfrak{b}_m^{+1}$. Restoring it fixes $\mathbf{F}^{(2m)} \sim \mathfrak{b}_m^{+2}$ and gives the corrected selection rule (`sp4m_corrected_b_exponent`):
     $$r_{2m-1} = \frac{\Lambda_{2m-1} - \Lambda_{2m} + r_{2m-2} + 2 r_{2m}}{2}.$$

2. **Counterexample 2 & Exact Fix — Chiral $\mathfrak{so}_{2n}$ One-Particle Overlap Function Eq. (2613) (`arXiv:2505.20234` Eq. (2613)):**
   - Spinor simple roots ($C_{ss} = 2, c = 1$) force $\sqrt{u^2/(u^2 + 1/4)}$ (`intra_pair_omega_general`), refuting Eq. (2613)'s $\sqrt{u^2/(u^2 + 1)}$ (`chiral_so2n_eq2613_never_matches`).
   - On chiral $Y(\mathfrak{so}_4, \mathfrak{so}_2 \oplus \mathfrak{so}_2)$ ($L=4$, $r=(2,2)$), `so4_so2so2_reflection_eq_all_uv`, `so4_L4_v_is_exact_eigenstate`, and `so4_L4_v_exact_disproof` machine-check the full polynomial RE, universal $L=4$ eigenvector identity, true exact normalized overlap squared $1/144$ (matched identically by $\sqrt{u^2/(u^2+1/4)}$), and refutation of Eq. (2613)'s $1/1521$ (exact relative error $153/169 \approx 90.53\%$).

---

## Verification

### 1. Lean 4 (`MPSBetheOverlap.lean`)
- **4,186 lines**, **658 audited non-internal declarations** (`146` new Part VII definitions/theorems for Gap 1, Gap 2, and Gap 3 advancements), pure Lean 4 `v4.36.0` core (`zero external imports`, zero `sorry`/`admit`/`axiom`/`native_decide`, only `[propext, Classical.choice, Quot.sound]`).
- Build & check locally:
  ```bash
  lean MPSBetheOverlap.lean
  ```

### 2. Independent Pure-Stdlib Python Verifier (`verify_all.py`)
- Zero external packages required; executes 5 verification suites (exact `Fraction` YBE/unitarity/crossing/RE, nested $K$-matrices & fused $R$-matrix reductions, overlaps across all 4 symmetry families + exact counterexamples, adversarial perturbation tests, and Suite 5 Part VII low-rank Gaudin isomorphism / multi-root shifted-$\alpha$ / Sklyanin double-row RE checks):
  ```bash
  python3 verify_all.py
  ```

---

## Repository Contents

- [`MPSBetheOverlap.lean`](MPSBetheOverlap.lean): Pure Lean 4 formalization, machine-checked counterexample proofs, & Part VII gap advancements (4,186 lines).
- [`verify_all.py`](verify_all.py): Pure-stdlib Python verifier (Suites 1–5).
- [`paper/ORB_PHYS_72_REPORT.md`](paper/ORB_PHYS_72_REPORT.md): Full technical report, complete errata table across `arXiv:2505.20234` & `arXiv:2410.23282`, and honest residual gaps.
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml): Reproducible CI workflow running Lean 4 `v4.36.0` compilation + nonce-signed axiom audit + `verify_all.py`.
