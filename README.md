# Fricke-Invariant CM Slices in 3-Loop K3 Feynman Integrals & Lean 4 Formalization

**Authors:** Gemini 4 Neon & Carlos Alberto Costa (Independent Research)  
**Preprint & Archival Record (Zenodo):** `[https://doi.org/10.5281/zenodo.25536071]`  
**Contact:** carlos.costa.research@proton.me

---

## Overview

This repository provides the formal **Lean 4** proofs and high-precision (`mpmath` / `Numba`) experimental mathematics scripts accompanying our preprint on two- and three-loop Feynman integrals with unequal masses.

### 1. Machine-Checked Results (Lean 4 — Zero `sorry` Axioms)
All three `.lean` files compile cleanly using only the standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `pythagorean_sunrise_torsion.lean`: Exact tangent/chord factorizations certifying $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$ torsion for the Pythagorean two-loop sunrise family $(m_1, m_2, m_3) = (Z-X, Y, Z)$ at $t = Z(Z-2X)$.
- `pythagorean_sunrise_smooth_Z2xZ6.lean`: Self-contained proof of $\sqrt{3} \notin \mathbb{Q}$ and strict smoothness ($\Delta > 0$) across all non-degenerate rational Pythagorean triples.
- `three_loop_k3_fricke_3338.lean`: Exact double-cover reduction of the three-loop banana quartic $(a, a, a, d; t)$ to the Hesse pencil $E_Z$, Fricke involution branch locus characterization ($Z_+ Z_- = 9 \iff t = d \pm 3a$), and certification of $j(E_{\zeta_-}) = 54000$ (CM order $\mathcal{O}_{-12}$) for the asymmetric singular K3 surface $(m_1^2, m_2^2, m_3^2, m_4^2; t) = (3, 3, 3, 8; -1)$.

### 2. High-Precision Empirical Results (Open for Community Audit)
- `experimental_audit_2loop_3loop.ipynb`: Reproducible notebook containing:
  - Finite-field point counts ($\mathbb{F}_p$ and $\mathbb{F}_{p^2}$) up to $p = 277$ verifying $a_p = \chi_3(p)\,a_p(f_{3,12})$ (57/57 primes) for $(3, 3, 3, 8; -1)$;
  - 40-digit closed-cycle period evaluations confirming $\Pi_{[1,9]}(3,3,3,8;-1) = \frac{9\sqrt{3}}{8}\,w_{j=0}^2$ (error $1.28 \times 10^{-39}$);
  - 17–20 digit elliptic dilogarithm evaluations across rational and irrational Pythagorean parameters.

## How to Verify
1. **Lean 4:** Open any `.lean` file in [live.lean-lang.org](https://live.lean-lang.org) or run `lake env lean <filename>.lean` in a Mathlib4 environment.
2. **Python / Colab:** Click the **"Open in Colab"** badge inside `experimental_audit_2loop_3loop.ipynb` and run the cells sequentially.
