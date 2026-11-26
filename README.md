# UNIV-EXTRACT-CERT-1.0

**Sharp Non-Commuting Operator Constants, Quantitative One-Shot Converse Sharpenings, and Constructive Lean 4.35.0 Formalization for Universal Quantum Randomness Extraction**

Author: **Lluis Eriksson** (with Google Antigravity assistance)  
Licenses: **MIT** (Lean 4 proofs, Python verifier, certificates, tests, figure scripts) / **CC-BY-4.0** (manuscript and figures)  
Target reference: Bartosz Regula and Hao-Chung Cheng, *Sharp one-shot bounds and optimal exponents of universal randomness extraction*, `arXiv:2611.33270v1` (24 Nov 2026).

## Main Contributions

1. **Theorem A (Exact Universal Sharp Constant $25/16$ for Half-Quadratic vs. Fully-Quadratic Quantum Hypothesis Testing):** Proves via the explicit spectral-clipping operator $\varphi(M_0) = \min(I, \frac{5}{4}M_0)$ and the exact Loewner perfect-square identity $\frac{25}{16}(I - M_0)^2 - (I - \frac{5}{4}M_0) = \frac{1}{16}(5M_0 - 3I)^2 \ge 0$ that $\square\mathrm{err}(A\|B) \le \underline{\mathrm{err}}(A\|B) \le \frac{25}{16}\,\square\mathrm{err}(A\|B)$ holds for **all** (possibly non-commuting) positive semidefinite operators $A, B \ge 0$ on any Hilbert space, improving the factor $2$ implied by $\underline{\mathrm{err}} \le \mathrm{err} \le 2\,\square\mathrm{err}$ and proved globally sharp at $A/B = 3/2$. Together with exact sharpness of $4/3$ ($\mathrm{err} \le \frac{4}{3}\underline{\mathrm{err}}$) and $2$ ($\mathrm{err} \le 2\,\square\mathrm{err}$), this completes the exact sharp constant triangle.
2. **Theorem B (Strict Quantitative Sharpening of the $4^*$-Universal One-Shot Leftover Hash Converse Constant for All Finite $|\mathcal{Z}| \ge 2$):** Exploits the exact fourth-moment diagonal sign flip $1 - 6p(1-p) \le 0$ for $|\mathcal{Z}| \in \{2,3,4\}$ and exact truncation norm $A(p) = (1-2p)^2 + \frac{1-p}{2}$ to prove $\mathbb{E}_f \frac{1}{2}\|\rho^f_{ZE} - \frac{1_Z}{|\mathcal{Z}|}\otimes\rho_E\|_1 \ge C_{\mathrm{sharp}}(p)\,\pi_{|\mathcal{Z}|/4}(X|E)_\rho$ with $C_{\mathrm{sharp}}(p) = \frac{1-p}{2\max(A(p), \sqrt{B(p)})} > \frac{1}{3}$ strictly for every finite $|\mathcal{Z}| = 1/p \ge 2$, featuring an exact rational regime transition at $p^* = 1/8$ ($A(1/8) = B(1/8) = 1$) and peaking at $C_{\mathrm{sharp}}(1/4) = C_{\mathrm{sharp}}(1/5) = 1/2$ (+50.0% over Regula & Cheng's $1/3$).
3. **Theorem C (Strict Sharpening and Scaling-Typo Repair of Strong-Converse Achievability for $2^*$- and $2$-Universal Hash Families):** Retains the dropped $|\mathcal{Z}| - 1$ factor in Lemma 19 (Eqs. 173 & 177 of `arXiv:2611.33270v1`) and repairs the scaling typo on p. 40 ($\frac{1}{4|\mathcal{Z}|} \to \frac{1}{2(|\mathcal{Z}|-1)}$), proving $\mathbb{E}_f\,\mathrm{err}(\rho^f_{ZE} \| \frac{1_Z}{|\mathcal{Z}|}\otimes\rho_E) \ge \frac{1}{2}\,\mathrm{err}(\rho_{XE} \| \frac{1_X}{|\mathcal{Z}|-1}\otimes\rho_E)$ ($2^*$-universal) and $\ge \frac{1}{2}\,\mathrm{err}(\rho_{XE} \| \frac{1_X}{2(|\mathcal{Z}|-1)}\otimes\rho_E) \ge \frac{|\mathcal{Z}|}{4(|\mathcal{Z}|-1)}\,\mathrm{err}(\rho_{XE} \| \frac{1_X}{|\mathcal{Z}|}\otimes\rho_E)$ ($2$-universal, strictly beating $1/4$ for all finite $|\mathcal{Z}| \ge 2$ and doubling to $1/2$ at $|\mathcal{Z}| = 2$).

## Verification & Reproduction

```bash
# 1. Build 22 constructive Lean 4.35.0 theorems (0 sorry, 0 Classical.choice, 0 warnings)
lake build

# 2. Verify all 16 canonical JSON certificates (AST-audited zero-float engine)
python src/univ_extract_verifier.py certificates

# 3. Execute full unit + adversarial forgery-rejection test suite
pytest -q
```
