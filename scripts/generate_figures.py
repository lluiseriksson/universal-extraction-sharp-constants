"""Generate 3 publication-quality figures for UNIV-EXTRACT-CERT-1.0."""

from __future__ import annotations

import json
import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.linewidth": 0.9,
})


def fig1_sharp_triangle() -> None:
    """Figure 1: Theorem A — Exact sharp constant triangle (25/16, 4/3, 2) & spectral clipping witness."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.2), dpi=300)

    # Panel (a): Ratios hq/sq, err/hq, err/sq vs t = a/b in [0.05, 4.0]
    t = np.linspace(0.05, 4.0, 500)
    err = np.minimum(t, 1.0)
    hq = np.where(t <= 2.0, t - 0.25 * t * t, 1.0)
    sq = t / (t + 1.0)

    ax1.plot(t, err / sq, "-", color="#1f5aa6", lw=2.0, label=r"$\mathrm{err}/\mathrm{err}_{\mathrm{sq}} \leq 2$ (max at $t=1$)")
    ax1.plot(t, hq / sq, "-", color="#d62728", lw=2.3, label=r"$\mathrm{err}_{\mathrm{hq}}/\mathrm{err}_{\mathrm{sq}} \leq \frac{25}{16}$ (Thm. A, max at $t=\frac{3}{2}$)")
    ax1.plot(t, err / hq, "--", color="#2ca02c", lw=2.0, label=r"$\mathrm{err}/\mathrm{err}_{\mathrm{hq}} \leq \frac{4}{3}$ (max at $t=1$)")

    ax1.axhline(25 / 16, color="#d62728", lw=1.0, ls=":", alpha=0.8)
    ax1.axhline(4 / 3, color="#2ca02c", lw=1.0, ls=":", alpha=0.8)
    ax1.axhline(2.0, color="#1f5aa6", lw=1.0, ls=":", alpha=0.8)

    ax1.scatter([1.5], [25 / 16], s=55, color="#d62728", edgecolor="black", zorder=6)
    ax1.annotate(r"Sharp $\frac{25}{16}=1.5625$" + "\n(C01, $a/b=3/2$)", (1.5, 25 / 16),
                 xytext=(2.05, 1.66), fontsize=8.2, weight="bold", color="#d62728",
                 arrowprops=dict(arrowstyle="->", lw=0.95, color="#d62728"))
    ax1.scatter([1.0, 1.0], [2.0, 4 / 3], s=48, color=["#1f5aa6", "#2ca02c"], edgecolor="black", zorder=6)
    ax1.annotate(r"C02: $\frac{4}{3}$", (1.0, 4 / 3), xytext=(0.35, 1.18), fontsize=8.2, weight="bold", color="#2ca02c",
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#2ca02c"))

    ax1.set_xlim(0.05, 4.0)
    ax1.set_ylim(0.95, 2.15)
    ax1.set_xlabel(r"Density ratio $t = a / b$")
    ax1.set_ylabel(r"Exact error ratio")
    ax1.set_title(r"(a) Exact Sharp Constant Triangle $(25/16,\; 4/3,\; 2)$")
    ax1.legend(loc="lower right", frameon=True, fontsize=7.6)
    ax1.grid(alpha=0.25)

    # Panel (b): Spectral-clipping operator proof phi(u) = min(1, 5u/4) on u in [0, 1]
    u = np.linspace(0.0, 1.0, 400)
    lhs_clip = 1.0 - np.minimum(1.0, 1.25 * u)
    rhs_quad = (25 / 16) * (1.0 - u) ** 2
    slack = rhs_quad - lhs_clip

    ax2.plot(u, rhs_quad, "-", color="#1f5aa6", lw=2.2, label=r"$\frac{25}{16}(1-u)^2$")
    ax2.plot(u, lhs_clip, "--", color="#d62728", lw=2.2, label=r"$1 - \varphi(u) = (1 - \frac{5}{4}u)_+$")
    ax2.fill_between(u, lhs_clip, rhs_quad, color="#dceaf7", alpha=0.6, label=r"Exact slack $\frac{(5u-3)^2}{16} \geq 0$ ($u \leq \frac{4}{5}$)")
    ax2.scatter([0.6], [0.25], s=55, color="#d62728", edgecolor="black", zorder=6)
    ax2.annotate(r"Tangent touch $u = \frac{3}{5}$" + "\n(zero slack!)", (0.6, 0.25),
                 xytext=(0.56, 0.72), fontsize=8.2, weight="bold", color="#d62728",
                 arrowprops=dict(arrowstyle="->", lw=0.95, color="#d62728"))
    ax2.axvline(0.8, color="#666666", lw=1.0, ls=":")
    ax2.text(0.81, 1.05, r"Clip $u=\frac{4}{5}$", fontsize=8, color="#444444")

    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(-0.04, 1.62)
    ax2.set_xlabel(r"Eigenvalue $u \in [0, 1]$ of Bures PGM $M_0$")
    ax2.set_ylabel(r"Spectral function value")
    ax2.set_title(r"(b) Non-Commuting Operator Proof $\varphi(M_0)=\min(I,\frac{5}{4}M_0)$")
    ax2.legend(loc="upper right", frameon=True, fontsize=7.8)
    ax2.grid(alpha=0.25)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig1_sharp_constant_triangle.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def fig2_4star_converse_sharpening() -> None:
    """Figure 2: Theorem B — Sharpened 4*-universal converse constant C_sharp(1/|Z|) vs 1/3."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.2), dpi=300)

    # Panel (a): C_sharp(p) vs p = 1/|Z| in (0, 1/2] with integer markers |Z| = 2..32
    p_grid = np.linspace(0.005, 0.5, 600)
    A = (1.0 - 2.0 * p_grid) ** 2 + 0.5 * (1.0 - p_grid)
    B = np.maximum(0.0, 1.0 - 6.0 * p_grid * (1.0 - p_grid)) + 0.75 * (1.0 - p_grid)
    M = np.maximum(A, np.sqrt(B))
    C = (1.0 - p_grid) / (2.0 * M)

    ax1.axvspan(0.125, 0.5, color="#fde2d2", alpha=0.45, label=r"$\sqrt{B(p)}$ regime ($|\mathcal{Z}| \leq 7$)")
    ax1.axvspan(0.0, 0.125, color="#dceaf7", alpha=0.55, label=r"$A(p)$ rational regime ($|\mathcal{Z}| \geq 8$)")
    ax1.plot(p_grid, C, "-", color="#1f5aa6", lw=2.3, label=r"Theorem B: $C_{\mathrm{sharp}}(p)$")
    ax1.axhline(1.0 / 3.0, color="#d62728", lw=1.8, ls="--", label="Regula–Cheng: $1/3 \\approx 0.3333$")
    ax1.axvline(0.125, color="#555555", lw=1.1, ls=":")

    z_marks = [2, 3, 4, 5, 8, 16]
    for z in z_marks:
        pz = 1.0 / z
        Az = (1.0 - 2.0 * pz) ** 2 + 0.5 * (1.0 - pz)
        Bz = max(0.0, 1.0 - 6.0 * pz * (1.0 - pz)) + 0.75 * (1.0 - pz)
        Cz = (1.0 - pz) / (2.0 * max(Az, math.sqrt(Bz)))
        col = "#d62728" if z in (4, 5) else "#1f5aa6"
        ax1.scatter([pz], [Cz], s=48, color=col, edgecolor="black", zorder=6)

    ax1.annotate(r"Peak $C=\frac{1}{2}$ (+50%!)" + "\n" + r"$|\mathcal{Z}| \in \{4, 5\}$ (C06, C07)",
                 (0.25, 0.50), xytext=(0.275, 0.515), fontsize=8.0, weight="bold", color="#d62728",
                 arrowprops=dict(arrowstyle="->", lw=0.95, color="#d62728"))
    ax1.annotate(r"Transition $p^*=\frac{1}{8}$" + "\n" + r"$C=\frac{7}{16}$ (C08)",
                 (0.125, 7 / 16), xytext=(0.025, 0.485), fontsize=8.0, weight="bold", color="#1a3b5c",
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#1a3b5c"))
    ax1.annotate(r"$|\mathcal{Z}|=2$" + "\n" + r"$1/\sqrt{6}$ (C05)",
                 (0.5, 1.0 / math.sqrt(6)), xytext=(0.38, 0.375), fontsize=7.8, weight="bold", color="#1f5aa6",
                 arrowprops=dict(arrowstyle="->", lw=0.85, color="#1f5aa6"))

    ax1.set_xlim(0.0, 0.52)
    ax1.set_ylim(0.31, 0.565)
    ax1.set_xlabel(r"Inverse output alphabet size $p = 1/|\mathcal{Z}|$")
    ax1.set_ylabel(r"Certified one-shot converse constant")
    ax1.set_title(r"(a) Sharp $4^*$-Universal Converse $C_{\mathrm{sharp}}(p) > 1/3$")
    ax1.legend(loc="lower left", frameon=True, fontsize=7.4)
    ax1.grid(alpha=0.25)

    # Panel (b): Explicit finite-field GF(q) degree-3 4*-universal family verification (C10, C11, C12)
    cert_files = [
        ("C10\nGF(3)\n(81 hashes)", "C10_mode3_gf3_4star_hash_family.json"),
        ("C11\nGF(4)\n(256 hashes)", "C11_mode3_gf4_4star_hash_family.json"),
        ("C12\nGF(5)\n(625 hashes)", "C12_mode3_gf5_4star_hash_family.json"),
    ]
    labels, rc_lbs, sharp_lbs, actuals, ubs = [], [], [], [], []
    for lbl, fname in cert_files:
        d = json.loads((ROOT / "certificates" / fname).read_text(encoding="utf-8"))
        q = d["field_q"]
        pz = 1.0 / q
        Az = (1.0 - 2.0 * pz) ** 2 + 0.5 * (1.0 - pz)
        Bz = max(0.0, 1.0 - 6.0 * pz * (1.0 - pz)) + 0.75 * (1.0 - pz)
        Cz = (1.0 - pz) / (2.0 * max(Az, math.sqrt(Bz)))
        pi_mid = 0.5 * (d["claimed_pi_lo"][0] / d["claimed_pi_lo"][1] + d["claimed_pi_hi"][0] / d["claimed_pi_hi"][1])
        avg_td = d["claimed_expected_trace_dist"][0] / d["claimed_expected_trace_dist"][1]
        labels.append(lbl)
        rc_lbs.append(pi_mid / 3.0)
        sharp_lbs.append(Cz * pi_mid)
        actuals.append(avg_td)
        ubs.append(pi_mid)

    x = np.arange(len(labels))
    w = 0.19
    ax2.bar(x - 1.5 * w, rc_lbs, w, color="#aaaaaa", edgecolor="black", lw=0.7, label="Regula–Cheng $\\frac{1}{3}\\pi_{|\\mathcal{Z}|/4}$")
    ax2.bar(x - 0.5 * w, sharp_lbs, w, color="#d62728", edgecolor="black", lw=0.7, label=r"Thm. B $C_{\mathrm{sharp}}\pi_{|\mathcal{Z}|/4}$")
    ax2.bar(x + 0.5 * w, actuals, w, color="#1f5aa6", edgecolor="black", lw=0.7, label=r"Exact $\mathbb{E}_f\Delta_f$ (GF($q$))")
    ax2.bar(x + 1.5 * w, ubs, w, color="#2ca02c", edgecolor="black", lw=0.7, label=r"LHL upper $\pi_{|\mathcal{Z}|/4}$")

    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=8.5)
    ax2.set_ylim(0.0, 0.96)
    ax2.set_ylabel(r"Trace-distance error / bound")
    ax2.set_title(r"(b) Exact Enumeration of Explicit $4^*$-Universal Families")
    ax2.legend(loc="upper right", frameon=True, fontsize=7.4)
    ax2.grid(axis="y", alpha=0.25)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig2_four_star_converse_sharpening.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def fig3_strong_converse_sharpening() -> None:
    """Figure 3: Theorem C — Strong-converse achievability sharpening for 2*- and 2-universal families."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1), dpi=300)

    # Panel (a): Universal 2-universal strong-converse prefactor |Z|/(4(|Z|-1)) vs Regula-Cheng 1/4
    zs = np.arange(2, 17)
    pref = zs / (4.0 * (zs - 1.0))
    ax1.plot(zs, pref, "o-", color="#1f5aa6", lw=2.2, ms=6, label=r"Theorem C: $\frac{|\mathcal{Z}|}{4(|\mathcal{Z}|-1)}$")
    ax1.axhline(0.25, color="#d62728", lw=1.8, ls="--", label="Regula–Cheng Lemma 19: $\\frac{1}{4}$")
    ax1.fill_between(zs, 0.25, pref, color="#dceaf7", alpha=0.65, label="Strict finite-alphabet gain")
    ax1.scatter([2, 3], [0.5, 0.375], s=60, color="#d62728", edgecolor="black", zorder=6)
    ax1.annotate(r"$|\mathcal{Z}|=2$: $2\times$ gain ($\frac{1}{2}$ vs $\frac{1}{4}$)" + "\n(C15)",
                 (2, 0.5), xytext=(4.2, 0.46), fontsize=8.2, weight="bold", color="#d62728",
                 arrowprops=dict(arrowstyle="->", lw=0.95, color="#d62728"))
    ax1.annotate(r"$|\mathcal{Z}|=3$: $+50\%$ ($\frac{3}{8}$)" + "\n(C16)",
                 (3, 0.375), xytext=(5.5, 0.365), fontsize=8.0, weight="bold", color="#1a3b5c",
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#1a3b5c"))

    ax1.set_xlim(1.5, 16.5)
    ax1.set_ylim(0.21, 0.54)
    ax1.set_xlabel(r"Output alphabet size $|\mathcal{Z}|$")
    ax1.set_ylabel(r"$2$-universal strong-converse factor")
    ax1.set_title(r"(a) $2$-Universal Strong-Converse Prefactor Gain")
    ax1.legend(loc="upper right", frameon=True, fontsize=7.8)
    ax1.grid(alpha=0.25)

    # Panel (b): Certified exact bounds on C13-C16 (RC lower, Thm C lower, exact E_f err)
    cert_specs = [
        ("C13\n2*-univ\nGF(3)", "C13_thmC_2star_gf3_strong_converse.json"),
        ("C14\n2*-univ\nGF(4)", "C14_thmC_2star_gf4_strong_converse.json"),
        ("C15\n2-univ\n|Z|=2", "C15_thmC_2univ_binary_doubling_bound.json"),
        ("C16\n2-univ\n|Z|=3", "C16_thmC_2univ_ternary_strict_gain.json"),
    ]
    lbls, rc_v, tc_v, act_v = [], [], [], []
    for lbl, fname in cert_specs:
        d = json.loads((ROOT / "certificates" / fname).read_text(encoding="utf-8"))
        lbls.append(lbl)
        rc_v.append(d["claimed_rc_lb"][0] / d["claimed_rc_lb"][1])
        tc_v.append(d["claimed_thmC_lb"][0] / d["claimed_thmC_lb"][1])
        act_v.append(d["claimed_expected_err"][0] / d["claimed_expected_err"][1])

    x = np.arange(len(lbls))
    w = 0.25
    ax2.bar(x - w, rc_v, w, color="#aaaaaa", edgecolor="black", lw=0.7, label="Regula–Cheng Lemma 19")
    ax2.bar(x, tc_v, w, color="#d62728", edgecolor="black", lw=0.7, label=r"Theorem C (sharpened)")
    ax2.bar(x + w, act_v, w, color="#1f5aa6", edgecolor="black", lw=0.7, label=r"Exact $\mathbb{E}_f\,\mathrm{err}(\rho^f \| u_Z)$")

    ax2.set_xticks(x)
    ax2.set_xticklabels(lbls, fontsize=8.3)
    ax2.set_ylim(0.0, 1.18)
    ax2.set_ylabel(r"Strong-converse error / lower bound")
    ax2.set_title("(b) Certified Strong-Converse Gains (C13–C16)")
    ax2.legend(loc="upper right", frameon=True, fontsize=7.6)
    ax2.grid(axis="y", alpha=0.25)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig3_strong_converse_sharpening.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    fig1_sharp_triangle()
    fig2_4star_converse_sharpening()
    fig3_strong_converse_sharpening()
    print("Generated all 3 P95 figures in", FIG_DIR)
