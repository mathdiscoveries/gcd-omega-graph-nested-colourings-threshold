#!/usr/bin/env python3
"""Generate all 4 publication-grade 300-DPI figures for gcd-omega-graph-nested-colourings-threshold Draft 3."""
from __future__ import annotations

import json
import math
from collections import Counter
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from matplotlib.patches import FancyBboxPatch
import numpy as np

FIG_DIR = Path(__file__).resolve().parent
# The k = 8 certificates are read only from the draft's own SHA-256-pinned
# lean-inputs/ copies (the same files compute.py pins), so the script runs
# unchanged inside the unpacked checker archive.
CERT_DIR = FIG_DIR.parent / "lean-inputs"
for _name in ("nested-k8-n8959.json", "proper12-k8-n8960.json"):
    if not (CERT_DIR / _name).is_file():
        raise FileNotFoundError(f"Certificate file not found: lean-inputs/{_name}")

NAVY = "#16324F"
TEAL = "#1B7A78"
CORAL = "#C84B31"
GOLD = "#C88A1E"
SLATE = "#4A5A6A"
LIGHT_TEAL = "#E8F4F3"
LIGHT_CORAL = "#FDEEEB"
LIGHT_GOLD = "#FDF5E6"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "axes.edgecolor": "#475569",
    "axes.linewidth": 0.9,
    "savefig.dpi": 300,
})


def omega(n: int) -> int:
    c = 0
    d = 2
    while d * d <= n:
        while n % d == 0:
            c += 1
            n //= d
        d += 1
    if n > 1:
        c += 1
    return c


def compute_stats():
    rows = []
    for k in range(1, 10):
        N1 = 35 * (2 ** k) - 1
        act1 = [x for x in range(1, N1 + 1) if omega(x) >= k]
        odd1 = [x for x in act1 if x % 2 == 1]
        e1 = sum(1 for i, x in enumerate(act1) for y in act1[i + 1:] if omega(math.gcd(x, y)) == k)
        N2 = 35 * (2 ** k)
        act2 = [x for x in range(1, N2 + 1) if omega(x) >= k]
        e2 = sum(1 for i, x in enumerate(act2) for y in act2[i + 1:] if omega(math.gcd(x, y)) == k)
        rows.append((k, N1, N2, 3 ** k, len(act1), len(odd1), e1, len(act2), e2))
    return rows


def make_hero(stats):
    # 1:1 print scale: 6.40 in wide x 1.56 in tall (~4.10:1 inside governed 3.2:1..4.2:1); all fonts >= 8.3 pt
    fig = plt.figure(figsize=(6.40, 1.56), dpi=300)
    gs = fig.add_gridspec(1, 3, width_ratios=[1.08, 1.24, 1.06], wspace=0.22,
                          left=0.098, right=0.990, top=0.81, bottom=0.26)

    # Panel A: 35 * 2^k vs 3^k crossover
    ax1 = fig.add_subplot(gs[0, 0])
    ks = np.arange(1, 12)
    t_vals = 35 * (2.0 ** ks)
    p3_vals = 3.0 ** ks
    ax1.semilogy(ks, t_vals, "-o", color=NAVY, lw=1.5, ms=3.2, label=r"$35\cdot 2^k$")
    ax1.semilogy(ks, p3_vals, "--s", color=CORAL, lw=1.4, ms=3.0, label=r"$3^k$")
    ax1.axvspan(0.7, 8.45, color=LIGHT_GOLD, alpha=0.60, zorder=0)
    ax1.axvspan(8.55, 11.3, color=LIGHT_TEAL, alpha=0.60, zorder=0)
    ax1.axvline(8.5, color=TEAL, ls=":", lw=1.0)
    ax1.scatter([8], [8960], color=GOLD, edgecolor=NAVY, s=30, zorder=5)
    ax1.annotate(r"$k=8$", xy=(8, 8960), xytext=(3.4, 4.5e4),
                 fontsize=8.3, fontweight="bold", color=NAVY,
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85))
    ax1.set_title("(a) Crossover", fontsize=8.8, fontweight="bold", color=NAVY, pad=5)
    ax1.set_xlabel(r"$k$", fontsize=8.4, labelpad=2)
    ax1.set_ylabel(r"Bound $N$", fontsize=8.4, labelpad=2)
    ax1.set_xlim(0.7, 11.3)
    ax1.set_ylim(2, 4e5)
    ax1.set_xticks([1, 4, 8, 11])
    ax1.tick_params(labelsize=8.3, pad=2)
    ax1.legend(loc="lower right", fontsize=8.3, frameon=True, framealpha=0.94,
               handlelength=1.3, borderpad=0.22, labelspacing=0.18)
    ax1.grid(True, which="major", alpha=0.25, lw=0.5)

    # Panel B: 17-vertex obstruction S in G_70^(1)
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.set_xlim(0, 10)
    ax2.set_ylim(0, 10)
    ax2.axis("off")
    ax2.set_title(r"(b) Obstruction $S \subset G_{70}^{(1)}$", fontsize=8.8, fontweight="bold", color=NAVY, pad=5)

    b_top = FancyBboxPatch((0.2, 7.25), 9.6, 2.25, boxstyle="round,pad=0.18",
                           facecolor="#EBF2F7", edgecolor=NAVY, lw=1.0)
    ax2.add_patch(b_top)
    ax2.text(5.0, 8.38, r"12-clique $Q_{62}^{(1)}$ ($c=0..11$)",
             ha="center", va="center", fontsize=8.3, fontweight="bold", color=NAVY)

    mid_nodes = [(3.20, 5.10, "3→9"), (6.15, 5.10, "15: 4"), (8.70, 5.10, "21: 3")]
    for idx_m, (x, y, lbl) in enumerate(mid_nodes):
        col = LIGHT_GOLD if idx_m >= 1 else "#F1F5F9"
        ec = GOLD if idx_m >= 1 else SLATE
        w_b = 2.00 if idx_m == 0 else 2.15
        box = FancyBboxPatch((x - w_b / 2, y - 0.72), w_b, 1.44, boxstyle="round,pad=0.10",
                             facecolor=col, edgecolor=ec, lw=1.0)
        ax2.add_patch(box)
        ax2.text(x, y, lbl, ha="center", va="center", fontsize=8.3, fontweight="bold", color=NAVY)
    ax2.annotate("", xy=(4.95, 5.10), xytext=(4.32, 5.10),
                 arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.9))

    b_bot = FancyBboxPatch((0.2, 0.35), 9.6, 2.10, boxstyle="round,pad=0.18",
                           facecolor=LIGHT_CORAL, edgecolor=CORAL, lw=1.2)
    ax2.add_patch(b_bot)
    ax2.text(5.0, 1.40, r"$v=70$: all 12 blocked",
             ha="center", va="center", fontsize=8.3, fontweight="bold", color=CORAL)

    ax2.annotate("", xy=(5.75, 2.72), xytext=(6.15, 4.18),
                 arrowprops=dict(arrowstyle="->", color=CORAL, lw=1.2))
    ax2.annotate("", xy=(7.75, 2.72), xytext=(8.55, 4.18),
                 arrowprops=dict(arrowstyle="->", color=CORAL, lw=1.2))
    ax2.annotate("", xy=(1.38, 2.72), xytext=(1.38, 7.00),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.0, ls="--"))
    ax2.text(0.55, 4.90, "10e", ha="center", va="center", fontsize=8.3, color=NAVY, fontweight="bold")

    # Panel C: Transfer schematic from k=8
    ax3 = fig.add_subplot(gs[0, 2])
    ax3.set_xlim(0, 10)
    ax3.set_ylim(0, 10)
    ax3.axis("off")
    ax3.set_title("(c) All-$k$ transfer", fontsize=8.8, fontweight="bold", color=NAVY, pad=5)

    boxes = [
        (0.2, 7.55, 9.6, 1.95, LIGHT_TEAL, TEAL, r"$k \geq 9$: Halve $x/2$"),
        (0.2, 3.95, 9.6, 1.95, LIGHT_GOLD, GOLD, r"$k = 8$: 2 Lean certs"),
        (0.2, 0.35, 9.6, 1.95, "#EBF2F7", NAVY, r"$k \leq 7$: Dilate $2^{8-k}x$"),
    ]
    for x, y, w, h, fc, ec, t1 in boxes:
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.16", facecolor=fc, edgecolor=ec, lw=1.05)
        ax3.add_patch(p)
        ax3.text(x + w / 2, y + h / 2, t1, ha="center", va="center", fontsize=8.3, fontweight="bold", color=NAVY)
    ax3.annotate("", xy=(5.0, 7.28), xytext=(5.0, 6.18), arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.3))
    ax3.annotate("", xy=(5.0, 2.62), xytext=(5.0, 3.72), arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.3))

    out = FIG_DIR / "hero_gcd_omega_threshold.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print("Wrote", out)


def sanity_line() -> str:
    """The Sanity.lean counts, read from the pinned copy of the package
    receipt that compute.py reads (never typed by hand): all theorems, and
    the witnesses and definition tests the receipt credits among them."""
    sanity = json.loads((CERT_DIR / "lean-receipt.json").read_text())["sanity"]
    tests = int(sanity["positive_tests"]) + int(sanity["negative_tests"])
    return (f"{len(sanity['theorems'])} Sanity thms (incl. "
            f"{int(sanity['nonvacuous_witnesses'])} witnesses, {tests} def tests)")


def make_architecture():
    fig, ax = plt.subplots(figsize=(10.8, 4.35), dpi=300)
    ax.set_xlim(0, 12.6)
    ax.set_ylim(0, 6.6)
    ax.axis("off")

    ax.text(6.3, 6.30, "Proof and Pure-Kernel Lean 4 Formalization Architecture (GcdOmegaGraphNestedColouringsThreshold)",
            ha="center", va="center", fontsize=10.4, fontweight="bold", color=NAVY)

    def draw_box(x, y, w, h, title, lines, fc, ec):
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.14", facecolor=fc, edgecolor=ec, lw=1.2)
        ax.add_patch(p)
        ax.text(x + w / 2, y + h - 0.30, title, ha="center", va="center", fontsize=8.3, fontweight="bold", color=NAVY)
        ax.text(x + w / 2, y + (h - 0.44) / 2, "\n".join(lines), ha="center", va="center", fontsize=7.8, color=SLATE, linespacing=1.32)

    # Row 1: Foundations, k=0, Sanity & Comparator (neutral phrasing, zero model/provider names)
    draw_box(0.20, 4.35, 3.80, 1.50, "Defs.lean + Basic.lean (Foundations)",
             ["G_N^(k), deadline lim_k(x), IsNested,", "IsNestedPrefix equivalence, isNested_mono,", "scaledClique_spec, G_eq_bot, forced_clique"],
             "#EBF2F7", NAVY)
    draw_box(4.40, 4.35, 3.80, 1.50, "Basic + Main: k = 0 Base Case",
             ["c_0(1) = 0, c_0(x) = pi(lpf(x))", "colourZero_isNested (all N >= 0)", "colourZero_online_optimal (all n >= 1)"],
             LIGHT_TEAL, TEAL)
    draw_box(8.60, 4.35, 3.80, 1.50, "Sanity + Comparator + Fidelity",
             [sanity_line(), "Challenge/Solution comparator: 21/21", "Independent blind fidelity: 21/21 exact"],
             "#F1F5F9", SLATE)

    # Row 2: Obstruction, Dilation & Halving, k=8 Certs
    draw_box(0.20, 2.28, 3.80, 1.48, "Obstruction.lean (k = 1, N = 70)",
             ["17-vertex forcing obstruction S", "12-clique + {3, 9, 15, 21} -> 70 blocked", "not_exists_isNested_70 (pure kernel)"],
             LIGHT_CORAL, CORAL)
    draw_box(4.40, 2.28, 3.80, 1.48, "Basic.lean: Dilation & Halving",
             ["isNested_dilate (x -> 2^j x, all j >= 0)", "isNested_halfLift, isProperColouring_halfLift", "threshold_cmp_three_pow, half_threshold"],
             "#EBF2F7", NAVY)
    draw_box(8.60, 2.28, 3.80, 1.48, "CertData.lean + Certificates.lean",
             ["k = 8 nested cert (G_8959^(8), 162v, 864e)", "k = 8 proper 12-col (G_8960^(8), 163v, 900e)", "decide +kernel (0 external checker)"],
             LIGHT_GOLD, GOLD)

    # Row 3: Main headlines
    draw_box(0.45, 0.28, 5.65, 1.34, "Main.lean: Exact Threshold Theorem (k >= 1)",
             ["exists_isNested_iff & exists_isNestedPrefix_iff:", "(exists nested c on G_N^(k)) <-> N < 35 * 2^k  (all k >= 1)"],
             LIGHT_TEAL, TEAL)
    draw_box(6.50, 0.28, 5.65, 1.34, "Main.lean: Online-Optimal Dichotomy",
             ["no_online_optimal_colouring (k >= 1, via colorable_8960)", "contrasted with colourZero_online_optimal (k = 0)"],
             LIGHT_TEAL, TEAL)

    arrow_kw = dict(arrowstyle="->", color=SLATE, lw=1.25)
    ax.annotate("", xy=(4.36, 5.10), xytext=(4.04, 5.10), arrowprops=arrow_kw)
    ax.annotate("", xy=(2.10, 3.80), xytext=(2.10, 4.31), arrowprops=arrow_kw)
    ax.annotate("", xy=(5.50, 3.80), xytext=(3.40, 4.31), arrowprops=arrow_kw)
    ax.annotate("", xy=(2.60, 1.66), xytext=(2.10, 2.24), arrowprops=dict(arrowstyle="->", color=CORAL, lw=1.35))
    ax.annotate("", xy=(4.80, 1.66), xytext=(5.70, 2.24), arrowprops=arrow_kw)
    ax.annotate("", xy=(7.80, 1.66), xytext=(6.90, 2.24), arrowprops=arrow_kw)
    ax.annotate("", xy=(5.60, 1.66), xytext=(9.40, 2.24), arrowprops=dict(arrowstyle="->", color=GOLD, lw=1.35))
    ax.annotate("", xy=(9.60, 1.66), xytext=(10.40, 2.24), arrowprops=dict(arrowstyle="->", color=GOLD, lw=1.35))
    ax.annotate("", xy=(6.46, 0.95), xytext=(6.14, 0.95), arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.6))

    out = FIG_DIR / "discovery_architecture.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)
    print("Wrote", out)


def make_obstruction_fig():
    fig, ax = plt.subplots(figsize=(10.5, 4.80), dpi=300)
    ax.set_xlim(-0.4, 12.6)
    ax.set_ylim(-0.2, 7.05)
    ax.axis("off")

    ax.text(6.1, 6.76, r"17-Vertex Forcing Obstruction $S \subset G_{70}^{(1)}$ ($\gcd(x,y)$ prime, deadline $\mathrm{lim}_1(x)=\pi(\lfloor x/2\rfloor)$)",
            ha="center", va="center", fontsize=10.6, fontweight="bold", color=NAVY)

    clique = [2, 4, 6, 10, 14, 22, 26, 34, 38, 46, 58, 62]
    xs_top = np.linspace(0.35, 11.85, 12)
    y_top = 5.30
    ax.add_patch(FancyBboxPatch((-0.18, 4.48), 12.56, 1.78, boxstyle="round,pad=0.14",
                                facecolor="#EEF4F9", edgecolor=NAVY, lw=1.15))
    ax.text(6.1, 6.02, r"Step 1: Forced 12-clique $Q_{62}^{(1)}$ (every pair has $\gcd = 2$, prime; forced-clique lemma gives $c(v_i)=i$)",
            ha="center", va="center", fontsize=8.9, fontweight="bold", color=NAVY)

    pos = {}
    for idx, (x, v) in enumerate(zip(xs_top, clique)):
        pos[v] = (x, y_top)
        is_bypassed = v in (10, 14)
        fc = "#FFF7ED" if is_bypassed else "#FFFFFF"
        ec = GOLD if is_bypassed else NAVY
        circ = mpatches.Circle((x, y_top), 0.35, facecolor=fc, edgecolor=ec, lw=1.4, zorder=4)
        ax.add_patch(circ)
        ax.text(x, y_top, str(v), ha="center", va="center", fontsize=8.8, fontweight="bold", color=NAVY, zorder=5)
        ax.text(x, y_top - 0.56, f"c={idx}", ha="center", va="center", fontsize=7.9, fontweight="bold",
                color=GOLD if is_bypassed else TEAL, zorder=5)

    # Middle row: forced odd chain 3, 9, 15, 21 (with extra horizontal separation)
    odd_specs = [
        (1.15, 2.86, 2.30, 3, 0, r"$\mathrm{lim}_1=0 \Rightarrow c=0$"),
        (3.92, 2.86, 2.75, 9, 1, r"$\mathrm{lim}_1=2;\ \sim 3,6 \Rightarrow c=1$"),
        (7.22, 2.86, 3.25, 15, 4, r"$\mathrm{lim}_1=4;\ \sim 3,9,6,10 \Rightarrow c=4$"),
        (10.75, 2.86, 3.15, 21, 3, r"$\mathrm{lim}_1=4;\ \sim 3,9,6,15,14 \Rightarrow c=3$"),
    ]
    for x, y, w, v, c, note in odd_specs:
        pos[v] = (x, y)
        ec = CORAL if v in (15, 21) else SLATE
        fc = LIGHT_GOLD if v in (15, 21) else "#F8FAFC"
        box = FancyBboxPatch((x - w / 2, y - 0.48), w, 0.96, boxstyle="round,pad=0.10",
                             facecolor=fc, edgecolor=ec, lw=1.3, zorder=6)
        ax.add_patch(box)
        ax.text(x, y + 0.21, f"Step {2 + [3,9,15,21].index(v)}: v = {v}  (c = {c})",
                ha="center", va="center", fontsize=8.4, fontweight="bold", color=NAVY, zorder=7)
        ax.text(x, y - 0.19, note, ha="center", va="center", fontsize=7.5, color=SLATE, zorder=7)

    # Bottom full-width box for vertex 70
    b70 = FancyBboxPatch((-0.18, 0.02), 12.56, 1.15, boxstyle="round,pad=0.14",
                         facecolor=LIGHT_CORAL, edgecolor=CORAL, lw=1.6, zorder=6)
    ax.add_patch(b70)
    ax.text(6.1, 0.80, r"Step 6: Vertex $70 = 2 \cdot 5 \cdot 7$ ($\mathrm{lim}_1(70)=\pi(35)=11 \Rightarrow c(70) \in \{0,\dots,11\}$): NO VALID COLOUR",
            ha="center", va="center", fontsize=9.1, fontweight="bold", color=CORAL, zorder=7)
    ax.text(6.1, 0.31, r"Blocked from all 12 colours: $\{0,1,2,5,6,7,8,9,10,11\}$ via 10 clique neighbours ($\gcd=2$); $4$ via $15$ ($\gcd=5$); $3$ via $21$ ($\gcd=7$)",
            ha="center", va="center", fontsize=8.1, color=NAVY, zorder=7)

    # Subtle background edges from 10 clique vertices to vertex 70 (routed cleanly at lower zorder)
    for v in clique:
        x0, y0 = pos[v]
        if v in (10, 14):
            ax.plot([x0, x0], [y0 - 0.72, 3.92], color=GOLD, ls=":", lw=1.2, zorder=2)
        else:
            ax.plot([x0, 6.1 + (x0 - 6.1) * 0.60], [y0 - 0.72, 1.25], color="#CBD5E1", lw=0.85, alpha=0.85, zorder=1)

    # Key forcing arrows
    ax.annotate("", xy=(6.95, 3.40), xytext=(pos[10][0], pos[10][1] - 0.72),
                arrowprops=dict(arrowstyle="->", color=GOLD, lw=1.5), zorder=5)
    ax.text(5.15, 4.02, r"$\gcd(10,15)=5$", fontsize=7.9, color="#9A6700", fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.92), zorder=8)
    ax.annotate("", xy=(10.35, 3.40), xytext=(pos[14][0], pos[14][1] - 0.72),
                arrowprops=dict(arrowstyle="->", color=GOLD, lw=1.5), zorder=5)
    ax.text(7.65, 4.02, r"$\gcd(14,21)=7$", fontsize=7.9, color="#9A6700", fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.92), zorder=8)

    ax.annotate("", xy=(7.05, 1.25), xytext=(7.22, 2.30),
                arrowprops=dict(arrowstyle="->", color=CORAL, lw=1.8), zorder=5)
    ax.text(8.20, 1.76, r"$\gcd=5$" "\n" r"blocks $4$", fontsize=8.0, color=CORAL, fontweight="bold", ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.88), zorder=8)
    ax.annotate("", xy=(9.40, 1.25), xytext=(10.60, 2.30),
                arrowprops=dict(arrowstyle="->", color=CORAL, lw=1.8), zorder=5)
    ax.text(10.85, 1.76, r"$\gcd=7$" "\n" r"blocks $3$", fontsize=8.0, color=CORAL, fontweight="bold", ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.88), zorder=8)

    # Clean non-edge callout box centered in open left-middle gap
    ax.text(3.18, 1.76, r"Non-edges: $\gcd(70,10)=10$ and $\gcd(70,14)=14$ have $\Omega=2$, so $70$ is not adjacent to $10,14$ in $G_{70}^{(1)}$",
            fontsize=7.4, color=NAVY, ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.26", facecolor="#FFFBEB", edgecolor=GOLD, lw=1.1, alpha=1.0), zorder=9)

    out = FIG_DIR / "obstruction_17_forcing.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print("Wrote", out)


def make_crossover_and_certs(stats):
    c8 = json.load(open(CERT_DIR / "nested-k8-n8959.json"))
    p8 = json.load(open(CERT_DIR / "proper12-k8-n8960.json"))
    cnt_n = Counter(c8.values())
    cnt_p = Counter(p8.values())

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.8, 3.35), dpi=300)
    plt.subplots_adjust(wspace=0.34, left=0.075, right=0.985, top=0.87, bottom=0.17)

    ks = [r[0] for r in stats]
    act = [r[4] for r in stats]
    odd = [r[5] for r in stats]
    edges = [r[6] for r in stats]

    ax1_r = ax1.twinx()
    l1, = ax1.plot(ks, act, "-o", color=NAVY, lw=1.8, ms=4.5, label=r"Active vertices $|A(35\cdot 2^k - 1)|$")
    l2, = ax1.plot(ks, odd, "--s", color=CORAL, lw=1.6, ms=4.0, label="Odd active vertices")
    l3, = ax1_r.plot(ks, edges, "-^", color=TEAL, lw=1.6, ms=4.3, label=r"Edges $|E(G_{35\cdot 2^k-1}^{(k)})|$")
    ax1.axvline(8, color=GOLD, ls=":", lw=1.3)
    ax1.annotate("Stabilizes:\n162v, 864e", xy=(8, 162), xytext=(4.8, 118),
                 fontsize=8.2, fontweight="bold", color=NAVY,
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))
    ax1.annotate("0 odd\n($k \\geq 9$)", xy=(9, 0), xytext=(7.2, 26),
                 fontsize=8.0, fontweight="bold", color=CORAL, ha="center",
                 arrowprops=dict(arrowstyle="->", color=CORAL, lw=0.9))
    ax1.set_title(r"(a) Active graph stabilization ($k=1\dots 9$)", fontsize=9.6, fontweight="bold", color=NAVY, pad=6)
    ax1.set_xlabel(r"Multiplicity parameter $k$", fontsize=9.0)
    ax1.set_ylabel("Vertex count", fontsize=9.0, color=NAVY)
    ax1_r.set_ylabel("Edge count", fontsize=9.0, color=TEAL)
    ax1.set_xticks(ks)
    ax1.set_ylim(-10, 185)
    ax1_r.set_ylim(580, 920)
    ax1.tick_params(labelsize=8.2)
    ax1_r.tick_params(labelsize=8.2, colors=TEAL)
    ax1.grid(True, alpha=0.25, lw=0.6)
    lines = [l1, l2, l3]
    ax1.legend(lines, [l.get_label() for l in lines], loc="center", bbox_to_anchor=(0.48, 0.42),
               fontsize=7.3, frameon=True, framealpha=0.95)

    cols = np.arange(12)
    w = 0.38
    y_n = [cnt_n.get(c, 0) for c in cols]
    y_p = [cnt_p.get(c, 0) for c in cols]
    ax2.bar(cols - w / 2, y_n, width=w, color=TEAL, edgecolor=NAVY, lw=0.5, label=r"Nested $G_{8959}^{(8)}$ (162v, 864e)")
    ax2.bar(cols + w / 2, y_p, width=w, color=GOLD, edgecolor=NAVY, lw=0.5, label=r"Proper 12-col $G_{8960}^{(8)}$ (163v, 900e)")
    ax2.set_yscale("log")
    ax2.set_ylim(0.7, 150)
    ax2.set_xticks(cols)
    ax2.set_xlabel(r"Colour label $c \in \{0,\dots,11\}$", fontsize=9.0)
    ax2.set_ylabel("Active vertices (log scale)", fontsize=9.0)
    ax2.set_title(r"(b) $k=8$ Lean certificate colour classes", fontsize=9.6, fontweight="bold", color=NAVY, pad=6)
    ax2.tick_params(labelsize=8.2)
    ax2.grid(True, axis="y", alpha=0.25, lw=0.6)
    ax2.legend(loc="upper right", fontsize=7.6, frameon=True, framealpha=0.95)

    out = FIG_DIR / "threshold_crossover_and_certs.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print("Wrote", out)


def main():
    stats = compute_stats()
    make_hero(stats)
    make_architecture()
    make_obstruction_fig()
    make_crossover_and_certs(stats)


if __name__ == "__main__":
    main()
