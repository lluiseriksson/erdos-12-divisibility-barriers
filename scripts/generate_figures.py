"""Generate 3 publication-grade 300-DPI figures for Breakthrough #28 (Erdos #12 Part iii)."""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"


def load_cert(name: str) -> dict:
    return json.loads((CERT_DIR / name).read_text(encoding="utf-8"))


def setup_style() -> None:
    plt.rcParams.update({
        "font.size": 10,
        "axes.titlesize": 11,
        "axes.labelsize": 10,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "legend.fontsize": 8.5,
        "figure.dpi": 300,
        "savefig.dpi": 300,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })


def make_fig1(c01: dict, c03: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.8), constrained_layout=True)

    # Panel A: Max cardinality density on [1..N] vs upper-third prefix 1/3 limit
    ns = [r["N"] for r in c01["records"]]
    dens = [r["density_per_1e6"] / 1_000_000.0 for r in c01["records"]]
    hvals = [r["harmonic_per_1e6"] / 1_000_000.0 for r in c01["records"]]

    ax1.plot(ns, dens, "-o", color="#1b4965", lw=2.1, ms=6, label="Max Cardinality Density $|A|/N$")
    ax1.axhline(1.0 / 3.0, color="#2a9d8f", linestyle="--", lw=1.6, label="Upper-Third Floor $1/3 \\approx 0.3333$")
    ax1.plot(ns, hvals, ":s", color="#ca6702", lw=1.7, ms=5.5, label="Harmonic Sum $H(A)$ of Card-Optimal Set")
    ax1.annotate("Prefix $[16..24]$\n(9/24 = 0.3750)", xy=(24, 0.375), xytext=(17.5, 0.44),
                 arrowprops=dict(arrowstyle="->", color="#1b4965", lw=1.0), fontsize=8.2, color="#1b4965")

    ax1.set_title("A. Cardinality Density & Harmonic Weight of $[1..N]$ Optima")
    ax1.set_xlabel("Prefix Limit $N$")
    ax1.set_ylabel("Density / Harmonic Sum")
    ax1.set_xticks(ns)
    ax1.set_ylim(0.28, 1.09)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=8)

    # Panel B: Harmonic optima on [1..N], [2..N], [3..N], and greedy [3..3000]
    ns3 = [r["N"] for r in c03["records"]]
    hs3 = [r["harmonic_per_1e6"] / 1_000_000.0 for r in c03["records"]]
    ax2.plot(ns3, hs3, "-D", color="#9b2226", lw=2.0, ms=6, label="Exact MILP $\\max H(A)$ on $[3..N]$")
    ax2.axhline(1.5, color="#1b4965", linestyle="--", lw=1.5, label="Anchor $1 \\in A$ Ceiling ($3/2 = 1.500$)")
    ax2.axhline(13.0 / 12.0, color="#2a9d8f", linestyle=":", lw=1.7, label="Anchor $2 \\in A$ Ceiling ($13/12 \\approx 1.0833$)")
    ax2.axhline(1.103895, color="#ca6702", linestyle="-.", lw=1.5, label="Greedy $[3..3000]$ ($1.1039$)")

    ax2.set_title("B. Exact Harmonic Ceilings by Minimum Anchor Element")
    ax2.set_xlabel("Prefix Limit $N$")
    ax2.set_ylabel("Maximal Harmonic Sum $\\sum 1/n$")
    ax2.set_xticks(ns3)
    ax2.set_ylim(0.84, 1.58)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="center right", frameon=True, framealpha=0.92, fontsize=8)

    fig.savefig(FIG_DIR / "fig1_harmonic_caps_and_optima.png", dpi=300)
    plt.close(fig)


def make_fig2(c12: dict, c13: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.8), constrained_layout=True)

    # Panel A: Coprime CRT cumulative density collapse
    steps = c12["steps"]
    xs = list(range(1, len(steps) + 1))
    ys = [s["cumulative_per_1e6"] / 1_000_000.0 for s in steps]
    lbls = [f"p={s['prime_a']}" for s in steps]
    ax1.semilogy(xs, ys, "-o", color="#ae2012", lw=2.1, ms=6, label="Surviving CRT Density $\\prod_{i=1}^m \\frac{p_i - 1}{2 p_i}$")
    for x, y, s in zip(xs, ys, steps):
        if x in (1, 2, 4, 7):
            ax1.annotate(s["cumulative_density_cap"], xy=(x, y), xytext=(x + 0.15, y * 1.45),
                         fontsize=7.8, color="#333333")
        elif x == 10:
            ax1.annotate(s["cumulative_density_cap"], xy=(x, y), xytext=(x - 2.55, y * 0.63),
                         fontsize=7.8, color="#333333",
                         arrowprops=dict(arrowstyle="->", color="#666666", lw=0.75))
    ax1.set_title("A. Multi-Modulus Coprime CRT Surviving Density Cap")
    ax1.set_xticks(xs)
    ax1.set_xticklabels(lbls, rotation=25)
    ax1.set_xlim(0.5, 10.6)
    ax1.set_ylabel("Density Upper Bound (log scale)")
    ax1.set_ylim(1.35e-4, 1.2)
    ax1.grid(True, which="both", alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8)

    # Panel B: Dyadic shell harmonic breakdown of greedy [3..2047]
    blks = c13["blocks"]
    ks = [b["k"] for b in blks]
    b_hs = [b["block_harmonic_per_1e6"] / 1_000_000.0 for b in blks]
    cnts = [b["count"] for b in blks]
    bars = ax2.bar(ks, b_hs, color="#457b9d", edgecolor="#1d3557", lw=0.8)
    for b, v, cnt in zip(bars, b_hs, cnts):
        ax2.text(b.get_x() + b.get_width() / 2.0, v + 0.014, f"{v:.3f}\n({cnt})",
                 ha="center", va="bottom", fontsize=7.6)

    ax2.set_title("B. Dyadic Shell Contributions $[2^k, 2^{k+1}-1]$ of Greedy $[3..2047]$")
    ax2.set_xlabel("Dyadic Shell Index $k$")
    ax2.set_ylabel("Shell Harmonic Sum $\\sum 1/n$")
    ax2.set_xticks(ks)
    ax2.set_ylim(0, 0.68)
    ax2.grid(True, axis="y", alpha=0.25)

    fig.savefig(FIG_DIR / "fig2_crt_collapse_and_dyadic_shells.png", dpi=300)
    plt.close(fig)


def make_fig3(c08: dict, c14: dict, c15: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.8), constrained_layout=True)

    # Panel A: Greedy [s..3000] harmonic sum vs Single dyadic upper-third harmonic sum -> ln(3/2)
    cas = c08["cascades"]
    starts = [r["start"] for r in cas]
    c_hs = [r["harmonic_per_1e6"] / 1_000_000.0 for r in cas]
    ax1.plot(starts, c_hs, "-o", color="#ca6702", lw=2.0, ms=6, label="Greedy $[s..3000]$ Total Harmonic Sum")

    dy_ns = [r["N"] for r in c14["blocks"]]
    dy_hs = [r["harmonic_per_1e6"] / 1_000_000.0 for r in c14["blocks"]]
    ax1.axhline(math.log(1.5), color="#2a9d8f", linestyle="--", lw=1.7,
                label=f"Single Upper-2/3 Block Limit $\\ln(3/2) \\approx {math.log(1.5):.4f}$")
    ax1.set_title("A. Greedy Harmonic Weight vs Starting Anchor $s$")
    ax1.set_xlabel("Starting Threshold $s$")
    ax1.set_ylabel("Harmonic Sum $\\sum 1/n$")
    ax1.set_ylim(0.15, 1.22)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8)

    # Panel B: Sum-Free (100% on [N, 2N-1]) vs IsGood Upper-2/3 Block Sizes
    comps = c15["comparisons"]
    ns = [r["N"] for r in comps]
    sf_sz = [r["sum_free_max_on_dyadic"] for r in comps]
    ig_sz = [r["upper_third_isGood_size"] for r in comps]
    x = list(range(len(ns)))
    w = 0.36
    b1 = ax2.bar([xi - w / 2 for xi in x], sf_sz, width=w, color="#1b4965", edgecolor="#222", label="Sum-Free Max ($|A|=N$)")
    b2 = ax2.bar([xi + w / 2 for xi in x], ig_sz, width=w, color="#ca6702", edgecolor="#222", label="Upper-$2/3$ $3a=b+c$-Free Block")
    for b in list(b1) + list(b2):
        h = int(b.get_height())
        ax2.text(b.get_x() + b.get_width() / 2.0, h + 0.4, f"{h}", ha="center", va="bottom", fontsize=8.5, fontweight="bold")

    ax2.set_title("B. Dyadic Sum-Free vs Weighted-$3a$ Obstruction ($[N, 2N-1]$)")
    ax2.set_xticks(x)
    ax2.set_xticklabels([f"N={n}" for n in ns])
    ax2.set_ylabel("Subset Cardinality")
    ax2.set_ylim(0, 24)
    ax2.grid(True, axis="y", alpha=0.25)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8)

    fig.savefig(FIG_DIR / "fig3_cascades_and_weighted_ap.png", dpi=300)
    plt.close(fig)


def main() -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    setup_style()
    c01 = load_cert("C01_cardinality_optima.json")
    c03 = load_cert("C03_harmonic_records_ge3.json")
    c08 = load_cert("C08_multi_start_cascades.json")
    c12 = load_cert("C12_coprime_crt_decay.json")
    c13 = load_cert("C13_dyadic_harm_breakdown.json")
    c14 = load_cert("C14_isolated_dyadic_blocks.json")
    c15 = load_cert("C15_weighted_ap_bridge.json")

    make_fig1(c01, c03)
    make_fig2(c12, c13)
    make_fig3(c08, c14, c15)
    print("ALL 3 ERDOS12 FIGURES GENERATED SUCCESSFULLY")


if __name__ == "__main__":
    main()
