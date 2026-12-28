"""The animation clouds.gif, its last frame clouds.png, and the plot spread.svg (data: clouds_data.py)."""
import io
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image

INK, GREY = "#191919", "#8a8f98"
COLOR = {"smooth": "#2563a8", "rough": "#c2410c"}
TEXT = {"smooth": "smooth flow", "rough": "rough flow"}
NU = (30, 3, 0.3)
d = np.load("data/clouds.npz")
R, M = float(d["R"]), 4.2


def frame(k, dpi):
    fig, ax = plt.subplots(2, 3, figsize=(9.6, 6.7), facecolor="white")
    for i, kind in enumerate(("smooth", "rough")):
        for j, nu in enumerate(NU):
            a = ax[i, j]
            if k >= 0:
                x = d[f"{kind}_{nu}"][:, k] / R
                a.plot(x[:, 0], x[:, 1], "o", ms=1.7, mew=0, color=COLOR[kind], alpha=0.45, rasterized=True)
            a.plot(0, 0, "o", ms=5, mfc="white", mec=INK, mew=1.2)
            a.set_xlim(-M, M), a.set_ylim(-M, M), a.set_aspect("equal"), a.set_xticks([]), a.set_yticks([])
            for s in a.spines.values():
                s.set_color("#d5d8dd")
            if i == 0:
                a.set_title(f"viscosity {nu:g}", fontsize=13, color=INK, pad=7)
        ax[i, 0].set_ylabel(TEXT[kind], fontsize=13, color=INK, labelpad=8)
    fig.subplots_adjust(0.045, 0.012, 0.992, 0.945, wspace=0.03, hspace=0.03)
    b = io.BytesIO()
    fig.savefig(b, dpi=dpi), plt.close(fig)
    return Image.open(b).convert("RGB")


n = len(d["time"])
f = [frame(k, 90) for k in range(-1, n)]
pal = f[-1].quantize(48, method=Image.Quantize.MEDIANCUT)
g = [x.quantize(palette=pal, dither=Image.Dither.NONE) for x in f]
g[0].save("../clouds.gif", save_all=True, append_images=g[1:], duration=[500] + [70] * (n - 1) + [3500], loop=0, optimize=True)
frame(n - 1, 110).save("../clouds.png", optimize=True)

matplotlib.rcParams.update({"font.size": 11, "svg.fonttype": "path", "svg.hashsalt": "a", "axes.edgecolor": "#b9bdc4", "xtick.color": "#555a63", "ytick.color": "#555a63"})
s = np.load("data/spread.npz")
fig, a = plt.subplots(figsize=(6.6, 3.9))
nu = s["nu"]
for kind in ("smooth", "rough"):
    y = np.sqrt(s[kind] / 4) / R
    a.loglog(nu, y.T, color=COLOR[kind], lw=0.8, alpha=0.4)
    a.loglog(nu, np.sqrt((y**2).mean(0)), color=COLOR[kind], lw=2.4, marker="o", ms=5)
a.axhline(1, color=GREY, lw=1.3, ls=(0, (4, 3)))
a.set_xlim(130, 0.23), a.set_xticks([100, 10, 1]), a.set_xticklabels(["100", "10", "1"]), a.set_yticks([0.1, 0.2, 0.5, 1, 2]), a.set_yticklabels(["0.1", "0.2", "0.5", "1", "2"]), a.minorticks_off()
a.set_xlabel("viscosity, decreasing to the right", color=INK), a.set_title("width of the cloud, in units of its theoretical value for zero viscosity", fontsize=11, color=INK, pad=9)
for e in ("top", "right"):
    a.spines[e].set_visible(False)
print({k: np.round(np.sqrt((s[k] / 4 / R**2).mean(0)), 3) for k in ("smooth", "rough")})
a.text(0.4, np.sqrt((s["rough"] / 4 / R**2).mean(0))[-1] * 1.17, "rough flow", color=COLOR["rough"], ha="center")
a.text(0.55, np.sqrt((s["smooth"] / 4 / R**2).mean(0))[-1] * 0.8, "smooth flow", color=COLOR["smooth"], ha="right")
fig.savefig("../spread.svg", bbox_inches="tight", metadata={"Date": None})

