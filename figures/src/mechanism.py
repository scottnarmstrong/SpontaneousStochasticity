"""The plot mechanism.svg: the recursion s -> s + A/s for five viscosities."""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
matplotlib.rcParams.update({"svg.fonttype": "path", "font.size": 11.5, "mathtext.fontset": "cm"})
INK, GREY = "#191919", "#8a8f98"
RAMP = ["#0b3c6f", "#1f63a5", "#4a8ac4", "#7aaedb", "#a9cdec"]
gamma, m0, m1 = 0.1, -130, 10
NU = [0.01, 0.03, 0.1, 0.3, 1.0]
m = np.arange(m0, m1 + 1)
A = np.log(3) * 3.0 ** (2 * gamma * m)          # strength of the shell m (c_* = 1)
fig, ax = plt.subplots(1, 2, figsize=(10.2, 4.1), facecolor="white")
for nu, c in zip(NU, RAMP):
    s, t = np.empty(len(m)), np.empty(len(m))
    x, y = nu, 1.0                              # diffusivity and its logarithmic derivative in nu
    for i in range(len(m)):
        y *= (x - A[i] / x) / (x + A[i] / x)
        x += A[i] / x
        s[i], t[i] = x, y
    ax[0].semilogy(m, s, color=c, lw=2)
    ax[1].semilogy(m, t, color=c, lw=2)
    ax[0].text(-71.5, nu, rf"$\nu={nu:g}$", ha="right", va="center", color=INK, fontsize=11)
    k = np.argmin(abs(np.log(t) - np.log(4e-3 if nu < 1 else 1.1e-1)))
ax[0].semilogy(m, np.sqrt(1 / gamma) * 3.0 ** (gamma * m), color="#c2410c", lw=1.3, ls=(0, (4, 3)))
ax[0].text(-22, 0.055, "limit $\\nu\\to0$", color="#c2410c", fontsize=11.5)
ax[0].set_xlim(-70, 10), ax[0].set_ylim(0.0075, 14)
ax[0].set_title("effective diffusivity $s_m$", color=INK, fontsize=12.5, pad=8)
ax[1].set_xlim(-70, 10), ax[1].set_ylim(1e-5, 1.6)
ax[1].set_title("sensitivity $\\partial\\log s_m/\\partial\\log\\nu$", color=INK, fontsize=12.5, pad=8)
ax[1].annotate("smaller $\\nu$", (-45, 1.2e-3), (-62, 5e-5), color=INK, fontsize=11.5,
               arrowprops=dict(arrowstyle="<-", color=GREY, lw=1))
for i, a in enumerate(ax):
    a.set_xlabel("scale $m$ (the length is $3^m$)", color=INK)
    a.grid(True, which="major", color="#e8eaee", lw=0.8), a.set_axisbelow(True), a.minorticks_off()
    for k, sp in a.spines.items():
        sp.set_visible(k in ("left", "bottom")), sp.set_color("#c9cdd4")
    a.tick_params(colors="#555b66", length=3)
ax[0].tick_params(axis="y", pad=46), ax[0].set_yticks([0.01, 0.1, 1, 10])
fig.tight_layout(w_pad=3)
fig.savefig("../mechanism.svg")
