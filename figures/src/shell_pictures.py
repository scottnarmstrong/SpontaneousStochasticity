"""The picture shells.png: three shells of a stream function in the plane, and the sum of all shells on the grid."""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
rng = np.random.default_rng(5)
N, gamma = 1458, 0.1
xi = np.sqrt(np.add.outer(np.fft.fftfreq(N) ** 2, np.fft.rfftfreq(N) ** 2)) * 2 * np.pi


def shell(width):
    """White noise, smoothed over the given number of grid cells, with variance one."""
    w = np.fft.irfft2(np.fft.rfft2(rng.standard_normal((N, N))) * np.exp(-(xi * width) ** 2 / 2), (N, N))
    return w / w.std()


n = range(7)
j = [3 ** (gamma * k) * shell(0.23 * 3.0 ** k) for k in n]      # the shell k varies over the distance 3^k
view = slice(0, 729)
pic = [j[5][view, view], j[4][view, view], j[3][view, view], sum(j)[view, view]]
titles = ["one shell", "the next smaller shell", "and the next", "the sum of all shells"]
fig, ax = plt.subplots(1, 4, figsize=(11.6, 3.25), facecolor="white")
for a, p, t in zip(ax, pic, titles):
    v = 2.4 * p.std()
    p = p - p.mean()
    a.imshow(p, cmap="RdBu_r", vmin=-v, vmax=v, interpolation="antialiased")
    a.contour(p, levels=np.linspace(-v, v, 9), colors="#191919", linewidths=0.35, alpha=0.6) if t[:3] != "the" or "next" in t else None
    a.set_title(t, fontsize=12, color="#191919", pad=7), a.set_xticks([]), a.set_yticks([])
    for s in a.spines.values():
        s.set_color("#d5d8dd")
fig.subplots_adjust(0.005, 0.01, 0.995, 0.9, wspace=0.04)
fig.savefig("../shells.png", dpi=130)
