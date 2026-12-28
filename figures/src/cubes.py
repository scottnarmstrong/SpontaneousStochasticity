"""The diagrams whitney.svg (cubes near the boundary) and chain.svg (a chain of cubes)."""
S, O = 340, 10
o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {S+2*O} {S+2*O}" width="{S+2*O}">', f'<rect width="{S+2*O}" height="{S+2*O}" fill="white"/>']
RAMP = ["#dbe9f7", "#b8d3ee", "#8db4dc", "#5f93c9", "#3a73b0", "#1f5a96"]


def split(x, y, r, depth):
    """Divide until the size is at most the distance to the boundary."""
    if min(x, y, 1 - x - r, 1 - y - r) >= r * 0.99 or depth == 6:
        c = RAMP[min(max(depth - 2, 0), 5)]
        o.append(f'<rect x="{O+S*x:.2f}" y="{O+S*y:.2f}" width="{S*r:.2f}" height="{S*r:.2f}" fill="{c}" stroke="white" stroke-width="{1.4 if depth < 5 else 0.6}"/>')
        return
    for i in (0, 1):
        for j in (0, 1):
            split(x + i * r / 2, y + j * r / 2, r / 2, depth + 1)


split(0, 0, 1, 0)
o.append(f'<rect x="{O}" y="{O}" width="{S}" height="{S}" fill="none" stroke="#191919" stroke-width="1.5"/></svg>')
open("../whitney.svg", "w").write("\n".join(o) + "\n")

import numpy as np
rng = np.random.default_rng(11)
n, L, H = 8, 84, 150
W = n * L + 40
o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" font-family="Helvetica, Arial, sans-serif">', f'<rect width="{W}" height="{H}" fill="white"/>']
for i in range(n):
    o.append(f'<rect x="{20+i*L}" y="20" width="{L}" height="{L}" fill="{"#e9f1fa" if i % 2 else "#f7fafd"}" stroke="#8db4dc"/>')
P = []
for i in range(n):   # a random bridge between two neighboring centers, kept in the cube
    k = 60
    b = np.cumsum(rng.standard_normal((k, 2)), 0) * 3.4
    s = np.linspace(0, 1, k)[:, None]
    b = b - b[:1] * (1 - s) - b[-1:] * s
    e = L if i < n - 1 else 0
    p = np.array([20 + i * L + L / 2, 20 + L / 2]) + s * np.array([e, 0]) + b * (1 if e else 0)
    P.append(p)
p = np.concatenate(P[:-1])
p[:, 1] = np.clip(p[:, 1], 25, 20 + L - 5)
o.append('<path d="M' + " L".join(f"{x:.1f} {y:.1f}" for x, y in p) + '" fill="none" stroke="#c2410c" stroke-width="1.3" stroke-linejoin="round"/>')
for x, y in (p[0], p[-1]):
    o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4" fill="white" stroke="#191919" stroke-width="1.5"/>')
o.append(f'<text x="{W/2}" y="{20+L+26}" text-anchor="middle" font-size="14" fill="#555b66">n cubes, each crossed in its natural time</text></svg>')
open("../chain.svg", "w").write("\n".join(o) + "\n")
