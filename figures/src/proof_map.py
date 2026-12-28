"""The diagram proof-map.svg."""
INK, SUB, LINE = "#191919", "#555b66", "#8a8f98"
FILL = {"in": ("#f3f4f6", "#c9cdd4"), "core": ("#fdeee4", "#e0956b"), "mid": ("#e9f1fa", "#8db4dc"), "out": ("#ffffff", "#9aa1ac")}
B = {  # key: x, y, w, h, kind, title, lines
    "model": (20, 40, 210, 74, "in", "The model", ["shells, homogenization at", "a fixed viscosity"]),
    "contr": (280, 40, 230, 74, "core", "The contraction", ["sensitivity and local pairing,", "from scale to scale"]),
    "rate": (560, 40, 220, 74, "core", "The rate", ["for solutions in a cube, with", "a power of the viscosity"]),
    "sel": (280, 190, 230, 74, "mid", "Selection", ["exits from cubes determine", "one limit process"]),
    "time": (20, 340, 210, 74, "mid", "The law at a fixed time", ["heat equation on cubes,", "the flip of one shell"]),
    "diss": (280, 340, 230, 74, "mid", "Dissipation", ["the loss is the variance", "of the paths"]),
    "curr": (560, 340, 220, 74, "mid", "Potentials and currents", ["energy bounds which are", "uniform in the viscosity"]),
    "t6": (830, 52, 150, 50, "out", "Theorem 1.6", ["effective diffusivity"]),
    "t1": (830, 202, 150, 50, "out", "Theorem 1.1", ["selection"]),
    "t23": (40, 470, 170, 50, "out", "Theorems 1.2 and 1.3", ["spreading and tails"]),
    "t45": (310, 470, 170, 50, "out", "Theorems 1.4 and 1.5", ["dissipation, Yaglom"]),
    "t78": (585, 470, 170, 50, "out", "Theorems 1.7 and 1.8", ["path law, generator"]),
}
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 540" font-family="Helvetica, Arial, sans-serif">',
     '<rect width="1000" height="540" fill="white"/>']


def head(x, y, dx, dy):
    a, b = x - 9 * dx, y - 9 * dy
    o.append(f'<path d="M{x} {y} L{a + 4.5 * dy} {b + 4.5 * dx} L{a - 4.5 * dy} {b - 4.5 * dx}z" fill="{LINE}"/>')


def arrow(*p):
    o.append(f'<path d="M{" L".join(f"{x} {y}" for x, y in p)}" fill="none" stroke="{LINE}" stroke-width="1.6"/>')
    (x0, y0), (x, y) = p[-2:]
    dx, dy = (x > x0) - (x < x0), (y > y0) - (y < y0)
    head(x, y, dx, dy)


arrow((230, 77), (277, 77)); arrow((510, 77), (557, 77)); arrow((780, 77), (827, 77))
arrow((670, 114), (670, 227), (513, 227)); arrow((125, 114), (125, 337))
arrow((280, 227), (180, 227), (180, 337)); arrow((395, 264), (395, 337))
arrow((700, 114), (700, 337)); arrow((510, 377), (557, 377))
arrow((125, 414), (125, 467)); arrow((395, 414), (395, 467)); arrow((670, 414), (670, 467))
o.append(f'<path d="M510 212 L640 212" fill="none" stroke="{LINE}" stroke-width="1.6"/>')
o.append(f'<path d="M640 212 L663 212 A7 7 0 0 1 677 212 L693 212 A7 7 0 0 1 707 212 L827 212" fill="none" stroke="{LINE}" stroke-width="1.6"/>')
head(828, 212, 1, 0)
for x, y, w, h, k, t, ls in B.values():
    f, s = FILL[k]
    o.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="8" fill="{f}" stroke="{s}" stroke-width="1.5"/>')
    o.append(f'<text x="{x+w/2}" y="{y+(24 if h>60 else 21)}" text-anchor="middle" font-size="{16 if h>60 else 14.5}" font-weight="bold" fill="{INK}">{t}</text>')
    for i, l in enumerate(ls):
        o.append(f'<text x="{x+w/2}" y="{y+(43 if h>60 else 38)+17*i}" text-anchor="middle" font-size="13" fill="{SUB}">{l}</text>')
o.append("</svg>")
open("../proof-map.svg", "w").write("\n".join(o) + "\n")
