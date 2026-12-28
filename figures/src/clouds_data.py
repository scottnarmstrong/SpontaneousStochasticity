"""Particles which start at one point, at three viscosities, in a smooth flow and in a rough flow; writes clouds.npz and spread.npz."""
import sys
import numpy as np
from shells import CSTAR, run, shells, spline

GAMMA, L, T, DT = 0.5, 8, 1e5, 0.03
R = ((CSTAR / GAMMA) ** 0.5 * T) ** (1 / (2 - GAMMA))  # the length R_0(T)


def flows(seed):
    """All shells, and only the largest one."""
    c = np.stack([spline(a) for a in shells(L, seed)])
    return {"rough": c, "smooth": np.concatenate([0 * c[:-1], c[-1:]])}


def step(kind):
    return DT if kind == "rough" else 50 * DT


if __name__ == "__main__":
    what, out = sys.argv[1:]
    if what == "clouds":
        frames = np.linspace(0, 1, 61)[1:] ** 1.5  # the clouds grow like t^(1/(2-gamma))
        data = {}
        for kind, c in flows(200).items():
            for nu in (30, 3, 0.3):
                when = np.maximum(1, np.round(frames * T / step(kind)).astype(int))
                data[f"{kind}_{nu}"] = run(c, GAMMA, nu, step(kind), 4000, when, seed=5).astype(np.float32)
                print(kind, nu, data[f"{kind}_{nu}"][:, -1].std(0) / R, flush=True)
        np.savez_compressed(out, R=R, T=T, time=frames * T, **data)
    else:
        nus = np.array([100, 30, 10, 3, 1, 0.3])
        var = {k: np.zeros((8, len(nus))) for k in ("rough", "smooth")}
        for env in range(8):
            for kind, c in flows(200 + env).items():
                for i, nu in enumerate(nus):
                    x = run(c, GAMMA, nu, step(kind), 400, [round(T / step(kind))], seed=env + 1)[:, 0]
                    var[kind][env, i] = x.var(0, ddof=1).sum()
            print(env, flush=True)
            np.savez(out, R=R, T=T, nu=nus, **var)
