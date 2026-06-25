"""
Empirical pre-eval: is M(G) connected for the concrete 4-reaction network {0<->A, 2A<->3A}?
Reduced (faithful up to the connected 2-dim scaling action) to the family
  f(x) = -x^3 + b x^2 - c x + 1,  (b,c) in R^2_{>0}   [k3=k0=1, b=k2, c=k1]
Multistationary iff f has >=2 distinct positive roots. We grid (b,c), mark the region,
and count connected components. >1 component => disconnection at r=4 (r*=4). 1 => this net connected.
"""
import numpy as np
from scipy.ndimage import label

def npos_float(b, c):
    r = np.roots([-1.0, b, -c, 1.0])
    pos = [z.real for z in r if abs(z.imag) < 1e-7 and z.real > 1e-7]
    # distinct
    pos = sorted(pos)
    dist = [p for k, p in enumerate(pos) if k == 0 or p - pos[k-1] > 1e-6]
    return len(dist)

N = 400
B = np.linspace(0.02, 12, N)
C = np.linspace(0.02, 12, N)
grid = np.zeros((N, N), dtype=int)
for i, b in enumerate(B):
    for j, c in enumerate(C):
        grid[i, j] = 1 if npos_float(b, c) >= 2 else 0

lab, ncomp = label(grid)  # 4-connectivity
sizes = [(lab == k).sum() for k in range(1, ncomp + 1)]
print(f"grid {N}x{N} over (b,c) in (0,12]^2")
print(f"multistationary cells: {int(grid.sum())}  ({100*grid.sum()/grid.size:.1f}% of grid)")
print(f"connected components (4-conn): {ncomp}  sizes: {sorted(sizes, reverse=True)[:6]}")
# sample a multistationary point to report a concrete witness
ys, xs = np.where(grid == 1)
if len(xs):
    bi, ci = B[ys[len(ys)//2]], C[xs[len(xs)//2]]
    print(f"example multistationary (b,c)=({bi:.3f},{ci:.3f}), pos roots={npos_float(bi,ci)}")
