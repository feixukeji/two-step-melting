"""Triangular box with fixed exterior. Cartesian components occupy separate blocks."""
from types import SimpleNamespace
import numpy as np
from scipy import sparse as sp

A = np.sqrt(3)/2
basis = np.array([[1., 0.], [.5, A]])
p = 2*np.pi/np.sqrt(3)
axes = [(1, 0), (0, 1), (-1, 1)]


def J(x):
    return np.stack((-x[..., 1], x[..., 0]), axis=-1)


def parts(v):
    return sp.hstack([sp.diags(x) for x in v.T], format='csr')


def box(L):
    coords = [(i, j) for i in range(L) for j in range(L)]
    ids = {x: i for i, x in enumerate(coords)}
    es = {}
    for x, y in coords:
        for k, (dx, dy) in enumerate(axes):
            for a in [0, 1]:
                es.setdefault((x-a*dx, y-a*dy, k), len(es))
    n, m = len(ids), len(es)
    ends = np.empty((m, 2), dtype=int)
    faces = {}
    adj = np.empty((m, 2), dtype=int)
    tail = np.empty((m, 2))
    head = np.empty((m, 2))
    for (x, y, k), e in es.items():
        dx, dy = axes[k]
        ends[e] = [ids.get((x, y), n), ids.get((x+dx, y+dy), n)]
        tail[e] = (x, y)
        head[e] = (x+dx, y+dy)
        lr = [((x, y, 0), (x, y-1, 1)),
              ((x-1, y, 1), (x, y, 0)),
              ((x-1, y, 0), (x-1, y, 1))][k]
        adj[e] = [faces.setdefault(f, len(faces)) for f in lr]
    I, O = [sp.csr_matrix((np.ones(m), (np.arange(m), idx)), shape=(m, n+1))[:, :n]
            for idx in ends.T]
    d = O-I
    C = sp.csr_matrix((np.tile([1., -1.], m), (adj.ravel(), np.repeat(np.arange(m), 2))),
                      shape=(len(faces), m))
    assert (C@d).nnz == 0 and len(faces) == m-n+1
    # The lower face with vertices (x+1,y), (x+1,y+1), (x,y+1) is based at (x,y+1).
    o = np.array([(x, y+a) for x, y, a in faces])@basis
    head, tail = head@basis, tail@basis
    a = head-tail
    P = parts(a)
    R = np.sqrt(3)*J(head)
    R0 = np.sqrt(3)*J(o)
    W = (I+O).T@parts(J(a))/6
    W_s = (np.sqrt(3)/6)*O.T
    Cv = sp.block_diag((C, C), format='csr')
    dv = sp.block_diag((d, d), format='csr')
    Ds = Cv@parts(R).T-parts(R0).T@C
    return SimpleNamespace(**locals())

