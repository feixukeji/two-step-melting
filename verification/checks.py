"""Gauge invariance, discrete stress, block routing and tilted lattice sums."""
from grid import J, box, basis, p, parts, A, axes, np, sp
from scipy.linalg import svd

rng = np.random.default_rng(803121)


def geom():
    g = box(6)
    nf = len(g.faces)
    c = g.C
    B = rng.normal(size=2*g.m)
    s = rng.integers(-4, 5, g.m)
    n = rng.integers(-5, 6, g.n)
    Bs = B + parts(np.sqrt(3)*J(g.a)).T@(g.I@n)
    ss = s + g.d@n
    Q = -g.Cv@B-g.Ds@s
    w = g.W@B+g.W_s@s
    err = [g.P@(Bs-B), c@(ss-s), -g.Cv@Bs-g.Ds@ss-Q,
           g.W@Bs+g.W_s@ss-w-n*np.sqrt(3),
           np.exp(1j*p*(g.W@Bs+g.W_s@ss-w))-1]
    # Interpolate an independent scalar field on each triangle.
    height = rng.normal(size=(9, 9))
    phi = np.zeros((nf, 2))
    psi = np.zeros(nf)
    for (x, y, d), f in g.faces.items():
        verts = np.array([[(x, y), (x+1, y), (x, y+1)],
                         [(x, y+1), (x+1, y), (x+1, y+1)]][d])
        z = height[tuple((verts+1).T)]
        pts = verts@basis
        grad = np.linalg.solve(pts[1:]-pts[:1], z[1:]-z[:1])
        phi[f] = J(grad)
        psi[f] = -np.sqrt(3)*z[0]
    tau = g.P@g.Cv.T@phi.T.ravel()
    err.extend([g.P.T@tau-g.Cv.T@phi.T.ravel(),
                -g.Ds.T@phi.T.ravel()+c.T@psi,
                phi.T.ravel()@Q+psi@(c@s)+tau@(g.P@B)])
    e = max(np.max(abs(x)) for x in err)
    assert e < 2e-11
    print('gauge and Airy: max residual %.4g' % e)
    # Include exterior stars in the edge differences.
    nodes, ends = np.unique(np.vstack([g.tail, g.head]), axis=0, return_inverse=True)
    i, j = (sp.csr_matrix((np.ones(g.m), (np.arange(g.m), e)), shape=(g.m, len(nodes)))
            for e in ends.reshape(2, -1))
    G = sp.hstack(((j-i)@(i+j).T@parts(J(g.a))/6,
                   np.sqrt(3)*((j-i)@j.T/6-sp.eye(g.m)))).toarray()
    M = sp.bmat([[g.P, None], [g.Cv, g.Ds], [None, c]]).toarray()
    _, vals, vt = svd(M, full_matrices=False)
    keep = vals > 1e-9
    assert (~keep).sum() == g.n and np.linalg.norm(G@vt[~keep].T) < 1e-10
    print('local 6x6 nullity %d max quotient %.9g' %
          (g.n, np.linalg.norm((G@vt[keep].T)/vals[keep], 2)**2))


def block(L):
    # Route residuals on a fixed dual tree in order of discovery.
    tris = []
    for i in range(L):
        for j in range(L-i):
            tris.append([(i, j), (i+1, j), (i, j+1)])
            if i+j+2 <= L:
                tris.append([(i+1, j), (i+1, j+1), (i, j+1)])
    edge, kinds, data = {}, [], []
    for k, t in enumerate(tris):
        for a, b in zip(t, t[1:]+t[:1]):
            vec = tuple(np.subtract(b, a))
            sign = 1 if vec in axes else -1
            if sign < 0:
                a, b = b, a
            if (a, b) not in edge:
                edge[a, b] = len(edge)
                kinds.append(axes.index(tuple(np.subtract(b, a))))
            data.append((k, edge[a, b], sign))
    N = len(tris)
    C = np.zeros((N, len(edge)))
    for i, e, s in data:
        C[i, e] = s
    tree = []
    seen = {0}
    for i in range(N-1):
        for e in range(len(edge)):
            pts = set(np.nonzero(C[:, e])[0])
            if len(pts) == 2 and len(pts & seen) == 1:
                tree.append(e)
                seen |= pts
                break
        else:
            raise RuntimeError('disconnected')
    # The three side sums and N-1 curls determine the last curl.
    T = np.eye(N+2)[:3]
    Q = np.zeros((N, N+2))
    Q[:-1, 3:] = np.eye(N-1)
    Q[-1] = -(T[0]-T[1]+T[2])-Q[:-1].sum(0)
    B = T[kinds]/L
    B[tree] += np.linalg.solve(C[:-1, tree], (-Q-C@B)[:-1])
    assert np.max(abs(C@B+Q)) < 1e-10
    a = np.array(axes)@basis
    num = parts(a[kinds])@sp.block_diag([B]*2).toarray()
    den = np.vstack([parts(a)@sp.block_diag([T]*2).toarray(), sp.block_diag([Q]*2).toarray()])
    _, vals, vt = svd(den, full_matrices=True)
    assert vals[-1] > 1e-10 and np.linalg.norm(num@vt[-1]) < 1e-10
    print('block L=%d, N=%d, twice max quotient %.8g' %
          (L, N, 2*np.linalg.norm((num@vt[:-1].T)/vals, 2)**2))


def tilt(K):
    # Invert the tilted characteristic function at its mean. The half shift gives a half-lattice mean.
    kappa = K+1
    b = np.arange(-8, 9)
    x = np.array(np.meshgrid(b, b)).reshape(2, -1).T
    bxy = x@basis
    size = 256
    freq = np.fft.fftfreq(size)*2*np.pi
    for center in [0, .5]:
        w = np.exp(-kappa*((bxy-[center, 0])**2).sum(axis=1))
        w /= w.sum()
        V = np.cov(bxy.T, aweights=w, ddof=0)
        y = np.zeros((size, size))
        y[tuple(x.T)] = w
        cf = np.fft.fft2(y)*np.exp(1j*center*freq[:, None])
        assert abs(cf.imag).max() < 1e-12
        for scale in (10., 40., 160.):
            N = 2*int(np.ceil(scale/np.linalg.eigvalsh(V)[0]/2))
            # Resize the grid on the natural scale of the tilted law to limit aliasing.
            width = np.sqrt(np.linalg.eigvalsh(V)[-1]*N)
            m = max(256, int(16*width))
            assert m < 2400
            y = np.zeros((m, m))
            y[tuple(x.T)] = w
            cf = np.fft.fft2(y)*np.exp(2j*np.pi*center*np.fft.fftfreq(m)[:, None])
            val = np.mean(cf.real**N)*N*2*np.pi*np.sqrt(np.linalg.det(V))/A
            print('tilt K=%d shift=%.1f N=%d grid=%d u(centre)=%+.6g N*u=%+.6g' %
                  (K, center, N, m, val-1, N*(val-1)))
            assert abs(val-1) < .1


if __name__ == '__main__':
    geom()
    for L in [2, 4, 8, 16]:
        block(L)
    for K in [2, 10]:
        tilt(K)

