"""Finite-box bounds at fixed core energies. Work with negative logs to avoid underflow."""
from grid import box, p, sp, np
from scipy.sparse.linalg import splu
from scipy.spatial.distance import pdist
from math import log, pi, exp, sqrt


def energy(matrix, tests):
    lu = splu(matrix.tocsc())
    sol = lu.solve(tests.T)
    assert np.max(abs(matrix@sol-tests.T)) < 2.e-6
    return np.sum(tests*sol.T, axis=1)/2, sol


def main(L=36):
    g = box(L)
    w, Ed = 5., 2000000.
    bc, bm, bh = 40., .002, 5.e-10
    r = np.array([1, 2, 4, 8, 12])
    mid = L//2
    ends = [((mid-j//2, mid), (mid+(j+1)//2, mid)) for j in r]
    assert min(sqrt(3)/2*min(x[0]+1, L-y[0], mid+1, L-mid)/j
               for j, (x, y) in zip(r, ends)) >= .8
    test = np.stack([np.eye(1, g.n, g.ids[y])[0]-np.eye(1, g.n, g.ids[x])[0]
                     for x, y in ends])
    path = np.zeros((len(r), g.m))
    for k, (x, y) in enumerate(ends):
        for u in range(x[0], y[0]):
            path[k, g.es[u, x[1], 0]] = 1.
    assert np.array_equal(path@g.d, test)
    omega = (p*test)@g.W
    vs = np.hstack((4*pi*test, 0*test))
    assert np.allclose((4*pi*path)@g.P@g.dv, vs)
    nf = len(g.faces)
    # Cold regime. Integrate phonons at zero charge and bound the other sectors.
    D = g.P@g.dv
    cold = energy(D.T@D, np.vstack((omega@g.dv, vs)))[0]/bc
    x = exp(-bc*min(w, Ed)/2)
    err = 2*np.expm1(3*nf*(np.log1p(x)-np.log1p(-x)))
    print('w0=%g Ed=%g L=%d edges=%d faces=%d' % (w, Ed, L, g.m, nf))
    print('cold beta=%g omitted error in G <= %.6g' % (bc, err))
    print('r   zero-sector Gtheta    Gv')
    for j, at, av in zip(r, *np.exp(-cold.reshape(2, -1))):
        assert min(at, av) > err
        print('%2d  %.8f %.8f' % (j, at, av))

    # First suppress disclinations. Use a Gaussian lower bound and a graph Laplacian for the reverse bound.
    free, X = energy(g.P.T@g.P+2*w*(g.Cv.T@g.Cv), omega)
    b = (g.Cv@X).reshape(2, nf, -1).transpose(1, 0, 2).reshape(nf, -1)
    lap = g.C@g.C.T
    u = np.zeros_like(b)
    u[1:] = splu(lap[1:, 1:].tocsc()).solve(b[1:])
    assert np.max(abs(lap@u-b)) < 2e-9
    z = u+2*w*b
    diam = np.array([pdist(z0).max() for z0 in z.reshape(nf, 2, -1).transpose(2, 0, 1)])
    ell, h = 4*pi/sqrt(3), 1+12*w
    eta = 1-2*diam/ell
    assert np.min(eta) > .3
    # In shortest-vector units the reciprocal norm squared is at least (i*i+j*j)/2.
    S = ell**2/(2*bm*h)
    log_mass = lambda s: 2*(np.log1p(np.exp(-s/2))-np.log1p(-np.exp(-s/2)))
    al = free/bm-g.m*log_mass(S*eta)
    print("diameters", np.round(diam, 6), "largest log loss", max(g.m*log_mass(S*eta)))
    au = free/bm
    # For each nonzero c the shifted Gaussian sum is bounded by its value at zero shift.
    assert bm*Ed > max(au)+log(32*nf)+20
    au += 1e-8
    # Reserve half the cost for path length. Sum the remaining half without constraints.
    vl = S*r/2-g.m*log_mass(S/2)
    vu = (4*pi)**2*r/(2*bm)
    print('middle beta=%g eta_min=%.6g, angular free -log per doubling (infinite plane) %.7g'
          % (bm, min(eta), p*p*log(2)/(2*pi*(sqrt(3)/2)*bm*w)))
    print('r   -log Gtheta [lower,upper]   -log Gv [lower,upper]')
    for line in zip(r, al, au, vl, vu):
        print('%2d  %10.4f %10.4f     %10.4f %10.4f' % line)
    assert np.all((0 < al) & (al < au)) and np.all((0 < vl) & (vl < vu))

    # Hot regime. The independent edge comparison bounds both characters from above.
    # Adding the squared angle fixes the real gauge and leaves the g test unchanged.
    O = sp.hstack([g.W, g.W_s], format='csr')
    gs = p*test@O
    gs[:, 2*g.m:] -= 2*pi*path
    M = sp.bmat([[g.P, None], [sqrt(2*w)*g.Cv, sqrt(2*w)*g.Ds],
                 [None, sqrt(2*Ed)*g.C], [g.W, g.W_s]], format='csr')
    hu = energy(M.T@M, gs)[0]/bh
    a = bh*(1+96*w+12*Ed)
    cost = (5/6)**2*(2*pi)**2/(2*a)
    # Reserve half the exponent. Bound the other sum by (1+2/expm1(cost/4))**3.
    assert cost > 100
    hl = r*cost/2-3*g.m*np.log1p(2/np.expm1(cost/4))
    hv = (4*pi)**2*r/(2*bh)
    print('hot beta=%g a=%.7g' % (bh, a))
    print('r  -log Gtheta [lower,upper]   -log Gv [lower,upper]')
    for line in zip(r, hl, hu, hl, hv):
        print('%2d  %10.4f %11.5g      %10.4f %11.5g' % line)
    assert np.all((0 < hl) & (hl < hu) & (hl < hv))


if __name__ == '__main__':
    main()

