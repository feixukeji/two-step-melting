"""Integer right inverse and constant patches for the relaxed model."""
from grid import np, box, J, basis


def inverse():
    g = box(1)
    C = g.C.toarray().astype(int)
    Gamma = np.sqrt(3)*J(basis)
    head = np.rint(g.head@np.linalg.inv(basis)).astype(int)
    o = np.rint(g.o@np.linalg.inv(basis)).astype(int)
    route = np.zeros_like(C)
    route[1:, 1:] = np.rint(np.linalg.inv(C[1:, 1:])).astype(int)
    lifts = []
    targets = []
    for k, v in enumerate(np.eye(2, dtype=int)):
        c = np.zeros(6, dtype=int)
        c[np.flatnonzero((o == 0).all(axis=1))[0]] = 1
        c[np.flatnonzero((o == -v).all(axis=1))[0]] = -1
        s = route@c
        assert np.array_equal(C@s, c)
        for f in range(6):
            q = np.zeros_like(o)
            q[f] = v
            b = q-o*c[:, None]
            assert np.all(b.sum(axis=0) == 0)
            B = -route@b-head*s[:, None]
            # Check integrality in the Gamma basis and verify the physical coordinates.
            assert np.array_equal(-C@(B+head*s[:, None])+o*c[:, None], q)
            lifts.append(np.r_[(B@Gamma).T.ravel(), s])
            targets.append((q@Gamma).T.ravel())
    T = np.linalg.solve(np.array(targets), np.array(lifts)).T
    Q = np.hstack((-g.Cv.toarray(), -g.Ds.toarray()))
    Pi = np.eye(18)-T@Q
    gauge = np.concatenate(((np.sqrt(3)*J(g.a)*g.I.toarray()).T.ravel(),
                            g.d.toarray().ravel()))
    err = max(abs(Q@T-np.eye(12)).max(), abs(Pi@Pi-Pi).max(),
              abs(Pi@gauge-gauge).max())
    print('12 integer lifts; QT, Pi^2 and gauge residual %.5g; ||T|| %.6g' %
          (err, np.linalg.norm(T, 2)))
    assert err < 1e-12


def cutoff(x):
    a = np.clip(x, 0., 1.)
    return 1-a**3*(10+a*(-15+6*a))


def test(r):
    # The potential is -1/sqrt(3) up to 6r and zero beyond 10r. Patch near (8r,0).
    # Store only nearby rows. Compare the two triangle orientations in each row.
    N = 14*r+5
    def values(i, j):
        x, y = i+.5*j, np.sqrt(3)*j/2
        original = -cutoff((np.hypot(x, y)/r-6)/4)/np.sqrt(3)
        eta = cutoff(np.hypot(x-8*r, y)/(r/4)-2)
        return original + eta*(-.5/np.sqrt(3)-original)
    def grad(i, j):
        a, b = values(i, j), values(i+1, j)
        c, d = values(i, j+1), values(i+1, j+1)
        up = np.stack([b-a, c-a], axis=-1)@inv
        down = np.stack([d-c, d-b], axis=-1)@inv
        return up, down
    inv = np.linalg.inv(basis.T)
    f = h = 0.
    j = np.arange(-N, N+1)[None, :]
    for n in range(-N, N+1, 32):
        i = np.arange(n-1, min(n+32, N+1))[:, None]
        a, b = grad(i, j)
        f += (a[1:]**2+b[1:]**2).sum()
        h += ((a[1:]-b[1:])**2+(a[1:]-b[:-1])**2).sum()
        h += ((a[1:, 1:]-b[1:, :-1])**2).sum()
    assert abs(values(0, 0)+1/np.sqrt(3)) < 1e-14
    assert abs(values(8*r+1, 0)+.5/np.sqrt(3)) < 1e-14
    print('r=%d ||phi||^2=%.8g r^2||tau||^2=%.8g' % (r, f, h*r*r))
    return f, h*r*r


if __name__ == '__main__':
    inverse()
    x = np.array([test(r) for r in [4, 8, 16, 32, 64]])
    assert (x[-1]/x[-2] < 1.2).all()

