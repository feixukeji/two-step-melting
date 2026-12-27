"""Enumerate a coupled star. Match the two triples of faces by total b and c."""
import math
from collections import defaultdict
from itertools import product
from grid import np, basis, box, p

T = 8
g = box(1)
R0 = np.rint(g.R0@np.linalg.inv(basis)).astype(int)
letters = []
for a, b, c in product(range(-4, 5), repeat=3):
    cost = a*a+a*b+b*b+c*c
    if cost <= T:
        letters.append((a, b, c, cost))
letters.sort(key=lambda x: x[3])


def groups(start):
    data = defaultdict(list)

    def rec(j, cost, x, y, z, lab):
        if j == start+3:
            data[x, y, z, cost].append(lab)
            return
        u, v = R0[j]
        for a, b, c, w in letters:
            if w+cost > T:
                break
            rec(j+1, cost+w, x+a-u*c, y+b-v*c, z+c, lab+[a, b, c])

    rec(start, 0, 0, 0, 0, [])
    return data


def configs():
    first, last = groups(0), groups(3)
    for (x, y, z, w), rows in first.items():
        for j in range(T-w+1):
            others = last.get((-x, -y, -z, j))
            if others is not None:
                yield np.hstack([np.repeat(rows, len(others), axis=0),
                                 np.tile(others, (len(rows), 1))]).reshape(-1, 6, 3)


def measure(labels, beta):
    # Set s and slip to zero on the first spoke. The other five form a dual tree.
    inv = np.zeros((6, 6))
    inv[1:, 1:] = np.linalg.inv(g.C.toarray()[1:, 1:])
    Q = labels[:, :, :2]@basis
    c = labels[:, :, 2]
    b = Q-g.R0*c[:, :, None]
    s = c@inv.T
    sig = inv@b + s[:, :, None]*g.R
    assert np.max(abs(s@g.C.T-c)) < 1e-10
    assert np.max(abs(g.C.toarray()@sig-Q-(s@g.Ds.T).reshape(-1, 2, 6).transpose(0, 2, 1))) < 1e-10
    D = (g.P@g.dv).toarray()
    flat = sig.transpose(0, 2, 1).reshape(-1, 12)
    ext = flat@g.P.T
    mean = ext@D/3
    el = .5*((mean@D.T-ext)**2).sum(1)
    a = (Q**2).sum((1, 2))
    dc = (c*c).sum(1)
    w = ((mean@g.dv.T-flat)@g.W.T+s@g.W_s.T).ravel()
    v = 2*np.pi*np.array([1., -1/np.sqrt(3)])
    assert np.max(abs((g.W@g.dv).toarray())) < 1e-10
    return np.stack([el, a, dc, np.cos(p*w),
                     np.exp(-v@v/(6*beta))*np.cos(mean@v)], axis=1)


def tail(h):
    # Outside the cutoff W >= 9. Use a*a+a*b+b*b >= (a*a+b*b)/2.
    # The first five labels determine the last one by neutrality.
    z = sum(math.exp(-a*a-a*b-b*b-c*c)
            for a, b, c in product(range(-9, 10), repeat=3))
    z += 3*2*math.exp(-50)/(1-math.exp(-10))*(1+2/math.expm1(.5))**2
    assert z < 6.5
    return 2*math.exp(-(h-1)*(T+1))*6.5**5


def main():
    beta = 4.8
    pool = []
    obs = []
    count = 0
    for a in configs():
        pool.append(a)
        count += len(a)
        if count >= 15000:
            obs.append(measure(np.concatenate(pool), beta))
            pool, count = [], 0
    if count:
        obs.append(measure(np.concatenate(pool), beta))
    el, W, C, angle, pos = np.concatenate(obs).T
    print('W<=', T, 'neutral count', len(el), ' c!=0 count', np.count_nonzero(C))
    print('beta=', beta, ' w0=1.  Ed, P(c!=0), Gtheta, Gv, P(Q!=0|c!=0), P(Q!=0|c=0)')
    prev = None
    for d in [1., 1.2, 1.5, 2., np.inf]:
        weight = np.exp(-beta*(el+W+(d*C if np.isfinite(d) else 0)))
        if not np.isfinite(d):
            weight *= C == 0
        weight /= weight.sum()
        cur = np.array([weight@angle, weight@pos])
        cp = weight[C > 0].sum()
        cond = weight[(C > 0) & (W > .5)].sum()/cp if cp else float('nan')
        print('%4g  %.9g %.11g %.11g %.9g %.9g' %
              (d, cp, *cur, cond, weight[(C == 0) & (W > .5)].sum()/(1-cp)))
        if prev is not None:
            assert min(cur-prev) > -2*tail(beta)
        prev = cur
    print('uniform absolute error for unconditioned means <= %.4g (before rounding)' % tail(beta))


if __name__ == '__main__':
    main()

