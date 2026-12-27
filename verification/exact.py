"""Star enumeration without disclinations and the free Fourier symbol."""
from itertools import product
from math import pi, exp, sqrt
import numpy as np
from numba import njit
A = sqrt(3)/2
basis = np.array([[1., 0.], [.5, A]])
a = np.array([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]) @ basis
ja = np.stack((-a[:,1],a[:,0]),axis=1)
v = 2*pi*np.array([1.,-1/sqrt(3)])


@njit
def star_sum(vectors, angles, tangent, beta, cutoff):
    # Six outward spokes. Fix the first slip and close after five increments.
    total = np.zeros((len(beta), 6))
    steps = np.zeros(5, np.int64)
    cost = np.zeros(6, np.int64)
    slip = np.zeros((6,2))
    pos = 0
    cnt = 0
    while pos >= 0:
        i = steps[pos]
        if i >= len(vectors) or cost[pos]+vectors[i,2]>cutoff:
            steps[pos]=0
            pos -= 1
            continue
        steps[pos] += 1
        cost[pos+1] = cost[pos]+vectors[i,2]
        for j in range(2):
            slip[pos+1,j] = slip[pos,j]+vectors[i,j]
        if pos < 4:
            pos += 1
            continue
        core = cost[5]+round(slip[5,0]**2+slip[5,1]**2)
        if core > cutoff:
            continue
        cnt += 1
        rx=ry=rot=strain=el=0.
        for i in range(1,6):
            p = slip[i,0]*angles[i,0]+slip[i,1]*angles[i,1]
            el += p*p
            rx += angles[i,0]*p
            ry += angles[i,1]*p
            rot += slip[i,0]*tangent[i,0]+slip[i,1]*tangent[i,1]
            strain += p
        E = core+.5*(el-(rx*rx+ry*ry)/3)
        ori = np.cos(rot)
        pv = np.cos((rx*v[0]+ry*v[1])/3)
        for j in range(len(beta)):
            w = np.exp(-beta[j]*E)
            total[j,0] += w
            total[j,1] += w*ori
            total[j,2] += w*pv
            total[j,3] += w*strain**2
            total[j,4] += w*E
            total[j,5] += w*E*ori
    return total,cnt


def star():
    m=22
    zs=sorted([(i+.5*j,A*j,i*i+i*j+j*j) for i,j in product(range(-8,9),repeat=2)
               if i*i+i*j+j*j<=m],key=lambda z:z[2])
    beta=np.array([2.,2.5,3.,4.,6.,10.])
    raw,cnt=star_sum(np.array(zs),a,ja,beta,m)
    norm=raw/raw[:,0,None]
    proj=np.zeros((6,12))
    for i in range(6):
        proj[i,2*i:2*i+2]=a[i]
    circ=np.kron(np.eye(6)-np.roll(np.eye(6),-1,axis=0),np.eye(2))
    Q=np.linalg.inv(proj.T@proj+2*circ.T@circ)
    G=ja.ravel()
    s=.4
    tail=exp(-(beta.min()-s)*(m+1))*(1+sqrt(2*pi/s))**10
    print("star w0=1 cutoff",m,"terms",cnt,"partition tail bound %.4g"%tail)
    print("beta   <cos6omega>   Gaussian      d_beta       <cos vu>      f''_I")
    for b,(_,ori,pv,ss,E,Ec) in zip(beta,norm):
        pv*=exp(-v@v/(6*b))
        lf=exp(-G@Q@G/(2*b))
        assert ori>=lf-1e-10 and ori*E-Ec>=-1e-10 and 6-b*ss>=-1e-9
        print("%4g  %.10f  %.10f  %.8f  %.9f  %.9f"%(b,ori,lf,ori*E-Ec,pv,6-b*ss))


def symbol():
    print("w, k^2 Cov(unit rotation), beta*S_long, beta*S_trans free")
    U=a[:3]
    P=np.zeros((3,6))
    for i in range(3):
        P[i,2*i:2*i+2]=U[i]
    rot=ja[:3].ravel()/sqrt(3)
    direction=np.array([.8,.6])
    for w in [.25,1.,4.]:
        k=.0005*direction
        x,y=np.exp(1j*(basis@k))
        C=np.kron([[1,-1,x],[-y,x,-x]],np.eye(2))
        Q=np.linalg.inv(P.T@P+2*w*C.conj().T@C)
        B=np.kron(np.exp(-1j*np.array([1,2])*np.sum(basis@k)/3),np.eye(2))@C
        R=np.stack((direction,direction[::-1]*[-1,1]))
        sp=(R@B@Q@B.conj().T@R.T).real
        print("%g %.9g %.9g %.5g"%(w,(k@k)*(rot@Q@rot).real,sp[0,0],sp[1,1]))
        assert abs(w*sp[0,0]-1)<1e-5 and sp[1,1]<1e-5


if __name__ == "__main__":
    star()
    symbol()
