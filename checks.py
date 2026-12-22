"""Independent small-instance checks. Python 3, standard library only."""
from math import comb, exp, fsum, log, log1p, sqrt, pi, cos, sin
from itertools import product, combinations
from random import Random


def thermal(t):
    # t = y-1. Avoid subtracting two nearly equal numbers.
    x = t / (2 * (1 + sqrt(1+t)))
    return (x+1)*log1p(x) - (x*log(x) if x else 0.0)


def check_cube(m, c=1):
    q = [comb(m, j) / (1 << m) for j in range(m+1)]
    t = [c*((m-2*j)/m)**2 for j in range(m+1)]
    gap = abs(fsum((-1)**j * q[j] * thermal(t[j]) for j in range(m+1)))
    n = m // 2
    assert gap >= c/(128*n*n*sqrt(n))
    return gap, gap*m**2.5/c


def folded(m, s):
    n = 1 << (m-1)
    b = [[0]*n for i in range(n)]
    for i in range(n):
        for j in range(m-1):
            b[i][i ^ (1 << j)] = 1
        b[i][i ^ (n-1)] = s
    return b


def test_local():
    # Integer version of the two shears with redundant bit removed.
    # B = [[0,M],[M,0]]. Global scaling does not affect this comparison.
    mats = [folded(6,s) for s in (1,-1)]
    n = len(mats[0])
    def entry(M,i,j):
        return M[i%n][j%n] if (i//n)!=(j//n) else 0
    bb = [[[sum(entry(a,i,z)*entry(a,z,j) for z in range(2*n))
             for j in range(2*n)] for i in range(2*n)] for a in mats]
    count = 0
    for k in (1,2):
        for cut in combinations(range(2*n),k):
            def ok(d):
                return all(entry(mats[0],i,j)==d[a]*d[b]*entry(mats[1],i,j)
                    and bb[0][i][j]==d[a]*d[b]*bb[1][i][j]
                    for a,i in enumerate(cut) for b,j in enumerate(cut))
            assert any(ok(d) for d in product([1,-1], repeat=k))
            count += 1
    print('Folded 6-cube, 64 physical sites, exact switches for',count,'subsets')


def check_fejer(d):
    idx = range(4*d)
    t = [sin(pi*j/(4*d))**2 for j in idx]
    w = [(-1)**j*(sin(pi*j/4)**2/(d*t[j]) if j else d)/(4*d) for j in idx]
    err = max(abs(fsum(x*cos(2*pi*j*h/(4*d)) for j,x in enumerate(w)))
              for h in range(d+1))
    assert err < 2e-12 and abs(fsum(map(abs,w))-1)<2e-12
    gap = abs(2*fsum(x*thermal(y) for x,y in zip(w,t)))
    assert gap > 1/(768*d*d)
    return err, gap*d*d


def test_og():
    # Products of random reflections give exact orthogonal matrices.
    # This is a parity check, not uniform group sampling or orbit estimation.
    rng = Random(1107)
    for m in (4,6,10):
        eye = [[int(i==j) for j in range(m)] for i in range(m)]
        a = [r[:] for r in eye]
        for step in range(1,201):
            while True:
                v = [rng.randrange(11) for j in range(m)]
                c = sum(x*x for x in v)%11
                if c: break
            for row in a:
                t = 2*sum(x*y for x,y in zip(v,row))*pow(c,-1,11)
                for j in range(m):
                    row[j] = (row[j]-t*v[j])%11
            b = [[(a[i][j]-eye[i][j])%11 for j in range(m)] for i in range(m)]
            rank = 0
            for j in range(m):
                pivot = next((i for i in range(rank,m) if b[i][j]),None)
                if pivot is None: continue
                b[pivot],b[rank]=b[rank],b[pivot]
                inv=pow(b[rank][j],-1,11)
                for i in range(rank+1,m):
                    t=inv*b[i][j]
                    b[i]=[(y-t*x)%11 for x,y in zip(b[rank],b[i])]
                rank+=1
            assert (m-rank)%2 == step%2
    print('Orthogonal products over F_11, 600 exact fixed-space parity checks')


if __name__ == '__main__':
    test_og()
    test_local()
    print('Cube with c=1. Columns m, gap per site, scaled by m^(5/2)')
    for m in [16,32,64,128,256,512,1024,2048]:
        print('%5d  %.10e  %.8f'%(m,*check_cube(m)))
    print('Limit %.8f'%(7*sqrt(2*pi)*1.202056903159594/pi**3))
    print('Moment relaxation c=1. Columns d, max cosine error, d^2 times gap')
    for d in [8,16,32,64,128,256]:
        print('%5d  %.3e  %.8f'%(d,*check_fejer(d)))
