"""Exact checks for the two-variable regular Hadamard construction. Python 3, NumPy."""
import numpy as np
from math import isqrt
if not __debug__: raise ValueError('Keep assertions enabled')
def table(s):
    return np.array([['-0+'.index(x)-1 for x in row] for row in s.split()],np.int64)
B=table('+++0 0+++ +0-- --0+')
T=table('000- +000 0-00 00-0')
Y=table('0--0 00+- +00+ ++00')
X=table('0-+0 00++ -00+ -+00')
Y8=table('0+-0 ++00 +00- +0+0 0--0 00++ -00- 0-0+')
X8=table('0++0 +-00 +00+ -0+0 0-+0 00-+ -00+ 0-0-')
H8=table('00+0 0000 0000 0+00 000+ 0000 0000 +000')
Z8=table('--0+ ---- -+-+ -0+- -+-0 -++- ++-- 0+++')
def kernel(v):
    a,b,c,d=v
    row=np.array([0,a,b,c,d,-c,b,-a])
    return np.array([np.r_[-row[8-j:],row[:8-j]]*(-1)**j for j in range(8)])
eye=np.eye(4,dtype=np.int64)
for a,b,c,d in [*eye,*[x+y for i,x in enumerate(eye) for y in eye[:i]]]:
    p=2*(a*a+b*b+c*c)+d*d
    P=a*b-b*c+b*d+c*d
    Q=a*a-c*c+2*a*c+2*b*d
    D=kernel((a,b,c,d))@X8
    assert np.array_equal((D*D).sum(1)-2*p,[4*P-2*Q,-4*P]*4)
for v in [(1,-1,-1,-1),(-1,1,-3,1)]:
    D=kernel(v)@Z8
    r=2*sum(x*x for x in v[:3])+v[3]**2
    assert np.array_equal((D*D).sum(1),r*np.array([3,4,4,3]*2))
    assert all(D[i,j]==0 for i,j in [(0,0),(3,3),(4,1),(7,2)])
print("Eight-class polynomial identities and input tables at 7,23 verified")
def skew(u,v):
    return u.T@v-v.T@u
def coeffs(m):return m[np.triu_indices(4,1)]
for a,b in [(1,0),(0,1),(1,1)]:
    K=np.array([[0,a,b,-a],[-a,0,-a,-b],[-b,a,0,a],[a,b,-a,0]])
    q=2*a*a+b*b
    assert np.array_equal(K.T@K,q*np.eye(4))
    for j,(y,d,u,v) in enumerate(zip(Y,K@X,B,K@T)):
        assert d@d==2*q and v@v==q
        l=coeffs(skew(y[None,:],d[None,:]))
        assert l[0]-l[5]==l[2]-l[3]==(2*a if j!=3 else -2*a)
        U=coeffs(skew(u[None,:],v[None,:]))
        assert U[1]==U[4]==0 and U.sum()==0
print('All polynomial coefficient checks passed')
def build(r,constant,variable,divisor):
    h0=len(constant)
    # prime cases and F_27 = F_3[X]/(X^3-X-1), base-3 coordinate labels
    if r==27:
        def digits(n):return (n%3,n//3%3,n//9)
        def value(t):return sum((x%3)*3**i for i,x in enumerate(t))
        def add(x,y):return value([a+b for a,b in zip(digits(x),digits(y))])
        def mul(x,y):
            u,v,w=digits(x);a,b,c=digits(y)
            return value((u*a+v*c+w*b,u*b+v*a+v*c+w*b+w*c,u*c+v*b+w*a+w*c))
    else:
        def add(x,y):return (x+y)%r
        def mul(x,y):return x*y%r
    squares={mul(x,x) for x in range(1,r)}
    assert len(squares)==(r-1)//2
    neg=next(x for x in range(r) if add(x,1)==0)
    assert neg not in squares
    for h in range(r):
        x,y=1,0;lines=[]
        for _ in range(r+1):
            lines.append((x,y))
            if h0==8:
                # g=(1+2i)^(-1)
                t=pow(5,-1,r)
                x,y=(x+2*y)*t%r,(y-2*x)*t%r
            else:
                x,y=add(mul(h,x),mul(neg,y)),add(x,mul(h,y))
            if y==0:break
        if len(lines)==r+1 and x not in squares:break
    else:raise ValueError('no generator')

    W=np.zeros((r,r,4),np.int64)
    W[0,0]=[1,0,0,0] if divisor==2 else 1
    for j,(x,y) in enumerate(lines):
        for t in range(1,r):
            row=constant[j%h0]+(1 if t in squares else -1)*variable[j%h0]
            assert (row%divisor==0).all()
            W[mul(t,x),mul(t,y)]=(-1)**(j//h0)*row//divisor
    assert (W.sum((0,1))==r*W[0,0]).all()
    assert ((abs(W).sum(-1)==1) if divisor==2 else (abs(W)==1)).all()
    print('field',r,'classes',h0,'generator',str(h)+'+i' if h0==4 else '1/(1+2i)')
    return W.reshape(([3]*6 if r==27 else [r,r])+[4])
def prime(n):return all(n%k for k in range(2,isqrt(n)+1))
def invert(M):
    for j,n in enumerate(M.shape[:-1]):M=np.take(M,(-np.arange(n))%n,axis=j)
    return M
def reals(C):
    assert (C.real==C.real.astype(np.int64)).all() and (C.imag==C.imag.astype(np.int64)).all()
    return C.real.astype(np.int64),C.imag.astype(np.int64)
def product(p,r):
    U=build(p,Y8,X8,2) if p in [7,23] else build(p,Y,X,2)
    W=build(r,H8,Z8,1) if r in [7,23] else build(r,B,T,1)
    a,b,c,d=np.moveaxis(U,-1,0)
    z=a+1j*b;w=c+1j*d
    a,b,c,d=np.moveaxis(invert(U),-1,0)
    zs=a-1j*b;ws=c-1j*d
    a,b,c,d=np.moveaxis(W,-1,0)
    f=a+1j*c;g=b-1j*d
    mul=np.multiply.outer
    h,j=reals(mul(z,f)+mul(w,g))
    k0,l=reals(-mul(ws,f)+mul(zs,g))
    F=np.stack([h,k0,j,-l],axis=-1)
    k=p*r
    assert (abs(F)==1).all() and (F.reshape(-1,4).sum(0)==k).all()
    n=4*k*k
    m=next(t for t in range(2*n+k+1,20*n,k) if prime(t))
    # Exact finite-field transform on the additive group. All axes have prime length.
    D=F
    for j,s in enumerate(F.shape[:-1]):
        w=next(w for w in range(2,m) if pow(w,s,m)==1)
        L=np.array([[pow(w,i*l,m) for i in range(s)] for l in range(s)],dtype=np.int64)
        assert s*m*m<2**63
        D=np.moveaxis(np.tensordot(L,np.moveaxis(D,j,0),axes=1)%m,0,j)
    inv=D
    for j,s in enumerate(F.shape[:-1]):inv=np.take(inv,(-np.arange(s))%s,axis=j)
    assert ((D*inv%m).sum(-1)%m==n).all()
    print('k',k,'order',n,'margins',2*k,'all',k*k,'shifts verified modulo',m)

    if k==9:
        ids=np.indices(F.shape[:-1]).reshape(len(F.shape)-1,-1)
        ix=tuple((x[None,:]-x[:,None])%m0 for x,m0 in zip(ids,F.shape))
        A,B0,C,D0=np.moveaxis(F[ix],-1,0)
        rev=np.ravel_multi_index(tuple(-x%m0 for x,m0 in zip(ids,F.shape)),F.shape[:-1])
        def R(P):return P[:,rev]
        H0=np.block([[-A,R(B0),R(C),R(D0)],[R(B0),A,-R(D0.T),R(C.T)],[R(C),R(D0.T),A,-R(B0.T)],[R(D0),-R(C.T),R(B0.T),A]])
        assert (H0.sum(0)==2*k).all() and (H0.sum(1)==2*k).all()
        assert np.array_equal(H0@H0.T,n*np.eye(n))
        print('Full order 324 Gram and margins verified')
if __name__=="__main__":
    for p,r in [(3,3),(11,19),(27,11),(11,43),(11,59),(11,67),(19,43),(11,83),
                (23,11),(23,19),(23,43),(11,7),(11,23),(7,23),(23,7),(23,23)]:
        product(p,r)
