"""Check the eight-variable design by integer coefficient comparisons."""
from verify_products import np, build,Y,X,coeffs,skew,eye
def M(v):
 a,b,c,d=v
 return np.array([[a,b,c,d],[b,-a,d,-c],[c,-d,-a,b],[d,c,-b,-a]])
def N(v):
 a,b,c,d=v
 return np.array([[-d,-c,b,a],[c,-d,-a,b],[a,b,c,d],[b,-a,d,-c]])
for x in eye:
 for y in eye:
    h=coeffs(skew(M(x),N(y)))
    assert np.array_equal(h,h[1]*np.array([0,1,1,1,-1,0]))
    for f in (M,N):
        assert np.array_equal(f(x+y).T@f(x+y),((x+y)@(x+y))*eye)
print("Design coefficient identities verified.")
def make(q):
    U=build(q,Y,X,2)
    ids=np.indices(U.shape[:-1]).reshape(U.ndim-1,-1)
    ix=tuple((x[None,:]-x[:,None])%m for x,m in zip(ids,U.shape))
    rev=np.ravel_multi_index(tuple(-x%m for x,m in zip(ids,U.shape)),U.shape[:-1])
    A,B,C,D=np.moveaxis(U[ix],-1,0)
    T=np.stack([A,-C,B,-D])
    a,b,c,d=T
    R=a@(c+d).T+b@(c-d).T
    assert (R==R.T).all()
    assert np.array_equal(sum(t@t.T for t in T),q*q*np.eye(q*q))
    print("Weak amicability and T identities verified at order",q*q)
    if q!=3:return
    S=np.diag([1,-1])
    J=np.array([[0,1],[-1,0]])
    R=np.kron(S,np.eye(q*q,dtype=int)[:,rev])
    def design(v):
        P=np.tensordot(M(v[:4]),T,axes=1)
        Q=np.tensordot(N(v[4:]),T,axes=1)
        a,b,c,d=[np.kron(np.eye(2,dtype=int),p)+np.kron(J,s) for p,s in zip(P,Q)]
        return np.block([[-a,b@R,c@R,d@R],[b@R,a,-d.T@R,c.T@R],
                         [c@R,d.T@R,a,-b.T@R],[d@R,-c.T@R,b.T@R,a]])
    L=[design(v) for v in np.eye(8,dtype=int)]
    assert (sum(abs(h) for h in L)==1).all()
    for i,h in enumerate(L):
        assert np.array_equal(h@h.T,q*q*np.eye(8*q*q))
        for j in range(i): assert (h@L[j].T+L[j]@h.T==0).all()
    print("OD(72;9,9,9,9,9,9,9,9) verified coefficient by coefficient.")
for q in (3,11,19,27):make(q)
