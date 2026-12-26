"""Three exact checks for the bounded-exception formula. Python 3.10+."""
from itertools import permutations, product, groupby
from collections import Counter
from functools import cache
from math import factorial


def legal(x):
    return all(a >= b >= 0 for a,b in zip(x,x[1:]))


def add(x,i,h):
    return x[:i]+(x[i]+h,)+x[i+1:]


def literal(k,n,d):
    @cache
    def go(x,last,r):
        if x[-1]==n:
            return Counter({int(r%d!=0):1})
        ans=Counter()
        for i in range(k):
            if x[i]==n or (i and x[i]==x[i-1]):
                continue
            v=go(add(x,i,1),i,r+1 if i==last else 1)
            bump=int(i!=last and r%d!=0)
            for b,z in v.items():
                ans[b+bump]+=z
        return ans
    return go((0,)*k,-1,0)


def reflected(k,n,d,bmax):
    box=[x for x in product(range(n+1),repeat=k) if legal(x)]
    end=(n,)*k

    # Independent convention: suffix offset and permutations of the start.
    def shift(x):
        return tuple(x[i]//d+sum(x[j]%d>=x[j+1]%d for j in range(i,k-1))
                     for i in range(k))

    @cache
    def paths(x,y):
        if not legal(x) or not legal(y) or any(a>b or (b-a)%d for a,b in zip(x,y)):
            return 0
        t=(sum(y)-sum(x))//d
        a,b=shift(x),shift(y)
        ans=0
        for p in permutations(range(k)):
            inv=sum(p[i]>p[j] for i in range(k) for j in range(i+1,k))
            delta=[b[i]-a[p[i]] for i in range(k)]
            if min(delta)<0:
                continue
            v=factorial(t)
            for l in delta:
                v//=factorial(l)
            ans+=(-1)**inv*v
        return ans

    @cache
    def gap(x,y,i,j):
        if x==y:
            return int(i<0 or j<0 or i!=j)
        v=paths(x,y)
        if not v:
            return 0
        if i<0 and j<0:
            return v
        if sum(y)-sum(x)==d:
            return sum(add(x,l,d)==y and l!=i and l!=j for l in range(k))
        return sum(paths(add(x,r,d),add(y,s,-d))
                   for r in range(k) for s in range(k) if r!=i and s!=j)

    @cache
    def go(x,i,b):
        if b==0:
            return gap(x,end,i,-1)
        ans=0
        for y in box:
            if any(a>c or (c-a)%d for a,c in zip(x,y)):
                continue
            for j in range(k):
                w=gap(x,y,i,j)
                if not w:
                    continue
                for h in range(1,n-y[j]+1):
                    z=add(y,j,h)
                    if h%d and legal(z):
                        ans+=w*go(z,j,b-1)
        return ans

    return [go((0,)*k,-1,b) for b in range(bmax+1)]


def brute(k,n,d):
    """Unaided enumeration of every filling word in small rectangles."""
    c=Counter()
    for w in product(range(k),repeat=k*n):
        x=[0]*k
        for i in w:
            x[i]+=1
            if x[i]>n or not legal(x):
                break
        else:
            c[sum(len(list(g))%d!=0 for _,g in groupby(w))]+=1
    return c


def target(x,y,d):
    """Gap count by the Lean convention, summing over all target permutations."""
    if not legal(x) or not legal(y) or any((a-b)%d for a,b in zip(x,y)):
        return 0
    def shift(v):
        return tuple(a//d-sum(v[j]%d>=v[j+1]%d for j in range(i))
                     for i,a in enumerate(v))
    s,t=shift(x),shift(y)
    n=sum(t)-sum(s)
    if n<0:
        return 0
    ans=0
    for z in permutations(t):
        delta=[a-b for a,b in zip(z,s)]
        if min(delta)<0:
            continue
        sign=(-1)**sum(a<b for i,a in enumerate(z) for b in z[i+1:])
        den=1
        for a in delta:
            den*=factorial(a)
        ans+=sign*(factorial(n)//den)
    return ans


@cache
def dynamic(x,y,d):
    if x==y:
        return 1
    return sum(dynamic(z,y,d) for i in range(len(x))
               if x[i]+d<=y[i] and legal(z:=add(x,i,d)))


if __name__=='__main__':
    count=small=gaps=0
    for k,maxn in [(1,6),(2,9),(3,7),(4,5)]:
        for d in [1,2,3,4]:
            for n in range(maxn+1):
                c=literal(k,n,d)
                if k**(k*n)<=40000:
                    assert brute(k,n,d)==c
                    small+=1
                v=reflected(k,n,d,5)
                assert v==[c[b] for b in range(6)],(k,n,d,v,c)
                count+=len(v)
                if k==3 and d==2:
                    print('n',n,'counts at b=0..5',*v)
    for k,n in [(2,7),(3,5),(4,4)]:
        box=[x for x in product(range(n+1),repeat=k) if legal(x)]
        for d in [1,2,3,4]:
            for x,y in product(box,repeat=2):
                assert target(x,y,d)==dynamic(x,y,d),(x,y,d)
                gaps+=1
            dynamic.cache_clear()
    print('rectangle coefficients',count)
    print('complete distributions checked by brute force',small)
    print('individual gaps checked by target reflection',gaps)
    assert reflected(2,2,2,2)[2]==0
    print('2 by 2 with exactly two odd runs: 0')

