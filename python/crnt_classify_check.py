"""Exhaustive check of the classification claim: for every signature t in {+,-,0}^s,
the orthant graph Gamma(t) is connected (or has <=1 vertex) UNLESS s==3 and t==(0,0,0).
Also checks the two lemmas separately: (A) single-flip adjacency between occupied patterns;
(B) exact component count. Prints per-s summary; exit 1 on any counterexample."""
import itertools, sys, time
def sc(v): return sum(1 for i in range(1,len(v)) if v[i]!=v[i-1])
def occupied(t):
    free=[i for i,x in enumerate(t) if x==0]
    out=[]
    for combo in itertools.product([1,-1],repeat=len(free)):
        v=list(t)
        for i,x in zip(free,combo): v[i]=x
        if sc(v)>=2: out.append(tuple(v))
    return out
def components(occ,s):
    n=len(occ)
    if n<=1: return n, n
    par=list(range(n))
    def f(a):
        while par[a]!=a: par[a]=par[par[a]]; a=par[a]
        return a
    for i in range(n):
        for j in range(i+1,n):
            red=[occ[i][k] for k in range(s) if occ[i][k]==occ[j][k]]
            if sc(red)>=2: par[f(i)]=f(j)
    return n, len({f(i) for i in range(n)})
bad=[]
for s in range(1, int(sys.argv[1])+1):
    t0=time.time(); nsig=0; ndisc=0; flipfail=0; flippairs=0
    for t in itertools.product([1,-1,0],repeat=s):
        nsig+=1
        occ=occupied(t); occset=set(occ)
        # (A) single-flip lemma: any two occupied patterns differing in exactly one coord are adjacent
        for v in occ:
            for k in range(s):
                if t[k]!=0: continue
                w=list(v); w[k]=-w[k]; w=tuple(w)
                if w in occset:
                    flippairs+=1
                    red=[v[i] for i in range(s) if i!=k]
                    if sc(red)<2: flipfail+=1; bad.append(('flip',t,v,k))
        nv,nc=components(occ,s)
        if nc>1:
            ndisc+=1
            if not (s==3 and t==(0,0,0)): bad.append(('disc',t,nv,nc))
    print(f"s={s}: signatures={nsig} disconnected={ndisc} single-flip-pairs={flippairs} single-flip-failures={flipfail} ({time.time()-t0:.1f}s)", flush=True)
print("COUNTEREXAMPLES:", bad if bad else "none")
sys.exit(1 if bad else 0)
