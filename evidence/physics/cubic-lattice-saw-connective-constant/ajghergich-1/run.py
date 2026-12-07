"""Certify an upper bound for cubic-lattice self-avoiding walks.

Enumerate the length-15 memory states of walks with no cycles of length at
most 16. Build the transfer matrix and check a positive integer certificate
for its growth rate. See README.md for coverage and integer overflow bounds.
"""

import itertools as it
import json
import resource
import sys
import time

import numpy as np

D=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
DI={v:i for i,v in enumerate(D)}
# The preceding vertex is always at (-1, 0, 0) in a canonical state.
DELTAS=D[:1]+D[2:]
BATCH_SIZE=250_000


def functions(d):
    """Yield the signed coordinate permutations that take d to +e_1."""
    for axes in it.permutations(range(3)):
        for signs in it.product((-1,1),repeat=3):
            def apply(p, axes=axes, signs=signs):
                return tuple(p[a]*s for a,s in zip(axes,signs))
            if apply(d)==D[0]:
                yield apply


def positions(steps):
    p=(0,0,0)
    for s in steps:
        p=tuple(a+b for a,b in zip(p,D[s]))
        yield p


def balls(t,b):
    """List possible age-t displacements with remaining budget b."""
    return [None]+[p for p in it.product(range(-b,b+1),repeat=3)
                   if 0<sum(map(abs,p))<=b and sum(p)%2==t%2]


class Machine:
    def __init__(self,k,y):
        # The youngest y vertices are encoded as a sequence of step directions.
        # Each older vertex has its own field in the key. Zero means absent.
        old=[balls(t,k-t) for t in range(y+1,k)]
        bix=[{p:i for i,p in enumerate(b)} for b in old]
        widths=[(len(b)-1).bit_length() for b in old]
        shifts=list(it.accumulate([0]+widths))
        self.widths=widths
        self.shifts=shifts
        self.lastbits=shifts[-1]
        books=[]
        for d in DELTAS:
            funcs=list(functions(d))
            books.append((funcs,[tuple(DI[f(v)] for v in D) for f in funcs]))
        rotations=books[0][1]
        def normal(ss):
            return min(tuple(g[i] for i in ss) for g in rotations)
        # Walk backwards from the tip, fixing the immediately preceding step.
        # Enumerate all short self-avoiding sequences modulo its stabilizer.
        frontier={(1,)}
        younger=[]
        for _ in range(y-1):
            younger.extend(sorted(frontier))
            nex=set()
            for ss in frontier:
                known={(0,0,0),*positions(ss)}
                endpoint=tuple(positions(ss))[-1]
                for i,v in enumerate(D):
                    if tuple(a+b for a,b in zip(endpoint,v)) not in known:
                        nex.add(normal(ss+(i,)))
            frontier=nex
        younger.extend(sorted(frontier))
        younger_index={ss:i for i,ss in enumerate(younger)}
        self.start=np.array([younger_index[(1,)]<<self.lastbits],dtype=np.uint64)
        assert len(younger).bit_length()+self.lastbits <= 64
        # Precompute the effect of a step followed by a signed permutation.
        # The youngest sequence determines which permutations can minimize the
        # full key. Break any remaining tie by the older vertex fields.
        self.transforms=[]
        all_young_p=[tuple(positions(s)) for s in younger]
        for d,(funcs,perms) in zip(DELTAS,books):
            # Direction indices are paired with their opposite directions.
            nd=DI[d]^1
            young_ok=np.array([d not in p for p in all_young_p])
            def move(p):
                return tuple(a-b for a,b in zip(p,d))
            unrot_young=[(nd,)+ss[:y-1] for ss in younger]
            all_codes=[list(map(lambda g: tuple(g[i] for i in ss),perms)) for ss in unrot_young]
            mins=list(map(min,all_codes))
            uz=np.array([younger_index[s]<<self.lastbits if valid else 0
                         for valid,s in zip(young_ok,mins)],dtype=np.uint64)
            rs=np.asarray([sum(1<<j for j,seq in enumerate(codes) if seq==mn)
                           for codes,mn in zip(all_codes,mins)],dtype=np.uint8)
            offsets=[np.array([bix[0].get(f(move(p[-1])),0) if len(p)==y else 0
                               for p in all_young_p],dtype=np.uint64) for f in funcs]
            trans=[[
                np.array([bix[t+1].get(f(move(p)),0)<<shifts[t+1] if p is not None else 0
                          for p in b],dtype=np.uint64)
                for t,b in enumerate(old[:-1])]
               for f in funcs]
            collisions=[b.get(d,0) for b in bix]
            self.transforms.append((young_ok,uz,rs,offsets,trans,collisions))
        print('preprocess', len(younger), self.lastbits, flush=True,file=sys.stderr)

    def successors(self, keys):
        """Yield a validity mask and canonical targets for each possible step."""
        young=(keys >> self.lastbits).astype(np.intp)
        digits=[((keys>>s)&((1<<w)-1)).astype(np.intp) for s,w in zip(self.shifts,self.widths)]
        for young_ok,uz,rs,offsets,trans,collisions in self.transforms:
            valid=young_ok[young]
            for c,dig in zip(collisions,digits):
                if c:
                    valid &= (dig!=c)
            local_young=young[valid]
            local_dig=[dig[valid] for dig in digits[:-1]]
            allow=rs[local_young]
            best=np.full(len(allow),np.iinfo(np.uint64).max,dtype=np.uint64)
            for g in range(8):
                eligible=(allow&(1<<g))!=0
                if not eligible.any():
                    continue
                sb=offsets[g][local_young[eligible]]
                for table,dig in zip(trans[g],local_dig):
                    sb |= table[dig[eligible]]
                best[eligible]=np.minimum(best[eligible],sb)
            yield valid, uz[local_young] | best

    def expand(self,n):
        """Form the sorted set of states reached after exactly n steps."""
        keys=self.start
        for i in range(2,n+1):
            start=time.monotonic()
            pool=np.empty(5*len(keys),dtype=np.uint64)
            end=0
            for batch_start in range(0,len(keys),BATCH_SIZE):
                for _,successors in self.successors(keys[batch_start:batch_start+BATCH_SIZE]):
                    pool[end:end+len(successors)]=successors
                    end+=len(successors)
            pool=pool[:end]
            pool.sort()
            distinct=np.ones(len(pool),dtype=bool)
            distinct[1:]=pool[1:]!=pool[:-1]
            keys=pool[distinct]
            del pool,distinct
            print('depth',i,len(keys),f'{time.monotonic()-start:.3f}',flush=True,file=sys.stderr)
        return keys

    def build(self,keys):
        """Store one target per valid direction, preserving multiplicities."""
        edges=np.empty((5,len(keys)),dtype=np.int32)
        edges.fill(len(keys))
        alive_before=0
        for start in range(0,len(keys),BATCH_SIZE):
            end=min(start+BATCH_SIZE,len(keys))
            for e,(valid,nex) in zip(edges,self.successors(keys[start:end])):
                idx=np.searchsorted(keys,nex)
                if np.any(idx>=len(keys)) or not np.array_equal(keys[idx],nex):
                    raise AssertionError('states are not closed')
                e[start:end][valid]=idx
            if start==0:
                print('first edges',end,flush=True,file=sys.stderr)
        return edges


def certify(edges,iterations,p,q):
    n=edges.shape[1]
    w=np.ones(n+1,dtype=np.float64)
    w[-1]=0
    alive=w.astype(bool)
    # The final array element stands for a forbidden step and remains zero.
    # Repeatedly remove states with no successor that is still alive.
    while True:
        live_next=alive[edges[0]]
        for a in edges[1:]:
            live_next|=alive[a]
        if np.array_equal(alive[:-1],live_next):
            break
        alive[:-1]=live_next
    print('live', np.count_nonzero(alive),flush=True,file=sys.stderr)
    assert np.any(alive)
    w[~alive]=0
    clock=time.monotonic()
    for t in range(iterations):
        fw=w[edges[0]]
        for a in edges[1:]:
            fw+=w[a]
        w[:-1]=fw/fw.max()
        if t in (0,3,7,15,31,63,99):
            print('iter',t+1,f'{time.monotonic()-clock:.3f}',flush=True,file=sys.stderr)
    v=np.maximum(1,np.rint(w*10**12).astype(np.int64))
    v[~alive]=0
    av=v[edges[0]]
    for a in edges[1:]:
        av+=v[a]
    assert 0 < p and 0 < q
    # The five terms in a row are nonnegative. This also bounds the magnitude
    # of the difference because both products are nonnegative.
    assert q*5*int(v.max()) < 2**63 and p*int(v.max()) < 2**63
    difference=q*av-p*v[:-1]
    worst=int(np.max(difference, where=alive[:-1], initial=-(2**63)))
    print('max live row diff',worst,flush=True,file=sys.stderr)
    if worst>0:
        raise ArithmeticError('integer certificate failed')
    return {'interval':['3',f'{p}/{q}']}


def main():
    start=time.monotonic()
    machine=Machine(16,8)
    keys=machine.expand(15)
    edges=machine.build(keys)
    del keys
    print('build total',time.monotonic()-start,flush=True,file=sys.stderr)
    interval=certify(edges,48,473191,100000)
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print('elapsed',time.monotonic()-start,'peak RSS (Linux KiB, macOS bytes)',peak,
          flush=True,file=sys.stderr)
    print(json.dumps(interval))


if __name__=='__main__':
    main()
