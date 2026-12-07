"""Bound cubic self-avoiding walks with a finite three-step transfer matrix."""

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
DIRECTIONS=(0,2,3,4,5)
SLOT_BY_DIRECTION=np.array([0,-1,1,2,3,4],dtype=np.intp)
BATCH_SIZE=250_000
WEIGHT_SCALE=10**12
WEIGHT_RADIX=10**6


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
        self.contact_direction=np.array(
            [-1 if point is None else DI[point] for point in old[-1]],dtype=np.int8
        )
        books=[]
        for d in DELTAS:
            funcs=list(functions(d))
            books.append((funcs,[tuple(DI[f(v)] for v in D) for f in funcs]))
        self.frames=np.array([perms for _,perms in books],dtype=np.uint8)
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

    def parts(self, keys):
        young=(keys >> self.lastbits).astype(np.intp)
        digits=[((keys>>s)&((1<<w)-1)).astype(np.intp) for s,w in zip(self.shifts,self.widths)]
        return young,digits

    def step(self, young, digits, slot, record_frame=False):
        young_ok,uz,rs,offsets,trans,collisions=self.transforms[slot]
        valid=young_ok[young]
        for c,dig in zip(collisions,digits):
            if c:
                valid &= (dig!=c)
        local_young=young[valid]
        local_dig=[dig[valid] for dig in digits[:-1]]
        allow=rs[local_young]
        best=np.full(len(allow),np.iinfo(np.uint64).max,dtype=np.uint64)
        frame=np.full(len(allow),255,dtype=np.uint8) if record_frame else None
        for g in range(8):
            eligible=np.flatnonzero((allow&(1<<g))!=0)
            if len(eligible)==0:
                continue
            candidate=offsets[g][local_young[eligible]]
            for table,dig in zip(trans[g],local_dig):
                candidate |= table[dig[eligible]]
            previous=best[eligible]
            if record_frame:
                frame[eligible[candidate<previous]]=g
            best[eligible]=np.minimum(previous,candidate)
        if record_frame and np.any(frame==255):
            raise AssertionError('no canonical frame for a valid step')
        return valid,uz[local_young] | best,frame

    def successors(self, keys):
        """Yield a validity mask and canonical targets for each possible step."""
        young,digits=self.parts(keys)
        for slot in range(5):
            valid,targets,_=self.step(young,digits,slot)
            yield valid,targets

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
        if len(keys)>np.iinfo(np.int32).max:
            raise ArithmeticError('target indices exceed signed 32-bit range')
        edges=np.empty((5,len(keys)),dtype=np.int32)
        edges.fill(len(keys))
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

    def excursions(self, keys, edges):
        """List the allowed three-step paths that return to the age-15 site."""
        n=len(keys)
        exclusions=[]
        for first_slot,first_direction in enumerate(DIRECTIONS):
            starts_by_batch=[]
            ends_by_batch=[]
            for first in range(0,n,BATCH_SIZE):
                end=min(first+BATCH_SIZE,n)
                chunk=keys[first:end]
                last_digit=(chunk>>self.shifts[-2]) & ((1<<self.widths[-1])-1)
                contact=self.contact_direction[last_digit]
                eligible=(contact>=0) & (contact//2!=first_direction//2)
                eligible &= edges[first_slot,first:end]!=n
                local=np.flatnonzero(eligible)
                if len(local)==0:
                    continue
                young,digits=self.parts(chunk[local])
                valid,key1,frame1=self.step(young,digits,first_slot,record_frame=True)
                if not valid.all() or not np.array_equal(key1,keys[edges[first_slot,first+local]]):
                    raise AssertionError('first excursion step disagrees with the base graph')
                step2=self.frames[first_slot,frame1,contact[local]]
                step3=self.frames[first_slot,frame1,first_direction^1]
                if np.any(step2==1):
                    raise AssertionError('second excursion step is not transverse')
                target=np.full(len(local),n,dtype=np.int32)
                for second_slot,second_direction in enumerate(DIRECTIONS):
                    group=np.flatnonzero(step2==second_direction)
                    if len(group)==0:
                        continue
                    young,digits=self.parts(key1[group])
                    valid,key2,frame2=self.step(young,digits,second_slot,record_frame=True)
                    group=group[valid]
                    col2=np.searchsorted(keys,key2)
                    if np.any(col2>=n) or not np.array_equal(key2,keys[col2]):
                        raise AssertionError('second excursion state missing from the base graph')
                    last_direction=self.frames[second_slot,frame2,step3[group]]
                    last_slot=SLOT_BY_DIRECTION[last_direction]
                    if np.any(last_slot<0):
                        raise AssertionError('third excursion step is not transverse')
                    target[group]=edges[last_slot,col2]
                complete=target!=n
                starts_by_batch.append((first+local[complete]).astype(np.int32))
                ends_by_batch.append(target[complete])
            starts=np.concatenate(starts_by_batch) if starts_by_batch else np.empty(0,dtype=np.int32)
            ends=np.concatenate(ends_by_batch) if ends_by_batch else np.empty(0,dtype=np.int32)
            exclusions.append((starts,ends))
        return exclusions


def block_transfer(edges,exclusions,weights):
    """Apply A^3 and subtract each excluded path once."""
    current=weights
    for _ in range(3):
        following=np.empty_like(weights)
        following[-1]=0
        following[:-1]=current[edges[0]]
        for direction in edges[1:]:
            following[:-1]+=current[direction]
        current=following
    for starts,ends in exclusions:
        # Within one first-direction slot, each start occurs at most once.
        current[starts]-=weights[ends]
    return current


def floor_cube_times(weights,p,q):
    """Compute floor(p^3 * weights / q^3) without a wide machine product."""
    denominator=q**3
    whole,fraction=divmod(p**3,denominator)
    high,low=np.divmod(weights,WEIGHT_RADIX)
    quotient,remainder=np.divmod(fraction*high,denominator)
    residual=remainder*WEIGHT_RADIX + fraction*low
    return whole*weights + quotient*WEIGHT_RADIX + residual//denominator


def verify_cube(edges,exclusions,weights,alive,p,q):
    max_weight=int(weights.max())
    if not 0 < p or not 0 < q:
        raise ArithmeticError('endpoint must be positive')
    denominator=q**3
    _,fraction=divmod(p**3,denominator)
    largest=max(
        125*max_weight,
        fraction*(max_weight//WEIGHT_RADIX),
        (denominator-1)*WEIGHT_RADIX + fraction*(WEIGHT_RADIX-1),
        p**3*max_weight//denominator,
    )
    if largest>=2**63:
        raise ArithmeticError('integer certificate exceeds signed 64-bit range')
    if np.any(weights[alive]<=0) or np.any(weights[~alive]!=0):
        raise ArithmeticError('live states must have positive weights')
    bw=block_transfer(edges,exclusions,weights)
    if np.any(bw<0):
        raise ArithmeticError('excursion subtraction exceeds the base paths')
    minimum=2**63-1
    worst_state=None
    for first in range(0,len(weights)-1,BATCH_SIZE):
        end=min(first+BATCH_SIZE,len(weights)-1)
        live=alive[first:end]
        if not live.any():
            continue
        allowed=floor_cube_times(weights[first:end],p,q)
        slack=allowed-bw[first:end]
        slack[~live]=2**63-1
        row=int(slack.argmin())
        if int(slack[row])<minimum:
            minimum=int(slack[row])
            worst_state=first+row
    if worst_state is None:
        raise ArithmeticError('no live states')
    exact_difference=p**3*int(weights[worst_state])-q**3*int(bw[worst_state])
    print('minimum floor slack',minimum,'row',worst_state,'exact lhs minus rhs',exact_difference,
          flush=True,file=sys.stderr)
    if minimum<0:
        raise ArithmeticError('integer certificate failed')


def certify(edges,exclusions,iterations,p,q):
    n=edges.shape[1]
    alive=np.ones(n+1,dtype=bool)
    alive[-1]=False
    # The final array element represents a forbidden step.
    # Repeatedly remove states with no successor that is still alive.
    while True:
        has_successor=block_transfer(edges,exclusions,alive.astype(np.int64))>0
        live_next=alive & has_successor
        if np.array_equal(alive,live_next):
            break
        alive=live_next
    print('live', np.count_nonzero(alive),flush=True,file=sys.stderr)
    if not np.any(alive):
        raise ArithmeticError('no live states')
    w=alive.astype(np.float64)
    clock=time.monotonic()
    for t in range(iterations):
        fw=block_transfer(edges,exclusions,w)
        # The floating-point iteration only proposes weights.
        np.maximum(fw,0,out=fw)
        fw[~alive]=0
        w=fw/fw.max()
        if t in (0,3,7,15,31,63,99):
            print('block iter',t+1,f'{time.monotonic()-clock:.3f}',flush=True,file=sys.stderr)
    v=np.maximum(1,np.rint(w*WEIGHT_SCALE).astype(np.int64))
    v[~alive]=0
    verify_cube(edges,exclusions,v,alive,p,q)
    return {'interval':['3',f'{p}/{q}']}


def main():
    start=time.monotonic()
    machine=Machine(16,8)
    keys=machine.expand(15)
    edges=machine.build(keys)
    exclusions=machine.excursions(keys,edges)
    del keys
    print('three-step exclusions',sum(len(starts) for starts,_ in exclusions),
          flush=True,file=sys.stderr)
    print('build total',time.monotonic()-start,flush=True,file=sys.stderr)
    interval=certify(edges,exclusions,48,47319,10000)
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print('elapsed',time.monotonic()-start,'peak RSS (Linux KiB, macOS bytes)',peak,
          flush=True,file=sys.stderr)
    print(json.dumps(interval))


if __name__=='__main__':
    main()
