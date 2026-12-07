"""Certify a reflection average of a 14-site Heisenberg dual."""
import base64
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
import json
import math
from time import perf_counter
import zlib

import numpy as np

# Exact orbit coefficient data by retiredrats, Left to Solve PR #218678,
# head d67b8fc810056030c7e435122444ef45925c85fe.
OPERATORS = """
c-n1QTaxS`2;ES3mArK=Q+NN{xJ1!F((^Z%5ae|Z^xxm#U;Dtnf1l0_^zSqOC;uO?aT_6E7w{11G6nF#>j^Q!7J~UiXA=m4xInm@>J;D<P#eHYz*C^3HRdUhPj>-|=-~6&&tG>-T>gd8xgAwgewlrXuWNk#kmu7Z
Og*WArQL)uNh!WL%t9*j+4aRHG_ssShe`--K74&p6u2kpdeqdNdK~oeE83-4K|qh2E}O^Y8<%2|@|1pstZ%VS@#VL!)-9xcs<@<}tdOL#R3HFjxNezo8K<Oz#dDVmqb%cPFtVr>ai6YlG)~5B%lvB|<l_0uo7Njk
k}ey#3Fj!;lzu^l@nqV5_>0&hSGIUwPr03^mukJj)OMzA>3o=xig<s~0Fv)}IF2F}F~y&(p%uT~Vfm_u>*1*VX;JO%;g@af7du6v?89sZn7zL^KG0ThMu*oo<Mj8ThTh?SDS-K-Y>NG5ZM+D6IDTAHXNlv`AJ<%8
?5+6V5}z0#f<E$b`~0hI@Gs}hBtkQIM0zWQ4mw^+_cgF}fZ~8VQ)DpWBVqTO3e<mTT><gD6MMZG0m+9sAnOobm2<~A9p<!Kt{aUh9cC90G4V@lq!!adX-YdbB7HQ2lO7ErduLg*;$eXN(s^#-@AYD7cFyAvXGTFs
(Z}Un(=a$<I(<fL3@Xl_Du!ol0hP#OZ(&x!<^mPzAe0)-YJ=p(#3|1XGD(j<2nCrOK8#-xi(V$+uf3eRu13AJR-AiB1*pEamCpC1agHYC#)pp0`f$wch=yHWTH~;zbuDTwRf!Y_<`?mDSW!ANhb2csBY~AqM@c^X
0v$47H!=^F47TfYP9;oAXOHlB;bdGLp&G@(r#NIiKTN1V(i9IwtM;vjk-1nh#n3#H6X5RKkmT^h!<<ypjR+oQ$qjhK7X`S;0pb7&sHLQhkFuLGO7$%DUQ^FbeDztC4)yl1nz~9&eOOQ^Rx^KI-@9&whtvU_64}F?
yE{A%DHkhJH+j7oRl(N#k9KsOjn=cyXtk(R%Hg1ClHa!Pmq^)OD1BZ{r;re1wYGsnUNwEXVmgHzpd6hbcaVsN-$-j7K_uO2^mK<5yeqU)aZ&P4n`*k?>^;Jk#5?VrH?{G@FPE-v-5xyf1V&Kayk_$cexg<)C*H@~
cwuv(Pp>taQJnxv0HeXMqf+(%Y*9|RHI;QZm`M-v+0Cv=5t4K_R<r;u*qJnoy?1D-Hg-EA!}dt=6=`h`_s-sh<BTzMrVVonIv!rVxLzMvP;2RE{&-={Isu%lC9BsJ$6&BRrTQG>Oh=hamP<!qMh^J5s}}gDr05!E
j9*Z)3?)Zb{(*>#pLZd8WkYa0<sUTmkad+;{srM=A#D$boiuV+SUI~X?pH4!`{QuJkg(cgcG*gOCPjQW{Wwni&G8sxZh!{F_A0-9Nbn%Xa+9ZYc84Pz;Nv^VOY3IN$iKL8kIKcj=K_bFJB>%a9aE_Ry&Q0+3K4uH
-#MgOAF>*!nf40dvz;dK&az8IZ}RNV(+M}|&?%;C#u<+m<9EZ&m+!z|o!1A`%omr<J_sum(2P*36~1V(Rsj1!vL>N!4PW^k<bLm0aw47%|8zr?ZKZQ-DdCWP(3Q@<<SX~S<o>Ajvg-(k5x2tC!o7Xd&TZkEEflRd
Y=y!Jvy}8$;EtL{c0D;Ltt>`nui8^TCZ9VbfK=`f&G>Rgx%E{uy`4>%BnU*3!bM?|y$)P%xZt=uzbv&irt2)XvDj9LsnvcyHyC6+b7BnUMs#54t~zn|OJ$<d3KOW!f0e?JL8a6-SC$h1Np~5db&Ied&gWq51^HLr
i)K*OjoGHflJ&_x3L@-gcpA)h)Z8aRqbJRa%**Asva~Y{sJM*51j?Ra%N+|8$|q+K7)Xom<q>CWQkB4(wS|k0n6kOBiM8@+e0Cw0I3IPa-&<DKv2R_`amYqte6bDSUYOnDDQ$Bd$UKlnFL@dtl!00_hm)E}S(WbT
!w2`X5U|^;pjtX(_z7EYxt(t{IH1HJY~(ZZEG?(>5YK`(@>jWSKh1Wa?ab^Jw0HkMsjH)$M8AkZwBO?bP9MvN2O{aWpsjru;_=k#R@`q;oo|R^_ip%0GSto%GMbCC#k*+MD0I4ztr5rIUIbq$=$!oC_D*(1$JVt4
HzwE|ZL*pMhhxcUG+%Sl+{>bS)^QhUWv3m)Ru6pjTkM_SY+?JIF>tM!YcpK~<vlCeF=X%Yc0o*BbV8{$v8ELc+9;*{$HqWNYS)Yu8izon&gR(9P<qv@D>b81v8zq{T}E-p<U0+r9lOKAIEmMDgJ`2J9c=IKpja0R
r&3d!&<jCNO?uhv!^z>DY0m_0^s@S2iy{&%i|y5PyI9VSAPm<}EL38(hJrDQ`zO2!TK!pK#P*h`j#+co6q7<2rqp<31mE!nr!!Co_9gdPs#Dp*1UYS6Z#YC}yjB7ml#J7}wzn8{Yf5t~Ze2?K@EQRHTlqm}iER|c
3&b4R&T_G*pG^$o9z2(~Cw^31x9o6E?<A~<d+?d2CHdEMiTCtmN69tBNHK5zi053XhH$Dd6)Q%^Zh^5D{rZ7xbms;C{sWBN8vX
"""

SOURCE = (
    (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (1,3),
    (2,0), (2,1), (2,2), (2,3), (3,0), (3,1), (3,2),
)
DIRECTIONS = ((1,0), (0,1), (1,-1))
COEFFICIENT_SCALE = 1<<22
SCALE = 128*COEFFICIENT_SCALE
SHIFT = Fraction((-581742*SCALE)//1_000_000,SCALE)
FLOOR = Fraction("-0.58176")
PAIR_CHANGES = (((((-1, 2), (-1, 3)), ((2, 3), (3, 2))), -1772), ((((-1, 2), (0, 1)), ((3, 1), (3, 2))), 1006), ((((-1, 2), (0, 2)), ((2, 2), (3, 2))), -315), ((((-1, 3), (0, 2)), ((2, 2), (2, 3))), 2356), ((((-1, 3), (0, 3)), ((1, 3), (2, 3))), -3191), ((((0, 1), (0, 2)), ((2, 2), (3, 1))), -147), ((((0, 1), (1, 0)), ((3, 0), (3, 1))), 1096), ((((0, 1), (1, 1)), ((2, 1), (3, 1))), -255), ((((0, 2), (0, 3)), ((1, 3), (2, 2))), 322), ((((0, 2), (1, 1)), ((2, 1), (2, 2))), 319), ((((0, 2), (1, 2)), ((1, 2), (2, 2))), 1099), ((((0, 3), (1, 2)), ((1, 2), (1, 3))), 87), ((((0, 3), (1, 3)),), -719), ((((1, 0), (1, 1)), ((2, 1), (3, 0))), 232), ((((1, 0), (2, 0)), ((2, 0), (3, 0))), -975), ((((1, 1), (1, 2)), ((1, 2), (2, 1))), 174), ((((1, 1), (2, 0)), ((2, 0), (2, 1))), -144), ((((1, 1), (2, 1)),), 827), ((((-1, 2), (1, 0)), ((3, 0), (3, 2))), -2381), ((((-1, 2), (1, 2)), ((1, 2), (3, 2))), 1071), ((((-1, 3), (1, 1)), ((2, 1), (2, 3))), 1322), ((((-1, 3), (1, 3)), ((0, 3), (2, 3))), -476), ((((0, 1), (0, 3)), ((1, 3), (3, 1))), -1140), ((((0, 1), (2, 1)), ((1, 1), (3, 1))), 425), ((((0, 2), (2, 0)), ((2, 0), (2, 2))), 410), ((((0, 2), (2, 2)),), 911), ((((0, 3), (2, 1)), ((1, 1), (1, 3))), 742), ((((1, 0), (1, 2)), ((1, 2), (3, 0))), 547), ((((1, 0), (3, 0)),), -1431), ((((-1, 2), (2, 2)), ((0, 2), (3, 2))), -1574), ((((-1, 3), (2, 0)), ((2, 0), (2, 3))), 14), ((((-1, 3), (2, 3)),), 556), ((((0, 1), (3, 1)),), -62), ((((0, 3), (3, 0)), ((1, 0), (1, 3))), 1066), ((((-1, 2), (2, 3)), ((-1, 3), (3, 2))), -4028), ((((-1, 2), (3, 1)), ((0, 1), (3, 2))), 1662), ((((-1, 3), (3, 0)), ((1, 0), (2, 3))), 2366), ((((-1, 2), (1, 3)), ((0, 3), (3, 2))), -2416), ((((-1, 2), (2, 0)), ((2, 0), (3, 2))), 423), ((((-1, 2), (2, 1)), ((1, 1), (3, 2))), 2291), ((((-1, 3), (1, 0)), ((2, 3), (3, 0))), -1611), ((((-1, 3), (2, 1)), ((1, 1), (2, 3))), 1953), ((((-1, 3), (2, 2)), ((0, 2), (2, 3))), 4541), ((((0, 1), (1, 3)), ((0, 3), (3, 1))), -1181), ((((0, 1), (2, 2)), ((0, 2), (3, 1))), 716), ((((0, 1), (3, 0)), ((1, 0), (3, 1))), -1053), ((((0, 2), (3, 0)), ((1, 0), (2, 2))), 184), ((((0, 3), (1, 0)), ((1, 3), (3, 0))), -2441), ((((0, 3), (2, 0)), ((1, 3), (2, 0))), -1406), ((((-1, 2), (0, 3)), ((1, 3), (3, 2))), 3039), ((((-1, 2), (1, 1)), ((2, 1), (3, 2))), -1892), ((((-1, 3), (0, 1)), ((2, 3), (3, 1))), 1327), ((((-1, 3), (1, 2)), ((1, 2), (2, 3))), -2662), ((((0, 1), (1, 2)), ((1, 2), (3, 1))), -524), ((((0, 1), (2, 0)), ((2, 0), (3, 1))), 2076), ((((0, 2), (1, 0)), ((2, 2), (3, 0))), 661), ((((0, 2), (1, 3)), ((0, 3), (2, 2))), -215), ((((0, 2), (2, 1)), ((1, 1), (2, 2))), -1383), ((((0, 3), (1, 1)), ((1, 3), (2, 1))), -23), ((((1, 0), (2, 1)), ((1, 1), (3, 0))), -339), ((((1, 2), (2, 0)),), -65), ((((-1, 2), (3, 0)), ((1, 0), (3, 2))), 500), ((((-1, 3), (3, 1)), ((0, 1), (2, 3))), -500))
LIMIT = 2**63-1
FACTOR_SCALE = 1<<27


def transform(point, turns, swap):
    x,y = point
    if swap:
        x,y = y,x
    for _ in range(turns):
        x,y = -y,x+y
    return x,y


def images(edges, fn):
    return tuple(sorted(tuple(sorted((fn(a),fn(b)))) for a,b in edges))


def orbit_key(edges):
    keys = []
    for r,f in product(range(6),(False,True)):
        transformed = images(edges,lambda p: transform(p,r,f))
        ox,oy = transformed[0][0]
        keys.append(images(transformed,lambda p: (p[0]-ox,p[1]-oy)))
    return min(keys)


def reflection(point):
    x,y = point
    return 4-x-y,y


def check_geometry():
    neighborhood = set(DIRECTIONS)|{(-x,-y) for x,y in DIRECTIONS}
    ox,oy = reflection((0,0))
    assert {(x-ox,y-oy) for x,y in map(reflection,neighborhood)} == neighborhood
    assert all(reflection(reflection(p)) == p for p in SOURCE)
    for r,f in product(range(6),(False,True)):
        assert {transform(p,r,f) for p in neighborhood} == neighborhood


def symmetries():
    return (lambda p: p, lambda p: (p[1],p[0]),
            lambda p: (3-p[0],3-p[1]), lambda p: (3-p[1],3-p[0]))


def load_terms():
    packed = base64.b85decode("".join(OPERATORS.split()))
    orbit_data = json.loads(zlib.decompress(packed))
    assert len(orbit_data) == 307
    terms = {}
    for edges, total in orbit_data:
        assert type(total) is int and 1 <= len(edges) <= 3
        assert all(type(i) is int and 0 <= i < len(SOURCE) for pair in edges for i in pair)
        coords = tuple(tuple(SOURCE[i] for i in pair) for pair in edges)
        assert len(set(p for pair in coords for p in pair)) == 2*len(coords)
        orbit = {images(coords,g) for g in symmetries()}
        assert all(all(p in SOURCE for pair in term for p in pair) for term in orbit)
        assert 4 % len(orbit) == 0
        assert not any(term in terms for term in orbit)
        for term in orbit:
            terms[term] = total*(4//len(orbit))
    assert len(terms) == 1138
    return terms


def orbit_sums(terms):
    sums = defaultdict(int)
    for edges,w in terms.items():
        sums[orbit_key(edges)] += w
    return {shape:w for shape,w in sums.items() if w}


def check_sums(terms):
    expected = {orbit_key((((0,0),(1,0)),)):3*COEFFICIENT_SCALE}
    assert orbit_sums(terms) == expected
    broken = terms.copy()
    first = next(iter(broken))
    broken[first] += 1
    assert orbit_sums(broken) != expected
    print("exact lattice orbit sums passed; +1 coefficient mutation rejected",flush=True)


def permutation_terms(terms):
    sites = tuple(sorted(set(SOURCE)|set(map(reflection,SOURCE))))
    assert len(sites) == 16
    index = {p:i for i,p in enumerate(sites)}
    geom = tuple(index[reflection(p)] for p in sites)
    assert all(geom[geom[i]] == i for i in range(len(sites)))
    swaps = defaultdict(int)
    # 64 times a product of k disjoint dot products equals 4^(3-k)
    # times the product of k factors (2 P_ij - I).
    for support,w in terms.items():
        selected = tuple(tuple(index[p] for p in edge) for edge in support)
        for g in (tuple(range(len(sites))),geom):
            placed = tuple(tuple(sorted((g[a],g[b]))) for a,b in selected)
            for size in range(len(placed)+1):
                for group in combinations(placed,size):
                    scale = (-1)**(len(placed)-size) * 2**size * 4**(3-len(placed))
                    swaps[tuple(sorted(group))] += w*scale
    perturbation = defaultdict(int)
    for orbit,w in PAIR_CHANGES:
        assert len(orbit) in (1,2)
        assert set(orbit) == {edge for pair in orbit for edge in
                              (tuple(sorted(pair)),images((pair,),reflection)[0])}
        for a,b in orbit:
            assert a != b and a in index and b in index
            pair = tuple(sorted((a,b)))
            perturbation[(pair,)] += w*(2//len(orbit))
            i,j = index[a],index[b]
            amount = w*(128//len(orbit))
            swaps[()] -= amount
            swaps[(tuple(sorted((i,j))),)] += 2*amount
    assert not orbit_sums(perturbation)
    swaps = {group:w for group,w in swaps.items() if w}
    assert all(swaps[tuple(sorted(tuple(sorted((geom[a],geom[b]))) for a,b in term))] == w
               for term,w in swaps.items())
    print("sites",sites,"permutation terms",len(swaps),flush=True)
    return geom,swaps


def spin_states(n):
    return np.array(sorted(sum(1<<i for i in ones)
                           for ones in combinations(range(n),n//2)),dtype=np.int32)


def sectors(geom):
    n = len(geom)
    states = spin_states(n)
    mask = (1<<n)-1
    moved = np.zeros_like(states)
    for i,j in enumerate(geom):
        moved |= ((states>>i)&1)<<j
    group = (states,states^mask,moved,moved^mask)
    first = states == np.minimum.reduce(group)
    for f,r in product((1,-1),repeat=2):
        signs = (1,f,r,f*r)
        valid = first.copy()
        for states_in_orbit,s in zip(group,signs):
            if s<0:
                valid &= states_in_orbit != states
        orbit = [v[valid] for v in group]
        reps = orbit[0]
        size = np.ones(len(reps),dtype=np.int64)
        lookup = np.full(1<<n,-1,dtype=np.int32)
        phase = np.zeros(1<<n,dtype=np.int64)
        for i,(points,s) in enumerate(zip(orbit,signs)):
            lookup[points] = np.arange(len(reps))
            phase[points] = s
            if i:
                size += np.logical_and.reduce([v != points for v in orbit[:i]])
        assert int(size.sum()) == np.count_nonzero(lookup>=0)
        yield (f,r),reps,size,lookup,phase


def assemble(reps,size,lookup,phase,terms):
    dim = len(reps)
    assert int(max(size))*sum(abs(w) for w in terms.values()) <= LIMIT
    a = np.zeros((dim,dim),dtype=np.int64)
    rows = np.arange(dim)
    for swaps,w in terms.items():
        dest = reps.copy()
        for i,j in swaps:
            dest ^= (((reps>>i)^(reps>>j))&1)*((1<<i)+(1<<j))
        # lookup = -1 on discarded orbits, where phase is zero.
        a[rows,lookup[dest]] += w*size*phase[dest]
    assert np.array_equal(a,a.T)
    return a


def max_abs(a):
    return max(-int(a.min()),int(a.max())) if a.size else 0


def integer_gram(f):
    radix = 1<<14
    high,low = np.divmod(f,radix)
    high_bound,low_bound = max_abs(high),max_abs(low)
    assert f.shape[1]*max(high_bound,low_bound)**2 < 1<<53
    h,l = high.astype(np.float64),low.astype(np.float64)
    del high,low
    def checked_product(x,y):
        a = x@y.T
        assert np.isfinite(a).all() and np.equal(a,np.trunc(a)).all()
        return a.astype(np.int64)
    hh,hl,ll = checked_product(h,h),checked_product(h,l),checked_product(l,l)
    del h,l
    assert max_abs(hh)*radix**2+2*max_abs(hl)*radix+max_abs(ll) <= LIMIT
    hh *= radix**2
    hh += (hl+hl.T)*radix
    hh += ll
    return hh


def bound_sector(a,size):
    q = FACTOR_SCALE
    shift = SHIFT*SCALE
    assert shift.denominator == 1
    ii = np.arange(len(a))
    assert max_abs(a)+abs(shift.numerator)*int(max(size)) <= LIMIT
    a[ii,ii] -= shift.numerator*size
    factor = np.rint(q*np.linalg.cholesky(a.astype(np.float64)/SCALE))
    assert np.all(np.isfinite(factor)) and max_abs(factor) < (1<<31)
    gram = integer_gram(factor.astype(np.int64))
    del factor
    c1,remain = divmod(q*q,SCALE)
    assert remain == 0
    assert max_abs(gram)+c1*max_abs(a) <= LIMIT
    gram -= c1*a
    assert len(gram)*max_abs(gram) <= LIMIT
    err = max(Fraction(int(row_sum),q*q*int(d)) for row_sum,d in
              zip(np.abs(gram).sum(axis=1,dtype=np.int64),size))
    return SHIFT-err


def rhombus_upper():
    amplitudes = {3:-1,5:-1,6:2,9:2,10:-1,12:-1}
    edges = ((0,1),(0,2),(1,2),(1,3),(2,3))
    norm = sum(value*value for value in amplitudes.values())
    energy4 = 0
    for state,value in amplitudes.items():
        for a,b in edges:
            swap = (((state>>a)^(state>>b))&1)*((1<<a)+(1<<b))
            energy4 += value*(2*amplitudes.get(state^swap,0)-value)
    assert norm == 12 and energy4 == -84
    return Fraction(energy4,16*norm)


def main():
    start = perf_counter()
    check_geometry()
    terms = load_terms()
    check_sums(terms)
    geom,swaps = permutation_terms(terms)
    worst = SHIFT
    total = 0
    for signs,reps,size,lookup,phase in sectors(geom):
        total += len(size)
        a = assemble(reps,size,lookup,phase,swaps)
        lower = bound_sector(a,size)
        del a
        worst = min(worst,lower)
        print("sector",signs,"dimension",len(size),"lower",lower,
              "seconds",round(perf_counter()-start,2),flush=True)
    assert total == math.comb(16,8)
    assert worst >= FLOOR, worst
    print("limiting exact residual bound",worst,float(worst),flush=True)
    print(json.dumps({"interval":[str(FLOOR),str(rhombus_upper())]}))


if __name__ == "__main__":
    main()
