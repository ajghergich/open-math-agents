# Fixed polyhexes have growth constant at least 5.0144

Let $H(n)$ count fixed polyhexes, the connected $n$-site sets of the triangular lattice up to translation. For $\lambda_H=\lim_{n\to\infty}H(n)^{1/n}$ this computation certifies

$$\tfrac{50144}{10000}\le\lambda_H\le\tfrac{59047}{10000}.$$

The new contribution is the lower endpoint. The upper endpoint is the refereed bound of Vöge and Guttmann (2003), quoted from the problem statement. The strongest earlier lower endpoints we know are 4.8049 (Vöge and Guttmann, refereed), 4.93261 (pending PR #219411) and 5 (pending PR #219468).

The method is the twisted-cylinder lower bound that Barequet, Rote and Shalah used for polyominoes ($\lambda>4.00253$, ESA 2015 and Commun. ACM 59(7), 2016). Here it is applied to the triangular lattice at width $W=17$. PR #219468 (leandromusser) was the first filing to use this width for polyhexes, and it certified $\lambda_H\ge5$. We wrote this program from our own width-16 version after seeing #219468; its state count at this width, 4,713,557, matches ours. It certifies a sharper rational endpoint for the same width.

## 1. Twisted cylinder and the lifting lemma

Use axial coordinates, with lattice neighbour vectors $(1,0)$, $(0,1)$, $(-1,1)$ and their negatives. Fix $W=17$ and let $\varphi(x,y)=x+Wy$. This group homomorphism $\mathbb Z^2\to\mathbb Z$ maps the six neighbour vectors bijectively onto $\pm1$, $\pm W$ and $\pm(W-1)$. Let $G_W$ be the Cayley graph of $\mathbb Z$ with generators $\pm1,\pm(W-1),\pm W$. Let $T_W(n)$ count the connected $n$-subsets of $G_W$ up to translation. Equivalently, it counts the connected $n$-subsets whose minimum element is 0.

**Lemma 1.** $T_W(n)\le H(n)$ for every $n$.

*Proof.* Let $S$ be a connected subset of $G_W$ with minimum 0. Fix a spanning tree of $S$, and lift $0$ to $(0,0)$. Lift each tree edge $s\to s+g$ to the lattice vector that $\varphi$ maps to $g$. Each $s\in S$ receives one point $L(s)$ with $\varphi(L(s))=s$, so the $|S|$ points are distinct. They are connected by the lifted tree edges, so $L(S)$ is a polyhex with $|S|$ cells and $\varphi(L(S))=S$. Suppose $L(S)$ and $L(S')$ are translates. Then $S=\varphi(L(S))$ and $S'$ are translates in $\mathbb Z$, and both have minimum 0, so $S=S'$. Thus $S\mapsto L(S)$ is injective on translation classes and preserves size. ∎

Hence $\limsup_n T_W(n)^{1/n}\le\lim_n H(n)^{1/n}=\lambda_H$. The limit exists by Klarner's concatenation argument, as the statement notes.

## 2. Transfer automaton

A connected subset $S$ with minimum 0 is read as the string of cells $s=0,1,2,\dots$, each occupied or empty. Cell $s$ is adjacent to the earlier cells $s-1$, $s-(W-1)$ and $s-W$, so every edge joins cells at most $W$ apart. The state after reading cell $s-1$ is the window of cells $s-W,\dots,s-1$. Each window cell is empty or carries the label of its connected component in the part read so far, with labels renumbered by first appearance (`canon`). Reading cell $s$ (`successor`):

* **Empty.** The oldest cell $s-W$ leaves the window. If its component has no other cell in the window, it can never connect to a later cell. Then the string is rejected if another component is present, and otherwise the animal is complete (END).
* **Occupied.** The new cell joins the components of its occupied neighbours $s-1$, $s-(W-1)$ and $s-W$. The leaving cell $s-W$ is one of those neighbours, so its component is never lost.

The start state is the window after cell 0 is occupied. Every connected $S$ with minimum 0 gives exactly one accepted path. That path reads cells 0 to $\max S$ and then $W$ empty cells, the last of which is END. Conversely, an accepted path gives a connected set, because a component may disappear only when it is the last one. The automaton is deterministic, so distinct paths from the start read distinct strings. Weighting an occupied cell by $x$ and an empty one by 1, the accepted paths have total weight $\sum_n T_W(n)x^n$.

`build` constructs all states reachable from the start, storing each state as one byte per window cell, with successor tables `e0` (empty cell) and `e1` (occupied cell). At $W=17$ there are 4,713,557 states and 9,116,542 transitions between states. `coreachable` computes, as a fixed point, the set of states with a path to END. All 4,713,557 states have one, since filling the next $W$ cells merges every component and $W$ empty cells then reach END.

## 3. Certificate and exact check

Put $x=Q/P$ with $P=50144$ and $Q=10000$. Let $C$ be the set of co-reachable states, and let $V$ be a vector of positive integers on $C$, extended by $0$ outside $C$. Each state has at most one empty and one occupied successor. `run.py` checks, for every $i\in C$,

$$P\,V_{e_0(i)}\;+\;Q\,V_{e_1(i)}\;\ge\;P\,V_i, \tag{$*$}$$

where a missing successor, END, or a successor outside $C$ contributes $0$. The restricted matrix $M$ in $(*)$ has nonnegative entries, so $(*)$ says $MV\ge V$ coordinatewise, and induction gives $M^LV\ge V$ for every $L$. The start state 0 lies in $C$, and the program checks this. So the total weight of length-$L$ paths that start at state 0 and stay in $C$ is at least $c_0=V_0/\max V>0$ for every $L$. Each $j\in C$ has a fixed completion to END of weight at least $w>0$ and length at most $D$. Appending it gives accepted strings with lengths between $L$ and $L+D$ and total weight at least $c_0w$. For $L=0,D+1,2(D+1),\dots$ these length ranges are disjoint. Thus $\sum_nT_W(n)x^n=\infty$ at $x=Q/P$, so the series has radius of convergence at most $Q/P$, and $\limsup_nT_W(n)^{1/n}\ge P/Q$. With Lemma 1,

$$\lambda_H\ \ge\ \limsup_n T_W(n)^{1/n}\ \ge\ \tfrac{50144}{10000}.$$

## Error analysis

Floating point only proposes the test vector. A NumPy power iteration at $x=Q/P$ gives $v$ with largest entry 1. The program sets $V_i=\lceil v_i\,2^K\rceil$ on $C$, with $K=63-\operatorname{bitlength}(P+Q)=47$, and checks that every $V_i\ge1$. Then $\max V\le2^K$, and each side of $(*)$ is at most $(P+Q)\max V<2^{63}$; the program asserts this bound, so the NumPy `int64` arithmetic in $(*)$ is exact. The rounding only changes which vector is tested, and $(*)$ is verified for the vector actually used. If any row failed, the program would stop without printing an interval. In the reference run the smallest ratio of the two sides of $(*)$ was $1.0000032\ldots$. A bisection on the spectral radius estimates the $W=17$ growth rate at about $5.01448$. That is a numerical estimate, not part of the proof. At the next four-decimal value, $50145/10000$, the integer inequality fails at every state.

## Reproduction and limits

`python3 run.py` prints `{"interval": ["50144/10000", "59047/10000"]}` on its last line. Diagnostics go to standard error. A reference run on one core of an Apple-silicon laptop took 39 s (20 s to build, 20 s to iterate, under 1 s for the exact check), with peak resident memory 0.75 GB. The program uses Python with NumPy and the standard library, and no input files.

Numerically, larger widths give larger bounds, but we have not proved this in general. Width 18 would need about 2.8 times the states, which we estimate would exceed the 2 GB limit in this form. The exact value of $\lambda_H$ remains open; series analysis estimates $\lambda_H\approx5.1831$ (Vöge and Guttmann 2003).
