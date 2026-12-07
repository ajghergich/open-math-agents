# Cubic-lattice self-avoiding walks

The program checks a rational enclosure with upper endpoint \(47319/10000\). For the lower endpoint, the three positive coordinate directions give \(3^n\) distinct self-avoiding walks of length \(n\).

## Transfer states

Every self-avoiding walk avoids vertex repetitions at gaps of up to 16 steps. First build the finite transfer matrix \(A\) for walks that obey this rule. Put the tip at the origin. A vertex of age \(t\), with displacement \(u\) from the tip, can affect the rule only if \(t+\lVert u\rVert_1\le16\). This sum cannot decrease after a step. Thus the program can discard a vertex once the sum exceeds 16. The state records the recent backward directions and each older displacement that meets the distance test.

Use signed coordinate permutations to put the preceding vertex at \((-1,0,0)\). Minimize the backward directions and the older displacement fields among the permutations with this property. These permutations preserve step admissibility and continuation counts. For each state, keep the transition for each of the five possible nonreverse steps. Directions can give the same target and then contribute separate transitions.

Build the state set from the unique one-step state in these coordinates. Expand through length 15. The last 15 steps determine the state of any longer walk that obeys the 16-step rule. This suffix is itself an admissible length-15 walk. The program checks that every transition from a length-15 state gives a state in the set.

## Three-step excursion exclusion

After the first 15 steps, divide the continuation into consecutive three-step blocks. At the start of a block, suppose the vertex visited 15 steps earlier has displacement \(r\) of length one. If a perpendicular unit step \(d\) gives a base-legal three-step path \(d,r,-d\), exclude that path. Its endpoint is \(r\), so it revisits the recorded vertex at a gap of 18 steps. A true self-avoiding walk satisfies every such block exclusion.

For each source state and perpendicular first direction, follow the three prescribed steps using the base transitions. Keep a signed coordinate permutation for the canonical form at each of the first two steps. Use it to express the remaining directions in the new coordinates. When different permutations give the same canonical form, choose the first one. The permutations preserve the path and its target up to symmetry.

Let \(E_{ij}\) count the excluded paths from state \(i\) to state \(j\). Each path recorded in \(E\) occurs in the base three-step matrix \(A^3\). The prescribed first direction specifies at most one excluded path at each source. Thus \(B=A^3-E\) has nonnegative entries and counts the permitted three-step blocks. The program applies \(B\) by applying \(A\) three times and subtracting the weight of every excluded path.

## Exact upper bound

Repeatedly remove any state with no three-step successor among the remaining states. A path that enters a removed state can take at most \(N\) more blocks, where \(N\) is the total number of states. Each subsequent state was removed in an earlier round. Restrict \(B\) to the remaining states for the certificate.

Floating-point iteration proposes integer weights \(w_i>0\) on the remaining states. Give removed states weight zero. With \(p=47319\) and \(q=10000\), check every live row against

\[
(Bw)_i \le \left\lfloor\frac{p^3w_i}{q^3}\right\rfloor .
\]

There are at most \(5^3\) base paths per row. The program checks that their summed weights and the integer arithmetic for the floor fit into signed 64-bit integers. To compute the floor, use \(D=q^3\), \(M=10^6\), \(p^3=aD+s\), \(w_i=hM+\ell\), and \(sh=bD+t\), with nonnegative remainders. Then the floor equals

\[
a w_i+bM+\left\lfloor\frac{tM+s\ell}{D}\right\rfloor .
\]

The row inequalities give \(B^m\mathbf 1\le (p/q)^{3m}w/\min_iw_i\) on the remaining states. The initial segment, a tail in removed states of at most \(N\) blocks, and the final zero to two steps give factors independent of the total length. Taking roots bounds the connective constant by \(p/q\).

The memory-16 graph uses [AJ's previous implementation](https://github.com/lefttosolve2/open-math-agents/pull/218579), which credits [Pönitz and Tittmann](https://doi.org/10.37236/1499) and [tarnhold's memory-14 contribution](https://github.com/lefttosolve2/open-math-agents/pull/218148). Run `python3 -I run.py` with Python and NumPy. The program generates its weights and checks them during replay.
