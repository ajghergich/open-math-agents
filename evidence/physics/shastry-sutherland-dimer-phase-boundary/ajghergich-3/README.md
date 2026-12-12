# A two-sided enclosure for the Shastry–Sutherland dimer boundary

For spin 1/2, dimer exchange 1 and nearest-neighbor exchange $g$, this program tests

$$
65207/100000\ \le g_d \le\ 68063/100000.
$$

The decimal interval is $[0.65207000, 0.68063000]$. Here $g_d$ is the end of the interval on which the thermodynamic ground energy per spin equals $-3/8$. These endpoints leave the exact transition open.

The lower test checks one pair of rotated 18-spin operators on 24 spins. The physical coefficients in one patch are $a=1$ and $b=163/250$, its reference energy is $h=11/5000$, and the requested pair gap above the dimer vacuum is $\delta=14/65207$. The upper test constructs a stationary mixed strip state with a local completion of the virtual transfer. It measures the change made by two alternating eight-spin rotations across strip boundaries.

Run `python -I run.py` in the Physics sandbox with Python 3.12 and its pinned NumPy. The only input is the program itself. It generates all numerical proposals on one thread. The proof checks all omitted states in the lower test and defines the upper trial state from the actual proposed arrays. All final comparisons use rational numbers. The last output line gives both endpoints.

## Methods and sources

The nine-dimer cluster and its first local directions are due to Lauri Lehtinen. The patch uses the additional directions and whole-overlap operator of ajghergich. The two-copy geometry and the sparse singlet tree are due to enjoymoon-busdriver. This certificate keeps the individual mode coefficients in the Gram comparison. The source problem asks for a rational enclosure of the thermodynamic endpoint. [Problem](https://lefttosolve.com/physics/p/shastry-sutherland-dimer-phase-boundary) · [STAR_9](https://github.com/lefttosolve2/open-math-agents/pull/228728) · [Additional directions](https://github.com/lefttosolve2/open-math-agents/pull/232306) · [Whole overlap](https://github.com/lefttosolve2/open-math-agents/pull/240507) · [Two-copy geometry](https://github.com/lefttosolve2/open-math-agents/pull/258009)

The periodic strip generator and the first layer of gates adapt the work of enjoymoon-busdriver in [#258009, revision c0a9f757](https://github.com/lefttosolve2/open-math-agents/pull/258009/commits/c0a9f75782a3a4faeab3bd46e216a9c6741ba364). Earlier strip work includes [minimumnz, #229151](https://github.com/lefttosolve2/open-math-agents/pull/229151) and [Hrishikesh Huilgolkar, #245869](https://github.com/lefttosolve2/open-math-agents/pull/245869). The proposal is a four-column segment of a longer optimized state on six rows. Our local reset channel, dyadic gate checks and second-layer witness are specified below.

## Lattice identity

Let $D$ be the sum of the triplet projectors of all physical dimers, and let $S$ be the sum of the square-bond spin products. Then $D+gS$ is the Hamiltonian shifted to give the product of dimer singlets energy zero. The program reconstructs the exact patch operator $K$ from two integer payloads. One gives the coefficients of the real words $X^x Z^z$ over a common denominator. The other gives symmetric integer coefficient matrices over one denominator for a 12-spin operator, ordered by highest weight. Base85 and LZMA preserve the integer byte planes. The decoder checks their lengths and SHA-256 before use.

The checker verifies the Pauli sum exactly under the eight point actions and all even translations. The point actions are generated, modulo even translations, by the quarter-turn $R(x,y)=(1-y,x)$ and the reflection $(x,y)\mapsto(y-1,x+1)$. Their orbit sum for the patch is $4(aD+bS)$, with lattice coefficients $a$ and $b$ from the payload. The reconstructed overlap operator commutes with spin raising and is symmetric on each magnetization block. The verifier checks that it kills the overlap vacuum. Its two ordered placements differ by the rotation. The patch uses the difference averaged over its spatial symmetries. The verifier matches the signed placement tuples modulo even translations in the full lattice sum. This adds zero to the lattice identity. The same symmetry average leaves each character-diagonal matrix of the unaveraged difference unchanged.

The verifier checks that $C\cup R(C)$ consists of twelve complete dimers and that it embeds in all compatible tori of period at least eight. The orbit sum of $K+RKR^{-1}$ is $8(aD+bS)$, since composing lattice actions with $R$ permutes the summands. Let $Q_U$ project onto the pair vacuum. On the commuting algebra of the twelve dimer triplet projectors, $I-Q_U$ is at least the average of those projectors. The program counts 48 copies of each physical dimer per orbit of the union. If the pair inequality is $K+RKR^{-1}\succeq\delta(I-Q_U)$, these counts give $(a-\delta/2)D+bS\succeq0$ on compatible tori. The verified denominator $a-\delta/2$ is positive. Dividing by it gives $g=b/(a-\delta/2)$. The energy per spin passes to the thermodynamic limit since the interactions are finite range and the boundary term per spin vanishes. The singlet product attains energy $-3/8$, and concavity gives the lower endpoint for the dimer interval.

## Local matrix inequality

Each cluster has an even number of spin-½ sites. Every total-spin multiplet has a magnetization-zero member. The checker verifies that the Pauli operator and the overlap operator commute with global spin rotations. It reconstructs the eight spatial and global spin-flip character bases of the local magnetization-zero sector. These are signed orbit columns, unnormalized. A character can keep an orbit only when the character is trivial on its stabilizer. The checker verifies the trace dimensions, the pairwise orthogonality of the eight orbit spaces, the complete dimension, the exact kernel, and matrix symmetry. It checks exact integer bounds before the Pauli and overlap matrix products and accumulations. In the integer congruences formed with binary64 dot products, even the sums of absolute products are smaller than $2^{52}$. Thus every partial sum is exact. The overlap uses integer lowering with a division by $k$ at its $k$-th step, checked for zero remainder. The final tables also pass the direct spin-raising commutator test.

Write $Q$ for the local vacuum projector. The runtime uses shifted inverse iteration, polynomial spin filtering and small Rayleigh–Ritz diagonalizations to propose columns weighted by the square root of the deficit below $h+\text{padding}$. It rounds the orbit amplitudes to dyadic rationals and removes the local vacuum component in integer arithmetic. Let $W$ be the exact matrix of those rounded columns. In each orbit block with column matrix $U$, the checker tests

$$
U^T(K+Q+WW^T-(h+\mu)I)U
$$

with exact rational $h$ and positive cushion $\mu$. The integer part of this matrix is assembled exactly. The checker encloses the additional terms in binary64 and applies the residual test below with allowance $\mu\min_i\lVert U_i\rVert^2$. Adding back $\mu U^T U$ proves $K+Q+WW^T\succeq hI$. The kernel and orthogonality checks give $K\succeq h(I-Q)-WW^T$. This inequality checks the entire local magnetization-zero space including any low modes absent from the numerical proposals.

The checker applies the exact integer Casimir $S^-S^+$ at magnetization zero to each column. For a column $w_i$ labelled with spin $s_i$, let $x_i=P_{s_i}w_i$ be its true spin projection. On the other spin-$t$ spaces the measured residual has the factor $t(t+1)-s_i(s_i+1)$. This gap controls the projection error $\lVert W-X\rVert_F$. The checker gets diagonal bounds $d_i$ by enclosing the absolute row sums of $W^TW$ within every group of equal spin label and character. This gives a diagonal matrix dominating each group Gram. Orthogonal spin projection preserves this inequality and gives orthogonal images for different groups. Thus $X^TX\preceq\operatorname{diag}(d_i)$. A bound $e$ for $\lVert W-X\rVert_2$ and a bound $n$ for $\lVert X\rVert_2$ give a loss at most $e(2n+e)$ in the local inequality. Both frames kill the vacuum. The code subtracts this loss from $h$ to obtain $h_*>0$ and extends each exact column across its whole spin multiplet by normalized ladder operations. The inequality holds on the other magnetizations by spin invariance. The full spin frame includes the vacuum column with squared norm $h_*$.

## Weighted Schur comparison on the pair

At pair magnetization zero each local spin component with magnetization $m$ is tensored with all exterior kets of magnetization $-m$. Denote the two resulting weighted frames, projected away from the common pair vacuum, by $A$ and $B$. The combined local inequality gives

$$
(K+RKR^{-1})\big|_{Q_U^\perp}\succeq 2h_* I - AA^T - BB^T.
$$

The diagonal blocks of the joint Gram matrix are dominated by copies of $D_0=\operatorname{diag}(h_*,d_i)$ with the entries repeated for each applicable magnetic component and exterior ket. Set $t=2h_*-\delta$. The program checks that each corresponding $t-d$ is positive. It uses an exactly representable upper dyadic bound on $(t-d)^{-1/2}$ for each column. Call the resulting diagonal matrix $Z$. The Schur test checks $\lVert ZA^TBZ\rVert_2<1$. Since $Z^{-2}\preceq tI-D_0$, this implies the joint Gram is at most $tI$. The Gram and outer-product sum have the same nonzero eigenvalues. This proves the pair inequality on $Q_U^\perp$. The exact vacuum kernel supplies the remaining eigenvalue. Every union spin is integer, so checking magnetization zero gives the result on all magnetizations.

The checker forms the normalized cross Gram by summing over the common spins at fixed shared magnetization. The projection off the vacuum subtracts a signed rank-one matrix on the two exterior vacuum supports. Each local spin projection changes its magnetic component by at most the measured Casimir residual times the largest squared-ladder-ratio bound, with the square root taken outward. The ratios use $\prod_{k=0}^{|m|-1}(s-k)(s+k+1)$ for the square of each ladder normalization. Each embedded-frame error is a maximum over $m$ because its magnetization ranges and exterior labels are orthogonal. If this error is at most $e_A$ for either normalized frame and the exact frame norms are at most $n_A$, the error in their cross product is at most $e_A(2n_A+e_A)$. The dot-product and vacuum subtraction errors are added separately.

Global bit complement on a true local spin-$s$ multiplet sends $m$ to $-m$ with sign $(-1)^{9+s}$. This follows from the collective rotation by $\pi$ about $x$ in the spin-$s$ representation. On the exterior it sends a computational ket to its bitwise complement. The two normalized frames intertwine the same signed involution on their column coordinates with global bit complement on the union. This also commutes with $Q_U$. The true normalized cross Gram therefore preserves both eigenspaces of the involution. The checker computes and encloses the two blocks in the orthonormal basis of signed orbit sums and differences, using an outward dyadic approximation of $1/\sqrt2$. The checked upper bound is the larger of the two block bounds.

## Arithmetic checks

The replay uses binary64 with correctly rounded elementary operations and binary64 BLAS dot-product evaluation. Let $u=2^{-53}$ and $\gamma_k=ku/(1-ku)$. Each matrix product of inner dimension $r$ uses the componentwise bound $\gamma_{2r+2}$ times the sum of the absolute products. Positive sums of squares enclose those absolute-product sums by Cauchy–Schwarz. Frobenius bounds dominate the spectral norm. The checker takes absolute conversion errors of the rational shifts and scales, and adds the errors of the successive floating additions and subtractions. It evaluates the error budgets with exact rational operations and uses integer square root for outward rounded square roots. It uses explicit magnitude checks or dyadic grids for the integer-to-float operations. Local dyadic mode entries and the bounded radical scales keep products and partial sums in the normal range. For the Schur and residual checks, truncating entries below $2^{-400}$ leaves retained binary64 entries on the $2^{-452}$ grid. This prevents products and partial sums from underflowing. The cross truncations have a separate matrix error allowance. The verifier checks finite results before relying on them.

For the local inequality and the Schur norm test, a numerical Cholesky call proposes a lower-triangular binary64 factor $L$. The checker measures every entry of $LL^T$ minus the stored center, using the dot-product bound and subtraction allowance. If the true center differs from the stored one by at most $e_{\rm entry}$ per entry, the measured maximum residual plus $e_{\rm entry}$ bounds each entry of the exact remainder. The operator norm of a symmetric $n$-by-$n$ remainder is at most $n$ times that entry bound. The checker requires this to fit in the positive cushion and returns the difference as a positive reserve. For a stored cross block $C$ with certified operator error $e_C$, the Schur target is $(1-e_C)^2 I-C^TC$ with a positive cushion subtracted for the proof. The resulting lower reserve bounds the stored cross norm. Adding $e_C$ and rounding the square root upward must give a value strictly less than one. This procedure checks the complete cross norm and uses numerical eigensolvers only to propose local columns.

## Trial state and bond cover

Take a product over infinite strips on rows $6b+1,\ldots,6b+6$, with a common four-column tensor period. Average each strip independently over a common SU(2) rotation of its spins. The average preserves reality because complex conjugation preserves SU(2) and its Haar measure. Next place one vertical four-spin gate at every column on rows $(6b+5,6b+6,6b+7,6b+8)$, with the two gate choices alternating by column parity. Place the second layer of gates on the eight spins in those same four rows and the two columns $(2a,2a+1)$. Its two gate choices alternate by $a$ parity. Permutations commute with joint spin rotations, and the gates are rational Cayley transforms of sums of permutation differences $P-P^T$. The resulting state is SU(2)-invariant.

The dimer partner is $p(x,y)=(x+(-1)^y,y+(-1)^x)$. It is an involution whose diagonal bonds lie in checkerboard plaquettes. The cell contains 24 sites, 48 square bonds, and 12 dimers. Use one east and one north square bond per site and one dimer from each even column site. Gates are disjoint within each layer. The second layer can touch a bond once or twice. The checker counts its incident gate placements on every bond orbit, then verifies that the two reference gate supports give the correct multiplicities. There are eight square and four dimer bridges between gates. The coordinate span of any gate is two columns and four rows and a physical bond changes either coordinate by at most one, so the neighboring-image checks cover all possible interactions. Horizontal coordinates remain unwrapped until their support has been assigned to the corresponding strip. Boundary effects vanish on restricting this periodic state to expanding square boxes.

## Gate arithmetic and the energy comparison

The first-layer bond expectation is $3/4$ of the $ZZ$ expectation. The checker pulls $ZZ$ through the vertical gates, uses exact rational dual bases on the resulting product of small strip densities, and sums the interval coefficients. For each incident bond of a new gate, it evaluates the one-gate conjugation difference. An interior bond uses a two-site $ZZ$ observable. An exterior bond uses one rotated $Z$ times the untouched $Z$. These expressions have the factor $3/4$ from spin rotation invariance. If a bond touches both new gates, the product of the two conjugation maps adds the direct cross term proved below.

For an integer skew matrix $S$ with scale $d$, put $A=dI-S$ and $B=A^T$. The desired gate is $U=A^{-1}B$. Since $S$ is skew, $A^TA\succeq d^2I$. The checker verifies that both matrices preserve magnetization. In each block a binary64 solve proposes an approximation to $U$ on the dyadic grid $2^{-47}\mathbb Z$. Integer arithmetic with split digits gives the exact residual $AX-B$ at that grid scale. The Frobenius error of $X$ is at most the residual Frobenius norm divided by $d$. This argument only uses the proposed values after the exact residual test and covers all magnetization sectors. The norm of the exact $U$ is one.

To approximate $U^TZU$ or $U^TZZU$, calculate the product of the proposed gate with that diagonal sign matrix. The split dyadic digits make the small integer products exact, and their weighted sum is formed with Python integers. For a gate Frobenius error at most $e$ the error in the $3/4$-scaled observable is at most $(3/4)e(2+e)$ before the final per-entry dyadic rounding. The row-sum allowance for that rounding is at most $n/(8\,2^{47})$ in a matrix of order $n$. The code contracts each single-gate difference with its required pre-gate strip centers through the vertical gate channels. A channel retaining $k$ output spins has squared Frobenius norm $2^{4+k}$. The local contractions use the actual dot length of each binary64 product and exact rational Frobenius error propagation. They account separately for the trace-norm radii of the strip centers and the gate approximation error on the exact state.

After adding the first-layer, single-gate and direct bridge coefficients at the positive rational coupling, the upper estimate is compared as an exact fraction to $-3/8$. The dimer state is a trial state with energy $-3/8$ at all couplings. The ground energy per spin is concave as the thermodynamic limit of infima of affine functions. Its equality set with $-3/8$ is therefore an interval containing zero. The strict inequality at the tested coupling gives the upper endpoint.

## A stationary strip with a local error bound

The strip calculation has two tasks. The search proposes a low-energy state. The checker takes the resulting arrays as exact dyadic numbers and defines a slightly different, exactly stationary state. Its measurements need only the sites between the first and last requested spins.

### State construction

Let a site have real rectangular matrices $M_s$ with $s=0,1$, and combine them vertically into $M$. The map emits one physical spin as it takes right virtual input to left virtual output. Each bond carries a positive diagonal $D$, with
$$
 Z=\operatorname{tr}D^2,\qquad \rho=D^2/Z .
$$
The data are periodic. The subscripts $l,r$ denote the two sides of the site. Put
$$
 B_s=D_l^{-1} M_s D_r,\qquad
 0\le\eta<10^{-9},\qquad a=1/(1+\eta).
$$
At each site verify
$$
 \|M^T M-I\|_2\le\eta,\qquad
 \|(Z_l/Z_r)\textstyle\sum_s B_s B_s^T-I\|_2\le\eta . \tag{1}
$$
Thus both $F=I-a M^TM$ and
$\sigma=\rho_l-a\sum_s M_s\rho_r M_s^T$ are positive semidefinite. Their masses agree in the sense that $\tau=\operatorname{tr}(F\rho_r)=\operatorname{tr}\sigma$. Define the local quantum channel
$$
 Y\ \longmapsto\ a M Y M^T+
 \operatorname{tr}(F Y) \left(\tfrac12 I_{\rm spin}\otimes \sigma/\tau\right).
$$
If $\tau=0$, omit the second term. In that case $F=0$ since $\rho_r$ is strictly positive, and $\sigma=0$ since it is positive semidefinite with zero trace. The first term is a single Kraus map. The second measures a positive effect and prepares a density matrix. Hence their sum is completely positive. Its trace is exactly $\operatorname{tr}Y$. On input $\rho_r$ the reduced left output is exactly $\rho_l$.

For any finite interval, use the right boundary density, apply the channels from right to left and trace the final left virtual system. Extending either end leaves that interval's density unchanged. These consistent densities define a periodic infinite strip. The lattice state uses independent strips, independent spin averages and the indicated gates. This is a variational state. It need not be pure. No spectral gap, preferred fixed point or convergence of an iterative solver is assumed.

### Verifying (1)

The checker uses real binary64 arrays with one-step rounding unit $u=2^{-53}$. Write $\gamma_k=ku/(1-ku)$. Assume binary64 dot products with the usual bound $\gamma_{2k}$ times the sum of the absolute products for inner length $k$. Fused multiply-add and reordering within this bound are allowed. All entries of $M$ below $2^{-200}$ in magnitude are set to zero **before** defining the state. The entries of $D$ lie in $[2^{-32},2)$. Their squared mass is checked with exact rationals against $1\pm10^{-12}$.

All charges obey $r=q+1-2s$. For fixed right charge $r$ stack its incoming slices of $M$. For fixed left charge $q$ stack the transposes of its outgoing slices of the computed $B$. These are precisely the diagonal blocks of the two Gram tests. Other charge blocks vanish because a fixed charge and spin determine the adjacent charge. There are at most 288 columns and 576 rows per stack. The two positive factors in the computation of each nonzero $B$ entry introduce at most $\gamma_2$ relative error.

The program uses a separate bound at each site. Let $d\le288$ be the largest charge multiplicity on either side, $D_*\le768$ the larger total virtual dimension, and $r$ the largest computed absolute row sum of a Gram residual at that site. Define
$$
 \eta=1.0001r+d(4d+32)u+3\cdot10^{-12}.
$$
The checker requires $r\le5\cdot10^{-10}$ with the displayed binary64 threshold, and checks the rational $\eta<10^{-9}$. Subtracting the unit diagonal and summing at most $d$ entries cost less than the factor $1.0001$ on $r$. To check the dot products, every computed stack has column norm squared at most $(1+1.0001r)/(1-\gamma_{4d})<1.000000002$, by the self dot product. Cauchy-Schwarz now bounds the absolute product sum in a cross dot by the same number. Allowing also for the two rounded factors in each reverse-stack entry, the error of any Gram entry is at most
$$
 1.000000002\left(\gamma_{4d}+(1-\gamma_2)^{-2}-1\right)<(4d+32)u.
$$
Multiply by $d$ for an absolute row sum and use symmetry to bound the operator norm. Finally the ratio $Z_l/Z_r$ differs from one by less than $2.1\cdot10^{-12}$, so rescaling the second Gram matrix costs less than $3\cdot10^{-12}$. This proves (1) for the exact entries.

### Evaluating Pauli words from both ends

Use the real letters $I,Z,X,J$, where $J=iY$ and $Y$ here is the Pauli matrix. All four are signed permutations. The ordinary transfer on the left is
$$
 X\mapsto \sum_{s,t}P_{st}M_s^T X M_t=M^T(P\otimes X)M.
$$
Its real Frobenius adjoint on the right is $Y\mapsto\sum_{s,t}P_{st}M_s Y M_t^T$. This indexing includes the sign of the antisymmetric letter. The corresponding *completed* left transfer is a contraction in operator norm. Indeed the adjoint of a trace-preserving quantum channel is a compression of a representation by an isometry, and $\|P\|_2=1$. The difference from the ordinary transfer costs at most $3\eta\|X\|_2$. Scaling costs $(1-a)(1+\eta)=\eta$, and omitting the reset costs at most $\|F\|_2\le2\eta$ times the input norm. By duality the completed right transfer is a trace-norm contraction and the same error factor applies in trace norm.

Translate supports by whole periods only. A window groups several supports, padded with identities to its full span of at most 64 sites. Split that span at a bond. The left bank starts at the identity. The right bank starts at the diagonal of squared weights. This approximates the exact normalized density to within $1.1\cdot10^{-12}$ in trace norm, including the rounding of the squares. Identical partial words share one evaluation. The two propagated matrices meet in the sum of their entrywise products, including the identity steps between requested sites. Only equal block indices enter this inner product. Grouping by the parity of the letter counts only schedules the requested pairs.

For the arithmetic, let $|A|$ mean entrywise absolute value. Disjoint right charge blocks and the squared Frobenius norm of each block give $\||M|\|_2^2\le d(1+\eta)$. Each output block sums at most two terms. Each has two matrix products of inner length at most $d$. The entrywise error is bounded by $\gamma_{4d+4}$ times the result of replacing all inputs and signs by absolute values. On the left, the latter matrix has Frobenius norm at most $d(1+\eta)\sqrt{D_*}\|X\|_2$, using $\||X|\|_F=\|X\|_F$ and the operator norm of the signed permutation with signs removed. On the right, first form $|M||Y||M|^T$ in the bound. Its Frobenius norm is at most $d(1+\eta)\|Y\|_1$, with $\|\cdot\|_1$ denoting trace norm. Summing the two selected physical blocks costs at most $\sqrt 2$ by Cauchy-Schwarz. Convert the output to trace norm with a factor $\sqrt{D_*}$. Use the factor $3/2$ for either direction. Clipping entries of magnitude below $2^{-200}$ adds at most $D_*^{3/2}2^{-200}$ in either norm. Nonzero inputs to these triple products are multiples of $2^{-252}$. Their products and intermediate sums stay above underflow when nonzero. The norm and dimension bounds exclude overflow.

Thus use the following rational cost per site, rounded up to the next multiple of $10^{-14}$ and increased by a further $10^{-14}$:
$$
 c_j=1.0001\left[3\eta+\tfrac32(4d+8)d\lceil\sqrt{D_*}\rceil u\right].
$$
The unrounded costs are below $5\cdot10^{-9}$. At most 64 steps keep both computed norms below $1+10^{-5}$ by induction, since the ideal operations contract and the costs sum. The factor $1.0001$ covers that drift and the small factors in the arithmetic bound.

At the join, the absolute product sum is bounded by the two Frobenius norms, hence by $28.1$. Dots of length at most 2048 and at most 4096 additions cost less than $28.1\gamma_{8196}<3\cdot10^{-11}$. The product of the left and right errors is below $2\cdot10^{-13}$. Including the initial density error, each word has radius at most
$$
 \sum_{j\text{ in the window}} c_j+10^{-10}.
$$
For a product of $k$ disjoint $Q_{ij}=X_iX_j+Z_iZ_j-J_iJ_j$ the checker adds all $3^k$ signed centers as exact rationals and multiplies that radius by $3^k$. Every measurement refers to the same completed periodic state.

### Integer range and rounding in the second layer

Let the integer skew matrix be $K$ over denominator $d$, and let $U=(dI-K)^{-1}(dI+K)$. This is exactly orthogonal. Also $(dI-K)^T(dI-K)=d^2I-K^2\succeq d^2I$. The program constructs $K$ from the recorded permutations, checks skew symmetry and charge conservation, and rounds a numerical proposal to $X/L$ with $L=2^{47}$. A direct integer calculation gives
$$
 \|U-X/L\|_F\le e=\frac{\|(dI-K)X-L(dI+K)\|_F}{dL}.
$$
The checker takes the square root outward. It does not need a condition estimate for the numerical solver. The infinity norms of $dI\pm K$ are below $2^{30}$. In the split $X=2^{23}H+B$ the rounded entries give $|H|<2^{25}$ and $0\le B<2^{23}$. The high residual is computed first and checked to be below $2^{37}$ in magnitude before the final scaling and addition. Thus all signed 64-bit residual steps fit. Squaring and summing use unbounded integers.

For a diagonal sign matrix $Z$ on the gate, the changed observable is $3(U^TZU-Z)/4$. The checker replaces $U$ by $X/L$ and rounds the resulting matrix to the grid $1/(4L)$. Three signed radix-$2^{16}$ pieces suffice for $X$. Each product in a charge block has at most 70 summands of magnitude less than $2^{32}$. Recombination and division use unbounded integers. For gate dimension $p$, the operator-norm error is at most
$$
 \tfrac34 e(2+e)+p/(8L).
$$
A bond leaving the gate also has a Pauli factor on the other site, of norm 1. The gate error is charged directly against a density of trace 1.

### Remaining contractions

The first-layer expectation uses rational interval arithmetic on its small invariant bases. For a changed bond the program contracts the gate observable, reduced first-layer channels and strip densities. A partial first-layer channel with $k$ retained spins is obtained by unitary conjugation after appending the identity on $4-k$ spins in the adjoint. Its Frobenius norm as a matrix of coefficients is $\sqrt{2^{4+k}}$. A channel rounded to entry spacing $2^{-45}$ costs at most half that spacing times the square root of the entry count in Frobenius norm. An observable of dimension $p'$ has Frobenius norm at most $\sqrt{p'}$ times the maximum absolute row sum of its symmetric dyadic center. The latter row sum also bounds the energy error from the input trace-norm radii. All row sums fit the signed integer range since $p'\le512$ and each integer entry is below $8L$ in magnitude.

Each tensor label occurs twice. A pairwise contraction is a matrix product after permutations and reshapes. If the ideal input Frobenius norms are bounded by $u_1,u_2$ with errors $v_1,v_2$, the ideal output norm is at most $u_1u_2$. The propagated error is at most
$$
 (u_1+v_1)(u_2+v_2)(1+\gamma_{2r+2})-u_1u_2
$$
for dot length $r$. This follows by expanding the product and bounding the Frobenius norm of the absolute matrix product. The program uses the actual length at each contraction. There are at most six dyadic inputs on grids no finer than $2^{-50}$, each bounded by 1024 in Frobenius norm. Nonzero products and sums are far from underflow and overflow. Only a strictly negative upper bound for the difference from $-3/8$ passes.

The resulting lattice state is periodic. Restricting it to growing boxes loses only a boundary fraction of the bonds. The expectation per site therefore gives an upper bound on the thermodynamic ground energy. The dimer product stays an eigenstate at every coupling, and concavity makes the equality set an interval starting at zero. The strict energy comparison places the tested coupling above the end of that interval.

## Direct contraction of the two-gate bridge

Each second-layer gate occupies two adjacent columns at one strip seam. The two gates in a four-column cell act on disjoint sites. A square or dimer edge can join their supports, so the total change includes the cross term of the two conjugations. The verifier reconstructs the period-cell geometry and counts every one-gate term and bridge once at its required multiplicity.

For a bridge with one endpoint in each gate, let $Z_i,Z_j$ be their Pauli $Z$ operators and write $D_A=U_A^T Z_iU_A-Z_i$ and $D_B=U_B^T Z_jU_B-Z_j$. SU(2) invariance implies that the bridge contribution to the spin-dot bond is $3\langle D_AD_B\rangle/4$. Each vertical gate is an SU(2)-invariant rational Cayley rotation. Pull $D_A$ and $D_B$ back through the vertical gates in their columns to obtain $K_A,K_B$. Each operator now acts on eight input sites, four in the upper strip and four in the lower strip. The two operators act on disjoint sites. The independently averaged strip state supplies one eight-spin marginal $\rho_L$ below the seam and one $\rho_U$ above it. Each covers two boundary rows over four columns.

### Eight-spin strip densities

Use $Q_{ij}=2P_{ij}-I$, the sum of the three equal-axis Pauli products. The product of $Q$ over the pairs in a matching is real, symmetric, and spin-invariant. Distinct supports give orthogonal operators for normalized trace because at least one Pauli factor in one support has trace zero in the other. For two perfect matchings of the same support, a contributing term in their Gram product must choose the same Pauli axis at each site. Each connected component of the union of the two matchings thus has three independent common choices. The Gram entry is $3^c$, where $c$ counts those components. This permits an exact Gram check without storing the matrices of all operators.

On eight spins the spin multiplicities are $14,28,20,7,1$. The real symmetric invariant space therefore has dimension $750$. The full eight-site matching Gram matrix has size 105 and rank 91. The checker constructs a rational pseudoinverse by interpolation on $0,30,120,210,945$. It verifies the identities $GG^+G=G$, $G^+GG^+=G^+$, symmetry of $G^+$ and $GG^+$, and the exact projector trace $91$. These identities verify the pseudoinverse and rank independently of how the interpolation nodes were obtained. The checker repeats this for all smaller support sizes. Ranks sum to $1+28+210+420+91=750$. The operators therefore span the invariant space, including the linearly dependent basis entries on full support.

For a strip density of dimension $d$, reconstruct each matching coefficient as $(G^+m)_i/d$ using its interval moment centers. If $e_i$ bounds the error of moment $m_i$, the trace-norm error of the reconstructed density before rounding is at most $\sqrt{\sum_{ij}|G^+_{ij}| e_i e_j}$. In fact its squared Frobenius error times $d$ equals $\Delta m^TG^+GG^+\Delta m=\Delta m^TG^+\Delta m$, summed over the orthogonal support blocks. The exact density is reconstructed because its true moments lie in the range of the Gram matrix. Rounding coefficient $c_i$ to $2^{-50}\mathbb Z$ adds at most $|\Delta c_i|6^k2^{n-2k}$ to the density trace-norm error for a matching of $k$ pairs on $n$ sites. Each disjoint $Q$ has trace norm 6. Integer grid assembly expands each matching as a product of at most four terms $(2P-I)$. The checker bounds every integer accumulation by the sum of the absolute coefficients times the matching row-norm majorants $3^k$ before it uses signed 64-bit arithmetic. It checks the matrix symmetry and exact binary64 representability of every final grid entry.

The program measures the moments with the repaired stationary channel. It verifies both the identity and reverse-density Gram defect on the proposed Schmidt blocks, and allows the small positive resets described in the channel proof. Every required moment is a signed sum of Pauli words against that same exact periodic state. Each call returns rational errors that also cover the reset events.

### Bridge contraction and roundoff

Number the four sites in each strip on the left wing in horizontal order, and do the same on the right wing. In this order let $R_L[(a,b),(e,f)]=\rho_L[(a,e),(b,f)]$, and define $R_U$ in the same way. Here each $a,b,e,f$ is a four-spin basis index. Reshape each eight-spin operator $K$ into a matrix whose row is its pair of lower-strip basis indices and whose column is its pair of upper-strip basis indices. Call those matrices $X$ and $Y$. Then

$$\langle K_AK_B\rangle=\sum_{ij} X_{ij}(R_L Y R_U^T)_{ij}.$$

The expression follows by expanding the trace in the 16-site product of the two strip densities. Transposing the full density does not change the expression because the real strip marginals are symmetric. The program contracts only matrices of order 256. It never constructs a density matrix for all sixteen spins.

The Cayley checker uses integer residuals on magnetization blocks to enclose a dyadic center of each new gate. It then forms verified dyadic centers for $(3/4)D_A$ and $(3/4)D_B$ by exact integer products on those blocks. For the bridge multiply the expectation of the two scaled changes by $4/3$. If the two center operator norm bounds are $n_A,n_B$ and the two true gate errors are $e_A,e_B$, the additional error is at most $e_A n_B+n_A e_B+e_Ae_B$ before the $4/3$ factor. Exact conjugation by the vertical gates preserves each operator norm. The input four-spin precision and exact residual argument are shared with the single-gate corrections.

The vertical pullback rounds the exact orthogonal gate matrices to the $2^{-45}$ grid. It encloses each product with the Frobenius forward-error bound $(n+e)(m+f)(1+\gamma_{2l+2})-nm$ for inputs with exact norm bounds $n,m$, center errors $e,f$, and dot length $l$. The realignment permutations preserve Frobenius norm. The product $R_LYR_U^T$ and the last scalar dot are bounded in the same way. In these arithmetic bounds the strip centers are treated as exact dyadic inputs of Frobenius norm at most $1+r_L$ and $1+r_U$. The center grid for the pulled-back bridge changes is at least as coarse as $2^{-139}\mathbb Z$. Including the two density matrices and the last scalar product, the effective grid is at least as coarse as $2^{-378}\mathbb Z$. Nonzero intermediate values therefore lie far above the subnormal range, and the checked norm bounds exclude overflow.

To tighten the bridge operator norms, start with the absolute row-sum bound of each symmetric dyadic change. Repeatedly square its center to enclose the second, fourth, and eighth powers. Each matrix product has the same checked Frobenius error rule as the bridge contraction. For a power center, the larger of the observed maximum absolute row and column sums, divided by $1-\gamma_{2n}$ for dimension $n$, encloses its operator norm. Add the propagated Frobenius error to bound the exact power. Take the corresponding number of outward square roots to obtain an upper bound on the norm of the exact symmetric input. The checker uses the smallest of the initial row bound and the three verified upper bounds. These square products use dyadic grids down to $2^{-392}\mathbb Z$, keeping every nonzero intermediate above underflow.

Replacing the exact product of the strip densities by their centers adds trace-norm error at most $r_L+r_U+r_Lr_U$. Its expectation error for the two center changes is bounded by this error times the product of their operator norm bounds. This step uses the true operator norms rather than Frobenius norms of the realigned matrices. The program propagates all radii as exact fractions, fills the physical bond coefficients per 24-site cell, and checks that the upper energy is strictly below the dimer energy at the selected positive rational coupling.
