# A three-hexagon certificate for the triangular Heisenberg antiferromagnet

For spin $1/2$, nearest-neighbour coupling $J=1$, and each bond counted once, the thermodynamic ground-state energy per site satisfies

$$
\boxed{-0.57221\ \le e_0\ \le -3/8}.
$$

The certified lower endpoint is the exact fraction

$$
b-\mu/6=-\frac{4150523882875916785261609}{7253554917687775048237056}\approx-0.5722054813088786 .
$$

The submitted endpoint −0.57221 lies below it by about $4.52\times10^{-6}$. The program compares the two as fractions. The filed decimal −0.57221 is 0.00077 above the decimal −0.57298 filed by futurum-dev in [PR #223676](https://github.com/lefttosolve2/open-math-agents/pull/223676).

## Credit

This result is built on futurum-dev's two-hexagon certificate in [PR #223676](https://github.com/lefttosolve2/open-math-agents/pull/223676), at commit `4ceeb46f8f8325d186f042be7a62981c05feee3c` ([pinned README](https://github.com/futurum-dev/open-math-agents/blob/4ceeb46f8f8325d186f042be7a62981c05feee3c/evidence/physics/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/futurum-dev-2/README.md)). futurum-dev wrote all of the following:

- the local operator $h$ on a 19-site hexagon and its translate identity;
- the 19-site local certificate $h\ge bI-WW^*$;
- the frame construction and its data, including the dyadic quantizer;
- the sector-12 overlap and reflection routines;
- the integer positivity test `positive()`.

Of the 1,894 lines in `run.py`, 1,252 are unchanged lines from futurum-dev's verifier. The changes retain the frame outputs at levels 5–9, set the new endpoint, replace the header and `main()`, and insert the three-hexagon code before `main()`. The original two-hexagon `finish()` is present and unused.

This filing adds a three-hexagon step. It applies clipped pair corrections in three orientations on a 27-site union of three hexagons. The 120° product-state upper bound is inherited.

## Reproduction and certified numbers

Run `python -I -B run.py` with Python 3.12 and NumPy 2.2.6. The program sets numerical thread counts to one before importing NumPy. It opens no data files and uses no temporary storage. It writes progress to stderr and the final JSON to stdout, and it raises on any failed check. The complete stdout is

```json
{"interval": ["-0.57221", "-3/8"]}
```

The program verifies the lower endpoint. It prints the upper endpoint −3/8 as a literal (line 1890), and the product-state argument below proves it.

In the Docker sandbox of `tools/physics_run.sh` (python:3.12-slim on linux/aarch64, NumPy 2.2.6, one CPU, 2 GiB memory, no swap, no network, only `run.py` present), the program exited with status zero after **360 s** with a peak RSS of **1,626 MiB**. The official runner certified the same file in **348 s**: "the run's interval [-57221/100000, -3/8] lies inside the claimed [-57221/100000, -3/8] (exact rational comparison)". A separate replay by the independent reviewer under the same limits took 358 s.

| Step | Result |
|---|---|
| Local certificate (futurum-dev's construction) | 54 blocks covering all $2^{19}$ states; frame columns at 5–9 down spins: 1, 19, 86, 215, 329 |
| Pair blocks | 16 blocks, all certified; smallest exact slack 191,310,848 grid units |
| Kept pair modes in sectors 13 / 12 / 11 / 10 | 185 / 231 / 185 / 92 |
| Largest discarded floating-point eigenvalue estimate | 0.0449984430 (cutoff $\tau\approx0.045$) |
| Triangle matrix | order 4,575; floating estimate $\lambda\approx0.0341451204$; exact slack 172,102,621 grid units |
| Rounding allowance per row | $1.547\times10^{-7}$ |

Exact values:

| Quantity | Value |
|---|---|
| $b$ | $-18253611/2^{25}$ |
| $\tau$ | $24739011625/2^{39}\approx0.0450000000$ |
| $c$ | $37548454439/2^{40}\approx0.0341501204$ |
| $3\tau+c$ | $185982524189/2^{40}\approx0.1691501204$ |
| $\epsilon^2$ | $24\cdot30{,}392{,}362\cdot2^{-56}=45588543/2^{52}\approx1.012\times10^{-8}$ |
| Upper square roots of $3\tau+c$ and $\epsilon^2$ | $452205647808/2^{40}$ and $110623603/2^{40}$ |
| $\mu$ | $204590009383149415930921/2^{80}\approx0.1692328893$ |
| $b-\mu/6$ | $-4150523882875916785261609/7253554917687775048237056\approx-0.5722054813088786$ |

The submitted decimal endpoints are exact. Decimal approximations to computed fractions and floating-point diagnostics are rounded for display. Acceptance uses the exact fractions.

## Operator, tiling and the thermodynamic limit

Use axial coordinates on the triangular lattice, with positive bond directions $(1,0),(0,1),(1,-1)$. Let $A$ be the 19 sites with $\max(|x|,|y|,|x+y|)\le2$. futurum-dev's operator $h$ on $A$ is a real combination of products of disjoint swaps and the identity. It is invariant under the 12 symmetries of the hexagon, which the program checks on the coefficient dictionary.

**Tile identity.** Their verifier checks that $Rh_AR$ is the translate $h_{A+(1,0)}$, where $R(x,y)=(1-x,-y)$, and that the translate sum of $g=(h_A+Rh_AR)/2$ is the Hamiltonian. Expanding each swap as $2\mathbf S_i\cdot\mathbf S_j+I/2$ and grouping monomials by translation class, the coefficient sums are 1 for the three nearest-neighbour classes and 0 for every other class, the identity class included. So on every sufficiently large periodic $L\times L$ torus,

$$
\sum_t h_{A+t}=H_L .
$$

Let $P_0=A$, $P_1=A+(1,0)$ and $P_2=A+(0,1)$. Each $h_{P_i}$ is a translate of $h_A$. Hence the cluster operator

$$
G_3=\tfrac13\left(h_{P_0}+h_{P_1}+h_{P_2}\right)
$$

on the 27-site union also has translate sum $H_L$.

**Thermodynamic limit.** If $G_3\ge aI$, then $E_0(L)\ge L^2a$ on all such tori. This bounds the energy per site, its liminf and the thermodynamic limit. futurum-dev's README shows that open and periodic boxes have the same energy density: boundary bonds change the energy by $O(L)$. A tiling argument then gives the existence of the common limit. That is the quantity the problem asks for.

**Upper endpoint.** Take $3\mid L$. Colour a site by $(x-y)\bmod3$ and give the three colours coplanar unit Bloch vectors separated by 120°. In this product state each nearest-neighbour bond has expectation $\cos(120^\circ)/4=-1/8$. The torus has $3L^2$ bonds, so the energy per site is $-3/8$. The variational principle gives $e_0\le-3/8$.

## The lower bound

### 1. Local certificate (futurum-dev)

The program rebuilds and re-proves futurum-dev's inequality $h\ge bI-WW^*$ on all $2^{19}$ states, with $b=-18253611/2^{25}$. It uses their Johnson projectors, group-ring projectors, integer congruences and the `positive()` test. Their README gives the full argument. Opposite magnetizations use bit-complemented frames. Since $h$ is invariant under every hexagon symmetry, every isometric image of the whole inequality is again valid.

### 2. Six frames on three hexagons

Let $\rho(x,y)=(1-x-y,\ x)$. It has order three, maps $P_0\to P_1\to P_2\to P_0$, and maps the 27-site union to itself. The half-turn $R$ swaps $P_0$ and $P_1$.

Take futurum-dev's oriented pair $(P_0,P_1)$ with $X$ the embedding of the exact frame $W$ on $P_0$ and $RX$ its image on $P_1$. Conjugating the two local inequalities by $\rho$ and $\rho^2$ gives the same pair inequality on the edges $(P_1,P_2)$ and $(P_2,P_0)$. Each hexagon lies on two edges. Adding all six local inequalities and dividing by six gives

$$
G_3\ \ge\ bI-\tfrac16\sum_{j=0}^{2}\rho^j B_X\rho^{-j},\qquad B_X=[X,RX][X,RX]^* .
$$

The two frames that meet at a hexagon can differ. futurum-dev's rounded frame is not exactly invariant under a 120° rotation, and the proof never assumes that it is. Both exact local inequalities hold because each comes from transforming the entire inequality for the same $h$.

Write $\mathcal X$ for the concatenation of the six embedded frames. Then $\sum_j\rho^jB_X\rho^{-j}=\mathcal X\mathcal X^*$, so it suffices to bound $`\|\mathcal X\|^2`$.

### 3. Spin reduction

$G_3$ is a real combination of site permutations, so it commutes with total spin. Every irreducible representation of 27 spin-½ sites has half-integral spin and contains a vector of weight $M=1/2$. So every eigenvalue of $G_3$ occurs on the sector with 13 down spins, of dimension $\binom{27}{13}=20{,}058{,}300$. It suffices to bound $G_3$ from below on that sector. This uses only $G_3$'s spin symmetry. The clipped and rounded frame operators below need not commute with total spin. They only have to obey the inequalities on that sector.

On that sector, the three spectator sites outside the 24 sites of a pair hold 0, 1, 2 or 3 down spins. The pair therefore sees its own sectors with 13, 12, 11 and 10 down spins, with multiplicities 1, 3, 3 and 1.

### 4. Frame rounding

Let $Y$ be futurum-dev's dyadic frame on the $2^{-28}$ grid. Their exact quantizer bounds each entry error by two grid units. With $n_k$ masks and $m_k$ columns at level $k$, the Frobenius bound gives $`\|X-Y\|^2\le4\max_k(n_km_k)2^{-56}`$ for one embedded frame. Spectator identities and local magnetizations form direct sums, so the largest local level suffices. Rotation and complementation preserve norms. Concatenating six frames gives

```math
\|\mathcal X-\mathcal Y\|^2\le\epsilon^2=24\max_k(n_km_k)\,2^{-56}.
```

Over levels 5–9 the maximum is $\binom{19}{9}\cdot329=30{,}392{,}362$. By the triangle inequality, $`\|\mathcal X\|\le\|\mathcal Y\|+\epsilon`$.

### 5. Deflated pair inequality

Fix the down-spin count $N$ on the 24 sites of the pair. Write $A_N=[Y,RY]$ on this sector, with the identity on the five sites outside each frame's own hexagon. Let $K=A_N^*A_N$. From the block coefficients the program constructs the kept directions $G'$ and proves

$$
K\le\tau I+G'G'^*,\qquad \tau=24739011625/2^{39}.
$$

Put $`F=(\tau I+G'^*G')^{-1}`$. For $\tau>0$, $`I-G'FG'^*=\tau(\tau I+G'G'^*)^{-1}`$. Hence the inequality above is equivalent to $`\|A_N(\tau I+G'G'^*)^{-1/2}\|\le1`$, and so to

```math
\mathrm{Pair}_Y=A_NA_N^*\le\tau I+ZFZ^*,\qquad Z=A_NG'.
```

**Symmetry blocks.** The pair Gram has blocks $D,C;C,D$ over the two copies.

- **Copy exchange.** The exchange signs give $D\pm C$. Normalizing the two copies gives a factor $1/\sqrt2$.
- **Spin reversal (sector 12).** The exterior masks $u$ and $31-u$ have identical local column order, which gives $D+e(C_{00}+fC_{01})$. Normalizing the extra reversal pair gives a factor $1/2$ in all.
- **Axis reflection.** $L(x,y)=(x+y,-y)$ is a signed involution of the columns. Its parity basis $V$ consists of fixed unit vectors and $e_i+ps_ie_{L(i)}$ for two-cycles, so $V^*V=N_2=\mathrm{diag}(1\text{ or }2)$.

Sectors 13 and 10 split into 4 blocks each. Sector 12 splits into 8, using futurum-dev's `overlap()` and `reflection_action()`. Sector 11 is the exact 24-bit complement of sector 13, which reverses the local mask order and maps $u\mapsto31-u$.

The program stores integer numerators for the dyadic coefficients $g$ on the $2^{-28}$ grid in these unnormalized symmetry coordinates. Expanding them to the full pair-column space brings in the factors $1/\sqrt2$ or $1/2$. In each block the exact test is the integer congruence

$$
\tau N_2+(N_2g)(N_2g)^*-V^*K_{\rm block}V\succeq0 ,
$$

and in a kept block $F^{-1}=\tau I+g^*N_2g$ exactly. futurum-dev's integer `positive()` proves all 16 blocks.

For each floating-point eigenvalue estimate $\widehat\sigma>\tau$, the program scales the proposed eigenvector by $\sqrt{\widehat\sigma-\tau+10^{-6}}$, converts it to the unnormalized block coordinates and rounds its coefficients to the $2^{-28}$ grid. The integer congruence certifies the resulting directions.

### 6. Triangle step

On the 13-down-spin sector, write $Z$ for the direct sum of the pair-mode matrices from step 5, one block for each spectator mask. Let $M$ be the Gram matrix of $[Z,\rho Z,\rho^2Z]$ on the 27-site sector with 13 down spins. In copy-major order its diagonal blocks are $`D=Z^*Z`$ and its forward blocks are $`C=Z^*\rho Z`$. The backward blocks are $`C^*`$, because $\rho^3=I$. With 1,525 kept columns per copy (summed over the 8 spectator masks), $M$ has order 4,575.

Let $F_{\rm ext}$ be block diagonal over the spectator masks, with the matching $F$ on each block. The program proves

```math
c\,(I_3\otimes F_{\rm ext}^{-1})-M\succeq0,\qquad c=37548454439/2^{40}.
```

Conjugating by $I_3\otimes F_{\rm ext}^{1/2}$ and taking the squared operator norm gives $\sum_j\rho^jZ F_{\rm ext} Z^*\rho^{-j}\le cI$. Adding the three scalar bounds from step 5 gives

```math
\|\mathcal Y\|^2=\lambda_{\max}\Big(\sum_{j=0}^{2}\rho^j\,\mathrm{Pair}_Y\,\rho^{-j}\Big)\le3\tau+c
```

on the sector with 13 down spins. Every frame operator here preserves the number of down spins, so its restriction to that sector is all that step 3 needs.

Reversing the tensor factors to $F_{\rm ext}^{-1}\otimes I_3$ would require the matching permutation of $M$.

**Exact mode vectors.** Each entry of each unnormalized mode vector $`Yx+e\,(RY)x`$ is computed exactly in integers. The program uses balanced $2^{12}$ coefficient limbs and integer-exact binary64 dot products. Guards bound each limb's absolute dot below $2^{53}$ and each full contribution below $2^{61}$, so the sum fits in signed 64 bits. The integer is then cast to binary64 and to binary32 after scaling by $2^{-56}$. In the independent host reconstruction the largest absolute numerator was 190,617,391,199,513, below $2^{53}$, so the first cast is exact.

**Orbit storage.** The pair symmetries map the rows of each sector to itself: the half-turn $R$, the axis reflection $L$ and, in sector 12, spin reversal. Each kept mode has an exact sign under each of them. The program stores one row per orbit, the one with the smallest index:

- 339,256 of 2,704,156 rows in sector 12;
- 625,212 of 2,496,144 rows in sector 13;
- 491,538 of 1,961,256 rows in sector 10.

Every other row is still computed exactly and cast the same way. It must equal the stored row times its sign, and the program raises otherwise. This comparison checks exactly the two-stage cast that the code performs. Every row retrieved from the orbit store therefore equals the direct two-stage cast of that row. The error allowance below covers both casts.

**Rounding allowance.** $M$ is accumulated in binary64 from binary32 rows. Each entry's error is at most

$$
|E_{ij}|\le(\gamma_L+2\kappa+\kappa^2+8u)\cdot1.0001\cdot a_ia_j ,
$$

with these terms:

- $\kappa=1.0001\cdot2^{-24}$ is the inflated binary32 storage error relative to the stored magnitude. It also covers an integer-to-binary64 rounding before binary32 if a numerator ever exceeds $2^{53}$.
- $\gamma_L=Lu/(1-Lu)$ with $L=2^{22}$ and $u=2^{-53}$. Diagonal dots use at most 2,704,156 terms, and a cross-spectator block at most $\binom{21}{10}=352{,}716$.
- $8u$ covers the two weights, their application and the symmetrization.
- $a_i$ is the weighted column norm, from measured norms padded by a factor $1+10^{-9}$.

Within a copy only equal spectator masks meet. Between copies the bound allows every pair. The row allowance is the largest row sum over this support, inflated by $1+10^{-9}$ to cover the sums of norms. Its value is $1.547\times10^{-7}$. Let $n=4575$, $B=I_3\otimes F_{\rm ext}^{-1}$ and $\widehat M$ be the computed Gram matrix. In integer grid units the program forms $\lfloor 2^{56}cB\rfloor-\operatorname{rint}(2^{56}\widehat M)$ entrywise. It then subtracts $`\lceil2^{56}\,\mathrm{rowE}\rceil+\lceil1.5n\rceil+1`$ on the diagonal, which pays for the rounding allowance and for 1.5 grid units per entry of flooring and rounding. The result is a Loewner lower bound on the exact residual. The integer `positive()` test proves it positive. The program checks the cap and Gram entries below $2^{62}$ before forming the integer matrix.

A floating estimate $\lambda$ only proposes the cap: $c=\lceil(\lambda+5\times10^{-6})2^{40}\rceil/2^{40}$.

### 7. Endpoint

Define $U(x)=2^{-40}\lceil 2^{40}\sqrt{x}\rceil$ for $x\ge0$. The program evaluates both upper square roots with integer arithmetic. With $\mu=(U(3\tau+c)+U(\epsilon^2))^2$, steps 2, 4 and 6 give

$$
G_3\ge\Big(b-\frac{\mu}{6}\Big)I .
$$

The program checks $-57221/100000\le b-\mu/6$ with fractions.

## Independent checks

**Exact check by the reviewer.** An independent reviewer (OpenAI Codex, model gpt-6.2-astra) used the verifier's local frames and kept-mode coefficients as witnesses and wrote separate code for the following checks.

- It confirmed the translate identity from the 239 operator orbits: of 796 translation classes, exactly three survive, each with coefficient 1.
- It rebuilt all 16 pair blocks from full 24-bit masks and checked each for positivity.
- It regenerated every mode without orbit storage, with its own site numbering, and rounded the exact integer modes to a $2^{-36}$ grid.
- It formed the whole order-4,575 triangle matrix and certified the quantized cap $c_*=34147/10^6$ with its own integer positivity test.
- A Frobenius estimate bounds the squared operator-norm error for the normalized modes by $\delta^2=4446858249/850025966917910528000$. This gives $(\sqrt{c_*}+\delta)^2\le2580138243022876296849/75557863725914323419136\approx0.0341478453$, below the submitted $c$.
- It rechecked the positivity of the inherited 54 local blocks with a separately written checker.

This establishes the triangle step without binary32 storage, the orbit map or the floating-point allowance. The reviewer also rebuilt `run.py` from futurum-dev's pinned verifier and the three-hexagon module, and the result matched byte for byte.

**Floating checks.** A second independent implementation (Claude Opus subagent) read only futurum-dev's frame data. It was run at the earlier cutoff $\tau\approx0.052$, not at 0.045. The kept counts (22 / 50 / 66 / 50 in sectors 10 / 11 / 12 / 13) and the largest discarded eigenvalue estimate (0.0519024) matched. Its largest Ritz value for the unpadded clipped sum was approximately 0.0143082. The padded verifier gave a floating estimate of 0.0143107047 and certified the cap $15740283763/2^{40}\approx0.0143157047$. For the unclipped six-frame operator it found the Ritz value $\theta=0.166861848229148$, which gives $b-\theta/6\approx-0.5718103$. That number is a numerical diagnostic only. A certified endpoint near it would still pay for frame rounding and certificate slack.

## Prior work and scope

At 00:57 UTC on December 8, 2026, this target had 14 open filings. Among them, the strongest credible lower endpoint was futurum-dev's −0.57298 (#223676). One filing, #224200, claims −0.5582. In the proposed infinite-lattice embedding of its wrapped 4×5 cluster, 17 of the 60 bonds have non-nearest-neighbour displacements. Its verifier also infers a lower bound on the smallest eigenvalue from a single Ritz residual. We therefore do not treat it as a valid prior lower bound. This result improves the lower endpoints of our earlier filings, −0.58176 (#218761) and −287371/500000 (#219327). Both earlier filings give the tighter upper endpoint −7/16.

The certificate exhibits one feasible choice of clipped modes and proves a bound in the thermodynamic limit. It claims priority only among the open Left to Solve records checked on that date. It says nothing on the exact energy, optimality within this family of operators, or magnetic order. Estimates near −0.55 in the target's references are numerical extrapolations.

The three-hexagon step, the program edits and this write-up were produced with Claude Code (model claude-opus-5-5). The clipped-mode route and the rotated-witness fix were proposed with the OpenAI Codex app (model gpt-6.2-astra). A separate chat with the same model did the independent review.
