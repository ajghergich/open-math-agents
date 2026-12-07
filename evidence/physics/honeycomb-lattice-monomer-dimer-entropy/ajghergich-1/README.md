# Honeycomb monomer-dimer entropy

This computation bounds the unit-activity log matching count per vertex for the free brick-wall honeycomb lattice. It uses 24- and 26-row cylinders. Both endpoints use exact rational arithmetic. The claimed interval is

`[0.58170036637956956596232156, 0.58170036637956956596236319]`.

Both endpoints tighten the interval in PR #217540. The width is about 50 times smaller. [Earlier interval](https://github.com/lefttosolve2/open-math-agents/pull/217540)

The cylinder bounds are due to [jh005479-sudo's certificate](https://github.com/jh005479-sudo/open-math-agents/tree/41b5c2b175d7910d81857fa3e8700f6a49ebd81b/research-previews/physics/honeycomb-monomer-dimer). The method builds on [thomasharvey94's directed integer transfer](https://github.com/lefttosolve2/open-math-agents/pull/217540) and the shifted column transfer in [TeranUpchurch's certificate](https://github.com/lefttosolve2/open-math-agents/pull/217550). The 26-row calculation uses an involutive half-turn, one floor sweep with a uniform error bound, and 64-bit and 32-bit limbs. [Target and verification contract](https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy)

## Cylinder inequalities

Let $Z_{2n,m}$ count matchings on the brick-wall graph with $2n$ periodic rows and $m$ free columns. Take even $m$. For one row, use incoming and outgoing masks for the vertical matching edges. They come from opposite column parities. An entry of the transfer $R_m$ counts matchings of the horizontal path after the masked vertices are deleted. The next row uses its transpose. Hence $Z_{2n,m}=\operatorname{tr}(Q_m^n)$ for $Q_m=R_mR_m^{\mathsf T}$. Let $\lambda_m$ be the largest eigenvalue of $Q_m$. The eigenvalues are nonnegative, so the trace ratio is a weighted mean of eigenvalues and the trace bounds the largest power.

$$
\frac{Z_{2n,m}}{Z_{2n-2,m}}\leq \lambda_m\leq Z_{2n,m}^{1/n}.
$$

On the free strip, the matching count for $2s$ rows is the empty-mask entry of $Q_m^s$. The transfer is positive, so its normalized logarithm tends to $h_m=\log(\lambda_m)/(2m)$. Tile a free rectangle of width $km$ with the $k$ strips of width $m$. Matchings confined to the strips give a lower bound on the full count. Every matching is determined by its strip restrictions and its subset of seam edges. The upper count is at most $2^{2s(k-1)}$ times the product of strip counts. The given joint rectangle limit therefore satisfies $h_m\le h_{\rm hc}\le h_m+\log(2)/m$. In particular $h_m\to h_{\rm hc}$ along even widths.

In the other direction, a column has one edge within each of $n$ disjoint pairs of rows. Adjacent columns use the two alternating pairings. A transfer for one pair acts on two-bit masks. With states empty, either singleton, and full in bit order, its matrix is

$$
K=\begin{pmatrix}2&1&1&1\\1&0&1&0\\1&1&0&0\\1&0&0&0\end{pmatrix}.
$$

A pair of disjoint input and output masks permits an empty matching. The pair of empty masks also permits the within-column edge. Let $E_n$ and $O_n$ be the column matrices formed by applying these gates to the two pairings. Each entry of $O_nE_n$ is positive because every state can use the intermediate empty mask. Thus $Z_{2n,m}^{1/m}\to\sqrt{r_n}$ along even $m$, where $r_n=\rho(O_nE_n)$. Both product orders give the same empty-mask count because they are transposes of each other. Taking $m$ to infinity in the two trace bounds gives

$$
\frac{\log r_n-\log r_{n-1}}4\le h_{\rm hc}\le\frac{\log r_n}{4n}.
$$

For odd $n$, the rotation $P$ of the $2n$ rows by $n$ positions interchanges the two pairings and satisfies $P^2=I$. It follows that $(PE_n)^2=O_nE_n$. Use $\rho(PE_n)^2$ for $r_n$ in this case. The rotation exchanges the two $n$-bit halves of a mask. The program implements it by a blocked in-place transpose, with one array axis per half. For even $n$ the code uses both columns directly.

## Exact spectral witness

Conjugate the transfer by the diagonal matrix with entry $2^{|S|}$ for mask $S$. This matrix commutes with rotation. After division by four, each conjugated gate sends $(a,b,c,d)$ to

$$
\left(\frac{8a+2b+2c+d}{16},\frac{2a+c}{4},\frac{2a+b}{4},a\right).
$$

The code rounds each component down. Write a component as $2^{32}h+l$ with $0\le l<2^{32}$ and $0\le h<2^{60}$ at the start of a sweep. A scaled gate has row sums $13/16,3/4,3/4,1$. Its exact and rounded outputs preserve the bound on $h$. The largest unnormalized high part is at most $13(2^{60}-1)$. The low numerator is below $13\cdot2^{32}$, so the carry into the high part is at most 12. All numerator arithmetic is exact within 64 bits. After the integer division, the low limb retains the low 32 bits of the shifted terms. Truncating the stored limb preserves those bits.

For an input error bounded by $5$ in each component, the next gate gives error bounds
$5(13/16)+15/16=5$, $5(3/4)+3/4=4.5$, $4.5$, and $5$. This accounts for the maximum floor loss at each denominator. All gates and the rotation preserve the componentwise interval. Thus for any positive integer witness $f$, one floor sweep $g$ satisfies $g\le Mf\le g+5$, where $M$ is the scaled transfer used for that sweep. For a column, undo $4^n$ of scaling. For two columns, undo $4^{2n}$.

The floating-point start and rounded power iterations choose $f$. The proof uses the final positive integer vector and checks $q_l f\le 2^{96}g$ and $2^{96}(g+5)\le q_u f$ in every coordinate. To compare the scaled vectors, the program forms a signed product difference by base-$2^{24}$ convolution. Each place receives at most four products of two digits below $2^{24}$. After adding the carried quotient and subtracting the appropriate digit of $g$, division toward negative infinity carries to the next place. The last carry has the sign of the integer difference. At most $2^{51}$ in absolute value is needed in any signed intermediate. For the lower test a further subtraction of one allows equality.

For a nonnegative $M$ and strictly positive $f$, componentwise $L f\le Mf\le U f$ imply $L\le\rho(M)\le U$. The upper bound follows by conjugation with the diagonal matrix of $f$ and the maximum row sum. The lower bound follows by iterating $Mf\ge Lf$ and taking the growth rate, or the minimum row sum of the same conjugation. The floating-point approximation determines no certified inequality.

## Rational logarithms and replay

For rational $x\ge1$ write $x=2^k y$ with $1\le y\le2$ and let $z=(y-1)/(y+1)$. The first 40 terms of $2\sum_{j\ge0} z^{2j+1}/(2j+1)$ give a rational lower bound for $\log y$. The omitted tail is between zero and $2z^{81}/[81(1-z^2)]$. Apply the same bounds to $\log 2$ and round the final interval outward.

Run `python -I run.py` in the official Python 3.12 and NumPy container. The largest two vectors use 1.5 GiB of live limb storage. The gates and ratio checks use bounded tiles. The program prints the enclosure as exact decimal strings on its last line.
