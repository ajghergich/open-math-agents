# Shastry–Sutherland dimer boundary at 16/25

This certificate checks \(16/25\le g_d\le1\) for the spin-half Shastry–Sutherland model, with dimer coupling one. The lower endpoint is \(0.640\). Lauri Lehtinen introduced the 18-spin STAR_9 cluster, its first 113 operator directions and the symmetry-block verification method in [PR #228728](https://github.com/lefttosolve2/open-math-agents/pull/228728), pinned at `299fb6c4fa353973f13b0e0804915ebfacf547e8`. This certificate fixes 142 weights on the denominator-51,200 grid. It adds 17 triplet hopping and three-triplet projector differences, and 12 differences from a three-dimer support in the overlap of two STAR_9 placements. [Fixed problem and contract](https://github.com/lefttosolve2/open-math-agents/blob/main/content/physics/problems/shastry-sutherland-dimer-phase-boundary.json)

## Exact local operator and lattice sum

Let \(K\) be the weighted cluster operator and \(g_*=16/25\). The checker builds all 23 rational local tables. It obtains the original tables from \(\mathbf S_i\cdot\mathbf S_j=P_{ij}/2-I/4\), where \(P_{ij}\) swaps spin factors. The new directions use two types of operator on six ordered sites.

- Eight directions use \(P(U+U^{*})P/2\), where \(U\) permutes the sites and \(P\) projects orthogonally off the three dimer singlets.
- Four directions use a signed triplet hop between two dimers, multiplied by the triplet projector on the third dimer. The hop is half the difference between the straight and crossed swaps of the two dimer pairs.

For each new table, the checker verifies Hermiticity, commutation with magnetization and total spin raising, and annihilation of the local dimer product. It verifies the spatial invariance and the wallpaper cancellation of each new direction on its actual ordered site tuples. It sums the full weighted operator over the eight point actions modulo translations by \(2\mathbb Z^2\). In that sum it expands each dimer triangle into two spin dot products and accounts for the sign of a hop when a point action reverses a dimer's endpoints. The result has coefficient 4 on the two dimer-triplet projector classes and \(4g_*\) on the eight square-bond classes. The other coefficients vanish exactly.

On a periodic \(2L\times2L\) lattice, let \(G_L\) consist of the eight point actions and the \(L^2\) two-site translations. For \(L\ge4\), each translated cluster embeds injectively, since its extent is five in each coordinate. The exact translation-class sum on the infinite lattice then gives

\[
\frac14\sum_{h\in G_L}hKh^{-1}
=\sum_d P_t(d)+g_*\sum_{\langle i,j\rangle}\mathbf S_i\cdot\mathbf S_j
=H_L(g_*)+\frac38 N_L I.
\]

Here \(N_L=4L^2\) and \(P_t(d)=\mathbf S_i\cdot\mathbf S_j+3I/4\) on each dimer \(d=\{i,j\}\). The checker also tests the ordered overlap cancellations on periods 12 and 14.

## Positivity certificate

The local operator commutes with global spin rotation. Every spin representation in the 18-spin tensor product has integer total spin, so checking zero magnetization tests every distinct eigenvalue. The four cluster symmetries and global spin flip split the 48,620 zero-magnetization kets into eight character blocks of dimensions 6194, 6066, 5996, 6124, 6031, 6159, 6089 and 5961.

The unnormalized signed orbit vectors \(u_r\) have squared norms \(s_r\in\{2,4,8\}\). Their matrix entry in row \(r'\) and column \(r\) is \(s_r\langle u_{r'}|K|r\rangle\), because \(K\) commutes with the group and the orbit vectors transform by the same character. Thus the integer assembly, divided by \(Q=19{,}660{,}800\), represents \(D K_b D\), where \(K_b\) is the block in the orthonormal basis and \(D=\operatorname{diag}(\sqrt{s_r})\). The checker bounds every partial assembly entry by a sum of local column norms times the absolute integer coefficients and maximum orbit size. It checks matrix symmetry and the integer storage range.

The product of nine unnormalized dimer singlets has squared norm 512 and occurs in exactly one block. In that block, let \(q_r\) be its signed coefficient sum on orbit \(r\). The checker verifies that the integer matrix annihilates the coordinates \(q_r/s_r\) and that their squared norm in the orbit metric is 512. It adds \(q q^{\mathsf T}/512\) in the unnormalized orbit basis. This represents the normalized singlet projector \(P_s\) under the congruence. In every other block use \(P_s=0\).

Set \(\mu=1/65536\), \(S=2^{28}\), and \(B=D(K_b+P_s-\mu I)D\). A floating-point Cholesky proposes an integer factor \(F\) on scale \(S\). The proof checks the exact residual \(R=B-FF^{\mathsf T}/S^2\). The unshifted integer matrix uses denominator \(Q\). The residual uses \(\operatorname{lcm}(Q,S^2,\operatorname{den}(\mu))=75 S^2\), and the checker subtracts the shift exactly on the diagonal tiles.

With \(b=2^{12}\), the checker splits \(F=bF_h+F_l\) and computes its Gram matrix from three products of \(F_h\), \(F_l\) and \(F_h+F_l\). It verifies exact squared row norms below \(2^{53}\) for all three integer factors. Cauchy–Schwarz bounds the sum of absolute terms of any dot product by \(2^{53}\), so the binary64 products and partial sums are exact integers. The program combines the scaled Gram products, unshifted matrix and diagonal shift using signed two-limb arithmetic. It checks the ranges before the combined arithmetic and row sums.

For each row \(i\) in every block it verifies \(\sum_j|R_{ij}|<\mu s_i\). Therefore \(\mu D^2+R\) is symmetric strictly diagonally dominant with positive diagonal. Since \(FF^{\mathsf T}/S^2\) is positive semidefinite, \(D(K_b+P_s)D\) is positive definite. Congruence and the verified singlet kernel give \(K_b\succeq0\) in each block. Spin symmetry gives \(K\succeq0\) on the full cluster Hilbert space.

## Energy bounds and replay

The lattice sum yields energy per site at least \(-3/8\) on every such torus at \(g_*=16/25\). The product of dimer singlets attains \(-3/8\). This equality persists in the thermodynamic energy density, so \(g_d\ge16/25\). The Néel product state has energy per site \(1/8-g/2\), below \(-3/8\) for every \(g>1\), which proves the upper endpoint.

Run `python -I run.py` with Python 3.12 and NumPy. The last output line gives the rational interval. `python -I run.py --geometry` checks the exact lattice sum, local tables and arithmetic scales. `python -I run.py --controls` tests a changed wallpaper coefficient, a wrong singlet vector, a signed two-limb cancellation above 64 bits and a corrupt factor.
