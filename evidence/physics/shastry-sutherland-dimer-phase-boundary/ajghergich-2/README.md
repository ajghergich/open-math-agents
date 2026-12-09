# Shastry–Sutherland dimer boundary at 13/20

This certificate checks \(13/20\le g_d\le1\) for the spin-half Shastry–Sutherland model, with dimer coupling one. The lower endpoint is \(0.650\). Lauri Lehtinen introduced the 18-spin STAR_9 cluster, its first 113 operator directions and the symmetry-block verification method in [PR #228728](https://github.com/lefttosolve2/open-math-agents/pull/228728), pinned at `299fb6c4fa353973f13b0e0804915ebfacf547e8`. Our earlier certificate for \(16/25\) added 29 directions and fixed 142 weights. [PR #232306](https://github.com/lefttosolve2/open-math-agents/pull/232306) This certificate keeps those 142 operators, with new weights on the denominator-51,200 grid, and adds one direction built from a single operator on twelve spins. [Fixed problem and contract](https://github.com/lefttosolve2/open-math-agents/blob/main/content/physics/problems/shastry-sutherland-dimer-phase-boundary.json)

## The added direction

Let \(C\) be the 18 sites of the cluster and \(R(x,y)=(1-y,x)\) the lattice rotation. Let \(I=C\cap R^{-1}C\), the 12 sites of \(C\) whose images under \(R\) stay in \(C\). They form six whole dimers. Their images \(R(I)=C\cap RC\) form a different set of six dimers of the cluster. Let \(K_C\) be the four cluster symmetries. For an operator \(O\) on twelve labelled spins, write \(O@I\) for \(O\) with spin \(l\) placed on the \(l\)-th site of \(I\), and \(O@R(I)\) for \(O\) with spin \(l\) placed on the image of that site. The added direction is

\[
D(O)=\frac14\sum_{k\in K_C}k\,\bigl(O@I-O@R(I)\bigr)\,k^{-1}.
\]

**Zero lattice sum.** On the lattice, \(O@R(I)=R\,(O@I)\,R^{-1}\). For the group \(G_L\) defined below and each \(k\in K_C\), right multiplication by \(k\) and by \(kR\) permutes \(G_L\). So \(\sum_{h\in G_L}h\,D(O)\,h^{-1}=0\) for every \(O\), including one that distinguishes the two ends of a dimer. The checker confirms this on the actual ordered site lists. It derives \(I\) and \(R(I)\) from the coordinates and forms the eight signed ordered placements. It checks that they are invariant under \(K_C\), that their sum over the eight point actions cancels tuple by tuple modulo translations by \(2\mathbb Z^2\), and that the same sum cancels on periods 12 and 14. Sorting the two ends of each dimer breaks these checks.

**The operator.** \(O\) is rational, real symmetric, commutes with total spin on its twelve spins and annihilates the product of six dimer singlets. The program stores five symmetric integer matrices \(Y_S\), \(S=0,\dots,4\), with 104,269 independent entries. They are packed as zigzag-coded integers in byte planes, compressed and base85-encoded, and the SHA-256 of the unpacked bytes is checked. For each \(S\) the program forms integer vectors \(B_S\) with \(6+S\) raised spins from products of singlet pairs. For \(S=0\) it removes the six-dimer singlet. With \(e_k\) the sum of all products of \(k\) distinct lowering operators, the table at magnetization \(M\) is

\[
T_M=\sum_{S\ge|M|}\frac{840}{\binom{2S}{S-M}}\;e_{S-M}B_S\,Y_S\,B_S^{\mathsf T}e_{S-M}^{\mathsf T},
\qquad O\big|_M=\frac{T_M}{840\cdot19{,}660{,}800}.
\]

The proof does not rely on this construction. The checker tests the 13 integer tables directly. Each is symmetric. The identity \(S^+T_M=T_{M+1}S^+\) holds for all twelve adjacent pairs, including the two ends. Block form gives commutation with \(S^z\), and transposition gives commutation with \(S^-\). The table \(T_0\) annihilates the six-dimer singlet. For each product \(A Y_S A^{\mathsf T}\), the checker splits \(Y_S\), bounds the 64-bit partial sums before multiplication, and recombines the two pieces in unbounded integers.

## Exact local operator and lattice sum

Let \(K\) be the weighted sum of the 142 operators plus \(D(O)\), and \(g_*=13/20\). The checker builds the 23 rational local tables of the 142 operators as in the \(16/25\) certificate. The original tables come from \(\mathbf S_i\cdot\mathbf S_j=P_{ij}/2-I/4\), where \(P_{ij}\) swaps spin factors. Twelve six-site overlap directions use a projected site permutation or a signed triplet hop times a spectator triplet projector. For each six-site table the checker verifies Hermiticity, commutation with magnetization and total spin raising, and annihilation of the local dimer product. For each direction it verifies that its signed ordered placements are invariant under the patch symmetries and cancel in the lattice sum.

The checker sums the full weighted operator, including the eight placements of \(O\), over the eight point actions modulo translations by \(2\mathbb Z^2\). It expands each dimer triangle into two spin dot products and accounts for the sign of a hop when a point action reverses a dimer. The result has coefficient 4 on the two dimer-triplet projector classes and \(4g_*\) on the eight square-bond classes. Every other coefficient vanishes exactly.

On a periodic \(2L\times2L\) lattice, let \(G_L\) consist of the eight point actions and the \(L^2\) two-site translations. For \(L\ge4\), each translated cluster embeds injectively, since its extent is five in each coordinate. The exact translation-class sum on the infinite lattice then gives

\[
\frac14\sum_{h\in G_L}hKh^{-1}
=\sum_d P_t(d)+g_*\sum_{\langle i,j\rangle}\mathbf S_i\cdot\mathbf S_j
=H_L(g_*)+\frac38 N_L I.
\]

Here \(N_L=4L^2\) and \(P_t(d)=\mathbf S_i\cdot\mathbf S_j+3I/4\) on each dimer \(d=\{i,j\}\).

## Positivity certificate

\(K\) commutes with global spin rotation. Every spin representation in the 18-spin tensor product has integer total spin, so checking zero magnetization tests every distinct eigenvalue. The four cluster symmetries and global spin flip split the 48,620 zero-magnetization kets into eight character blocks of dimensions 6194, 6066, 5996, 6124, 6031, 6159, 6089 and 5961. Global spin flip is a spin rotation up to a scalar, so \(D(O)\) commutes with it.

The unnormalized signed orbit vectors \(u_r\) have squared norms \(s_r\in\{2,4,8\}\). Their matrix entry in row \(r'\) and column \(r\) is \(s_r\langle u_{r'}|K|r\rangle\), because \(K\) commutes with the group and the orbit vectors transform by the same character. The program applies this to the 142 operators through their local tables and to the eight signed placements of \(O\) through the tables \(T_M\). The integer assembly, divided by \(Q=66{,}060{,}288{,}000\), represents \(D K_b D\), where \(K_b\) is the block in the orthonormal basis and \(D=\operatorname{diag}(\sqrt{s_r})\). Here \(Q\) is the least common multiple of \(19{,}660{,}800\), 512 and \(4\cdot840\cdot19{,}660{,}800\). The checker bounds every partial assembly entry by local column norms times the absolute integer coefficients and the maximum orbit size, with the term \(8\cdot8\cdot\max_M\|T_M\|_1\) for the placements of \(O\). It asserts that the assembled entries respect this bound and that the matrix is symmetric. The matrices are stored as 64-bit integers.

The product of nine unnormalized dimer singlets has squared norm 512 and occurs in exactly one block. In that block, let \(q_r\) be its signed coefficient sum on orbit \(r\). The checker verifies that the full integer matrix, including the part from \(O\), annihilates the coordinates \(q_r/s_r\) and that their squared norm in the orbit metric is 512. It adds \(q q^{\mathsf T}/512\) in the unnormalized orbit basis. This represents the normalized singlet projector \(P_s\) under the congruence. In every other block use \(P_s=0\).

Set \(\mu=1/4096\), \(S=2^{28}\), and \(B=D(K_b+P_s-\mu I)D\). A floating-point Cholesky proposes an integer factor \(F\) on scale \(S\). The proof checks the exact residual \(R=B-FF^{\mathsf T}/S^2\). The residual uses the denominator \(\operatorname{lcm}(Q,S^2,\operatorname{den}(\mu))=7875\,S^2\), and the checker subtracts the shift exactly on the diagonal tiles.

With \(b=2^{12}\), the checker splits \(F=bF_h+F_l\) and computes its Gram matrix from three products of \(F_h\), \(F_l\) and \(F_h+F_l\). It verifies exact squared row norms below \(2^{53}\) for all three integer factors. Cauchy–Schwarz bounds the sum of absolute terms of any dot product by \(2^{53}\), so the binary64 products and partial sums are exact integers. The program combines the scaled Gram products, unshifted matrix and diagonal shift using signed two-limb arithmetic. It checks the ranges before the combined arithmetic and row sums.

For each row \(i\) in every block it verifies \(\sum_j|R_{ij}|<\mu s_i\). Therefore \(\mu D^2+R\) is symmetric strictly diagonally dominant with positive diagonal. Since \(FF^{\mathsf T}/S^2\) is positive semidefinite, \(D(K_b+P_s)D\) is positive definite. Congruence and the verified singlet kernel give \(K_b\succeq0\) in each block. Spin symmetry gives \(K\succeq0\) on the full cluster Hilbert space. The largest ratio of a row sum to its allowance is below 0.014 in every block.

## Energy bounds and replay

The lattice sum yields energy per site at least \(-3/8\) on every such torus at \(g_*=13/20\). The product of dimer singlets attains \(-3/8\). At \(g=0\) the shifted Hamiltonian is the sum of the dimer triplet projectors, and at every coupling between 0 and \(g_*\) it is a convex combination of the two positive endpoints, so the dimer product stays a ground state. This equality persists in the thermodynamic energy density, so \(g_d\ge13/20\). The Néel product state has energy per site \(1/8-g/2\), below \(-3/8\) for every \(g>1\), which proves the upper endpoint.

Run `python -I run.py` with Python 3.12 and NumPy. The last output line gives the rational interval. `python -I run.py --geometry` checks the exact lattice sum, local tables, the whole-overlap operator and the arithmetic scales. `python -I run.py --controls` tests a changed wallpaper coefficient, a wrong singlet vector, a signed two-limb cancellation above 64 bits, a corrupt factor, whole-overlap placements with sorted dimer ends, and a changed whole-overlap table.
