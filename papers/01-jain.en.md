# Exact local parent Hamiltonians for fully projected two-level Jain states

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

For the spherical two-level sequence 2/(2p+1) with integer p ≥ 1, the two- through five-body conditions leave ⌊(N+2)/4⌋ singlets at the closed-shell flux. One six-body direction selects the fully projected Jain state as the unique densest zero mode. On the fermionic sequence use the same rotational scalar on every group of a given size. If a Hamiltonian of order at most five keeps the target as an eigenstate and limsup T<sub>N</sub>/N < 1/2, all these singlets share its energy at large size.

[Review scope · 审查范围](../supplement/REVIEW.md)

At 2/5 the additional six-body projection imposes one linear constraint at relative angular momentum 33. See (I.3) for the coefficients.

> 49 a₁₁ + 283 a₀₁ − 20 a₀₀ = 0

Proofs　[A01](#parent) · [A02](#clustering) · [A03](#geometry) · [A04](#transfer) · [A05](#minimality) · [A06](#reduction) · [A07](#contact) · [A08](#squeezing) · [A09](#rotation) · [A10](#growing)

<details><summary>Statements, scope and proof links</summary>

**[A01 · Unique densest zero mode](#parent)**

On the sphere with N = 2n ≥ 4 and integer p ≥ 1, the fully projected two-level Jain state is the unique zero mode at flux N<sub>φ</sub> = p(N−1)+n−2. No zero mode exists below N<sub>φ</sub>. Even p gives fermions and odd p gives bosons.

**[A02 · Full clustering kernel](#clustering)**

At the target flux, the two- through five-body constraints leave exactly floor((N+2)/4) singlets. The projected states at integer q ≥ 1, rescaled by Δ to the power p−q, span this kernel. All higher clustering bounds of the same sequence leave it unchanged.

**[A03 · Rank of the six-body constraint](#geometry)**

Let d = floor((N+2)/4). For N ≥ 6 the dual consists of polynomials of degree at most d satisfying 2f′(0)+nf(0) = 0. Six-body measurements span precisely the subspace with f(3+1/p) = 0 and hence have rank d−1.

**[A04 · Selected amplitudes](#transfer)**

For any p,q ≥ 1 and n ≥ 3, two 2 × 2 matrices give all root-normalized R,S word amplitudes of Eq. (7). The target has q = p. This covers only the specified paired exponents.

**[A05 · Six-body minimality at fixed cutoff](#minimality)**

Fix an integer p ≥ 1 and a relative angular momentum cutoff T. Use the same rotational scalar on all groups of each size. On every sufficiently large closed shell, any rotationally invariant interaction of order at most five having the projected Jain state as an eigenstate gives the same energy to all ⌊(N+2)/4⌋ singlets of A02. The coefficients may have either sign and vary independently with size. With a common cutoff, six bodies suffice to make the target a nondegenerate eigenstate for T ≥ 15p+3. Below that value no body order suffices.

**[A06 · Minimum equal-kernel list](#reduction)**

At every flux the pair exclusions and one multiplet each at 3p−3, 6p−2, 10p and 15p+3 give the same kernel. Matching all kernels from two through six particles at one N<sub>φ</sub> ≥ 5p+1 requires exactly ⌊(p−1)/2⌋+4 positive multiplet projectors. Section 14 gives separate hypotheses for uniqueness on closed shells alone.

**[A07 · Explicit local contact operators](#contact)**

For every integer p ≥ 1, contact derivatives reproduce the reduced operator on the full LLL. Retain the pair terms and use orders 3p−3, 6p−2, 10p, 15p+3. The full and reduced models can have different positive spectra.

**[A08 · Singlets squeezed from the Jain root](#squeezing)**

On every closed shell the singlets dominated by the Jain root form exactly the clustering kernel of A02. At p = 2 this proves the 2009 counting conjecture of Regnault, Bernevig and Haldane. Graph polynomials indexed by the maximum number of pairs give an independent proof and an explicit basis.

**[A09 · Rotational averaging at fixed total degree](#rotation)**

One test collects all coefficients at the chosen degree and can penalize many multiplets. At closure N = 2n, n ≥ 3, the rotational average at six-body degree 15p+3 has the kernel of A01. Use four bodies at degree 6p for n = 2. With h extra flux units, n ≥ 4+5h suffices. At p = 2, n = 3, h = 1 the dimensions are 36 and 28.

**[A10 · Six-body minimality for growing cutoffs](#growing)**

Fix even p ≥ 2 on a sphere with a common interaction on all groups of each size. For rotational scalars of orders two through five with limsup T<sub>N</sub>/N < 1/2 in relative angular momentum, eigenstate status of the projected closed shell forces degeneracy with the full lower-body clustering kernel at large size. Signed size-dependent terms are allowed.

</details>

## Microscopic

**A local interaction after full projection**

![Page 2](../pages/01-jain.en/02.png)

## Select

**How six-particle correlations lift the degeneracy**

![Page 3](../pages/01-jain.en/03.png)

## Geometry

**Appendix · A03 · The parameter curve and coefficient coordinates**

![Page 4](../pages/01-jain.en/04.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 5](../pages/01-jain.en/05.png)

![Page 6](../pages/01-jain.en/06.png)

![Page 7](../pages/01-jain.en/07.png)

![Page 8](../pages/01-jain.en/08.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 9](../pages/01-jain.en/09.png)

## Clustering

**Appendix · A02 · Upper bound on the full space and completeness of the candidate states**

![Page 10](../pages/01-jain.en/10.png)

![Page 11](../pages/01-jain.en/11.png)

## Functional

**Appendix · A03 · Construction of the six-body functional**

![Page 12](../pages/01-jain.en/12.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 13](../pages/01-jain.en/13.png)

![Page 14](../pages/01-jain.en/14.png)

## Parent

**Appendix · A01 · Uniqueness and maximal density**

![Page 15](../pages/01-jain.en/15.png)

![Page 16](../pages/01-jain.en/16.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 17](../pages/01-jain.en/17.png)

![Page 18](../pages/01-jain.en/18.png)

## Transfer

**Appendix · A04 · Two transfer matrices and amplitudes of selected configurations**

![Page 19](../pages/01-jain.en/19.png)

## Minimality

**Appendix · A05 · Minimum body order at fixed pseudopotential cutoff**

![Page 20](../pages/01-jain.en/20.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 21](../pages/01-jain.en/21.png)

![Page 22](../pages/01-jain.en/22.png)

![Page 23](../pages/01-jain.en/23.png)

![Page 24](../pages/01-jain.en/24.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 25](../pages/01-jain.en/25.png)

![Page 26](../pages/01-jain.en/26.png)

![Page 27](../pages/01-jain.en/27.png)

![Page 28](../pages/01-jain.en/28.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 29](../pages/01-jain.en/29.png)

## Reduction

**Appendix · A06 · Four forbidden multiplets and the zero-mode space**

![Page 30](../pages/01-jain.en/30.png)

![Page 31](../pages/01-jain.en/31.png)

![Page 32](../pages/01-jain.en/32.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

## Contact

**Appendix · A07 · Contact integrals and orthogonal projectors**

![Page 33](../pages/01-jain.en/33.png)

![Page 34](../pages/01-jain.en/34.png)

![Page 35](../pages/01-jain.en/35.png)

![Page 36](../pages/01-jain.en/36.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 37](../pages/01-jain.en/37.png)

![Page 38](../pages/01-jain.en/38.png)

![Page 39](../pages/01-jain.en/39.png)

![Page 40](../pages/01-jain.en/40.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

## Squeezing

**Appendix · A08 · Singlets squeezed from the Jain root**

![Page 41](../pages/01-jain.en/41.png)

![Page 42](../pages/01-jain.en/42.png)

![Page 43](../pages/01-jain.en/43.png)

![Page 44](../pages/01-jain.en/44.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 45](../pages/01-jain.en/45.png)

![Page 46](../pages/01-jain.en/46.png)

![Page 47](../pages/01-jain.en/47.png)

![Page 48](../pages/01-jain.en/48.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 49](../pages/01-jain.en/49.png)

## Rotation

**Appendix · A09 · Rotational averaging at fixed total degree**

![Page 50](../pages/01-jain.en/50.png)

![Page 51](../pages/01-jain.en/51.png)

![Page 52](../pages/01-jain.en/52.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 53](../pages/01-jain.en/53.png)

## Growing

**Appendix A10 · A cutoff that grows with the particle number**

![Page 54](../pages/01-jain.en/54.png)

![Page 55](../pages/01-jain.en/55.png)

![Page 56](../pages/01-jain.en/56.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)

![Page 57](../pages/01-jain.en/57.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex) · [Index](../RESULTS.md)
