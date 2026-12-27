# Exact six-body parent Hamiltonians for the two-level Jain sequence

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

Select a result to jump to its proof. The pages below reproduce the typeset paper. Use the PDF or source to search and copy text.

The spherical flux is N<sub>φ</sub> = 2Q and the effective flux is N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1). N<sub>φ,0</sub> denotes the original closed-shell flux for 2n particles. The relative angular momentum is m.

**[A01 · Unique densest zero mode](#parent)**

On the sphere with N = 2n ≥ 4 and integer p ≥ 1, the fully projected two-level Jain state is the unique zero mode at flux N<sub>φ</sub> = p(N−1)+n−2. No zero mode exists below N<sub>φ</sub>. Even p gives fermions and odd p gives bosons.

**[A02 · Full clustering kernel](#clustering)**

At the target flux, the two- through five-body constraints leave exactly floor((N+2)/4) singlets. The projected states at integer q ≥ 1, rescaled by Δ to the power p−q, span this kernel. All higher clustering bounds of the same sequence leave it unchanged.

**[A03 · Rank of the six-body constraint](#geometry)**

Let d = floor((N+2)/4). For N ≥ 6 the dual consists of polynomials of degree at most d satisfying 2f′(0)+nf(0) = 0. Six-body measurements span precisely the subspace with f(3+1/p) = 0 and hence have rank d−1.

**[A04 · Selected amplitudes](#transfer)**

For any p,q ≥ 1 and n ≥ 3, two 2 × 2 matrices give all root-normalized R,S word amplitudes of Eq. (7). The target has q = p. This covers only the specified paired exponents.

**[A05 · Six-body minimality at fixed cutoff](#minimality)**

Fix an integer p ≥ 1 and a relative angular momentum cutoff T. On every sufficiently large closed shell, any rotationally invariant interaction of order at most five having the projected Jain state as an eigenstate gives the same energy to all ⌊(N+2)/4⌋ singlets of A02. The coefficients may have either sign and vary independently with size. With a common cutoff, six bodies suffice to make the target a nondegenerate eigenstate for T ≥ 15p+3. Below that value no body order suffices.

**[A06 · Minimum equal-kernel list](#reduction)**

At every flux the pair exclusions and one multiplet each at 3p−3, 6p−2, 10p and 15p+3 give the same kernel. Matching all kernels from two through six particles at one N<sub>φ</sub> ≥ 5p+1 requires exactly ⌊(p−1)/2⌋+4 positive multiplet projectors. Section 14 gives separate hypotheses for uniqueness on closed shells alone.

**[A07 · Explicit local contact operators](#contact)**

For every integer p ≥ 1, contact derivatives reproduce the reduced operator on the full LLL. Retain the pair terms and use orders 3p−3, 6p−2, 10p, 15p+3. The full and reduced models can have different positive spectra.

**[A08 · Singlets squeezed from the Jain root](#squeezing)**

On every closed shell the singlets dominated by the Jain root form exactly the clustering kernel of A02. At p = 2 this proves the 2009 counting conjecture of Regnault, Bernevig and Haldane. Graph polynomials indexed by the maximum number of pairs give an independent proof and an explicit basis.

**[A09 · Rotational averaging at fixed total degree](#rotation)**

One test collects all coefficients at the chosen degree and can penalize many multiplets. At closure N = 2n, n ≥ 3, the rotational average at six-body degree 15p+3 has the kernel of A01. Use four bodies at degree 6p for n = 2. With h extra flux units, n ≥ 4+5h suffices. At p = 2, n = 3, h = 1 the dimensions are 36 and 28.

**Six-body condition**  Exclude every channel below the two- through five-body thresholds (p−1, 3p−1, 6p, 10p+1), respectively. At six-body m = 15p+3 exclude a single multiplet. The labeled coefficients in the condition below are defined in Eq. (16).

> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0

[2/5 · m = 33](#functional)　49 a₁₁ + 283 a₀₁ − 20 a₀₀ = 0

The single averaged operator in [A09](#rotation) can exclude many multiplets. [Coefficient equations and dimension checks](../VERIFICATION.md#rotation)

[Geometry](#geometry) · [Clustering](#clustering) · [Functional](#functional) · [Parent](#parent) · [Transfer](#transfer) · [Minimality](#minimality) · [Reduction](#reduction) · [Contact](#contact) · [Squeezing](#squeezing) · [Rotation](#rotation)

## Geometry

**A03 · The parameter curve and coefficient coordinates**

![Page 2](../pages/01-jain.en/02.png)

![Page 3](../pages/01-jain.en/03.png)

![Page 4](../pages/01-jain.en/04.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 5](../pages/01-jain.en/05.png)

![Page 6](../pages/01-jain.en/06.png)

![Page 7](../pages/01-jain.en/07.png)

## Clustering

**A02 · Upper bound on the full space and completeness of the candidate states**

![Page 8](../pages/01-jain.en/08.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 9](../pages/01-jain.en/09.png)

## Functional

**A03 · Construction of the six-body functional**

![Page 10](../pages/01-jain.en/10.png)

![Page 11](../pages/01-jain.en/11.png)

## Parent

**A01 · Uniqueness and maximal density**

![Page 12](../pages/01-jain.en/12.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 13](../pages/01-jain.en/13.png)

![Page 14](../pages/01-jain.en/14.png)

![Page 15](../pages/01-jain.en/15.png)

![Page 16](../pages/01-jain.en/16.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

## Transfer

**A04 · Two transfer matrices and amplitudes of selected configurations**

![Page 17](../pages/01-jain.en/17.png)

## Minimality

**A05 · Minimum body order at fixed pseudopotential cutoff**

![Page 18](../pages/01-jain.en/18.png)

![Page 19](../pages/01-jain.en/19.png)

![Page 20](../pages/01-jain.en/20.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 21](../pages/01-jain.en/21.png)

![Page 22](../pages/01-jain.en/22.png)

![Page 23](../pages/01-jain.en/23.png)

![Page 24](../pages/01-jain.en/24.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 25](../pages/01-jain.en/25.png)

![Page 26](../pages/01-jain.en/26.png)

![Page 27](../pages/01-jain.en/27.png)

## Reduction

**A06 · Four forbidden multiplets and the zero-mode space**

![Page 28](../pages/01-jain.en/28.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 29](../pages/01-jain.en/29.png)

![Page 30](../pages/01-jain.en/30.png)

## Contact

**A07 · Contact integrals and orthogonal projectors**

![Page 31](../pages/01-jain.en/31.png)

![Page 32](../pages/01-jain.en/32.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 33](../pages/01-jain.en/33.png)

![Page 34](../pages/01-jain.en/34.png)

![Page 35](../pages/01-jain.en/35.png)

![Page 36](../pages/01-jain.en/36.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 37](../pages/01-jain.en/37.png)

![Page 38](../pages/01-jain.en/38.png)

## Squeezing

**A08 · Singlets squeezed from the Jain root**

![Page 39](../pages/01-jain.en/39.png)

![Page 40](../pages/01-jain.en/40.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 41](../pages/01-jain.en/41.png)

![Page 42](../pages/01-jain.en/42.png)

![Page 43](../pages/01-jain.en/43.png)

![Page 44](../pages/01-jain.en/44.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 45](../pages/01-jain.en/45.png)

![Page 46](../pages/01-jain.en/46.png)

![Page 47](../pages/01-jain.en/47.png)

## Rotation

**Appendix A09 · Rotational averaging at fixed total degree**

![Page 48](../pages/01-jain.en/48.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

![Page 49](../pages/01-jain.en/49.png)

![Page 50](../pages/01-jain.en/50.png)

![Page 51](../pages/01-jain.en/51.png)

![Page 52](../pages/01-jain.en/52.png)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)

[Overview](../README.md) · [中文](01-jain.md) · [PDF](../pdf/01-jain.en.pdf) · [LaTeX](01-jain/en.tex)
