# The locality cost of exact Landau-level projection

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

At 3/7 frustration-free selection of the entire top-level single-hole branch costs order linear in N. Static elimination preserves the ordinary image. The first persistent irreducible width is at order five for 2/5 and six for 3/7.

[Technical supplement · 技术附录](../supplement/README.md) · [Review scope · 审查范围](../supplement/REVIEW.md)

Proofs　[F04](#particlesupport) · [F06](#orderjump) · [D01](#elimination) · [D02](#kernel) · [D03](#sphere) · [D04](#plane) · [D05](#threshold) · [D06](#widths) · [D07](#envelopes) · [M01](#commonslices) · [M02](#threeranks) · [M03](#threeclusters) · [M04](#globalproof)

<details><summary>Statements, scope and proof links</summary>

**[F04 · Body order required to select the lowest branch](#particlesupport)**

With s,h ≥ 1 as in F03, the lowest branch and the full two-level image have the same k-particle support for k ≤ ⌊s/(p+1)⌋. For s ≥ S(h) the entire local kernel shares this support. A sum of positive terms selecting either CF space as its kernel needs body order at least 1+⌊s/(p+1)⌋, even with size-dependent coefficients and arbitrary orbital range.

**[F06 · Projection changes the minimum order for particle support](#orderjump)**

Take even N ≥ 2(p+1)k+4 on a sphere, p ≥ 1 and k ≥ 3. Keep k particles and all orbitals of the closed shell. The minimum order of positive terms selecting the particle support is two before full projection and k after projection.

**[D01 · Static effective operator](#elimination)**

Use pair contacts through relative degree p−1 in two degenerate physical Landau levels. Minimization at fixed LLL amplitude gives S = A − B D⁺ B†. At p = 2 we use TK normalization.

**[D02 · Exact kernel after elimination](#kernel)**

For N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0, ker S equals the full projected two-level CF space, of dimension C(2N<sub>φ</sub><sup>∗</sup>+4,N) if N ≥ N<sub>φ</sub><sup>∗</sup>+4. For n ≥ 2 there is a unique closed shell, both hole branches with (n+2)+n states and no single-quasiparticle zero mode.

**[D03 · Nonadditivity at infinite separation](#sphere)**

At fixed particle number five, normalizing the planar pair pseudopotential V<sub>p−1</sub> to one, the mixed energy difference at opposite poles tends to δₚ > 0. At p = 2 it is 54130344250743 / 935358180945625. This is not a bulk gap.

**[D04 · Long-range four- and five-body widths](#plane)**

The connected planar five-body spectral width has limit inferior at least δₚ > 0. For p ≥ 3 the four-body widths also have strictly positive limit inferior. At p = 2 the five-body width exceeds 0.05787 for every M ≥ 200.

**[D05 · First persistent spectral width](#threshold)**

The connected three-body term vanishes at M ≥ 3p+8. Four-body terms decay exponentially at p = 1, 2. The first persistent width after static elimination occurs at order five for p = 1, 2 and at order four for p ≥ 3.

**[D06 · Even and odd four-body limits](#widths)**

For the contacts (D.2) at every p ≥ 3, finite pair matrices determine both limits. At fermionic 2/9 the four-body spectral width tends to 19684/39429 for even M and 5453/217646 for odd M.

**[D07 · Finite thresholds for width bounds](#envelopes)**

The bounds in (D.47) give computable sufficient thresholds for the widths to exceed half the respective cluster differences. They apply to five bodies for p ≥ 1 and four for p ≥ 3. At 2/9 these are M = 130 for four bodies and M = 253 for five. The thresholds need not be optimal.

**[M01 · Frustration-free selection of a 3/7 hole](#selectioncost)** · [Proof](#commonslices)

On the L01 sphere with m ≥ 2k+3, positive terms of order at most k annihilating the whole top branch also kill all 4m−2 modes. Exact frustration-free selection of the top branch costs order linear in N.

**[M02 · Static elimination from three electronic Landau levels](#static)** · [Proof](#threeranks)

For the stated two-body projector model on the sphere the static Schur kernel at nonnegative effective flux is the projected ordinary three-level CF image. At N = 3n, n ≥ 3 the dimensions at fluxes 7n−6, 7n−5 and 7n−4 are 0, 1 and C(3n+3,3).

**[M03 · Spectral width at large separation](#persistent)** · [Proof](#threeclusters)

In the plane and at large relative degree, the irreducible five-body width for M02 vanishes. Every fixed order from six on has positive lower limiting width. The two-level onset at 2/5 occurs at five.

**[M04 · Global cost of approximating the static operator](#approximation)** · [Proof](#globalproof)

On the 3/7 closed shells exact representation of M02 costs Θ(N) bodies. For fixed k ≥ 2 the best operator-norm error through order k on the full electronic LLL is Θ(N) in units of the pair projector.

</details>

## Selection

**Selecting quasiholes after projection**

## Distance

**Persistent interactions after static elimination**

![Page 2](../pages/03-schur.en/02.png)

![Page 3](../pages/03-schur.en/03.png)

## SelectionThree

**Three spaces for one hole at three levels**

## SelectionCost

**M01 · Body order for termwise selection**

## Static

**M02 · Pair projectors in three electronic levels**

![Page 4](../pages/03-schur.en/04.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

## Persistent

**M03 · Cluster test for the six-body term**

## Approximation

**M04 · Operator norm on the full electronic LLL**

## ThreeRanks

**Appendix · Ranks of three-level projection**

![Page 5](../pages/03-schur.en/05.png)

![Page 6](../pages/03-schur.en/06.png)

## CommonSlices

**Appendix · Common three-level support in M01**

![Page 7](../pages/03-schur.en/07.png)

![Page 8](../pages/03-schur.en/08.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

![Page 9](../pages/03-schur.en/09.png)

![Page 10](../pages/03-schur.en/10.png)

## ThreeClusters

**Appendix · Cluster limits for M03**

![Page 11](../pages/03-schur.en/11.png)

![Page 12](../pages/03-schur.en/12.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

![Page 13](../pages/03-schur.en/13.png)

## GlobalProof

**Appendix · Two norm tests for M04**

![Page 14](../pages/03-schur.en/14.png)

![Page 15](../pages/03-schur.en/15.png)

![Page 16](../pages/03-schur.en/16.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

![Page 17](../pages/03-schur.en/17.png)

## Elimination

**Appendix · D01 · Contact model on two degenerate Landau levels**

![Page 18](../pages/03-schur.en/18.png)

![Page 19](../pages/03-schur.en/19.png)

## Kernel

**Appendix · D02 · Full kernel after elimination**

![Page 20](../pages/03-schur.en/20.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

![Page 21](../pages/03-schur.en/21.png)

## Sphere

**Appendix · D03 · Mixed energy of two separated clusters**

![Page 22](../pages/03-schur.en/22.png)

![Page 23](../pages/03-schur.en/23.png)

![Page 24](../pages/03-schur.en/24.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

## Plane

**Appendix · D04 · Long-range connected interactions**

![Page 25](../pages/03-schur.en/25.png)

![Page 26](../pages/03-schur.en/26.png)

![Page 27](../pages/03-schur.en/27.png)

## Threshold

**Appendix · D05 · First body order with persistent spectral width**

![Page 28](../pages/03-schur.en/28.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

![Page 29](../pages/03-schur.en/29.png)

![Page 30](../pages/03-schur.en/30.png)

## Widths

**Appendix · D06 · The two limiting four-body widths**

![Page 31](../pages/03-schur.en/31.png)

![Page 32](../pages/03-schur.en/32.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

## Envelopes

**Appendix · D07 · Finite thresholds for the width bounds**

![Page 33](../pages/03-schur.en/33.png)

![Page 34](../pages/03-schur.en/34.png)

## TKElimination

**Appendix · D01 · 2/5 · Static elimination and the variational formula**

![Page 35](../pages/03-schur.en/35.png)

## TKKernel

**Appendix · D02 · 2/5 · The zero-mode space and its projected image**

![Page 36](../pages/03-schur.en/36.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

## TKSphere

**Appendix · D03 · 2/5 · Nonadditivity of the energy at opposite poles of the sphere**

![Page 37](../pages/03-schur.en/37.png)

![Page 38](../pages/03-schur.en/38.png)

![Page 39](../pages/03-schur.en/39.png)

![Page 40](../pages/03-schur.en/40.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

## TKPlane

**Appendix · D04 · 2/5 · A rigorous lower bound on the irreducible five-body term in the plane**

![Page 41](../pages/03-schur.en/41.png)

![Page 42](../pages/03-schur.en/42.png)

![Page 43](../pages/03-schur.en/43.png)

![Page 44](../pages/03-schur.en/44.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

![Page 45](../pages/03-schur.en/45.png)

## PairLayers

**Appendix · First-order rows at finite flux**

![Page 46](../pages/03-schur.en/46.png)

![Page 47](../pages/03-schur.en/47.png)

![Page 48](../pages/03-schur.en/48.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

![Page 49](../pages/03-schur.en/49.png)

![Page 50](../pages/03-schur.en/50.png)

![Page 51](../pages/03-schur.en/51.png)

![Page 52](../pages/03-schur.en/52.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

![Page 53](../pages/03-schur.en/53.png)

## ParticleSupport

**Appendix · F04 · Particle support of the lowest CF branch and a bound on body order**

![Page 54](../pages/03-schur.en/54.png)

![Page 55](../pages/03-schur.en/55.png)

![Page 56](../pages/03-schur.en/56.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

![Page 57](../pages/03-schur.en/57.png)

![Page 58](../pages/03-schur.en/58.png)

![Page 59](../pages/03-schur.en/59.png)

## OrderJump

**Appendix F06 · Minimum body order after a particle cut**

![Page 60](../pages/03-schur.en/60.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)

![Page 61](../pages/03-schur.en/61.png)

![Page 62](../pages/03-schur.en/62.png)

[Overview](../README.md) · [中文](03-schur.md) · [PDF](../pdf/03-schur.en.pdf) · [LaTeX](03-schur/en.tex) · [Index](../RESULTS.md)
