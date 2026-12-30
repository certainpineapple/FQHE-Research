# Local Parent Hamiltonians and Composite-Fermion Excitations of Jain–Kamilla and Hard-Core Projected States

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

For the positive-field fermionic sequence at ν=2/(2p+1), changing a single six-body direction above common two- through five-body terms selects JK, full projection or one-factor HC. Pairwise overlap amplitudes decay exponentially with size. Keeping a fixed positive overlap with the fully projected state in a JK expansion requires promoting a number of composite fermions proportional to the particle number.

[Technical supplement · 技术附录](../supplement/README.md) · [Review scope · 审查范围](../supplement/REVIEW.md)

[Jain–Kamilla and hard-core projection · 投影方法与母模型](../JK.md)

Proofs　[JK01](#projectionproof) · [JK02](#parentproof) · [JK03](#supportproof) · [JK04](#reductionproof) · [JK05](#energyproof) · [JK06](#pairproof) · [JK07](#costproof) · [JK08](#densityproof)

<details><summary>Statements, scope and proof links</summary>

**[JK01 · From JK to one-factor hard-core projection](#microscopic)** · [Proof](#projectionproof)

For two filled levels on the sphere, take N=2n≥6 and positive even p, with limiting filling 2/(2p+1). Let Φ₂ denote the filled determinant and Δ the Vandermonde factor. For positive integer q, project Φ₂Δ<sup>q</sup> to the lowest Landau level at flux q(N−1)+n−2, then multiply by Δ<sup>p−q</sup>. Division is exact for q&gt;p. With t=3+1/q, the fixed-N limit q→∞ gives JK, q=p gives full projection, and q=1 gives one-factor hard-core projection (HC). HC retains nonzero pair weight at M=p−1.

**[JK02 · Selecting each point by varying one six-body multiplet](#parent)** · [Proof](#parentproof)

At N<sub>φ</sub>=p(N−1)+n−2 under JK01, the two- through five-body constraints leave ⌊(n+1)/2⌋ singlets. Varying one penalized multiplicity direction, with its entire magnetic multiplet at six-particle M=15p+3, gives a unique densest zero mode at every 3≤t≤4. The spherical inner product and highest-weight projection fix the direction.

**[JK03 · Common support and minimal body order](#support)** · [Proof](#supportproof)

Fix positive even p. JK and full projection have identical support in each fixed two- through five-body short-range window on sufficiently large two-level shells. With fixed body order, a uniform finite cutoff and a common rotational scalar per group size, nondegenerate selection of either state on an unbounded shell sequence requires and admits order six and cutoff 15p+3, even with signed terms. At 2/5 the penalty directions within the low-body allowed space approach an angle of 2.096544° in the plane. The lower bound on interaction order here concerns JK and full projection only.

**[JK04 · Minimum number of directions preserving every zero mode](#reduction)** · [Proof](#reductionproof)

At fixed t in JK02, use the same rotationally invariant list across particle numbers at each flux. To reproduce the kernel at all fluxes and particle numbers after removing the constant term, the smallest uniform bound on the sum of multiplicity-block ranks is p/2+3. At 2/5 one specified direction at each of (3,3), (4,10), (5,20) and (6,33) suffices. This fixes the kernel without specifying the positive spectrum.

**[JK05 · Local energy cost and exponential orthogonality](#orthogonality)** · [Proof](#energyproof)

Fix positive even p and positive lower-body couplings. Use either the specified fixed Taylor strengths or a full multiplet projector with fixed positive coupling per unordered sextet. For all large shells and s,t∈[3,4], the energy per electron of state t in model s is bounded above and below by positive multiples of (s−t)². The probability of measuring the six-body term at most aN(s−t)² is at most exp[−bN(s−t)²]. The normalized overlap amplitude is at most exp[−cN(s−t)²]. The positive constants a,b,c are independent of N,s,t. No uniform gap is assumed.

**[JK06 · An exact exponential of double CF excitations](#pairs)** · [Proof](#pairproof)

For the closed shells of JK01 with n≥p/2+2 a pure double excitation T₂ gives Y(t) ∝ 𝒥 exp[(t−3)T₂] Φ₂, with 𝒥 the JK map. For open shells fix N, p=2r and effective flux d with N≥6, N≤2d+4 and r≤d≤r(N−2)−3. A single T₂ realizes full projection for all inputs in the two lowest levels. Set γ<sub>q</sub>=(d+2)q/[q(N−1)+d+2]. Rescale each component of Λ₁ occupation j by (γ<sub>p</sub>/γ<sub>r</sub>)<sup>j</sup>, then apply exp(T₂/p) followed by the JK map.

**[JK07 · CF promotions required across projections](#cost)** · [Proof](#costproof)

On two-level closed shells with N≥6 and fixed positive even p, exact JK expansions of the fully projected or HC state require a minimum of 2⌊(N−2)/4⌋ simultaneous promotions. The least total level-jump cutoff is Θ(N²). Between JK and full projection, keep one filled-shell vacuum fixed and approximate it by arbitrary linear combinations of configurations projected with the other prescription. A fixed overlap amplitude threshold 0&lt;ε≤1 requires Θ(N) simultaneous promotions in either direction.

**[JK08 · JK excitons required for an electronic density wave](#density)** · [Proof](#densityproof)

On 2/5 JK spherical closed shells with N≥10, a nonzero Girvin–MacDonald–Platzman density wave needs exactly two JK excitons at L=2 and three at 3≤L≤N<sub>φ</sub>. For N≥6, superpositions within the bands of one and two extra defects can give the same electronic single-exciton quadrupole ray. In each magnetic component of the single-exciton quadrupole space the compressed three-body M=3 contact has rank one, and the full four-body M=10 contact is strictly positive on its one-dimensional kernel.

</details>

## Microscopic

**JK01 · Projection order and pair contact**

![Page 2](../pages/jk-two.en/02.png)

## Parent

**JK02 · Selection by one six-electron multiplet**

![Page 3](../pages/jk-two.en/03.png)

![Page 4](../pages/jk-two.en/04.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

## Support

**JK03 · Local support, the angle and minimum body order**

![Page 5](../pages/jk-two.en/05.png)

## Reduction

**JK04 · A shorter list with the same kernel at every flux**

## Orthogonality

**JK05 · Local probabilities and exponential orthogonality**

![Page 6](../pages/jk-two.en/06.png)

## Pairs

**JK06 · Generating the curve by double excitations**

![Page 7](../pages/jk-two.en/07.png)

![Page 8](../pages/jk-two.en/08.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

## Cost

**JK07 · Promotion count and total level increment**

![Page 9](../pages/jk-two.en/09.png)

## Density

**JK08 · Electronic density waves and quadrupole excitons**

![Page 10](../pages/jk-two.en/10.png)

![Page 11](../pages/jk-two.en/11.png)

## ProjectionProof

**Appendix A · Spherical projection and pair recurrence**

![Page 12](../pages/jk-two.en/12.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

![Page 13](../pages/jk-two.en/13.png)

![Page 14](../pages/jk-two.en/14.png)

## ParentProof

**Appendix B · Highest-weight duals and uniqueness**

![Page 15](../pages/jk-two.en/15.png)

![Page 16](../pages/jk-two.en/16.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

![Page 17](../pages/jk-two.en/17.png)

![Page 18](../pages/jk-two.en/18.png)

## SupportProof

**Appendix C · Local support and signed interactions**

![Page 19](../pages/jk-two.en/19.png)

![Page 20](../pages/jk-two.en/20.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

![Page 21](../pages/jk-two.en/21.png)

![Page 22](../pages/jk-two.en/22.png)

![Page 23](../pages/jk-two.en/23.png)

![Page 24](../pages/jk-two.en/24.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

![Page 25](../pages/jk-two.en/25.png)

![Page 26](../pages/jk-two.en/26.png)

![Page 27](../pages/jk-two.en/27.png)

![Page 28](../pages/jk-two.en/28.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

![Page 29](../pages/jk-two.en/29.png)

![Page 30](../pages/jk-two.en/30.png)

![Page 31](../pages/jk-two.en/31.png)

## ReductionProof

**Appendix D · Minimum rank for equality of kernels**

## EnergyProof

**Appendix E · Contact strength, imaginary time and spectral probabilities**

![Page 32](../pages/jk-two.en/32.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

![Page 33](../pages/jk-two.en/33.png)

![Page 34](../pages/jk-two.en/34.png)

![Page 35](../pages/jk-two.en/35.png)

![Page 36](../pages/jk-two.en/36.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

![Page 37](../pages/jk-two.en/37.png)

![Page 38](../pages/jk-two.en/38.png)

## PairProof

**Appendix F · Construction of the double excitation**

![Page 39](../pages/jk-two.en/39.png)

![Page 40](../pages/jk-two.en/40.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

![Page 41](../pages/jk-two.en/41.png)

## CostProof

**Appendix G · Exact expansion and fixed-overlap truncation**

![Page 42](../pages/jk-two.en/42.png)

![Page 43](../pages/jk-two.en/43.png)

![Page 44](../pages/jk-two.en/44.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

## DensityProof

**Appendix H · Quadrupole contacts and minimum exciton number**

![Page 45](../pages/jk-two.en/45.png)

![Page 46](../pages/jk-two.en/46.png)

![Page 47](../pages/jk-two.en/47.png)

![Page 48](../pages/jk-two.en/48.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)

![Page 49](../pages/jk-two.en/49.png)

![Page 50](../pages/jk-two.en/50.png)

## Literature

**References**

![Page 51](../pages/jk-two.en/51.png)

[Overview](../README.md) · [中文](jk-two.md) · [PDF](../pdf/jk-two.en.pdf) · [LaTeX](jk-two/en.tex) · [Index](../RESULTS.md)
