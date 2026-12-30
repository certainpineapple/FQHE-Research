# Charged sectors and composite fermions in Jain parent models

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

Each added flux quantum at two filled levels produces two holes. JK, full projection and one-factor HC have the same asymptotic counting ratios, yet maximum overlaps of their full quasihole spaces decay exponentially for fixed added flux. The fully projected analysis also treats a single hole, a single quasiparticle, promotion costs and charged sectors at 3/7.

[Technical supplement · 技术附录](../supplement/README.md) · [Review scope · 审查范围](../supplement/REVIEW.md)

[Jain–Kamilla and hard-core projection · 投影方法与母模型](../JK.md)

Proofs　[B01](#injection) · [B02](#inversion) · [B03](#singlehole) · [B04](#singleparticle) · [B05](#excitons) · [B06](#smallshells) · [B07](#twoholes) · [F03](#manyholes) · [B08](#filtration) · [B09](#eightcf) · [G02](#freetorushole) · [G03](#toruspromotion) · [C01](#support) · [C02](#locality) · [B10](#promotionproof) · [L01](#characters) · [L02](#holecharacters) · [L03](#particleproof) · [L04](#moments) · [JK09](#fluxholesproof) · [JK10](#kernelanglesproof)

<details><summary>Statements, scope and proof links</summary>

**[B01 · Injectivity on two levels](#injection)**

At fixed p ≥ 1, effective flux N<sub>φ</sub><sup>∗</sup> ≥ 0 and N ≥ N<sub>φ</sub><sup>∗</sup>+4, multiplication by Δᵖ followed by exact projection is injective on the full two-level CF space for either parity of N.

**[B02 · Inverting the lowest CF branches](#inversion)**

From N = 2n at closure the lowest branches have dimensions C(n+d+1,2d) for d added flux units with 1 ≤ d ≤ n+1 and C(n+3−d,2d) for d removed with n ≥ 3d, d ≥ 1. CF amplitudes can be recovered for every p.

**[B03 · Complete single-hole kernel](#singlehole)**

For N = 2n+1, N<sub>φ</sub> = (2p+1)n−1 and n ≥ 4 the local kernel has 3n states. The upper-level hole, lower-level hole and hole dressed by a collective exciton contribute one angular momentum multiplet each, with n+2, n and n−2 states.

**[B04 · No single-quasiparticle zero mode](#singleparticle)**

For N = 2n+1, N<sub>φ</sub> = (2p+1)n−2 and n ≥ 2 the local parent has trivial kernel. The lowest CF occupation (n−1,n+1,1) retains all n+3 states at L = (n+2)/2. This gives no energy ordering.

**[B05 · Two extra exciton branches](#excitons)**

At N = 2n ≥ 8, N<sub>φ</sub> = p(2n−1)+n−1, coherent promotion from the second to the third CF level gives two extra zero-mode multiplets, L = n−2 and n−3, of total dimension 4n−8 modulo the full two-level image.

**[B06 · Exact counts at small sizes](#smallshells)**

For every p the N = 7 single hole has ten zero modes. Of the 60 states at N = 8 with two holes, the two-level occupations give 15+24+6 = 45, starting with 15 in the lowest branch. The remaining 15 form 2V₂ ⊕ V₁ ⊕ 2V₀.

**[B07 · Complete two-hole count](#twoholes)**

With one added flux at N = 2n, the kernel has 11, 28, 60, 100, 144, 189 states for n = 2,…,7. For n ≥ 8 the lowest branch, two-level image and local kernel have dimensions C(n+2,2), C(2n+2,2), (9n²−11n+8)/2. See (B.30), (B.33) for spin multiplicities.

**[F03 · Exact counting at any fixed number of holes](#manyholes)**

On the sphere set N = 2s+h+4, N<sub>φ</sub><sup>∗</sup> = s+h for h holes. For s ≥ S(h) the lowest branch, two-level image and local kernel have dimensions C(s+h+3,h), C(N+h,h) and ∑<sub>r=0</sub><sup>h</sup> C(s+r−1,r) C(N+h−2r,h−r). The first factor is 1 at r = 0. Their ratio tends to 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup> at fixed h. The proof gives spin multiplicities and a sufficient S(h).

**[B08 · Minimum number of promoted composite fermions](#filtration)**

Fix p ≥ 1 and h ≥ 1 holes on a sphere. Span projected configurations with at most r particles promoted beyond the first two levels, then intersect with the kernel. Exactly h promotions are needed for full coverage at large size. The fraction added at step r tends to C(h,r)(1/3)<sup>r</sup>(2/3)<sup>h−r</sup>.

**[B09 · The final singlet for eight electrons and two holes](#eightcf)**

For N = 8, p = 2 and N<sub>φ</sub> = 17 on a sphere the two-level image has dimension 45. One promotion through Λ₂ gives 54 and unrestricted single promotions give 59, reached by Λ₃. The last L = 0 direction requires two promotions and Λ₂ suffices.

**[G02 · Third branch of a free torus quasihole](#freetorushole)**

For even p ≥ 2, N = 2n+1 ≥ 9 and N<sub>φ</sub> = pN+n+1 at any shape and common electronic twist, the projected two-level image has dimension 2N<sub>φ</sub> and the unpinned local kernel has dimension 3N<sub>φ</sub>. Include all compatible internal twists and overall magnetic translations. The p filled-level determinants in the multiplier share a twist. Upper-level deletions span Nφ dimensions. Lower-level deletions add Nφ in the quotient.

**[G03 · Higher levels for a torus quasihole](#toruspromotion)**

Under G02 a single promotion through level ⌊pN N<sub>φ</sub>/(n+1)⌋ suffices. Outside a discrete exceptional set of shapes, a single promotion restricted to Λ₂ adds no zero modes beyond the two-level image.

**[C01 · Many-hole bound for positive terms](#support)**

Use flux-independent linear conditions on highest weights. If each positive term kills all sufficiently large closed shells, two holes have at least (9n²−11n+8)/2 zero modes for n ≥ 4. At fixed hole number Nₕ the dimension ratio to the two-level image has limit inferior at least (3/2)<sup>Nₕ</sup>. See (B.44), (B.57).

**[C02 · Degeneracy with signed terms](#locality)**

Assume rotation invariance and fixed body and relative angular momentum cutoffs. Up to scalars, each local matrix entry in fixed highest-weight bases follows one algebraic branch in flux with no separate N dependence. If all large closed shells are eigenstates, at large n at least 3n one-hole and (9n²−11n+8)/2 two-hole states share the respective energies, which need not be minimal.

**[B10 · Highest level needed by a single exciton](#levelcost)** · [Proof](#promotionproof)

For two holes at 2/5 with N = 2n, Nφ = 5n−3 and n ≥ 12, at most one promotion gives 4n²−n−6 zero modes. The smallest level ceiling for this span is n−4 counting from zero. The last (n−4)(n−5)/2 directions require two promotions.

**[L01 · Fourth single-hole branch at 3/7](#fourth)** · [Proof](#characters)

At N = 3m−1, Nφ = 7m−7 and m ≥ 4, the ten-body kernel has dimension 4m−2 versus 3m for ordinary holes. A coherent combination at occupations (m−2,m,m,1) adds a fourth spin-(m−3)/2 branch.

**[L02 · Fixed-hole counts at 3/7](#many)** · [Proof](#holecharacters)

For fixed h, N = 3m−h and Nφ = 7m−2h−5, the lowest branch, ordinary image and ten-body kernel approach the dimension ratio 1 ∶ 3ʰ ∶ 4ʰ. Full spin characters are given for h = 2, 3 and sufficiently large m.

**[L03 · One quasiparticle at 3/7](#particle)** · [Proof](#particleproof)

At N = 3m+1, Nφ = 7m−3 and m ≥ 3, the combined nine- and ten-body kernel is empty. Projection preserves the lowest CF spin (m+3)/2. The ten-body term by itself suffices for m ≥ 4.

**[L04 · Spectral weight of the quasiparticle trial state](#spectral)** · [Proof](#moments)

With both terms of L03 in the labelled coefficient norm scaled by Nφ to the power −104, for each fixed r a positive weight stays outside any r sufficiently narrow energy windows at large size. Width and bound can depend on r. No practical overlap bound is inferred.

**[JK09 · Quasihole counting for three projection prescriptions](#fluxholes)** · [Proof](#fluxholesproof)

For two filled levels on the sphere take N=2n≥4 and fixed positive even p, with limiting filling 2/(2p+1). Adding a fixed number δ<sub>φ</sub>≥1 of flux quanta gives h=2δ<sub>φ</sub> holes. For each of JK, full projection and one-factor HC, the dimensions of the lowest CF branch, the projected two-level hole space and the full kernel approach the ratio 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>. Angular momentum counts hold for every closed shell with one added flux quantum. For larger increments, n≥13δ<sub>φ</sub>−1 suffices for the counting formula.

**[JK10 · Maximum overlap of complete quasihole spaces](#kernelangles)** · [Proof](#kernelanglesproof)

For two filled levels on the sphere take N=2n and fix positive even p and 0&lt;ε&lt;1/10. The number of added flux quanta δ<sub>φ</sub> may vanish or grow with N, subject to 0≤δ<sub>φ</sub>/N≤1/10−ε. On sufficiently large shells and for t,u∈[3,4], the maximum overlap amplitude between the two full kernels is at most exp[−cN(t−u)²], with c&gt;0 independent of N, added flux and t,u. With one added flux quantum and N≥14 the kernels for distinct real t,u≥3 intersect trivially.

</details>

## Vacancies

**Counting mobile quasiholes**

![Page 2](../pages/02-charged.en/02.png)

## FluxHoles

**JK09 · Extra quasihole zero modes under three projections**

![Page 3](../pages/02-charged.en/03.png)

![Page 4](../pages/02-charged.en/04.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 5](../pages/02-charged.en/05.png)

## KernelAngles

**JK10 · Maximum overlap of two full quasihole spaces**

![Page 6](../pages/02-charged.en/06.png)

## Promotion

**Promotions and the number of zero modes**

## LevelCost

**B10 · Promotion count and the highest level**

![Page 7](../pages/02-charged.en/07.png)

## GeometryChange

**One hole on a sphere and on a torus**

![Page 8](../pages/02-charged.en/08.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

## Fourth

**L01 · One vacancy at three levels**

## Many

**L02 · Exact counts and leading terms for several holes**

## Particle

**L03 · Nonzero projected trial and empty kernel**

![Page 9](../pages/02-charged.en/09.png)

## Spectral

**L04 · Spectral weight of a trial quasiparticle**

## Injection

**Appendix · B01 · Projection and flux counting**

![Page 10](../pages/02-charged.en/10.png)

![Page 11](../pages/02-charged.en/11.png)

## Inversion

**Appendix · B02 · Recovering the lowest CF branches**

![Page 12](../pages/02-charged.en/12.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 13](../pages/02-charged.en/13.png)

## Support

**Appendix · C01 · Local zero modes beyond the two levels**

![Page 14](../pages/02-charged.en/14.png)

## Excitons

**Appendix · B05 · CF excitons representing the extra classes**

![Page 15](../pages/02-charged.en/15.png)

## SingleHole

**Appendix · B03 · Exactly three single-hole multiplets**

![Page 16](../pages/02-charged.en/16.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 17](../pages/02-charged.en/17.png)

![Page 18](../pages/02-charged.en/18.png)

## SingleParticle

**Appendix · B04 · Projection of the single quasiparticle and exclusion of zero modes**

![Page 19](../pages/02-charged.en/19.png)

## SmallShells

**Appendix · B06 · Exact counts at small sizes**

![Page 20](../pages/02-charged.en/20.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 21](../pages/02-charged.en/21.png)

## TwoHoles

**Appendix · B07 · Complete count at one extra flux**

![Page 22](../pages/02-charged.en/22.png)

![Page 23](../pages/02-charged.en/23.png)

![Page 24](../pages/02-charged.en/24.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 25](../pages/02-charged.en/25.png)

![Page 26](../pages/02-charged.en/26.png)

![Page 27](../pages/02-charged.en/27.png)

![Page 28](../pages/02-charged.en/28.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 29](../pages/02-charged.en/29.png)

![Page 30](../pages/02-charged.en/30.png)

## Locality

**Appendix · C02 · Degeneracy across fluxes**

![Page 31](../pages/02-charged.en/31.png)

![Page 32](../pages/02-charged.en/32.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

## CaseTwoInversion

**Appendix · B02 · 2/5 · The lowest CF branches upon adding or removing flux**

![Page 33](../pages/02-charged.en/33.png)

![Page 34](../pages/02-charged.en/34.png)

![Page 35](../pages/02-charged.en/35.png)

![Page 36](../pages/02-charged.en/36.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 37](../pages/02-charged.en/37.png)

## CaseTwoInjection

**Appendix · B01 · 2/5 · Injectivity on all two-level states**

![Page 38](../pages/02-charged.en/38.png)

## CaseTwoSupport

**Appendix · C01 · 2/5 · Local support of closed shells and a lower bound on extra zero modes**

![Page 39](../pages/02-charged.en/39.png)

![Page 40](../pages/02-charged.en/40.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 41](../pages/02-charged.en/41.png)

![Page 42](../pages/02-charged.en/42.png)

## CaseTwoSingleHole

**Appendix · B03 · 2/5 · Exact classification of a single quasihole**

![Page 43](../pages/02-charged.en/43.png)

![Page 44](../pages/02-charged.en/44.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 45](../pages/02-charged.en/45.png)

![Page 46](../pages/02-charged.en/46.png)

![Page 47](../pages/02-charged.en/47.png)

![Page 48](../pages/02-charged.en/48.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

## CaseTwoSingleParticle

**Appendix · B04 · 2/5 · Projection of a single quasiparticle and exclusion of zero modes**

![Page 49](../pages/02-charged.en/49.png)

![Page 50](../pages/02-charged.en/50.png)

## CaseTwoExcitons

**Appendix · B05 · 2/5 · Exciton construction of the two extra multiplets**

![Page 51](../pages/02-charged.en/51.png)

![Page 52](../pages/02-charged.en/52.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 53](../pages/02-charged.en/53.png)

## CaseTwoLocality

**Appendix · C02 · 2/5 · Fixed local rules allowing cancellations between signs**

![Page 54](../pages/02-charged.en/54.png)

![Page 55](../pages/02-charged.en/55.png)

![Page 56](../pages/02-charged.en/56.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 57](../pages/02-charged.en/57.png)

![Page 58](../pages/02-charged.en/58.png)

## ManyHoles

**Appendix · F03 · Counting all zero modes at fixed hole number**

![Page 59](../pages/02-charged.en/59.png)

![Page 60](../pages/02-charged.en/60.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 61](../pages/02-charged.en/61.png)

![Page 62](../pages/02-charged.en/62.png)

![Page 63](../pages/02-charged.en/63.png)

![Page 64](../pages/02-charged.en/64.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 65](../pages/02-charged.en/65.png)

![Page 66](../pages/02-charged.en/66.png)

![Page 67](../pages/02-charged.en/67.png)

![Page 68](../pages/02-charged.en/68.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 69](../pages/02-charged.en/69.png)

## FluxHolesProof

**Appendix · JK09 · Inverting two-level projections and counting the full kernel**

![Page 70](../pages/02-charged.en/70.png)

![Page 71](../pages/02-charged.en/71.png)

![Page 72](../pages/02-charged.en/72.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 73](../pages/02-charged.en/73.png)

![Page 74](../pages/02-charged.en/74.png)

![Page 75](../pages/02-charged.en/75.png)

![Page 76](../pages/02-charged.en/76.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 77](../pages/02-charged.en/77.png)

![Page 78](../pages/02-charged.en/78.png)

![Page 79](../pages/02-charged.en/79.png)

![Page 80](../pages/02-charged.en/80.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 81](../pages/02-charged.en/81.png)

![Page 82](../pages/02-charged.en/82.png)

![Page 83](../pages/02-charged.en/83.png)

## KernelAnglesProof

**Appendix · JK10 · Joint contacts and the angle between kernels**

![Page 84](../pages/02-charged.en/84.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 85](../pages/02-charged.en/85.png)

![Page 86](../pages/02-charged.en/86.png)

![Page 87](../pages/02-charged.en/87.png)

![Page 88](../pages/02-charged.en/88.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 89](../pages/02-charged.en/89.png)

## Filtration

**Appendix · B08 · Minimum number of promotions at fixed hole count**

![Page 90](../pages/02-charged.en/90.png)

![Page 91](../pages/02-charged.en/91.png)

![Page 92](../pages/02-charged.en/92.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 93](../pages/02-charged.en/93.png)

![Page 94](../pages/02-charged.en/94.png)

![Page 95](../pages/02-charged.en/95.png)

![Page 96](../pages/02-charged.en/96.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

## EightCF

**Appendix · B09 · Promotions for eight electrons with two holes**

![Page 97](../pages/02-charged.en/97.png)

![Page 98](../pages/02-charged.en/98.png)

## FreeTorusHole

**Appendix · G02 · All zero modes of one free quasihole on the torus**

![Page 99](../pages/02-charged.en/99.png)

![Page 100](../pages/02-charged.en/100.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 101](../pages/02-charged.en/101.png)

![Page 102](../pages/02-charged.en/102.png)

![Page 103](../pages/02-charged.en/103.png)

![Page 104](../pages/02-charged.en/104.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 105](../pages/02-charged.en/105.png)

## TorusPromotion

**Appendix · G03 · Higher-level configurations for the torus branch**

![Page 106](../pages/02-charged.en/106.png)

![Page 107](../pages/02-charged.en/107.png)

![Page 108](../pages/02-charged.en/108.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 109](../pages/02-charged.en/109.png)

![Page 110](../pages/02-charged.en/110.png)

![Page 111](../pages/02-charged.en/111.png)

![Page 112](../pages/02-charged.en/112.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 113](../pages/02-charged.en/113.png)

![Page 114](../pages/02-charged.en/114.png)

## PromotionProof

**Appendix · B10 · Angular momentum and level ceiling**

![Page 115](../pages/02-charged.en/115.png)

![Page 116](../pages/02-charged.en/116.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 117](../pages/02-charged.en/117.png)

![Page 118](../pages/02-charged.en/118.png)

![Page 119](../pages/02-charged.en/119.png)

![Page 120](../pages/02-charged.en/120.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 121](../pages/02-charged.en/121.png)

![Page 122](../pages/02-charged.en/122.png)

![Page 123](../pages/02-charged.en/123.png)

## Characters

**Appendix · L01 · Four one-hole multiplets**

![Page 124](../pages/02-charged.en/124.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 125](../pages/02-charged.en/125.png)

![Page 126](../pages/02-charged.en/126.png)

![Page 127](../pages/02-charged.en/127.png)

![Page 128](../pages/02-charged.en/128.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 129](../pages/02-charged.en/129.png)

![Page 130](../pages/02-charged.en/130.png)

![Page 131](../pages/02-charged.en/131.png)

![Page 132](../pages/02-charged.en/132.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 133](../pages/02-charged.en/133.png)

![Page 134](../pages/02-charged.en/134.png)

![Page 135](../pages/02-charged.en/135.png)

![Page 136](../pages/02-charged.en/136.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 137](../pages/02-charged.en/137.png)

![Page 138](../pages/02-charged.en/138.png)

## HoleCharacters

**Appendix · L02 · Multiplets at fixed hole number**

![Page 139](../pages/02-charged.en/139.png)

![Page 140](../pages/02-charged.en/140.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 141](../pages/02-charged.en/141.png)

![Page 142](../pages/02-charged.en/142.png)

![Page 143](../pages/02-charged.en/143.png)

![Page 144](../pages/02-charged.en/144.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 145](../pages/02-charged.en/145.png)

![Page 146](../pages/02-charged.en/146.png)

![Page 147](../pages/02-charged.en/147.png)

![Page 148](../pages/02-charged.en/148.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 149](../pages/02-charged.en/149.png)

![Page 150](../pages/02-charged.en/150.png)

![Page 151](../pages/02-charged.en/151.png)

![Page 152](../pages/02-charged.en/152.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 153](../pages/02-charged.en/153.png)

![Page 154](../pages/02-charged.en/154.png)

![Page 155](../pages/02-charged.en/155.png)

![Page 156](../pages/02-charged.en/156.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

## ParticleProof

**Appendix · L03 · A surviving trial and an empty kernel**

![Page 157](../pages/02-charged.en/157.png)

![Page 158](../pages/02-charged.en/158.png)

![Page 159](../pages/02-charged.en/159.png)

## Moments

**Appendix · L04 · The quasiparticle spectral measure**

![Page 160](../pages/02-charged.en/160.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 161](../pages/02-charged.en/161.png)

![Page 162](../pages/02-charged.en/162.png)

![Page 163](../pages/02-charged.en/163.png)

![Page 164](../pages/02-charged.en/164.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 165](../pages/02-charged.en/165.png)

![Page 166](../pages/02-charged.en/166.png)

![Page 167](../pages/02-charged.en/167.png)

![Page 168](../pages/02-charged.en/168.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)
