# The origin of excess quasihole zero modes in projected Jain parent Hamiltonians

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

For fixed h holes on a sphere the lowest branch, two-level projected image and full local kernel approach the dimension ratio 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>. Full coverage eventually requires exactly h promotions beyond the two levels. A free torus hole also has a third branch. Promotion to Λ₂ alone fails at generic shape.

[B01](#injection) · [B02](#inversion) · [B03](#singlehole) · [B04](#singleparticle) · [B05](#excitons) · [B06](#smallshells) · [B07](#twoholes) · [F03](#manyholes) · [B08](#filtration) · [B09](#eightcf) · [G02](#freetorushole) · [G03](#toruspromotion) · [C01](#support) · [C02](#locality)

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

For even p ≥ 2, N = 2n+1 ≥ 9 and N<sub>φ</sub> = pN+n+1 at any shape and common electronic twist, the projected two-level image has dimension 2N<sub>φ</sub> and the unpinned local kernel has dimension 3N<sub>φ</sub>. Include all compatible internal twists and overall magnetic translations.

**[G03 · Higher levels for a torus quasihole](#toruspromotion)**

Under G02 a single promotion through level ⌊pN N<sub>φ</sub>/(n+1)⌋ suffices. Outside a discrete exceptional set of shapes, a single promotion restricted to Λ₂ adds no zero modes beyond the two-level image.

**[C01 · Many-hole bound for positive terms](#support)**

Use flux-independent linear conditions on highest weights. If each positive term kills all sufficiently large closed shells, two holes have at least (9n²−11n+8)/2 zero modes for n ≥ 4. At fixed hole number Nₕ the dimension ratio to the two-level image has limit inferior at least (3/2)<sup>Nₕ</sup>. See (B.44), (B.57).

**[C02 · Degeneracy with signed terms](#locality)**

Assume rotation invariance and fixed body and relative angular momentum cutoffs. Up to scalars, each local matrix entry in fixed highest-weight bases follows one algebraic branch in flux with no separate N dependence. If all large closed shells are eigenstates, at large n at least 3n one-hole and (9n²−11n+8)/2 two-hole states share the respective energies, which need not be minimal.

</details>

## Vacancies

**Counting mobile quasiholes**

## Promotion

**How many composite fermions must be promoted**

![Page 2](../pages/02-charged.en/02.png)

## GeometryChange

**One hole on a sphere and on a torus**

![Page 3](../pages/02-charged.en/03.png)

## Injection

**Appendix · B01 · Projection and flux counting**

![Page 4](../pages/02-charged.en/04.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

## Inversion

**Appendix · B02 · Recovering the lowest CF branches**

![Page 5](../pages/02-charged.en/05.png)

![Page 6](../pages/02-charged.en/06.png)

## Support

**Appendix · C01 · Local zero modes beyond the two levels**

![Page 7](../pages/02-charged.en/07.png)

## Excitons

**Appendix · B05 · CF excitons representing the extra classes**

![Page 8](../pages/02-charged.en/08.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

## SingleHole

**Appendix · B03 · Exactly three single-hole multiplets**

![Page 9](../pages/02-charged.en/09.png)

![Page 10](../pages/02-charged.en/10.png)

![Page 11](../pages/02-charged.en/11.png)

## SingleParticle

**Appendix · B04 · Projection of the single quasiparticle and exclusion of zero modes**

![Page 12](../pages/02-charged.en/12.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

## SmallShells

**Appendix · B06 · Exact counts at small sizes**

![Page 13](../pages/02-charged.en/13.png)

![Page 14](../pages/02-charged.en/14.png)

## TwoHoles

**Appendix · B07 · Complete count at one extra flux**

![Page 15](../pages/02-charged.en/15.png)

![Page 16](../pages/02-charged.en/16.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 17](../pages/02-charged.en/17.png)

![Page 18](../pages/02-charged.en/18.png)

![Page 19](../pages/02-charged.en/19.png)

![Page 20](../pages/02-charged.en/20.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 21](../pages/02-charged.en/21.png)

![Page 22](../pages/02-charged.en/22.png)

![Page 23](../pages/02-charged.en/23.png)

## Locality

**Appendix · C02 · Degeneracy across fluxes**

![Page 24](../pages/02-charged.en/24.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 25](../pages/02-charged.en/25.png)

## CaseTwoInversion

**Appendix · B02 · 2/5 · The lowest CF branches upon adding or removing flux**

![Page 26](../pages/02-charged.en/26.png)

![Page 27](../pages/02-charged.en/27.png)

![Page 28](../pages/02-charged.en/28.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 29](../pages/02-charged.en/29.png)

![Page 30](../pages/02-charged.en/30.png)

## CaseTwoInjection

**Appendix · B01 · 2/5 · Injectivity on all two-level states**

![Page 31](../pages/02-charged.en/31.png)

## CaseTwoSupport

**Appendix · C01 · 2/5 · Local support of closed shells and a lower bound on extra zero modes**

![Page 32](../pages/02-charged.en/32.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 33](../pages/02-charged.en/33.png)

![Page 34](../pages/02-charged.en/34.png)

![Page 35](../pages/02-charged.en/35.png)

## CaseTwoSingleHole

**Appendix · B03 · 2/5 · Exact classification of a single quasihole**

![Page 36](../pages/02-charged.en/36.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 37](../pages/02-charged.en/37.png)

![Page 38](../pages/02-charged.en/38.png)

![Page 39](../pages/02-charged.en/39.png)

![Page 40](../pages/02-charged.en/40.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 41](../pages/02-charged.en/41.png)

## CaseTwoSingleParticle

**Appendix · B04 · 2/5 · Projection of a single quasiparticle and exclusion of zero modes**

![Page 42](../pages/02-charged.en/42.png)

![Page 43](../pages/02-charged.en/43.png)

## CaseTwoExcitons

**Appendix · B05 · 2/5 · Exciton construction of the two extra multiplets**

![Page 44](../pages/02-charged.en/44.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 45](../pages/02-charged.en/45.png)

![Page 46](../pages/02-charged.en/46.png)

## CaseTwoLocality

**Appendix · C02 · 2/5 · Fixed local rules allowing cancellations between signs**

![Page 47](../pages/02-charged.en/47.png)

![Page 48](../pages/02-charged.en/48.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 49](../pages/02-charged.en/49.png)

![Page 50](../pages/02-charged.en/50.png)

![Page 51](../pages/02-charged.en/51.png)

## ManyHoles

**Appendix · F03 · Counting all zero modes at fixed hole number**

![Page 52](../pages/02-charged.en/52.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 53](../pages/02-charged.en/53.png)

![Page 54](../pages/02-charged.en/54.png)

![Page 55](../pages/02-charged.en/55.png)

![Page 56](../pages/02-charged.en/56.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 57](../pages/02-charged.en/57.png)

![Page 58](../pages/02-charged.en/58.png)

![Page 59](../pages/02-charged.en/59.png)

![Page 60](../pages/02-charged.en/60.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 61](../pages/02-charged.en/61.png)

![Page 62](../pages/02-charged.en/62.png)

## Filtration

**Appendix · B08 · Minimum number of promotions at fixed hole count**

![Page 63](../pages/02-charged.en/63.png)

![Page 64](../pages/02-charged.en/64.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 65](../pages/02-charged.en/65.png)

![Page 66](../pages/02-charged.en/66.png)

![Page 67](../pages/02-charged.en/67.png)

![Page 68](../pages/02-charged.en/68.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 69](../pages/02-charged.en/69.png)

## EightCF

**Appendix · B09 · Promotions for eight electrons with two holes**

![Page 70](../pages/02-charged.en/70.png)

![Page 71](../pages/02-charged.en/71.png)

## FreeTorusHole

**Appendix · G02 · All zero modes of one free quasihole on the torus**

![Page 72](../pages/02-charged.en/72.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 73](../pages/02-charged.en/73.png)

![Page 74](../pages/02-charged.en/74.png)

![Page 75](../pages/02-charged.en/75.png)

![Page 76](../pages/02-charged.en/76.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 77](../pages/02-charged.en/77.png)

![Page 78](../pages/02-charged.en/78.png)

## TorusPromotion

**Appendix · G03 · Higher-level configurations for the torus branch**

![Page 79](../pages/02-charged.en/79.png)

![Page 80](../pages/02-charged.en/80.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 81](../pages/02-charged.en/81.png)

![Page 82](../pages/02-charged.en/82.png)

![Page 83](../pages/02-charged.en/83.png)

![Page 84](../pages/02-charged.en/84.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)

![Page 85](../pages/02-charged.en/85.png)

![Page 86](../pages/02-charged.en/86.png)

![Page 87](../pages/02-charged.en/87.png)

![Page 88](../pages/02-charged.en/88.png)

[Overview](../README.md) · [中文](02-charged.md) · [PDF](../pdf/02-charged.en.pdf) · [LaTeX](02-charged/en.tex) · [Index](../RESULTS.md)
