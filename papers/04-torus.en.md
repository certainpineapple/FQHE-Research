# Twist response, pinning and transport on the torus

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

Corrected columnwise projection, full projection and one-factor HC with center-of-mass factors each generate a (2p+1)-dimensional densest torus kernel. Separate results concern pinning, transport and twist response for fully projected parents, and the relation between degeneracy and the mean Chern number at three filled levels.

[Technical supplement · 技术附录](../supplement/README.md) · [Review scope · 审查范围](../supplement/REVIEW.md)

[Jain–Kamilla and hard-core projection · 投影方法与母模型](../JK.md)

Proofs　[G01](#torus) · [G04](#pinning) · [G05](#layers) · [I01](#locality) · [I02](#pump) · [I03](#paired) · [I04](#exchange) · [I05](#twistproof) · [I06](#vacancies) · [JK11](#seedproof)

<details><summary>Statements, scope and proof links</summary>

**[G01 · Densest zero modes on a torus](#torus)**

For even p ≥ 2 let D = 2p+1 and N = 2n ≥ 6. On every flat torus with arbitrary electronic boundary twists, the magnetic translates of a fully projected Jain state span the D-dimensional local kernel at N<sub>φ</sub> = Dn. There are no zero modes below this flux.

**[G04 · Local pins for upper-level holes](#pinning)**

With p,D as in G01 take N = 2b+h, m = b+h, N<sub>φ</sub> = pN+m and b ≥ 3. Two- and three-body pins at h prescribed upper-level holes, with multiplicities for collisions, leave exactly D zero modes. Their span over all positions has dimension (N<sub>φ</sub>/m) C(m,h). For the complete unpinned single-hole kernel see G02.

**[G05 · Selecting the Λ levels of pinned holes](#layers)**

At the flux of G04, apply pair pins at h ≥ 1 distinct sites and add three-body pins at s of them. For b ≥ max(3,h+1) the full kernel has dimension 2<sup>h−s</sup>D. Two holes at 2/5 leave 20, 10 and 5 states in turn.

**[I01 · Twist response and local indistinguishability](#locality)**

The closed-shell twist Chern number has magnitude 2. Modular matrices are projective, with T² at odd flux and zero twist. At fixed p, h, torus shape and magnetic length, two states in the same D-dimensional closed-shell or fully pinned G04 kernel have reduced density matrices on a fixed physical disk within C exp[−c N<sub>φ</sub><sup>2/3</sup>(log N<sub>φ</sub>)<sup>1/3</sup>] in trace norm.

**[I02 · Geometric charge pump of a pinned quasihole](#pump)**

Move one site straight around the first cycle without collisions. With equal weights and the first twist averaged, the pumped charge has magnitude e/D in every G05 space. For full G04 pins it approaches that value exponentially for any twist and initial state at fixed h, p and shape. Take the adiabatic limit at each size first.

**[I03 · Moving one of two defects at the paired point](#paired)**

At six-body parameter t = 2/3, N = 4k+1, k ≥ 2 and N<sub>φ</sub> = 2kD+p+1, two distinct pair pins select 4D states. Fix one site and move the other as in I02. The geometric pumped charge approaches e/(2D) in magnitude exponentially for any initial state and twist.

**[I04 · Exchange of two holes on a specified path](#exchange)**

For two G04 upper-level holes at fixed center, move the relative coordinate counterclockwise along half the boundary of the centered fundamental parallelogram. After the finite-size adiabatic limit and background subtraction, the exchange matrix tends exponentially to exp[iπ(p+1)/D] I<sub>D</sub>. Path independence is open.

**[I05 · Equal mean Chern response at different ranks](#twists)** · [Proof](#twistproof)

On the 3/7 torus at n ≥ 4 the absolute twist Chern numbers of the Jain seven and the full 77 of N01 are 3 and 33. Each divided by its own rank gives 3/7.

**[I06 · Geometry and stationary modes of a pinned 3/7 hole](#pinned)** · [Proof](#vacancies)

On the torus at N = 3n−1, Nφ = 7n−2 and n ≥ 3 the ordinary triple pin leaves seven top-level states in the ordinary projected image with absolute mixed Chern number one. The free kernel has dimension at least 11Nφ and the pinned one at least 6Nφ+21, with at least 6Nφ stationary directions common to all positions. A separate averaged e/7 pump for the top branch requires isolation.

**[JK11 · Densest torus kernels for three projections](#densest)** · [Proof](#seedproof)

Fix a torus and common electronic twists on both cycles. Let p be positive and even, N=2n≥6, N<sub>φ</sub><sup>∗</sup>=n and N<sub>φ</sub>=(2p+1)n. Retain all center-of-mass factors and choose any compatible split of the twists. For two filled Λ levels, corrected columnwise Pu–Wu–Jain projection, full projection and the specified one-factor HC prescription correspond to t=3, 3+1/p and 4, respectively. In each case the orbit of one seed under both elementary collective magnetic translations spans the full (2p+1)-dimensional densest zero-mode space of the corresponding local Hamiltonian. The first two spaces intersect trivially.

</details>

## Densest

**JK11 · Projection and the densest two-level shell**

![Page 2](../pages/04-torus.en/02.png)

## Response

**Charge and exchange of quasiholes**

![Page 3](../pages/04-torus.en/03.png)

## Twists

**I05 · Twist Chern numbers and ranks for three filled levels**

![Page 4](../pages/04-torus.en/04.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

## Pinned

**I06 · Moving and stationary branches of one hole**

![Page 5](../pages/04-torus.en/05.png)

## Torus

**Appendix A · G01 · Electronic boundaries, local interaction and densest zero modes**

![Page 6](../pages/04-torus.en/06.png)

![Page 7](../pages/04-torus.en/07.png)

## Pinning

**G04 · Upper-level holes at prescribed positions**

![Page 8](../pages/04-torus.en/08.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

## Counting

**Upper bounds from merged pairs**

![Page 9](../pages/04-torus.en/09.png)

![Page 10](../pages/04-torus.en/10.png)

![Page 11](../pages/04-torus.en/11.png)

![Page 12](../pages/04-torus.en/12.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

![Page 13](../pages/04-torus.en/13.png)

## Projection

**Full projection spans the pinned kernel**

![Page 14](../pages/04-torus.en/14.png)

![Page 15](../pages/04-torus.en/15.png)

![Page 16](../pages/04-torus.en/16.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

![Page 17](../pages/04-torus.en/17.png)

## Span

**G04 · The linear span as the pin positions vary**

![Page 18](../pages/04-torus.en/18.png)

![Page 19](../pages/04-torus.en/19.png)

![Page 20](../pages/04-torus.en/20.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

## SeedProof

**Appendix A · JK11 · Three projections and the full two-level kernels**

![Page 21](../pages/04-torus.en/21.png)

![Page 22](../pages/04-torus.en/22.png)

![Page 23](../pages/04-torus.en/23.png)

![Page 24](../pages/04-torus.en/24.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

![Page 25](../pages/04-torus.en/25.png)

![Page 26](../pages/04-torus.en/26.png)

![Page 27](../pages/04-torus.en/27.png)

## Layers

**Appendix B · G05 · Partially resolved pins**

![Page 28](../pages/04-torus.en/28.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

![Page 29](../pages/04-torus.en/29.png)

![Page 30](../pages/04-torus.en/30.png)

![Page 31](../pages/04-torus.en/31.png)

![Page 32](../pages/04-torus.en/32.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

## Pump

**Appendix C · I02 · Twist response and geometric charge**

![Page 33](../pages/04-torus.en/33.png)

![Page 34](../pages/04-torus.en/34.png)

## Metric

**Appendix D · Physical inner product and state-resolved pumping**

![Page 35](../pages/04-torus.en/35.png)

![Page 36](../pages/04-torus.en/36.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

![Page 37](../pages/04-torus.en/37.png)

![Page 38](../pages/04-torus.en/38.png)

## Exchange

**Appendix E · I04 · Exchange matrix of two holes**

![Page 39](../pages/04-torus.en/39.png)

## Locality

**Appendix F · I01 · Local indistinguishability**

![Page 40](../pages/04-torus.en/40.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

![Page 41](../pages/04-torus.en/41.png)

![Page 42](../pages/04-torus.en/42.png)

![Page 43](../pages/04-torus.en/43.png)

## Paired

**Appendix G · I03 · Pumping one of two defects at the paired point**

![Page 44](../pages/04-torus.en/44.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

![Page 45](../pages/04-torus.en/45.png)

## TwistProof

**Appendix H · Three-level contacts and twist Chern number**

![Page 46](../pages/04-torus.en/46.png)

![Page 47](../pages/04-torus.en/47.png)

![Page 48](../pages/04-torus.en/48.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

## Vacancies

**Appendix H · Ranks of projected vacancies**

![Page 49](../pages/04-torus.en/49.png)

![Page 50](../pages/04-torus.en/50.png)

![Page 51](../pages/04-torus.en/51.png)

## Unpinned

**Appendix H · Additional electronic zero modes**

![Page 52](../pages/04-torus.en/52.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)

![Page 53](../pages/04-torus.en/53.png)

![Page 54](../pages/04-torus.en/54.png)

![Page 55](../pages/04-torus.en/55.png)

[Overview](../README.md) · [中文](04-torus.md) · [PDF](../pdf/04-torus.en.pdf) · [LaTeX](04-torus/en.tex) · [Index](../RESULTS.md)
