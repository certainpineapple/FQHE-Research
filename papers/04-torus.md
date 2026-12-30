# 环面上的扭转响应、准空穴钉扎与输运

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

环面上，修正的逐列投影、完全投影和保留质心因子的单幂 HC 各有 2p+1 维完整最密核。另研究完全投影母模型中的空穴钉扎、移动和扭转响应，以及三层的简并度与平均陈数。

[Technical supplement · 技术附录](../supplement/README.md) · [Review scope · 审查范围](../supplement/REVIEW.md)

[Jain–Kamilla and hard-core projection · 投影方法与母模型](../JK.md)

证明入口　[G01](#torus) · [G04](#pinning) · [G05](#layers) · [I01](#locality) · [I02](#pump) · [I03](#paired) · [I04](#exchange) · [I05](#twistproof) · [I06](#vacancies) · [JK11](#seedproof)

<details><summary>精确命题、适用范围与证明入口</summary>

**[G01 · 环面上的最密零模](#torus)**

偶数 p ≥ 2，D = 2p+1，N = 2n ≥ 6。对任意平直环面和电子边界扭转，N<sub>φ</sub> = Dn 时完全投影 Jain 态的磁平移张成局域核，维数恰为 D。更低磁通无零模。

**[G04 · 上层空穴的局域钉扎](#pinning)**

取 G01 的 p、D，N = 2b+h，m = b+h，N<sub>φ</sub> = pN+m，b ≥ 3。指定 h 个上层空穴的位置，允许重合并按重数施加条件。加上二、三体钉扎后核维数恰为 D。所有位置的解张成 (N<sub>φ</sub>/m) C(m,h) 维空间。撤去钉扎后的单空穴完整核见 G02。

**[G05 · 选择钉扎空穴的 Λ 能级](#layers)**

在 G04 的磁通下，h ≥ 1 个互异位置均加二体钉扎，其中 s 处再加三体钉扎。b ≥ max(3,h+1) 时完整零模维数为 2<sup>h−s</sup>D。2/5 的两个空穴依次留下 20、10、5 个零模。

**[I01 · 环面扭转响应与局域不可区分性](#locality)**

G01 的闭壳扭转陈数绝对值为 2。给出射影模变换，奇磁通零扭转使用 T²。闭壳或 G04 全钉扎时，在同一组位置的 D 维核中任意两个态，固定物理圆盘上的约化态迹范数差至多为 C exp[−c N<sub>φ</sub><sup>2/3</sup>(log N<sub>φ</sub>)<sup>1/3</sup>]。固定 p、h、环面形状和磁长。

**[I02 · 钉扎准空穴的几何电荷泵](#pump)**

一个位置沿第一周期直线绕行并避开其他位置。G05 各空间等权并对第一扭转平均，泵送电荷大小恰为 e/D。G04 的全钉扎空间在固定 h、p、环面形状下，对任意扭转和初态以指数精度趋于该值。逐尺寸先取绝热极限。

**[I03 · 配对点两枚缺陷的单点泵送](#paired)**

六体参数 t = 2/3，N = 4k+1，k ≥ 2，N<sub>φ</sub> = 2kD+p+1。两个异位二体钉扎选出 4D 维零模。固定一个点，另一点按 I02 绕行，对任意初态和扭转，几何泵送电荷大小以指数精度趋于 e/(2D)。

**[I04 · 指定路径的双空穴交换](#exchange)**

G04 的两个上层空穴固定质心，相对坐标沿原点居中的基本平行四边形边界逆时针走半圈。先取有限尺寸绝热极限，扣除均匀磁场背景后交换矩阵以指数精度趋于 exp[iπ(p+1)/D] I<sub>D</sub>。未证明路径无关。

**[I05 · 不同简并度给出相同平均陈数](#twists)** · [证明](#twistproof)

3/7 环面闭壳 n ≥ 4，Jain 七维与 N01 的完整 77 维扭转陈数绝对值为 3 和 33，除以各自维数同为 3/7。

**[I06 · 三层空穴的几何响应与不动分支](#pinned)** · [证明](#vacancies)

环面 N = 3n−1、Nφ = 7n−2、n ≥ 3。普通三人钉扎在投影普通空穴像中留下最高层七维，混合陈数绝对值为 1。未钉扎的核至少 11Nφ 维，钉扎后至少 6Nφ+21 维，其中至少 6Nφ 维对所有位置不动。单独解释最高层的 e/7 平均泵需要隔离该丛。

**[JK11 · 环面上三种投影的完整最密核](#densest)** · [证明](#seedproof)

在同一环面上固定两个周期的共同电子扭转。取正偶数 p，N=2n≥6，N<sub>φ</sub><sup>∗</sup>=n，N<sub>φ</sub>=(2p+1)n。保留所有质心因子，任选相容的扭转分配。对两条满 Λ 层，Pu–Wu–Jain 修正逐列投影、完全投影和指定的单幂 HC 分别对应 t=3、3+1/p、4。每种处方只需一份种子，其在两个基本整体磁平移下的轨道就张满相应局域母哈密顿量的 2p+1 维最密零模空间。前两个空间的交集为零。

</details>

## Densest

**JK11 · 两层闭壳的投影与最密零模**

![第 2 页](../pages/04-torus/02.png)

## Response

**准空穴的电荷与交换**

![第 3 页](../pages/04-torus/03.png)

## Twists

**I05 · 三层闭壳的扭转陈数与秩**

## Pinned

**I06 · 三层单空穴的移动支与不动支**

![第 4 页](../pages/04-torus/04.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 5 页](../pages/04-torus/05.png)

## Torus

**附录 A · G01 · 电子边界、局域模型与最密零模**

![第 6 页](../pages/04-torus/06.png)

![第 7 页](../pages/04-torus/07.png)

## Pinning

**G04 · 指定位置的上层空穴**

![第 8 页](../pages/04-torus/08.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

## Counting

**由配对取值证明上界**

![第 9 页](../pages/04-torus/09.png)

![第 10 页](../pages/04-torus/10.png)

![第 11 页](../pages/04-torus/11.png)

## Projection

**完全投影给出全部定点零模**

![第 12 页](../pages/04-torus/12.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 13 页](../pages/04-torus/13.png)

![第 14 页](../pages/04-torus/14.png)

![第 15 页](../pages/04-torus/15.png)

## Span

**G04 · 放开钉扎位置后的线性张成**

![第 16 页](../pages/04-torus/16.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 17 页](../pages/04-torus/17.png)

## SeedProof

**附录 A · JK11 · 两层闭壳的三种投影与完整电子核**

![第 18 页](../pages/04-torus/18.png)

![第 19 页](../pages/04-torus/19.png)

![第 20 页](../pages/04-torus/20.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 21 页](../pages/04-torus/21.png)

![第 22 页](../pages/04-torus/22.png)

![第 23 页](../pages/04-torus/23.png)

## Layers

**附录 B · G05 · 部分选层的钉扎**

![第 24 页](../pages/04-torus/24.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 25 页](../pages/04-torus/25.png)

![第 26 页](../pages/04-torus/26.png)

![第 27 页](../pages/04-torus/27.png)

## Pump

**附录 C · I02 · 扭转响应与几何电荷**

![第 28 页](../pages/04-torus/28.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 29 页](../pages/04-torus/29.png)

## Metric

**附录 D · 物理内积与逐态泵送**

![第 30 页](../pages/04-torus/30.png)

![第 31 页](../pages/04-torus/31.png)

![第 32 页](../pages/04-torus/32.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

## Exchange

**附录 E · I04 · 双空穴交换矩阵**

![第 33 页](../pages/04-torus/33.png)

## Locality

**附录 F · I01 · 局域不可区分性**

![第 34 页](../pages/04-torus/34.png)

![第 35 页](../pages/04-torus/35.png)

![第 36 页](../pages/04-torus/36.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

## Paired

**附录 G · I03 · 配对点的双缺陷泵送**

![第 37 页](../pages/04-torus/37.png)

![第 38 页](../pages/04-torus/38.png)

## TwistProof

**附录 H · 三层接触条件与扭转陈数**

![第 39 页](../pages/04-torus/39.png)

![第 40 页](../pages/04-torus/40.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

## Vacancies

**附录 H · 各层空穴投影后的维数**

![第 41 页](../pages/04-torus/41.png)

![第 42 页](../pages/04-torus/42.png)

![第 43 页](../pages/04-torus/43.png)

## Unpinned

**附录 H · 完整电子核中的额外分支**

![第 44 页](../pages/04-torus/44.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 45 页](../pages/04-torus/45.png)

![第 46 页](../pages/04-torus/46.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)
