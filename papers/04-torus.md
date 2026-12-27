# 环面上完全投影 Jain 准空穴的分数电荷与交换

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

在 2/5，两个异位空穴的钉扎依次留下 20、10、5 个零模。这三个空间等权取态并对扭转平均后，泵送电荷大小都是 e/5。对全钉扎还可控制固定扭转下的任意初态。交换矩阵只对指定路径求得，先在每个尺寸取绝热极限。

[G01](#torus) · [G04](#pinning) · [G05](#layers) · [I01](#locality) · [I02](#pump) · [I03](#paired) · [I04](#exchange)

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

</details>

## Response

**准空穴的电荷与交换**

![第 2 页](../pages/04-torus/02.png)

![第 3 页](../pages/04-torus/03.png)

## Torus

**附录 A · G01 · 电子边界、局域模型与最密零模**

![第 4 页](../pages/04-torus/04.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 5 页](../pages/04-torus/05.png)

## Pinning

**G04 · 指定位置的上层空穴**

![第 6 页](../pages/04-torus/06.png)

## Counting

**由配对取值证明上界**

![第 7 页](../pages/04-torus/07.png)

![第 8 页](../pages/04-torus/08.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 9 页](../pages/04-torus/09.png)

## Projection

**完全投影给出全部定点零模**

![第 10 页](../pages/04-torus/10.png)

![第 11 页](../pages/04-torus/11.png)

![第 12 页](../pages/04-torus/12.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

## Span

**G04 · 放开钉扎位置后的线性张成**

![第 13 页](../pages/04-torus/13.png)

![第 14 页](../pages/04-torus/14.png)

![第 15 页](../pages/04-torus/15.png)

## Layers

**附录 B · G05 · 部分选层的钉扎**

![第 16 页](../pages/04-torus/16.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 17 页](../pages/04-torus/17.png)

![第 18 页](../pages/04-torus/18.png)

## Pump

**附录 C · I02 · 扭转响应与几何电荷**

![第 19 页](../pages/04-torus/19.png)

![第 20 页](../pages/04-torus/20.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

## Metric

**附录 D · 物理内积与逐态泵送**

![第 21 页](../pages/04-torus/21.png)

![第 22 页](../pages/04-torus/22.png)

![第 23 页](../pages/04-torus/23.png)

![第 24 页](../pages/04-torus/24.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

## Exchange

**附录 E · I04 · 双空穴交换矩阵**

![第 25 页](../pages/04-torus/25.png)

## Locality

**附录 F · I01 · 局域不可区分性**

![第 26 页](../pages/04-torus/26.png)

![第 27 页](../pages/04-torus/27.png)

## Paired

**附录 G · I03 · 配对点的双缺陷泵送**

![第 28 页](../pages/04-torus/28.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)

![第 29 页](../pages/04-torus/29.png)

![第 30 页](../pages/04-torus/30.png)

[Overview](../README.md) · [English](04-torus.en.md) · [PDF](../pdf/04-torus.pdf) · [LaTeX](04-torus/zh.tex) · [Index](../RESULTS.md)
