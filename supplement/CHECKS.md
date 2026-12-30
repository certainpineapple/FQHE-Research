# 复算入口 · Reproducing the finite checks

[逐项推导 · Proofs](README.md) · [复算与审查范围 · Review](REVIEW.md) · [全辑核验与 Lean · Verification](../VERIFICATION.md)

## JK01–JK18

[局部计算与适用范围 · Local calculations and scope](../checks/jk/README.md) · [命题与证明 · Projection guide](../JK.md)

投影专题的精确局域检验在仓库根目录运行。与下列早期核对分开选择。 Run the exact local checks for the projection results separately from the earlier scripts below.

~~~sh
python -B checks/jk/verify.py --list
python -B checks/jk/verify.py two holes torus
~~~

## 早期核验 · Earlier calculations

本目录保留计算原件的换行和字节内容。只需复算下列九项时，在仓库根目录运行一条命令即可。大型矩阵的完整重建另列于后。

The calculation archive preserves the original bytes and line endings. To run the nine selected checks, use the command below from the repository root with Python 3.12. The script copies its inputs to a temporary directory. Full matrix reconstruction is a separate calculation.

## 先复算九项整数检查 · Nine selected checks

Python 3.12 标准库即可。脚本把所用目录复制到临时位置，保留原始数据不变。不要使用关闭断言的选项。

```text
python -B -X utf8 supplement/smoke.py
```

[脚本](smoke.py) 逐项调用以下程序，遇到第一个失败就停止。本轮用整理后的目录运行，九项均通过。给定矩阵的秩、从行列式重新生成的子式和一般证明分别核对。

| 目录 | 入口 | 检验内容 |
|---|---|---|
| [sphere](checks/sphere/) | [quick.py](checks/sphere/quick.py) | 92 阶给定子式模 65521 为 57546，下降不等式成立。 |
| [sphere](checks/sphere/) | [audit_direct.py](checks/sphere/audit_direct.py) | 直接从微分行列式取得三行。中心数 2、3、4 对应 22000、48540、1072。 |
| [particle](checks/particle/) | [verify_small.py](checks/particle/verify_small.py) | 低阶整数系数、十人权数及下降步。 |
| [particle](checks/particle/) | [chain.py](checks/particle/chain.py) | Krylov 递推首项、连续步及旁观粒子的因子。 |
| [particle](checks/particle/) | [edge9.py](checks/particle/edge9.py) | 九阶子式模 65521 为 29112，秩一更新的行列式为 7。 |
| [support](checks/support/) | [edge.py](checks/support/edge.py) | 低阶 PES 与 OES 的组合计数。 |
| [filtration](checks/filtration/) | [verify_saved.py](checks/filtration/verify_saved.py) | 从存档复核角动量重数加权和、分档与移位符号。 |
| [channels/cert](checks/channels/cert/) | [quick.py](checks/channels/cert/quick.py) | 行表、3882 个自旋块、恢复子式及磁通恒等式的存表算术。 |
| [boson](checks/boson/) | [nine.py](checks/boson/nine.py) | 九体见证的 203750 条整数恒等式。 |

Run the command at the repository root. The Python standard library is sufficient. The script works on temporary copies with assertions enabled. These checks include both direct generation and arithmetic on saved data. They cover selected inputs to the proofs.

## 更长的计算 · Longer runs

下表给出入口，实际完成的阶段以[审查记录](REVIEW.md)为准。每行在相应目录的独立可写副本内运行。先保留附带的相对目录结构。有些程序重写中间矩阵。证明稿的旧命令使用当时的文件布局，以下表为准。部分独立复核曾用原始研究目录的额外输入或审查者单独编写的代码。

参考环境为 64 位 Windows、Python 3.12、NumPy 1.26、SymPy 1.14、python-flint 0.9。需要本地库的步骤用 MSVC x64 及 C++20 编译。随稿提供源文件。各分支的依赖不同，部分大型步骤需较多内存与磁盘空间。

| 结果 | 工作目录 | 路径与作用 |
|---|---|---|
| K01、K02 | [sphere](checks/sphere/) | 先运行 `build_all.cmd`，再运行 `python run.py` 重建局部秩。共同引理另见 [base14.py](checks/hole/cert/base14.py) 和 [spin.cpp](checks/hole/cert/spin.cpp)。低体障碍见 [lower](checks/sphere/lower/)。 |
| K03 | [six](checks/six/) | `python run_all.py` 顺序调用默认的 13 项。 |
| K04 | [boson](checks/boson/) | `python verify.py` 复算基本证书，`python cut48.py` 复算两个截止。 |
| K05 | [channels/cert](checks/channels/cert/README.md) | 按目录说明先做 quick，再编译本地库、分阶段调用 rebuild。 |
| B10 | [filtration](checks/filtration/) | 见[分档复算说明](proofs/filtration/复算说明.md)。复核上限时用 cap_cert、cap_tail、topexact 和 capmid，另用 stencil 复算前置界。`python ainterp.py` 从头生成角动量系数并检查恒等式。只保留相关输入。 |
| L01 | [hole](checks/hole/) | [rebuild.py](checks/hole/rebuild.py) 定义依赖顺序，先看 [说明](proofs/hole/README.md)。 |
| L02 | [holes](checks/holes/) | `python verify_results.py` 复算公式和部分局部数据并核对旧日志。完整矩阵另见 [复算说明](proofs/holes/verification.md)。 |
| L03、L04 | [particle](checks/particle/) | 除上述三个直接检查外，[ker10.py](checks/particle/ker10.py) 检查小尺寸边界。 |
| M01、F08 | [support](checks/support/) | `python groups.py`、`python readout.py`、`python residue_check.py` 和 `python joint_check.py --all`。本轮用了全行选项。 |
| M02–M04 | [schur](checks/schur/) | `python verify.py` 运行静态消元各模块检查。 |
| I05、I06、N01 | [torus](checks/torus/) | [verify_closed.py](checks/torus/verify_closed.py) 依次处理 rank 和后续有限证书。陈数还需 [扭转推导](proofs/torus/03_扭转陈数与单空穴泵.md)。 |
| N02、N05 | [torus/cert14](checks/torus/cert14/README.md) | `python trimer.py`。运行 `build.cmd` 后分别用 `python verify.py` 和 `python verify13.py` 重建十四、十三人检验。 |
| N03、N04 | [解析证明](README.md#n03) | 变分上界和低能计数从文中估计导出。没有从有限尺寸能谱外推。 |

Each longer job assumes a separate writable copy of the indicated directory. Use the table for entry points and the review record for what was actually rerun. Some checks require compiled libraries. Historical auxiliary scripts may refer to the original research layout. The short suite does not reconstruct every upstream matrix. The long-wavelength and counting estimates are analytic.
