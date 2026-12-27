# 复算说明与证书状态

[回到结论索引](README.md)　·　[各自旋公式](answer23.md)　·　[未闭合部分](handoff.md)

## 1　核验记录的版本

本节使用[整理后的计算目录](../../checks/holes/)的独立副本。一般体系的结论还须使用解析归约和构造下界。

* [现行 21 步输出](../../checks/holes/rebuild_q7.log) 来自本轮重编后执行的 run.py。环面和多空穴目录的 84 个共用文件逐字节一致，球面和精简模型共用其中 76 个文件。这个计算只计一次。92 阶矩阵的 8464 项逐项等于附表，两个分块和联合秩为 65、27、92，行列式模 65521 为 57546。
* [旧版 22 步日志](../../checks/holes/historical_22.log) 保留了 pair.py 按错误位移 −4 得到的两个 7。此步已撤回。正确位移 −3 给出 9、10。改用[十四人引理](../sphere/four-centers.md)，另算十四人补全矩阵以及三、四中心子式。现行核验明确排除旧的 pair 步。
* [旧版收尾检查](../../checks/holes/verify_results.log) 只说明当时的记录。此轮重编 modes.cpp，从头生成三空穴 e = 0 至 13 的全部矩阵。e = 12、13 分别有 50630、88119 列，模秩分别为 49973、87336。前十二档另按旧版的列序重算。秩和分组数均一致。两种顺序的消元工作量可以不同。
* 两个补全问题、三种三人检验、双空穴与三空穴的边缘表、局部读出、角动量特征标也已重算。完整范围见[审查记录](../../REVIEW.md)。

## 2　查询角动量

在[多空穴计算目录](../../checks/holes/)用普通 Python 运行。下列数字只演示参数格式，工具不判定给定 \(m\) 是否已越过全计数门槛。

~~~powershell
python -B spin.py 2 120 --detail
python -B spin.py 3 120 --L 339/2 --detail
python -B spin.py 3 120 --all --detail
python -B spin.py --check
~~~

第一个参数是 \(h\)，第二个参数是 \(m\)。固定 \(N=3n\) 加一磁通时用 \(h=3,m=n+1\)。按自旋查询时，除 L、2L、states 外，各数值列均为**多重态数**。

| 输出列 | 含义 |
|---|---|
| multiplets | 给定 \(L\) 的总多重态数 |
| ordinary_CF | 前三层全部空穴构型的多重态数 |
| top_only | 只在第 2 层挖洞的多重态数，已包含在 ordinary_CF 中 |
| other_ordinary_CF | ordinary_CF 减去 top_only |
| extra | multiplets 减去 ordinary_CF |
| states | multiplets 乘以 \(2L+1\) |
| X、U、V、triple | 额外分支分组。带 --detail 时改列各个分支 |

不带 --all 或 --L 时返回总维数，--detail 附每组维数。CF 行中的 holes 与 occ 分别是实际的三个空穴数和电子占据。额外插入项里出现的 \(p_i\) 只是插入公式的参数。

## 3　主要有限证书

| 程序和记录 | 已得数值 | 用于哪一步 |
|---|---|---|
| [nine.py](../../checks/holes/nine.py) 与 [日志](../../checks/holes/nine.log) | 九人 72 次的 9 列，行列式余数 50513 | 读出 \(W\) |
| [pair_order.py](../../checks/holes/pair_order.py) 与 [日志](../../checks/holes/pair_order_check.log) | 12、13 人的四组候选列数 32、59、165、32 均满秩 | 配对和单人相遇阶的补强 |
| [decay_certificate.py](../../checks/holes/decay_certificate.py) 与 [日志](../../checks/holes/decay_certificate.log) | 两个补全问题最后的 23、60 列均无核 | 十五、十六人局部归纳的有限起点 |
| [constant_triple.py](../../checks/holes/constant_triple.py)、[另一种计算](../../checks/holes/triple_direct.py) 与 [交叉对照](../../checks/holes/triple_check.log) | 两种素数下各有 83 个独立列，另比对 492 个元素 | 排除大量普通中心和大量配对共存 |
| [ope.py](../../checks/holes/ope.py)、[two_fields.py](../../checks/holes/two_fields.py)、[系数](../../checks/holes/two_fields.json) | \(X,U,V\) 在有理数上全部主部为零 | 单、双空穴插入 |
| [edge.py](../../checks/holes/edge.py) 与 [日志](../../checks/holes/edge.log) | \(h=2,3\) 的 \(e=0,\ldots,7\) 有理秩，用整数消元 | 稳定维数和末六个多重态下界 |
| [packets.py](../../checks/holes/packets.py)、[fiber.py](../../checks/holes/fiber.py) 与 [日志](../../checks/holes/fiber.log) | 18 类局部读出。二、三空穴生成上限分别为 6、13 | 将无穷多超额归约到有限阶 |
| [modes.cpp](../../checks/holes/modes.cpp) 与 [前 12 档](../../checks/holes/modes3.log)、[后 2 档](../../checks/holes/modes3_high.log) | \(h=3,e=13\) 有 88119 列，模秩 87336，零度上界 783 | 与构造下界相合后确定有理零度 |
| [jets9.py](../../checks/holes/jets9.py) 与 [日志](../../checks/holes/jets9.log) | 九人 73 次的 27 列，行列式余数 55098 | 一般根处排除多余的幂零方向 |
| [check_char.py](../../checks/holes/check_char.py)、[check_stable.py](../../checks/holes/check_stable.py) | 符号恒等式及表间交叉检查均通过 | 核对公式的展开与合并 |

有限域上的非零子式证明特征零下相应的秩下界。要断言核维数恰好等于模零度，须另有同维数的特征零构造，或有足够的整数关系。三空穴的 14 档为何足够见 [稳定模第 5 节](stable3.md)，为何最后能覆盖全部 \(L\) 见 [转移](transfer.md) 和 [全局证明](global.md)。

## 4　逐项复算

先解压到独立目录，保留目录结构，启用 Python 断言。spin.py 只依赖标准库。下面的快速检查还要 SymPy。末尾的 --q7 额外核查重建日志，若存在本地重建的 v141all.npz，会实际比较 92 阶矩阵，需 NumPy 和 python-flint。复算包不附大中间矩阵，重建步骤见本节末。

~~~powershell
python -B verify_results.py
python -B verify_results.py --q7
~~~

分支自己的计算可按下列命令重做。部分脚本仅打印表，需对照上面的记录和相应证明。

~~~powershell
python -B nine.py
python -B pair_order.py
python -B packets.py
python -B fiber.py 1 2 3
python -B jets9.py
python -B ope.py
python -B two_fields.py
python -B polecost.py
python -B edge.py 2 3 -e 7
python -B constant_triple.py
python -B triple_direct.py
python -B triple_check.py
python -B decay_certificate.py
~~~

decay_certificate.py 需要 NumPy，在已重编的 _qa_q7 中自动寻找稀疏消元器，否则回退到较慢的纯 Python 实现。三空穴稳定模的整数矩阵另用 C++20 计算。这里最后的 4 指列排序，证书只用总秩。

~~~powershell
.\build_modes.cmd
.\modes.exe 3 0 11 4
.\modes.exe 3 12 13 4
~~~

经十四人引理修订的 q7 在包内保留主目录所需源码、local 输入表和关键说明，未复制其所有旁支文件。重建时可使用本机已装好的 NumPy、SymPy 和 python-flint，或把 python-flint 放在 _qa_q7/lib。Windows 上执行以下命令。该过程会在自己的 _qa_q7 中重建大矩阵并刷新 rebuild_q7.log，重做时应使用新的解压副本。

~~~powershell
Push-Location _qa_q7
.\build_all.cmd
Pop-Location
python -B -u rebuild_q7.py
python -B verify_results.py --q7
~~~

[原局部秩证明](../sphere/ranks.md) 说明输入行、列关系和各次必要条件的使用。[分支复算驱动](../../checks/holes/rebuild_q7.py) 直接读取原 run.py 的顺序。只有在已有完整前序中间文件时才可指定断点脚本名称续算。

