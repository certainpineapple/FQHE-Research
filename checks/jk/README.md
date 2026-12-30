# JK 与单幂硬核投影的局部复算 · Local calculations for JK and one-factor HC

[专题 · Guide](../../JK.md) · [结论 · Statements](../../RESULTS.md) · [双语附录 · Proofs](../../supplement/README.md#jk01) · [公式标签 · Labels](locations.json) · [复核范围 · Scope](../../VERIFICATION.md)

## 复算的对象 · What these checks establish

这些程序计算证明所用的局部矩阵、留数、行列式和非零见证。以三层模型为例，局部检验只约束有限个相对角动量通道。第 XII 篇附录再证明子组约束、次数界与配对递推如何覆盖任意允许的闭壳。固定粒子数的边界检验只承担该步所需的逻辑作用。它们本身不给出热力学能隙。

The programs compute local matrices, residues, determinants and witnesses of nonvanishing. In the three-level problem a local test resolves only finitely many relative angular momenta. The appendix of Paper XII uses subgroup constraints, degree bounds and pairing to reach the stated closed shells. A boundary calculation enters only at the step that needs it. It gives no thermodynamic gap estimate on its own.

有理矩阵在模素数时须先保证分母可逆。非零子式给出特征零下的秩下界。要得到秩上界，仍须控制候选空间、构造核中向量或作精确消元。角度以度表示时的十进制数是近似值。等式和非零性以文中有理式或整数证书为准。

For a rational matrix, denominators must be invertible at the chosen prime. A nonzero minor modulo that prime gives a characteristic-zero rank lower bound. Upper bounds require control of the ambient space, explicit kernel vectors or exact elimination. Decimal angles are rounded. The rational expressions and integer witnesses in the proofs determine identities and nonvanishing.

## 运行 · Running the checks

在仓库根目录，使用开启断言的 Python。以下为复算所用版本。推荐独立虚拟环境。主程序逐个启动新的进程。省略组名会依次执行全部 17 组、49 个入口，部分矩阵计算耗时较长。

Run from the repository root with Python assertions enabled. The versions below were used with Python 3.12.10. A separate virtual environment is recommended. Each entry runs in a fresh process. Omitting the group name runs all 49 entries in 17 groups, including the slower matrix calculations.

```sh
python -m pip install numpy==1.26.4 sympy==1.14.0 python-flint==0.9.0 psutil==7.2.2
python -B checks/jk/verify.py --list
python -B checks/jk/verify.py two holes torus
python -B checks/jk/verify.py
```

| 入口组 · Group | 对应结论 · Results | 局部问题 · Local calculation |
|---|---|---|
| [two](two.py) | JK03, JK05–08 | 六体夹角、八人检验、双空位与密度波的边界项 · Six-body angle, eight-electron test, two vacancies and density-wave boundaries |
| [holes](holes/) | JK09–10 | 标记插值和七、八人联合检验 · Marked interpolation and joint tests on seven and eight particles |
| [torus](torus.py) | JK11 | 环面接触式、平移与配对读数 · Contacts, translations and pair evaluations on the torus |
| [three](three/) | JK12, JK16 | 正则性、路径、球面次数与独立性，另见 [paths](paths/) 和 [dimension](dimension/) · Regularity, paths, sphere degrees and independence |
| [span](span/) | JK13 | 三个目标态的公共约束、选择行 · Common constraints and selection among the three targets |
| [arcs](arcs/) | JK13, JK16 | 连续弧和端点的局部条件 · Local tests along the arcs and at the endpoints |
| [order](order/run.py), [nine](kernel/check_nine.py), [count](kernel/) | JK14 | 九体和十体约束、最小体数 · Nine- and ten-body conditions and minimal order |
| [switch](kernel/joint_uniform.py), [extend](kernel/verify_extend.py), [gate](kernel/verify_gate.py), [boot](kernel/verify_boot.py) | JK15 | 共同核、混合碰撞、配对递推的输入 · Common kernel, mixed collisions and inputs to the pairing argument |
| [angle](angle.py) | JK15 | 六体 M=26 两条支撑线的平面夹角 · Planar angle between the two six-electron M=26 support lines |
| [contacts](contacts.py) | JK14–15, JK18 | 局部接触、矩阵元与非零子式 · Contacts, matrix entries and nonzero minors |
| [poles](poles/) | JK17 | 共同微分处方的无极点条件 · Pole cancellation in the shared differential prescription |
| [four](four/) | JK18 | 四层的竞争态、九体方向 · Competing four-level states and the nine-particle direction |

复查 JK15 时，可单独运行 `python -B checks/jk/verify.py gate boot`。[四、五中心检验](kernel/verify_gate.py)保留三电子零次的全部参数。[另一组检验](kernel/verify_boot.py)先复算同置前后的秩，包括六人十三次叠加总导数行的例外，再在不超过三个中心时证明五人下界。四中心的后续加强要等附录用配对计数排除零次以后才能使用。

For JK15, run `python -B checks/jk/verify.py gate boot`. The [four- and five-center tests](kernel/verify_gate.py) keep every parameter at order zero for three electrons. The [next calculation](kernel/verify_boot.py) starts with the ranks before and after fusion, including the total derivative at degree 13 for six particles. It then bounds the five-particle order using at most three centers. The stronger four-center test applies only after the pairing argument in the appendix rules out order zero.

第 XII 篇用 [angle.py](angle.py) 的相位约定。对同一条六体支撑线，[contacts.py](contacts.py) 使用相反的 JK 整体符号。将其第二个分量乘以 −1，两个程序在文中所取坐标上给出相同的系数。Gram 矩阵的非对角元随之变号，夹角及其正弦平方不变。

Paper XII uses the phase convention of [angle.py](angle.py). In [contacts.py](contacts.py) the JK vector on the same six-electron support line carries the opposite overall sign. Reversing the second component reproduces the coefficients at the two coordinates in the paper. This flips the off-diagonal Gram entry and preserves the angle and its squared sine.

[运行器](verify.py)列出每个组名下的完整入口。共享模块保留在 [kernel](kernel/) 内，须保留目录结构。[order](order/run.py) 内部顺次核查六个子程序。运行期间任一断言失败都会返回错误。实际运行通过只表示这些计算完成，JK01–JK18 的一般性命题和各自假设请查双语正文及证明。

The [runner](verify.py) lists every entry for each group. Keep the directory structure intact for the modules in [kernel](kernel/). The [order](order/run.py) entry runs six subprograms. An assertion failure produces a nonzero exit status. A successful run certifies the listed calculations. The bilingual statements and proofs specify the general claims and their hypotheses for JK01–JK18.
