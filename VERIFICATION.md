# 核验与复算 · Verification

[Overview](README.md) · [贡献说明](AI_CONTRIBUTIONS.md)

## 首版核验

正文是解析研究稿。以下六个脚本已经运行通过，使用 Python 3.12 和 SymPy 1.14.0。有限算例只用来检查推导。任何一个脚本的成功退出都不能代替一般性证明。

| 文件 | 核对内容 |
|---|---|
| [six_symbolic.py](checks/six_symbolic.py) | I 的六体测量列向量叉积与式 (22) 的法向量 |
| [verify_jain_cusp.py](checks/verify_jain_cusp.py) | I 的几何恒等式与小尺寸算术交叉检验 |
| [contact.py](checks/contact.py) | II 单空穴证明中六元次数 18 的平移核及三个系数 |
| [poles.py](checks/poles.py) | III 两极极限中的平面矩阵 |
| [contact_check.py](checks/contact_check.py) | III 以接触积分独立求得同一有理数，检验线性方程 |
| [tail.py](checks/tail.py) | III 的五体尾部界，输出 checks/tail.csv |

从仓库根目录依次运行，保留 Python 断言。

```sh
python -m pip install sympy==1.14.0
python -B checks/six_symbolic.py
python -B checks/verify_jain_cusp.py
python -B checks/contact.py
python -B checks/poles.py
python -B checks/contact_check.py
python -B checks/tail.py
```

III 中两种方法都得到 54130344250743 / 935358180945625。大角动量结论使用正文的单调包络估计，CSV 中逐行列出的值仅供复算。

## 阅读与编译

正文 Markdown 是排版源。使用已安装 ctex、amsmath、mathrsfs 和中文字体的 XeLaTeX，执行 `python -B checks/build.py` 生成三份带书签 PDF。脚本只处理本辑现有的 Markdown 语法。首版抽查每篇首页、内页和末页，并检查公式排版警告及作者元数据。

The scripts check selected algebraic identities and exact arithmetic. The general dimension bound, cross-flux argument, injectivity and asymptotic estimates require review of the proofs. The collection has no whole-paper formal verification.