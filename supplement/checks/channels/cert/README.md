# 复算与数据格式

## 最短路径

在本目录中使用启用断言的 Python 3.12。以下命令只需标准库。

    python quick.py
    python contact.py --test
    python contact.py 4 6 1 23 12 --file rows56.json
    python contact.py 9 72 1 16 9 --file rows59.json --brief
    python contact.py 10 95 1 23 12 --file old_rows.json.gz --brief

第一条核对已保存子式和判别式，重算四个磁通多项式的两组最大公因式，并检查 129、64、59、56 行表之间的逐行关系、各磁通截断、3882 个角动量块的权数、下降不等式和十二人反例的整数值。它只验证所给数据上的算术。接触导数程序先读整数行，取球面最高权投影，去掉统一比例，严格计算球面 Riesz 平方范数。最后一例是原两项等核表在十体 95 次的第一行。若要完整输出闭壳专用模型第一条十体导数并核对全部后裔，可运行

    python contact.py 10 95 1 23 12 --file rows56.json --out sample56.json.gz
    python contact_check.py sample56.json.gz

两张闭壳行表分别为 [rows56.json](rows56.json) 和 [rows59.json](rows59.json)。其中三个十体方向与中间的 [rows64.json](rows64.json) 完全相同。要重算两个尺寸全部导数和球面范数，在标准库环境中运行

    python shell_check.py

该步逐行比对或生成 [shell_9.json.gz](shell_9.json.gz) 和 [shell_12.json.gz](shell_12.json.gz)。9 人文件中九体 \(m=72\) 的第 1、2、3 行，分别对应 [rows129.json](rows129.json) 同一块内的第 3、7、8 行。物理上不生效的整块不在接触文件内。输出包含大整数。建议保留压缩形式，读取算法见第 6 篇（原稿附件）。若只是使用已有矩阵，不必重新编译。下列两条命令需 NumPy 和 python-flint。第二条可反复使用 --label 追加标号。

    python blocks.py 10 23 94 --out block94.json.gz
    python blocks.py 10 23 95 --label 0,1,3,5,8,9,15,17,18,19 --label 0,2,5,7,8,9,12,13,17,22 --out block95.json.gz

## 完整复算

本地复算使用 Windows x64、CPython 3.12、NumPy 1.26.4、SymPy 1.14.0、python-flint 0.9.0 与 Visual Studio 2022 的 x64 C++ 编译器。程序使用精确秩、有限域、整数回代和有理运算。若要安装对应 Python 依赖，可在单独环境中执行

    python -m pip install numpy==1.26.4 sympy==1.14.0 python-flint==0.9.0

建议把包解压到空目录。进入 cert，使用 x64 Native Tools 命令行，或让 build.cmd 在常用的 BuildTools 路径查找编译器。PowerShell 中运行

    .\build.cmd
    python -u rebuild.py

编译只生成本地库和原稿的证书程序。避免使用 Python 的 -O 选项。完整复算会写中间矩阵、覆盖运行记录并检查已存在的正式行表。不要在同一目录并发运行两个重建进程。若要只从源文件出发，可在空目录复制本层所有正式 .py、.cpp、.cmd 和 samples.json，以及 ref 中的 .py、.cpp、.cmd、.csv、.json 和 local 子目录内的输入文件。其余正式 .json、.npz、.gz、.csv 及所有编译产物由重建程序生成。每个步骤按返回码和断言判定，运行时间随设备负载变化。

执行指定阶段的例子如下。只有输入已就绪时才可跳过它的上游步骤。

    python -u rebuild.py rows original active choose nine
    python -u rebuild.py columns gram blocks nested old_contact
    python -u rebuild.py reference high6 closed polynomial
    python -u rebuild.py restore restore6 shell arithmetic

|阶段|核验内容|记录|
|:---|:---|:---|
|rows|逐体最高权、整数行、有限上限和全部真子组强化|local.log（原稿附件）|
|original, active|原核例外档、低体表的嵌套子集|original.log（原稿附件）、active.log（原稿附件）|
|choose, nine|十体三行的有理构造和 9 维合并核|select64.log（原稿附件）、nine.log（原稿附件）|
|contacts, ladder|接触通式核对及一个完整 41 级多重态|contacts.log（原稿附件）、[contact64.log](contact64.log)|
|columns, gram, blocks|允许列的整数重构、Gram 矩阵、逐块秩及矩阵元|[allowed.log](allowed.log)、[grams.log](grams.log)、[blocks.log](blocks.log)|
|nested, old_contact|所有磁通通用的原核最少行与接触检验|[old_rows.log](old_rows.log)、old_contact.log（原稿附件）|
|charged|额外一个磁通的边界归约和反例|[charged.log](charged.log)|
|reference, high6|共同引理所用原稿程序及额外的五人三中心 6 次|[replay_all.log](replay_all.log)、[high6.log](high6.log)|
|closed, polynomial|十至十三人的补全、39 阶子式、全部物理磁通判据|[full64.log](full64.log)、polynomial.log（原稿附件）|
|restore|九人合并、十人 91 和 92 次磁通消元、十二人 138 次、两张闭壳表|[restore.log](restore.log)、[子式](restore_minors.json)|
|restore6|磁通 30 下的十三人 166 次共同补全|[restore6.log](restore6.log)|
|shell|九人 31 行、十二人 56 行的导数、球面范数和各块秩|[shell.log](shell.log)|
|arithmetic|已给小证书的标准库复核|quick.log（原稿附件）|

编译记录（原稿附件） 和 [重建总记录](rebuild.log) 给出本次复算结果。复算在空目录中分两段完成。第一段从源文件生成全部共同输入并验证至 64 行中间模型，第二段沿用第一段刚生成的输入，加入第 7 篇的源文件及扩展核验，运行 restore、restore6、shell、arithmetic。未复制旧的结果表或中间缓存作为输入。两段均通过。[比对记录](compare.log) 确认 117 个源文件及固定输入与复算副本逐字节相同，18 份重建结果全部一致。普通文件按字节核对，gzip 按解压后的字节核对，NPZ 核对数组名、类型、形状和全部元素。压缩包内的 SHA256SUMS.txt 列出每份交付文件的 SHA-256。本目录发布的上述记录采用便于阅读的文件名。新运行的逐阶段记录命名为 verify_阶段名.log，原稿详细输出为 replay.log。每次执行 rebuild.py 只保留本次所选阶段的总记录，若分段运行可先自行留存前一段记录。closed64.py 使用新的临时目录计算大矩阵，--compact 模式只从 small64.npz 重新构造小矩阵及判别式。

## 文件来源和证据界限

ref 是从用户提供的三层项目材料复制的公共证明输入和对照稿。其中 83 个正式输入文件逐字节匹配 Jain37_q7.zip，原压缩包 SHA-256 为 84a579401a9f7fac6a929a9aaead99e38b1b02ec938f207b7fcc3ac086b327af。另参照 Jain_B_channels.zip 的旋转平均笔记和十体秩证书，该包 SHA-256 为 3b9e26502fae0784b4662efee745502278c9a97bb71b08a29ad497a6057d764f。ref 内的 README、脚本及公式编号按原来语境解释。这里只收录本分支用到的输入及相邻源文件，未收录原包内全部延伸问题和网页。运行本层 replay.py 会执行 base、disk_verify、pair、check11、check12、prepare、test、lall、t163、build、get、tail、mixed、top、extra9、audit。本层不采用强模型的 92 阶子式替代三行模型的 39 阶子式。

samples.json 只作候选取样、预期维数和行列式标签清单。秩下界由直接整数系数和非零子式取得，秩上界由必需的局部方程与真子组关系给出。用模零空间作候选上界和用模列作真实生成元的区别，见第 5 篇（原稿附件）。并非每个候选都能延拓到物理波函数。数值小数只用于展示矩阵元，没有参与零度或唯一性的判断。
