# 数值计算

书中数值表格与数据图的源程序、参数文件和生成数据。书中写作“资源仓库‘数值计算’目录下的 `dat`”“`numerical/ch19`”等，指的就是本目录下的两个子目录。

## 目录

| 路径 | 内容 | 对应章节 |
|------|------|----------|
| `numerical/ch19/` | 第 19 章数值实验（计算版本 v2.0）：源程序 `reproduce.py`、参数 `config.json`、测试 `test_reproduce.py`、依赖 `requirements.txt`，以及 `results/` 中的零点区间、逐点包络、统计与核验输出 | 第 19 章 |
| `numerical/ch2/reproduce_comparison.py` | 重算第 2 章 π(x)、Li(x)、x/log x 的对照数据 | 第 2 章 |
| `dat/pi_x_comparison.dat` | 第 2 章对照图数据 | 第 2 章 |
| `dat/li_real_a.dat`、`dat/li_real_b.dat` | 第 13 章 li 的实部曲线数据 | 第 13 章 |
| `dat/riemann_data.dat`、`dat/fourier_data.dat` 及 `generate_ch18_*.py` | 第 18 章两幅对照图的数据与生成程序 | 第 18 章 |
| `dat/riemann_data_{20,60,200,500}.dat`、`dat/ch19-*-rows.tex` | 第 19 章数据图与表格行，由 `reproduce.py` 生成 | 第 19 章 |
| [numerical/note03/](numerical/note03/) | 倍元公式与函数方程 | 学习笔记第 03 篇 |
| [numerical/note04/](numerical/note04/) | 边界上的部分和与聚点圆 | 学习笔记第 04 篇 |
| [numerical/note05/](numerical/note05/) | 渐近展开与两种对数积分的截断 | 学习笔记第 05 篇 |
| [numerical/note07/](numerical/note07/) | 几何和、共振与不等距频率的平均相消 | 学习笔记第 07 篇 |
| [numerical/note08/](numerical/note08/) | 复算积分前后的零点和与误差，核对习题 14.4 | 学习笔记第 08 篇 |
| [numerical/note09/](numerical/note09/) | 素数计数与生成函数的两组反演、Mertens 常数 | 学习笔记第 09 篇 |
| [numerical/note11/](numerical/note11/) | 解析延拓、光滑截断与单值正则化 | 学习笔记第 11 篇 |
| [numerical/note16/](numerical/note16/) | 两种精度的区间认证、变号计数及 Turing 检验 | 学习笔记第 16 篇 |
| [numerical/note17/](numerical/note17/) | 比较 Fourier 部分和与零点截断，改变采样步长和频宽 | 学习笔记第 17 篇 |
| [numerical/note19/](numerical/note19/) | 图 1 的复算程序及三份 CSV，比较素数计数误差、显式上界与参照尺度 | 学习笔记第 19 篇 |
| [numerical/note20/](numerical/note20/) | 余弦多项式与自由区宽度 | 学习笔记第 20 篇 |
| [numerical/note22/](numerical/note22/) | Ξ 的积分、导数与 Hardy 函数 | 学习笔记第 22 篇 |
| [numerical/note23/](numerical/note23/) | 素数计数误差与共轭零点的贡献 | 学习笔记第 23 篇 |
| [numerical/note26/](numerical/note26/) | 加权抽样与素因子指数分布 | 学习笔记第 26 篇 |
| [numerical/note27/](numerical/note27/) | 平方自由整数的比例和计数误差 | 学习笔记第 27 篇 |
| [numerical/note29/](numerical/note29/) | Hardy 函数的平均值、振荡与驻点 | 学习笔记第 29 篇 |
| `numerical/note30/stepanov_check.py`、`结果.txt` | 学习笔记第 30 篇的数值核对：解出 Stepanov 辅助多项式并检验重数，比较点数上界；仅用 Python 标准库 | 学习笔记第 30 篇；附录 H |
| [numerical/note31/](numerical/note31/) | 对数积分归一化、复分支与零点截断，两幅图和数值表 | 学习笔记第 31 篇 |
| [函数数值计算的常用软件.md](函数数值计算的常用软件.md) | ζ 函数数值计算可用的软件与库（mpmath、Arb/FLINT、PARI/GP 等） | 第 19 章 |

`dat/` 中另有 `pnt_data*.dat`、`riemann_data_{40,100}.dat`，是早期版本留下的数据，书中现已不用，保留供对照。`numerical/ch19/results/legacy/` 同理。

## 运行

在本目录（`数值计算/`）下执行，建议使用 Python 3.11。各专题的依赖见对应目录，按需选择命令。第 16、31 篇均使用 python-flint，请保留 Python 断言。

```sh
python3 -m pip install -r numerical/ch19/requirements.txt
python3 numerical/ch19/reproduce.py                    # 重建 dat/ 中第 19 章的数据与表格行
python3 -m unittest discover -s numerical/ch19 -v      # 运行测试
python3 numerical/ch19/reproduce.py --verify-artifacts # 核对输出文件的 SHA-256 摘要
python3 numerical/ch2/reproduce_comparison.py          # 重算第 2 章对照数据
python3 dat/generate_ch18_riemann.py                   # 第 18 章（读取 numerical/ch19/results/zeros.json）
python3 dat/generate_ch18_fourier.py
python3 numerical/note03/reproduce.py --check         # 第 03 篇，依赖见对应目录
python3 numerical/note04/reproduce.py --check         # 第 04 篇，依赖见对应目录
python3 numerical/note05/reproduce.py --check         # 第 05 篇，依赖见对应目录
python3 numerical/note07/reproduce.py --check         # 第 07 篇，依赖见对应目录
python3 numerical/note08/reproduce.py --check         # 第 08 篇，依赖见对应目录
python3 numerical/note09/reproduce.py --check         # 第 09 篇，依赖见对应目录
python3 numerical/note11/reproduce.py --check         # 第 11 篇，依赖见对应目录
python3 -m pip install -r numerical/note16/requirements.txt
python3 numerical/note16/认证示例.py                  # 两次精度下核对证书
python3 numerical/note17/reproduce.py --check         # 第 17 篇，依赖见对应目录
python3 numerical/note19/reproduce.py --check         # 比对第 19 篇图 1 的三份数据
python3 numerical/note20/reproduce.py --check         # 余弦多项式与自由区宽度
python3 numerical/note22/reproduce.py --check         # Ξ 的积分、导数与 Hardy 函数
python3 numerical/note23/reproduce.py --check         # 素数计数误差与共轭零点的贡献
python3 numerical/note26/reproduce.py --check         # 加权抽样与素因子指数分布
python3 numerical/note27/reproduce.py --check         # 平方自由整数的比例和计数误差
python3 numerical/note29/reproduce.py --check         # Hardy 函数的平均值、振荡与驻点
python3 numerical/note30/stepanov_check.py           # 学习笔记第 30 篇的数值核对（几秒）
python3 -m pip install -r numerical/note31/requirements.txt
python3 numerical/note31/reproduce.py --check         # 核对常数、分支、部分和及图形数据
```

程序按自身位置解析路径，因此 `dat/` 与 `numerical/` 须保持并列。参数、运行环境与耗时记录在 `numerical/ch19/results/manifest.json` 中。

**运行前注意：**请保留仓库原有的 `dat/` 目录。重建命令会覆盖其中相应的数据文件、表格行，以及 `numerical/ch19/results/` 中的核验输出；需要比较旧结果时，应在仓库副本中运行。测试与 `--verify-artifacts` 不重建这些产物。计算版本 v2.0 初建于书稿 10-19 版；2026-11-08 复核：测试与 `--verify-artifacts` 全部通过，第 2、18 章数据重算后逐字节一致，第 19 章 C 版正文与表格中的数值均与本目录产物相符；后续审阅稿（至 2026-11-22）未改动第 2、13、18、19 章数据与表格，故本版本继续适用；运行耗时会随机器变化，产物哈希只用于核对版本一致性，不代替数学认证。

## 核验的范围

`numerical/ch19/README.md`（英文）逐条说明了哪些结果有严格的区间包络、哪些只是取整后的中点值。要点如下：

- 零点由 FLINT 给出，脚本在每个零点两侧验证实函数 Ξ 变号，并与 FLINT 给出的计数 N(T) 对照，从而确认所用高度以下零点完整且为单零点。这不是 RH 的证明。
- 有限和以 160 位球算术计算，在有理网格点上给出严格包络；`.dat` 绘图文件中是取整后的中点值。
- 网格统计只针对 3001 个采样点，不声称连续区间上的上确界。
