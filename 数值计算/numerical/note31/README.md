# 第 31 篇　对数积分的两种归一化

[阅读笔记](../../../学习笔记/31-对数积分的两种归一化.pdf) · [复算程序](reproduce.py) · [依赖](requirements.txt)

先读第 1、2、7 节。精读第 3 节时对照正文定理 14.6.3 和附录 I 定理 I.5.1，再看第 4–6 节的复分支与取和次序。改变积分下限的影响可对读第 05 篇，估计截断余项可对读第 28 篇。

在本目录运行，建议使用 Python 3.11。

```sh
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
```

`--check` 只读核对六份 CSV。单独下载程序和依赖时，可运行 `python3 reproduce.py --out new-data` 另存结果。无参数运行会重建程序所在目录的 data 文件夹内的六份数据。请保留 Python 断言。

| 数据 | 对读与核对方法 |
|---|---|
| [constants.csv](data/constants.csv) | 第 2、3 节。li(2) 用级数复核。C、Ca、Cb 依次对应原式、只改变主项下限、同时改变零点项下限。S_limit 为图 1 的虚线。 |
| [sum-li2rho.csv](data/sum-li2rho.csv) | 图 1。逐对累加前 1500 对零点在 x=2 的贡献。记录前 200 对，此后每 3 对记录一次。 |
| [branches.csv](data/branches.csv) | 第 4 节三种读法的实部和虚部，k 表示折回圈数。mean 是第 6 节的角平均 c(x)。 |
| [branch-data.csv](data/branch-data.csv) | 图 2。ReEi、ImEi 对应 A，Reli、Imli 对应 B。在割线上用 nan 断开 B 的曲线。 |
| [jumps.csv](data/jumps.csv) | 图 2 的 11 个割线位置与跃变的虚部。此处 k 是穿越次数，偶数次跃变的虚部为 −2π。 |
| [partial10.csv](data/partial10.csv) | 第 6 节。比较 x=10 时前 10、50、100、200 对零点的两种部分和。 |

## 读者可以自行检验什么

取 w = ρ log x。A 沿水平射线计算 −E₁(−w)，B 先把 w 折回主值带再用同一函数，C 直接调用库函数 ei。对表列上半平面的输入，C 与 A 相差 πi。B 的实部也可能改变。试比较 x=10、N=200 时 A 和 B 的部分和，再解释为什么增加项数无法修正分支选择。

FLINT 在 160 位二进制精度下求零点，取虚部中点交给 mpmath，以 35 位十进制工作精度计算。输出是数值对照，不提供截断误差的严格证明。原笔记中各表的工作精度指原计算，本程序另行复核。
