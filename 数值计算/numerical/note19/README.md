# 第 19 篇图 1 复算

[《黎曼猜想在素数分布中的确切位置》](../../../学习笔记/19-黎曼猜想在素数分布中的确切位置.pdf)比较了素数计数误差、Schoenfeld 上界和平方根参照尺度。在本目录中运行以下命令。使用 Python 3.9 或更新版本，筛法数组约占 50 MB，运行时还需要临时空间。

~~~bash
python3 -m pip install mpmath
python3 reproduce.py --check
~~~

检查模式重算并逐行比对数据，遇到不一致时以非零状态退出。重建数据可运行以下命令。直接运行 `python3 reproduce.py`会覆盖本目录的 data 文件夹内同名 CSV。

~~~bash
python3 reproduce.py --out new-data
python3 reproduce.py --out new-data --check
~~~

| 文件 | 横坐标与计算方法 |
|---|---|
| dense-data.csv | 将 2657 × 10^(j/20) 取到最近整数，j 从 0 到 91。筛至 10⁸，计算这 92 个点的素数个数。 |
| oeis-data.csv | 10 的 4 至 22 次幂。程序内置 [OEIS A006880](https://oeis.org/A006880) 的计数，前 5 个点另用筛法核对。更大的点使用表值，不重新枚举素数。 |
| bound-data.csv | 在 2657 到 10²² 间按对数等距取 200 个点，取整后计算显式上界。 |

横坐标 x 保存为十进制整数。err 为 li(x) − π(x)，li 取 Cauchy 主值。bound 为 √x log(x)/(8π)，scale 为 √x/log(x)。程序以 60 位十进制工作精度求值，纵坐标输出 18 位有效数字。结果用于绘图与复算，采样点之间的连线不提供误差保证。

例如，x = 42110612 时 err 约为 496.324496。若先将横坐标舍入为 42110610，重新计算就会得到约 497.210574。
