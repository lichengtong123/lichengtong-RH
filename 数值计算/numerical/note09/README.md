# 第 09 篇复算 · 素数计数与生成函数的两组反演、Mertens 常数

[阅读学习笔记](../../../学习笔记/09-从Euler乘积到素数zeta函数.pdf)

进入本目录后运行以下命令。

~~~bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
python3 reproduce.py --out new-data
~~~

第二条命令重算并逐文件比对 data，第三条另存副本。直接运行 python3 reproduce.py 会更新 data 目录。请保留 Python 的数值断言。

P-data.csv 以 d = s − 1 为横坐标，保留至多 24 位有效数字。以 60 位工作精度计算到 k = 160，核对 mpmath 的 primezeta 与 mertens。approx 为渐近主项加常数。recip-data.csv 用奇数筛统计至一亿的全部 5,761,455 个素数，倒数用双精度分段累加，输出 71 个对数等距点。复算约需 100 MB 可用内存。

这些实验用于核对图表，不提供区间认证。
