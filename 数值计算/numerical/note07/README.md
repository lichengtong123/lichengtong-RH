# 第 07 篇复算 · 几何和、共振与不等距频率的平均相消

[阅读学习笔记](../../../学习笔记/07-振荡相消能带来多大改善.pdf)

进入本目录后运行以下命令。

~~~bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
python3 reproduce.py --out new-data
~~~

第二条命令重算并逐文件比对 data，第三条另存副本。直接运行 python3 reproduce.py 会更新 data 目录。请保留 Python 的数值断言。

图 1 用复指数求和与三角函数闭式核对两种角度下的 80 个项数。图 2 的 oscillation.csv 用前三个正虚部和单位系数，按 0.01 的步长从 0 到 10 取样。modulus 为振幅，mean 为平方模平均值，原点采用极限 9。以 50 位工作精度直接积分核对 U = 1、4、10。

这些实验用于核对图表，不提供区间认证。
