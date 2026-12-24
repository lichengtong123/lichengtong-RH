# 第 11 篇复算 · 解析延拓、光滑截断与单值正则化

[阅读学习笔记](../../../学习笔记/11-自然数之和与负十二分之一.pdf)

进入本目录后运行以下命令。

~~~bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
python3 reproduce.py --out new-data
~~~

第二条命令重算并逐文件比对 data，第三条另存副本。直接运行 python3 reproduce.py 会更新 data 目录。请保留 Python 的数值断言。

以 60 位工作精度核对光滑权重 χ。weights-data.csv 和 eta-curve.csv 对应图 1 的整数柱和连续曲线，后者保留原文件名。constant-data.csv 的 smooth 是扣除主项后的差，S 是未扣除主项的加权和。scaled.tex 对应第 4.4 节数值表，放大前使用未舍入的数据。程序另以指数积分核对主项系数，并检查常数列的偏差。

这些实验用于核对图表，不提供区间认证。
