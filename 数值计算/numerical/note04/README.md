# 第 04 篇复算 · 边界上的部分和与聚点圆

[阅读学习笔记](../../../学习笔记/04-用Abel求和构造zeta的延拓.pdf)

在本目录运行以下命令。

~~~bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
python3 reproduce.py --out new-data
~~~

第二条只读核对 data 中的文件。第三条生成独立副本。直接运行 python3 reproduce.py 会更新本目录的 data。请使用普通 Python 模式，保留数值断言。

取 t = π/log 2。trajectory.csv 按 N 从 16 到 2048 排列，x、y 为原部分和的实部和虚部，u、v 为扣除显式项后的实部和虚部，error 为修正值到延拓值的距离。circle.tex 给出理论圆心和半径。以 70 位精度逐项求和，每逢 2 的幂用 Hurwitz ζ 函数交叉核对，并逐点检查尾项界。

这些计算供复核图表使用，不提供区间认证。
