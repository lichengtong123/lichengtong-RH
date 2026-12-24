# 第 03 篇复算 · 倍元公式与函数方程

[阅读学习笔记](../../../学习笔记/03-Gamma倍元公式的两种证明.pdf)

在本目录运行以下命令。

~~~bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
python3 reproduce.py --out new-data
~~~

第二条只读核对 data 中的文件。第三条生成独立副本。直接运行 python3 reproduce.py 会更新本目录的 data。请使用普通 Python 模式，保留数值断言。

grid.csv 保留 1200 个等距点，横坐标为 −2.45 + 4.95i/1199（i 从 0 到 1199）。pole 是极点，gap 是距极点不足 0.004 的非极点。后者仍参与 80 位精度的相对差检查。dup-data.csv 只用于绘图，两类点均以 nan 断线。横坐标和函数值分别保留至多 55 和 45 位有效数字。相对差在输出舍入前计算。

这些计算供复核图表使用，不提供区间认证。
