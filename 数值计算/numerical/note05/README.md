# 第 05 篇复算 · 渐近展开与两种对数积分的截断

[阅读学习笔记](../../../学习笔记/05-渐近级数为什么越加越不准确.pdf)

在本目录运行以下命令。

~~~bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
python3 reproduce.py --out new-data
~~~

第二条只读核对 data 中的文件。第三条生成独立副本。直接运行 python3 reproduce.py 会更新本目录的 data。请使用普通 Python 模式，保留数值断言。

truncation-data.csv 与 truncation-summary.tex 对应交错模型的图和摘要。comparison.csv 比较 x = 10⁶ 时前 N 项之和减去 li 和 Li 的有符号误差，末列为正的下限常数 C_N。comparison.tex 提取第 11 至 14 行用于排版。两组实验均按 80 位和 120 位精度交叉复算，两种误差均以绝对值选取最小点。

这些计算供复核图表使用，不提供区间认证。
