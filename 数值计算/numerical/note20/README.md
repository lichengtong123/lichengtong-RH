# 学习笔记第 20 篇　余弦多项式与自由区宽度

在本目录运行以下命令。

```bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
```

`--check` 重新计算并逐文件核对 data 目录，保留原文件。用 `python3 reproduce.py --out new-data` 可另存结果。无参数执行会更新 data 目录。

先看输出的最优参数 c 和二次门槛 R₂，再对照第 6 节的导数符号证明。optimization.csv 给出图 4 的 601 个参数点。width.csv 按对数高度取 241 点，生成图 3 的五条宽度曲线。

程序也核对图 2 的临界点。三至八次的最优值取自笔记所引 Tan 的结果，只计算相应门槛。已发表常数和预印本常数用于比较，曲线不证明自由区成立。

[返回学习笔记](../../../学习笔记/README.md)
