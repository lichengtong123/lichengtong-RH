# 学习笔记第 22 篇　Ξ 的积分、导数与 Hardy 函数

在本目录运行以下命令。

```bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
```

`--check` 重新计算并逐文件核对 data 目录，保留原文件。用 `python3 reproduce.py --out new-data` 可另存结果。无参数执行会更新 data 目录。

程序用积分和原点导数核对前四个偶次系数，计算二次 Jensen 多项式所需的差值，并在三个位置比较 Ξ 的两种求值。积分取 0 至 3，级数取前 8 项。两种算法的数值吻合不能代替严格的截断误差证明。

hardy.csv 包含从 0 到 50、步长为 0.25 的 201 个函数值。zeros.csv 给出前十个零点的近似位置。程序在舍入前检查残差。图 1 用于观察变号，完整性认证另见第 16 篇。

[返回学习笔记](../../../学习笔记/README.md)
