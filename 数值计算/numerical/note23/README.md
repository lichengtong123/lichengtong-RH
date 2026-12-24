# 学习笔记第 23 篇　素数计数误差与共轭零点的贡献

在本目录运行以下命令。

```bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
```

`--check` 重新计算并逐文件核对 data 目录，保留原文件。用 `python3 reproduce.py --out new-data` 可另存结果。无参数执行会更新 data 目录。

ratio-data.csv 取 [Fungrim 的素数计数表](https://www.fungrim.org/entry/5404ce/) 中前 22 个正整数指数对应的已知计数。程序没有重新筛数。用 50 位与 80 位工作精度核对从 2 起算的对数积分，计算两种比值和绝对、相对误差。

pair-data.csv 在 log₁₀ x 从 1 到 8 的区间取 3,000 点，以复幂和余弦两种写法核对图 2。实部 0.8 只是假想比较值。绘图时振荡线使用全部样本，包络线每 8 点取一点。图 3 的柱高直接由定义给出。

[返回学习笔记](../../../学习笔记/README.md)
