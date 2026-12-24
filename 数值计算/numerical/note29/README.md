# 学习笔记第 29 篇　Hardy 函数的平均值、振荡与驻点

在本目录运行以下命令。需要 NumPy 和 SciPy。

```bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
```

`--check` 重新计算并逐文件比对 data 中的结果，不覆盖原文件。用 `python3 reproduce.py --out new-data` 可另存。无参数运行将更新 data 目录。

脚本用 NumPy 与 SciPy 双精度运算。它用 Euler–Maclaurin 展开计算临界线上的 ζ，取 N=T+50 和 20 项修正，再用 loggamma 计算相位。与原表的 Arb 中点算法独立。初次运行可先看 table.csv，再比较 steps.csv。

- table.csv 给出步长 0.01 的三个积分、比较尺度及采样变号次数。
- steps.csv 按 0.02、0.01、0.005、0.0025 四种步长做复合 Simpson 积分。T=3000 时，把 0.01 加倍，绝对值积分变化约 0.028249。
- curve.csv 使用 T=1000 的结果，每隔 0.5 保存累积积分，图 1 上图每五行取一点，下图使用全部样本。
- phase.csv 用 digamma 计算相位导数，再减去 log n。图 2 竖线表示各项进入主和的位置。

步长对照用于检查稳定性。程序没有给出严格的舍入与截断误差界，采样变号次数也不认证零点总数。不同平台的末位可能略有差异，本次核对使用 NumPy 1.24.4、SciPy 1.10.1。

[返回学习笔记](../../../学习笔记/README.md)
