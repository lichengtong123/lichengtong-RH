# 学习笔记第 26 篇　加权抽样与素因子指数分布

在本目录运行以下命令。使用 Python 3.9 或更高版本的标准库即可。

```bash
python3 reproduce.py --check
```

`--check` 重新计算并逐文件比对 data 中的结果，不覆盖原文件。用 `python3 reproduce.py --out new-data` 可另存。无参数运行将更新 data 目录。

weights.csv 给出前 20 个整数的权重，m3 列只保留 3 的倍数。图外仍有 3 的倍数，不能只加图内蓝柱就得到 1/9。

product.csv 依次使用前 100 个素数，最后一个是 541。exponents.csv 比较素数 2 与 3 的指数分布。脚本还核对前四项加上尾部的概率是否为 1。

[返回学习笔记](../../../学习笔记/README.md)
