# 学习笔记第 27 篇　平方自由整数的比例和计数误差

在本目录运行以下命令。使用 Python 3.9 或更高版本的标准库即可。

```bash
python3 reproduce.py --check
```

`--check` 重新计算并逐文件比对 data 中的结果，不覆盖原文件。用 `python3 reproduce.py --out new-data` 可另存。无参数运行将更新 data 目录。

先划去各素数平方的倍数，逐个累加至一百万。再用 Möbius 有限和核对每个绘图点的计数，并检查误差不超过 D+x/D，其中 D 为 √x 的整数部分。

counts.csv 列出表 1 的六组计数与比例偏差。density.csv 记录图 2 的对数网格样本和表列点，error 列为计数减去主项，尚未除以 x。

[返回学习笔记](../../../学习笔记/README.md)
