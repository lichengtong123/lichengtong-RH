# 学习笔记第 08 篇复算

在本目录打开终端，建议使用 Python 3.11 和独立虚拟环境。

~~~bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
python3 reproduce.py --bits 224 --out new-data
python3 reproduce.py --check --out new-data
~~~

第二条命令重新计算并核对 data 中的 CSV，不会写入文件。第三条命令提高 FLINT 工作精度，另存到 new-data。第四条命令以默认 160 位核对该副本。单独运行 python3 reproduce.py 会重建 data 中的文件。每次运行都重新生成零点，无需缓存。

零点由 FLINT 求出，随后转换为双精度复数。CSV 保留 17 位有效数字以便还原双精度值。检查容差为相对 2×10⁻¹⁰、绝对 2×10⁻¹¹。提高零点工作精度不会改变后续双精度求和的性质。结果供数值复核使用，不提供区间认证。

## [积分计数函数的显式公式与零点和的收敛](../../../学习笔记/08-积分计数函数的显式公式.pdf)

| 文件 | 对照内容 |
|---|---|
| abs-data.csv | 图 1 的 23 个截断位置。gamma 为第 K 个正纵坐标，s1 和 s2 分别累加 2/ρ 和 2/[ρ(ρ+1)] 的模。 |
| psi-data.csv、psi1-data.csv | 图 2 的 700 个等距点。ex 为直接求和后减去非零点项的值，k10 与 k50 为相应截断值。 |
| psi-exact.csv | 图 2 左图灰线。素数幂处同一横坐标的两行分别给出左极限与右极限。竖线只标示跳跃。 |
| errors.csv | integrated 为 0 表示积分前，为 1 表示积分后。rms 和 maxabs 只用上述 700 点计算。 |

网格从 2.02 到 30，包括两端。程序按素数幂分别累加 log p 与 (x−pᵏ)log p。积分后平凡零点和采用笔记第 4.3 节的闭式。另在 x=20 核对习题 14.4 的 10、100、1000 对零点结果。
