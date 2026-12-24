# 学习笔记第 17 篇复算

在本目录打开终端，建议使用 Python 3.11 和独立虚拟环境。

~~~bash
python3 -m pip install -r requirements.txt
python3 reproduce.py --check
python3 reproduce.py --bits 224 --out new-data
python3 reproduce.py --check --out new-data
~~~

第二条命令重新计算并核对 data 中的 CSV，不会写入文件。第三条命令提高 FLINT 工作精度，另存到 new-data。第四条命令以默认 160 位核对该副本。单独运行 python3 reproduce.py 会重建 data 中的文件。每次运行都重新生成零点，无需缓存。

零点由 FLINT 求出，随后转换为双精度复数。CSV 保留 17 位有效数字以便还原双精度值。检查容差为相对 2×10⁻¹⁰、绝对 2×10⁻¹¹。提高零点工作精度不会改变后续双精度求和的性质。结果供数值复核使用，不提供区间认证。

## [Fourier 部分和与零点截断](../../../学习笔记/17-Fourier逼近与零点逼近的比较.pdf)

| 文件 | 对照内容 |
|---|---|
| comparison.csv | 第 1 节。a=b=0 表示零点截断，order 为 K。其他行为周期区间 [a,b) 的 N 阶 Fourier 部分和。 |
| sampling.csv | 图 2 左。step 为步长，count 为点数。first 是 K 从 1 到 400 中首次达到或优于同一网格 F100 均方根误差的 K，若无则记 −1。 |
| bandwidth.csv | 图 2 右。N 取 100(b−a)/30 的最近整数，omega 为最高角频率。原固定 N=100 组见 comparison.csv。 |

在 [13,35] 上用整数格点除以 200 得到最细网格，再等距抽样。rms 包含跳点的左右平均值。maxfar 是距全部素数幂至少 0.5 的 260 个粗网格点上的最大绝对误差。周期系数利用笔记第 2 节的锯齿展开计算，接缝的跳跃量取所有内部跳跃量之和的相反数。

显式公式取共轭对的实部，用 SciPy 求 Ei。尾积分按 1/(t²−1) 展开为几何级数后逐项积分，取前 10 项。由 |Ei(−v)| ≤ exp(−v)/v，余项至多为 x⁻²²/[22 log(x)(1−x⁻²)]，在 x≥13 时小于 10⁻²⁵。

终端另列自由系数拟合诊断。各列依次为 K、相对奇异值阈值、数值秩、列数、最大与最小奇异值之比、均方根与远离跳点最大误差。None 采用 NumPy 默认阈值。矩阵接近秩亏，不同线性代数库的诊断量可能不同，未用来判定原表是否通过。
