# 勘误与更新

本页记录《素数计数与黎曼猜想：ζ 函数、零点与显式公式》的勘误，以及第 22 章所说“后续更新在配套资源仓库中说明”的内容。各条按日期排列，新条目加在表尾。

## 一、勘误

书中确认有误的地方在此列出。位置以书稿版本、页码及章节、定理、公式编号为准。

| 版本 | 位置 | 原文 | 改为 | 确认日期 |
|------|------|------|------|----------|
| — | — | — | — | — |

截至 2026 年 11 月 26 日，尚无已确认的勘误。

## 二、第 22 章前沿文献与纪录的更新

第 22 章的前沿文献选取截至 **2026 年 10 月 27 日**，另补记 2026 年 11 月 20 日公布的黎曼猜想形式化证明及其核验（状态记录至 11 月 26 日，见第 22.6.3 节），章末表（纪录与预印本一览）中各条以所列版本为准。此后的变化在此补充，包括：

- 数值纪录的更新（零点验证高度、零点比例、零点自由区常数等）；
- 表中预印本的状态变化（正式发表、修订、撤回，或发现错误）；
- 与第 22 章所讨论问题直接相关的新结果。

新纪录不改变正文对方法及其逻辑位置的说明。每条只收有公开出处可查的内容，并注明出处与对应的书中位置。

| 日期 | 类别 | 内容与出处 | 书中位置 | 说明 |
|------|------|------------|----------|------|
| 2026-11-26 | 对形式化证明的质疑 | J. L. Nielsen（Center for Topological Physics, Lawrence, Kansas）在 PhilArchive 发表 *Invalidity of the Alpoge Proposed Proof of the Riemann Hypothesis*（[PhilArchive](https://philpapers.org/rec/NIEIOT-2)，2026 年 11 月 20–21 日），指出 Lean 代码中的几何谓词 `anyGeometry` 被定义为恒真（`fun _ _ _ => True`），高度等式由定义（`rfl`）成立，据此认为证明无效。一份独立审计（[ArtificialZeng/Riemann-hypothesis-Auditing #1](https://github.com/ArtificialZeng/Riemann-hypothesis-Auditing/pull/1)）核对后认为：上述定义确实存在，但最终定理 `riemannHypothesis` 是不带假设的闭定理，类型为 Mathlib 的 `RiemannHypothesis`，只依赖 `propext`、`Quot.sound`、`Classical.choice`；该几何参数在证明路径上未被使用，填入 `True` 相当于删去，因此推不出证明无效。该审计未经同行评议，未从源码重建全部依赖库，也未审读其中的数学。 | 第 22.6.2、22.6.3 节；后记 | 该审计认为，上述质疑尚未说明最终定理的陈述或核验存在错误，书中关于黎曼猜想“已有形式化证明”的记述暂不改动。它说明代码中部分“几何”构造并不承担论证作用，代码实际走的路线与 Alpöge 说明所述思路之间的关系有待厘清，这属于“理解它为何成立”的问题。据 11 月 23 日前后的报道，尚未见 Alpöge 或 Lean FRO、Mathlib Initiative 的公开回应；有回应后再更新本条。 |
| 2026-12-14 | 新结果（扩展黎曼猜想的形式化证明） | 2026 年 12 月 12 日，OpenAI 在公开仓库 [openai/math](https://github.com/openai/math) 中加入 12 篇由其内部模型生成的手稿（PDF 署 12 月 11 日）。其中第 384 族约 145 页，声称证明了数域 Dedekind zeta 函数的扩展黎曼猜想（ERH）：对每个数域 $K$，$\zeta_K(s)$ 在 $0<\operatorname{Re}s<1$ 内的零点实部均为 $1/2$；取 $K=\mathbb Q$ 即经典 RH。所附 Lean 4 代码 1081 个模块、约 20 万行；论证与 11 月 20 日 Alpöge 的证明不同，OpenAI 未主张优先权。MIT 的 A. V. Sutherland 当日公布独立核验（[核验页](https://math.mit.edu/~drew/erh)，12 月 12 日 21:00 UTC 更新）：RH（采用 Mathlib 的 `RiemannHypothesis`）、本原 Dirichlet 特征的 GRH、每个数域的 ERH，以及 Hecke 与 Artin $L$ 函数的两条存在性陈述，共 5 个形式定理，全部通过构建、`comparator` 比对与多种独立检查器重放，只依赖 `propext`、`Classical.choice`、`Quot.sound`。 | 第 22.5.2、22.6.3 节；章末表 | 核验页明确说明：检查只确认代码证明了 OpenAI 挑战文件中写下的陈述，这些陈述是否与论文主张一致是另一问题。ERH 的形式陈述对满足 `IsDedekindZeta` 的延拓函数量化，而非直接使用 Mathlib 的 `dedekindZeta`；Hecke 与 Artin 两条依赖文件中的自定义定义，需对照原文核查。12 篇手稿均未经同行评议，尚无外部专家通读论证，也有数论学者认为其论证与可辨认的人类数学相去甚远。第 22.5.2 节“数域的 Dedekind zeta 函数所对应的黎曼猜想一般尚未证明”一句暂不改动；待 ERH 的形式陈述得到社区确认后，再修订该句及章末表。 |

截至 2026 年 12 月 14 日，共 2 条补充条目。

## 三、反馈

发现错误，或有可供补充的新结果、数值纪录或文献出处，请在本仓库 [Issues](https://github.com/lichengtong123/lichengtong-RH/issues) 中提出，或发邮件至 lichengtong-RH@qq.com。请写明书稿版本、页码或章节编号、原文和建议，并尽量附出处。同行审阅期间的意见按[同行审阅页](../同行审阅/README.md)所述方式提交。
