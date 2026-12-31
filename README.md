# 《素数计数与黎曼猜想：ζ 函数、零点与显式公式》配套资源

本仓库是李成桐著《素数计数与黎曼猜想：ζ 函数、零点与显式公式》的配套材料，收录书中动画的视频与 Python（Manim）源程序、插图的 Mathematica 程序、知识谱系图，以及供读者自选的学习笔记、习题与解答和形式化证明示例。[命题的形式化验证](命题的形式化验证-Lean4/README.md)配合第 22.8 节，介绍怎样用 Lean 4 和 Mathlib 表达命题、构造证明与解读核验报告。初学者可从[两个小实验](命题的形式化验证-Lean4/README.md#第一次运行)开始，也可以直接[与第 22 章对照阅读](命题的形式化验证-Lean4/README.md#与第-22-章对照阅读)和[学习笔记第 21 篇](学习笔记/21-AI时代的形式化验证.pdf)。这些材料都不是理解正文所必需的；书中的论证自足完整。

书中前言所写地址即本仓库：**https://github.com/lichengtong123/lichengtong-RH**

**For English readers.** The English review edition of the book can be [read online](https://lichengtong123.github.io/lichengtong-RH/同行审阅/index-en.html) (password required) or [downloaded as an encrypted PDF](https://lichengtong123.github.io/lichengtong-RH/同行审阅/Prime-Counting-and-the-Riemann-Hypothesis-Review-Encrypted.pdf). The English edition was updated on 29 December 2026 (Chapter 16 and the genealogy diagram). It does not yet include the new Section 7.7, the rewritten Chapter 22 or the new Appendix I; for the current text, see the Chinese PDF of 31 December 2026. The A3 knowledge-genealogy diagram is available in English as [PDF](知识谱系图/Knowledge-Genealogy%20Diagram%20of%20the%20Riemann%20Hypothesis-A3.pdf) and [SVG](知识谱系图/Knowledge-Genealogy%20Diagram%20of%20the%20Riemann%20Hypothesis-A3.svg). Source code for the animations ([Manim](manim/), supporting English labels and still frames via `RH_LANGUAGE=en`), the figures ([Mathematica](mathematica/)) and the Lean 4 formal proofs ([命题的形式化验证-Lean4](命题的形式化验证-Lean4/)) is in the corresponding directories; the READMEs and code comments there are in Chinese.

## 预印本同行审阅

[输入密码在线阅读](https://lichengtong123.github.io/lichengtong-RH/同行审阅/)，或下载预印本同行审阅稿：[加密 PDF](https://lichengtong123.github.io/lichengtong-RH/同行审阅/素数计数与黎曼猜想-预印本-同行审阅-加密.pdf)、[加密 Word](https://lichengtong123.github.io/lichengtong-RH/同行审阅/素数计数与黎曼猜想-预印本-同行审阅-加密.docx)。打开密码由作者通过其他渠道单独提供；审阅版本、下载方式及反馈说明见[同行审阅页面](同行审阅/README.md)。

英文审阅版：[输入密码在线阅读 / Read online](https://lichengtong123.github.io/lichengtong-RH/同行审阅/index-en.html)，或[下载加密 PDF / Download](https://lichengtong123.github.io/lichengtong-RH/同行审阅/Prime-Counting-and-the-Riemann-Hypothesis-Review-Encrypted.pdf)。使用与中文版相同的打开密码。英文版于 2026 年 12 月 29 日更新，同步了第 16 章和谱系图，尚未包含第 7.7 节、改写后的第 22 章和附录 I。中文 Word 仍为 2026 年 12 月 1 日版。最新内容请以中文 PDF 为准。

## 勘误与更新

2026 年 12 月 31 日更新[中文 PDF 审阅稿](同行审阅/README.md)，仍为 357 页，编号不变。补全表 9.2、表 16.2 中的倍元公式，并修正几处版面与书签。

2026 年 12 月 29 日更新[中英文 PDF 审阅稿](同行审阅/README.md)（中文 357 页，英文 408 页）。第 16 章、[中英文 A3 图](知识谱系图/README.md)、[交互推导版网页](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/#L28)及第三部分习题统一了虚线框、虚线与等价关系的说明。

2026 年 12 月 24 日发布的[中文 PDF 审阅稿](同行审阅/README.md)共 356 页，附录 I 位于第 309–313 页。配套更新了[五册习题与解答](习题与解答/README.md)、[31 篇学习笔记](学习笔记/README.md)、[数值复算程序](数值计算/README.md)及[交互推导版知识谱系图](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/)。

此前各版的改动见[中文书稿修订记录](勘误与更新/README.md#三中文书稿修订记录)，各版发布日期见[同行审阅说明](同行审阅/README.md)。

书中的勘误，以及第 22 章所说前沿文献与数值纪录的后续更新（该章资料选取至 2026 年 12 月 21 日），见[勘误与更新](勘误与更新/README.md)。

## 在线观看书中动画

书中第 20 章只印关键帧，完整动画可通过以下播放页观看，也可下载视频，无需安装 Manim：

| 书中内容 | 地址 |
|----------|------|
| 二维 ζ 同伦（ζ 映射） | [播放](https://lichengtong123.github.io/lichengtong-RH/videos/zeta.html) |
| Hardy 轨迹 | [播放](https://lichengtong123.github.io/lichengtong-RH/videos/hardy.html) |
| π₀ 逼近 | [播放](https://lichengtong123.github.io/lichengtong-RH/videos/pi0.html) |

另提供[三个黑底辅助视频](videos/black/README.md)，供屏幕观看参考；各白底播放页也设有黑底版入口。黑底版与白底版制作批次不同，不替代书稿对应版。

## 目录

各目录的使用方法见其中的 README；运行程序所需的软件与安装步骤见[运行环境建立与程序安装说明](运行环境建立与程序安装说明.md)。

### 一、阅读与拓展学习

| 目录 | 内容 | 对应章节 |
|------|------|----------|
| [学习笔记/](学习笔记/README.md) | 专题证明、推导与方法导读，共 31 篇 PDF，附[星级与分层阅读建议](学习笔记/README.md#按难度选读)、[表格与数位路线](学习笔记/README.md#表格与数位路线)及[专题复算入口](数值计算/README.md)（2026 年 12 月 24 日更新） | 独立专题 |
| [习题与解答/](习题与解答/README.md) | 参考习题（题目、提示与完整解答，共 146 题，PDF），第一至五部分均已发布，各部分均附自学路线，另有覆盖全五部分的 Google Colab 在线数值复算笔记本 | 第 1–22 章 |
| [命题的形式化验证-Lean4/](命题的形式化验证-Lean4/README.md) | 两个入门实验和四个阶段的八道例题，介绍 Lean 4 与 Mathlib，附 InfoView 截图；最后说明怎样检查一个形式化证明。另附本书其他命题与 mathlib 定理的对照表，以及学习笔记第 11、16 篇的配套例程。大部分例题不必安装，点链接即可在浏览器中运行。此外按章给出本书定理的 Lean 证明，并有[谱系图的形式化状态图](https://lichengtong123.github.io/lichengtong-RH/命题的形式化验证-Lean4/谱系图-形式化状态.html)：谱系图上每条公式或命题标出形式化状态，可查看 Lean 代码并在浏览器中运行 | 第 1、2、5、7、9–11、22 章，附录 A、B、F |
| [知识谱系图/](知识谱系图/README.md) | 黎曼猜想知识谱系图，概括主体理论（第 1–15 章）：[交互网页](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/)，点击节点或公式查看全部 28 条关系的分步推导、成立条件和易错点，并对照正文、附录、习题与解答、学习笔记及复算程序；A3 版下载（中文版与英文版；PDF 供查阅与打印，SVG 矢量图可插入文档或幻灯片） | 第 16 章 |
| [黎曼原稿扫描/](黎曼原稿扫描/README.md) | Riemann 1859 年论文德文原文扫描本（1876 年文集版，公有领域），供对照书中译稿 | 第 21 章 |

### 二、动画、图形与数值复算

| 目录 | 内容 | 对应章节 |
|------|------|----------|
| [videos/](videos/README.md) | 三个白底书稿对应视频及其黑底辅助版，供观看与下载 | 第 20 章 |
| [manim/](manim/README.md) | 第 20 章动画的 Python（Manim）源程序、渲染命令与参数说明（支持 `RH_LANGUAGE=en` 英文画面） | 第 20 章 |
| [mathematica/](mathematica/README.md) | 书中曲面图与零迹线图的 Mathematica 程序（`.wl`）及可用免费 Wolfram Player 查看的笔记本（`.nb`） | 第 5、7、9、10、13、17 章 |
| [数值计算/](数值计算/README.md) | 书中数值表格与数据图的源程序、参数与数据：第 19 章可复算的数值实验（含零点区间与核验输出），第 2、13、18 章的数据文件 | 第 2、13、18、19 章 |

### 三、审阅、勘误与透明说明

| 目录 | 内容 | 对应章节 |
|------|------|----------|
| [同行审阅/](同行审阅/README.md) | 预印本同行审阅稿（加密 PDF / Word，中文与英文）的下载、输入密码在线阅读的页面与反馈方式 | 全书 |
| [勘误与更新/](勘误与更新/README.md) | 书中勘误，以及第 22 章前沿文献与数值纪录的后续更新（该章资料选取至 2026 年 12 月 21 日） | 全书；第 22 章 |
| [AIGC检测/](AIGC检测/README.md) | AI 生成痕迹检测结果：知网全文检测与朱雀逐章检测，附核验图与检测说明；同时说明本书使用生成式 AI 的环节与范围 | 全书 |

## 使用注意

1. 动画与图形都是有限范围内的数值示意，不构成定理证明；与书中定义、证明不一致时，以书中正文为准。
2. 改变截断参数（零点个数、自变量范围等）只改变数值选择，不产生新的数学命题。
3. 文件名与目录以本仓库当前版本为准；书中印刷说明与本页不一致时，以本页为准。

## 许可与反馈

源程序（`manim/`、`mathematica/` 中的程序及播放页面，`命题的形式化验证-Lean4/` 中的 Lean 程序）采用 MIT 许可；学习笔记、参考习题、文档、关系图与视频采用 [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/deed.zh-hans)；黎曼原稿扫描本属公有领域；同行审阅稿保留所有权利。详见 [LICENSE](LICENSE)。引用书中数学内容请注明书名与作者。问题与勘误请通过本仓库 Issues 反馈，或发邮件至 lichengtong-RH@qq.com。
