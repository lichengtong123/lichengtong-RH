# 知识谱系图

本目录提供书中的黎曼猜想知识谱系图（第 16 章的全着色谱系图，概括第 1–15 章的主体理论），可在线浏览，也可下载 A3 单页放大版。

## 在线浏览与自学

[打开交互推导版](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/)

点击图中 16 个节点之一查定义和相关推导，或直接点击 34 个公式标注。目录列出全部 28 条关系，包括[RH 与 Ξ 的零点实性](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/#R27)。每条关系先列公式与适用条件。分步推导默认展开，另可展开证明要点。遇到引用文献的步骤，请结合书中的出处阅读。

- **初读**可从 [Euler 乘积的对数导数](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/#L17) 出发，经 [Perron 反演](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/#L15) 到达 [ψ 的显式公式](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/#L33)，再读 [J 的显式公式](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/#L34) 和[素数计数反演](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/#L2)。
- **查证**时，§ 对应正文或附录节号。题目和解答分别链接到配套 PDF 的相应页。若阅读器忽略页码，可在 PDF 中搜索题号。笔记链接打开全文，复算链接指向相应程序的说明。
- **形式化**：每个节点和公式标注的说明末尾列出 Lean 程序号与形式化状态，点击程序号打开[谱系图的形式化状态图](https://lichengtong123.github.io/lichengtong-RH/命题的形式化验证-Lean4/谱系图-形式化状态.html)的对应条目，可查看 Lean 代码并在浏览器中运行。
- **操作**时，用滚轮、双指或按钮缩放，拖动平移。“展开阅读”可隐藏图形，长公式可横滑。可复制公式的 LaTeX 或当前条目的链接。“返回”回到上一个阅读位置。

## 下载

| 文件 | 说明 |
|------|------|
| [黎曼猜想知识谱系图-A3.pdf](黎曼猜想知识谱系图-A3.pdf) | 中文版，A3 页面，供查阅与打印 |
| [黎曼猜想知识谱系图-A3.svg](黎曼猜想知识谱系图-A3.svg) | 中文版矢量图，白底，可插入文档或幻灯片 |
| [Knowledge-Genealogy Diagram of the Riemann Hypothesis-A3.pdf](Knowledge-Genealogy%20Diagram%20of%20the%20Riemann%20Hypothesis-A3.pdf) | English edition, A3 page, for viewing and printing |
| [Knowledge-Genealogy Diagram of the Riemann Hypothesis-A3.svg](Knowledge-Genealogy%20Diagram%20of%20the%20Riemann%20Hypothesis-A3.svg) | English edition, vector graphic with white background, for documents and slides |

打印时请选择 A3 纸、不缩放。SVG 文件可用浏览器直接打开，或导入 Inkscape、PowerPoint、Keynote 等软件。

## 读图

图中节点表示函数或结论，连线表示它们之间的数学关系。实线表示已建立的关系，不区分书内证明与文献引用；虚线框标示 RH 及其等价命题，框间实线表示等价关系已证。从零点指向 RH 的虚线表示 RH 对全部非平凡零点位置的断言。本书主体理论的建立不以 RH 成立为前提。RH 的证明进展见第 22 章，形式化核验范围见中文版第 22.8 节、英文审阅版第 22.6.3 节。图例与各条连线对应的证明或引用出处见书中第 16 章及其“证明状态索引”。

## 网页的生成

网页由书稿中的同一个谱系图源文件生成，图与书中完全一致：

| 文件 | 作用 |
|------|------|
| `谱系图-网页版.tex` | 独立排版谱系图，并导出各函数框与公式标注的位置 |
| `详细推导.json` | 适用条件、逐步推导、易错点、前后关系和配套资料编号 |
| `网页模板.html` | 图谱交互、阅读栏、公式排版及移动端布局 |
| `证明要点.json` | 28 条关系的证明要点，按关系次序排列 |
| `内容-简略版.json` | 网页显示的文字：16 个函数框、28 条关系、34 个公式标注的说明；节号以书稿标签记录 |
| `生成网页.py` | 由编译结果、书稿的节号与上述文字生成 `index.html` |
| `katex/` | 公式显示库 [KaTeX](https://katex.org/)（MIT 许可） |

书稿源文件只在作者本地，生成步骤供作者维护使用。

本目录文件（KaTeX 除外）采用 [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/deed.zh-hans) 许可；`生成网页.py` 按 MIT 许可。
