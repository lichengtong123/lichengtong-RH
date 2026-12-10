# 知识谱系图

本目录提供书中的黎曼猜想知识谱系图（第 16 章的全着色谱系图，概括第 1–15 章的主体理论），可在线浏览，也可下载 A3 单页放大版。

## 在线浏览（交互网页）

[打开交互网页](https://lichengtong123.github.io/lichengtong-RH/知识谱系图/)

- 点击函数框：图旁的文字栏（手机上在图下方）显示该对象的定义、在全书中的作用，以及与它相连的全部关系（公式、成立条件、证明状态与出处节号）；点击文字栏中的某条关系，图中会用绿色虚线框标出这条关系连接的另一个对象。
- 每条关系卡片下方可展开“证明要点”：列出证明的关键步骤、核心公式与所用定理；引用文献的部分如实注明。
- 点击公式标注：文字栏显示这条公式的简单说明、证明状态与出处节号。
- 滚轮或按钮缩放，拖动平移；手机上也可使用。

网页为简略版：列出定义、陈述、条件与出处，每条关系附证明要点；完整证明见书中相应章节。§ 为书中节号。

## 下载

| 文件 | 说明 |
|------|------|
| [黎曼猜想知识谱系图-A3.pdf](黎曼猜想知识谱系图-A3.pdf) | 中文版，A3 页面，供查阅与打印 |
| [黎曼猜想知识谱系图-A3.svg](黎曼猜想知识谱系图-A3.svg) | 中文版矢量图，白底，可插入文档或幻灯片 |
| [Knowledge-Genealogy Diagram of the Riemann Hypothesis-A3.pdf](Knowledge-Genealogy%20Diagram%20of%20the%20Riemann%20Hypothesis-A3.pdf) | English edition, A3 page, for viewing and printing |
| [Knowledge-Genealogy Diagram of the Riemann Hypothesis-A3.svg](Knowledge-Genealogy%20Diagram%20of%20the%20Riemann%20Hypothesis-A3.svg) | English edition, vector graphic with white background, for documents and slides |

打印时请选择 A3 纸、不缩放。SVG 文件可用浏览器直接打开，或导入 Inkscape、PowerPoint、Keynote 等软件。

## 读图

图中节点表示函数或结论，连线表示它们之间的数学关系。实线表示已建立的关系，不区分书内证明与文献引用；虚线和虚框表示本书不作证明的 RH 及其等价命题（等价关系本身已证）；证明状态见书中第 22.6.3 节。图例与各条连线对应的证明或引用出处见书中第 16 章及其“证明状态索引”。

## 网页的生成

网页由书稿中的同一个谱系图源文件生成，图与书中完全一致：

| 文件 | 作用 |
|------|------|
| `谱系图-网页版.tex` | 独立排版谱系图，并导出各函数框与公式标注的位置 |
| `证明要点.json` | 28 条关系的证明要点，按关系次序排列 |
| `内容-简略版.json` | 网页显示的文字：16 个函数框、28 条关系、34 个公式标注的说明；节号以书稿标签记录 |
| `生成网页.py` | 由编译结果、书稿的节号与上述文字生成 `index.html` |
| `katex/` | 公式显示库 [KaTeX](https://katex.org/)（MIT 许可） |

书稿源文件只在作者本地，生成步骤供作者维护使用。

本目录文件（KaTeX 除外）采用 [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/deed.zh-hans) 许可；`生成网页.py` 按 MIT 许可。
