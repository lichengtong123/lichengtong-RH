# 命题的形式化验证（Lean 4）

本书第 22 章介绍的黎曼猜想现代证明涉及 Lean 4 与数学库 Mathlib。为了帮助读者理解这些证明的形式化表达与核验过程，本栏目选取书中读者已经熟悉的数学命题，展示怎样把定义、命题和推理步骤写成形式化代码，怎样引用 Mathlib 中的定理，以及 Lean 如何逐步检查证明。

**最终希望读者达到的程度，是能够读懂形式化证明的基本结构，理解核验报告的数学含义，并具备继续追踪现代黎曼猜想证明进展的能力。**

读者无需具备 Lean 编程经验。八道例题按自行推导和引用数学库的程度分为四个阶段，最后结合实例说明怎样检查一项形式化证明。

不安装 Lean 也可以运行大部分例题：点表格中的“运行”，代码会在浏览器中打开，见[在浏览器中运行](#在浏览器中运行)。想在本机修改、完整检查全部例题，按[运行环境建立与程序安装说明](../运行环境建立与程序安装说明.md)第 3 节安装 Lean 与 VS Code。

希望系统学习 Lean 的读者可参阅[推荐教材](#推荐教材)。

## 从哪里开始

- **想读懂第 22 章的核验报告**，先看[例题 1](BookExamples/S1a_PrimeCount.lean)的两种计数证明，再读[例题 2](BookExamples/S1b_RHStatement.lean)、[例题 8](BookExamples/S4b_CriticalStrip.lean)和[收尾例题](BookExamples/S5_Checking.lean)，最后[对读第 22 章](#对读第-22-章)。第一次阅读可先看中文注释和定理陈述。
- **想动手写几步证明**，先做下面两个小实验，再到[例题表](#四个阶段与八道例题)按 1、2、4、3、5、6、7、8 的顺序学习。例题 4 用熟悉的三角恒等式练习改写，例题 3 再引入归纳法。遇到陌生符号时回查[常见记号](#常见记号)。

### 第一次运行

[在浏览器中打开两个小实验](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0AVJAYxmEJwDloRyBXEAKFElkRQ23yJLICVgA7AOaNw0eMjSZcAERRIcPAKZJ0OAEJIAzqXr0AtHriAab0AAcoEJrQAvxgGQjAQAyAoo0CSioHALQHymgCnU4WAJ5xAcCqAjdMAhyMB97UA7tydAGH%2FAWMV3OH4qAH1%2BOjhAaTlfG31DQFXouzgAVjhATlNALjk4ADYIkMBMVMB76IjANkdfIsA9tUBTc0zFAA8kcHRFOAAuOAAmOABqOABmOABeAqH573o4OMTkhiy4JEBABiw4QHozQG%2B5QHhDQDztQAdTe0BJb0B4fUASOUBO%2BMBVHUAAfQjAFetAYPjAGBVAbx9AJ4ZmQMcGygDAdQBnuo8ioAEIzgAAokHBDFgAJQAPRGEUAz8qPQBXKiYAYAQt0AZN6Ad%2BVAPpygEDIoqAfH%2F6N1emB%2BgikfthoBcQlRQ1ZE08GLG8yQmL5IwAVEgxftJlgRYMll4VnAoAJhEA%3D) · [查看完整源文件](BookExamples/FirstSteps.lean)

等文件加载完毕，把光标放在第一条 `by` 后面。右侧 InfoView 中的 `⊢` 右边是当前要证明的目标。再把光标移到 `norm_num` 末尾，看看还剩几个目标。

```lean
example : 2 + 3 = 5 := by
  norm_num
```

这里 `example` 引出一个不命名的命题，`by` 后面是证明。`norm_num` 完成数值计算。试把 5 改成 6，观察 Lean 不能完成证明时的提示，然后改回来。

```lean
example (a b : ℝ) : (a + b)^2 = a^2 + 2*a*b + b^2 := by
  ring
```

这次 `a`、`b` 是任意实数，`ring` 把等式两边化成同一种多项式形式。若把左边改成 `(a - b)^2`，右边也要把 `+ 2*a*b` 改成 `- 2*a*b`。试着先只改一边，再改另一边。

以上片段共用源文件开头的三行 `import`。若链接打开后代码为空，可把**完整源文件**复制到[在线编辑器](https://live.lean-lang.org/)中。初次运行遇到问题，可查[本机运行说明](#在本机运行可选)。

## Lean 与 Mathlib

[Lean](https://lean-lang.org/) 是一种证明助手，本栏目使用 Lean 4。[mathlib](https://github.com/leanprover-community/mathlib4) 是 Lean 社区共同维护的数学库，其中每条定理都有完整的形式化证明，并经 Lean 检查。引用 mathlib 的定理，相当于写论文时引用已发表的引理：省去重复的工作，检查的标准并不降低。

引用 mathlib 有两种方式：

| | 含义 | 例子 |
|---|---|---|
| **显式引用** | 在证明中点名使用某条库定理 | `rw [completedRiemannZeta_eq]` |
| **隐式引用** | 不写定理名，由自动化策略在幕后调用库中的引理；实数、复数、ζ 等定义本身也来自 mathlib | `ring`、`simp`、`field_simp`、`norm_num` |

两种写法生成的证明项都要经过内核检查。用 `simp?` 可以查看建议的简化步骤。

## 读懂 Lean 代码与 InfoView

初次接触 Lean 的读者，可以先读本节，再读例题。这里只解释本栏目用到的写法；系统学习请读下文推荐的教材。

### 一条定理的写法

下面节选自[例题 4](BookExamples/S2b_ThreeFourOne.lean)。其中的 `identity` 是文件前半段已证明的二倍角恒等式的改写。请在完整文件中运行这段证明。

```lean
theorem nonneg (θ : ℝ) :
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [identity]
  have hSquare : 0 ≤ (1 + Real.cos θ) ^ 2 := sq_nonneg _
  exact mul_nonneg (by norm_num) hSquare
```

逐段读：

| 部分 | 含义 |
|---|---|
| `theorem nonneg` | 声明一条定理，名字叫 `nonneg`，以后可以用这个名字引用它 |
| `(θ : ℝ)` | 参数：θ 是一个实数。冒号左边是名字，右边是它所属的类型 |
| `:` 后到 `:=` 前 | 定理的陈述，即要证明的命题 |
| `:= by` | 下面开始证明；`by` 表示用一行行**策略**（tactic）逐步完成证明 |
| `rw [identity]` 等 | 每行一个策略，各自把待证目标往前推进一步，直到没有剩余目标 |

其他常见写法：

- `example : 陈述 := 证明`：不起名字的定理，只用来演示。
- `def 名字 … := …`：定义一个函数或命题；`noncomputable def` 表示这个定义只用于证明，不能直接运行求值（例如用到实数的对数）。
- `:= 定理名 参数`（不写 `by`）：直接给出证明。例如 `:= Complex.Gamma_zero` 表示“这正是 mathlib 中的定理 `Complex.Gamma_zero`”。
- `:= Iff.rfl`：两边按定义展开后完全相同，所以 “↔” 成立。
- `-- …` 是单行注释，`/-- … -/` 是写在定义或定理前面的说明，`/-! … -/` 是一节的说明。注释不参与检查。
- `namespace A … end A`：把其中的名字放在 `A.` 之下，避免与 mathlib 中的名字冲突。
- `open Complex`：之后可以把 `Complex.cos` 简写为 `cos`。

### 常见记号

| 记号 | 读作 | 例子 |
|---|---|---|
| `ℕ` `ℤ` `ℝ` `ℂ` | 自然数（含 0）、整数、实数、复数 | `(n : ℕ)` |
| `(2 : ℕ)` | 把 2 指定为自然数。同一个 2 作为自然数和作为实数，在 Lean 中是不同类型的对象 | `(2 : ℕ) - 3 = 0` |
| `↑n` 或 `(n : ℝ)` | 把自然数 n 看作实数（类型转换）。InfoView 中常显示为 `↑n` | |
| `f x` | 函数 f 在 x 处的值；不加括号 | `riemannZeta s` 即 ζ(s) |
| `s.re` | 复数 s 的实部 | `0 < s.re` |
| `P → Q` | 若 P 则 Q | |
| `P ↔ Q` | P 当且仅当 Q | |
| `∀ x, P x` / `∃ x, P x` | 对一切 x / 存在 x | |
| `¬P`、`P ∧ Q`、`P ∨ Q` | 非 P、P 且 Q、P 或 Q | |
| `a ≠ b` | a 不等于 b，即 `¬(a = b)` | |
| `range n` | 集合 {0, 1, …, n−1} | |
| `∑ k ∈ range n, a k` | Σ_{k=0}^{n−1} a(k) | |
| `fun x => …` | 函数 x ↦ … | |
| `⟨a, b⟩` | 把两部分组成一个整体，例如“存在 x”的证明由 x 和 x 满足的性质组成 | |

`s ≠ 1 → s.re = 1 / 2` 这样连写的箭头，读作“若 s ≠ 1，则 Re s = 1/2”；多个箭头连写，前面的都是条件，最后一个是结论。

### InfoView：每一步的证明状态

在 VS Code 中把光标放在 `by` 之后的某一行，右侧 InfoView 的 **Tactic state** 显示此时的证明状态，例如：

```
θ : ℝ
hSquare : 0 ≤ (1 + Real.cos θ) ^ 2
⊢ 0 ≤ 2 * (1 + Real.cos θ) ^ 2
```

- `⊢` 上面的每一行是**已知条件**：`名字 : 内容`。这里 θ 是一个实数，`hSquare` 是已经证明的不等式。
- `⊢` 后面是**待证目标**。上例是 `0 ≤ 3 + 4 cos θ + cos 2θ` 经恒等式改写后的样子。
- 若有几个目标，会显示 `2 goals`，并依次列出；证明中 `·` 开头的一段专门处理其中一个目标。
- 目标全部完成时显示 `No goals`。
- 名字带 `✝` 的条件（如 `x✝`）是证明中没有起名字的条件，不能直接引用，但仍然成立。
- `↑n` 表示把自然数 n 看作实数或复数。

光标放在一行的末尾，显示的是这一行执行之后的状态；放在行首，是执行之前的状态。读证明时，逐行移动光标，比较每一行执行前后目标怎样变化，就能看懂这一行做了什么。这比只读代码容易得多。

光标停在一个表达式（例如定理名或某个参数）上时，InfoView 还会显示 **Expected type**：这个表达式应当证明的命题。例如光标停在 `exact mul_nonneg (by norm_num) hSquare` 的 `hSquare` 上，Expected type 显示 `⊢ 0 ≤ (1 + Real.cos θ) ^ 2`，即 `mul_nonneg` 的第二个参数所需的命题，而 `hSquare` 正是它。

InfoView 下方的 **Messages** 显示检查结果和 `#print`、`#check` 等命令的输出。光标所在处显示 `Goals accomplished!` 时，当前目标已处理完。还要查看整个文件的错误和警告。红色波浪线是错误，黄色是警告（例如证明中有 `sorry`），蓝色是普通信息（例如 `#print axioms` 的输出）。

### 常用策略

| 策略 | 作用 |
|---|---|
| `intro h` | 目标是“若 P 则 Q”或“对一切 x”时，把 P（或 x）移到已知条件中，记作 h |
| `exact e` | e 恰好就是目标的证明，目标完成 |
| `apply t` | 定理 t 的结论与目标相符；剩下要证的是 t 的前提 |
| `have h : P := …` | 先证明一个中间结论 P，记作 h，供后面使用 |
| `rw [t]` | 用等式 t 把目标中的左边换成右边；`rw [← t]` 反向替换；`rw [t] at h` 改写已知条件 h |
| `unfold f` | 把 f 按定义展开 |
| `simp` | 用 mathlib 中标记为化简规则的大量引理反复化简；`simp [h]` 额外使用 h；`simp at h` 化简已知条件 h |
| `norm_num` | 数值计算与化简，例如 2 + 2 = 4、97 是素数 |
| `ring` | 证明多项式（交换环中的）恒等式 |
| `field_simp` | 消去分母；分母不为零的条件需要已知 |
| `linarith` | 由已知的线性不等式推出目标中的线性不等式 |
| `linear_combination e` | 目标等式等于已知等式按 e 给出的线性组合，余下的恒等式由 `ring` 检查 |
| `omega` | 整数、自然数的线性算术 |
| `constructor` | 把“P 且 Q”或“P 当且仅当 Q”拆成两个目标 |
| `obtain ⟨x, hx⟩ := h` | 已知“存在 x 使 …”时，取出这个 x 和它满足的性质 |
| `rintro rfl` | 引入一个等式 x = a，并立即把 x 全部替换为 a |
| `by_contra h` | 反证法：假设目标不成立，记作 h，推出矛盾 |
| `push_neg` | 把“非”推到里面，例如 ¬(a < b) 变成 b ≤ a |
| `induction n with …` | 对自然数 n 归纳，分别处理 `zero`（n = 0）和 `succ`（n → n+1） |
| `calc` | 写一串等式或不等式 a = b ≤ c = d，每一步单独给理由 |
| `exact_mod_cast`、`push_cast` | 处理自然数、整数、实数、复数之间的类型转换 |
| `fun_prop` | 由组成部分推出函数的可微、连续等性质 |
| `decide` | 对可以有限检验的命题，直接计算判定真假 |

### 公理：`#print axioms` 的输出

`#print axioms 定理名` 列出一条定理最终依赖的全部公理。它沿着证明所用的定义和引理追溯依赖关系。

本栏目会遇到以下几条：

| 公理 | 含义 | 说明 |
|---|---|---|
| `propext` | 命题外延性：P ↔ Q 时 P = Q | Lean 的三条标准公理之一 |
| `Quot.sound` | 商的可靠性：等价的元素，其等价类相等 | 标准公理之一；构造商集（如模 n 剩余类）时需要，Lean 由它推出“在每一点取值相同的两个函数相等” |
| `Classical.choice` | 选择公理：已知集合非空，就可以从中取出一个元素 | 标准公理之一；由它可推出排中律，即可以使用反证法 |
| `Lean.ofReduceBool` | 承认编译执行得到的结果 | 只在使用 `native_decide` 时出现：计算由编译后的机器码完成，没有经内核检查，因此要额外信任编译器与运行时 |
| `sorryAx` | 用 `sorry` 跳过的步骤 | 出现它说明证明不完整 |

如果公理列表中的各项都属于上表的前三条标准公理，就说明该证明未依赖其他公理。定理本身仍可能带有额外前提，甚至有互相矛盾的前提。用 `#check 定理名` 核对前提和结论，再用 `#print axioms 定理名` 查看公理依赖。见[对读第 22 章](#对读第-22-章)。

## 在浏览器中运行

不安装 Lean 也可以运行这些例题：点表格中的“运行”，代码会载入 Lean 官方的在线编辑器 [live.lean-lang.org](https://live.lean-lang.org)，右侧就是 InfoView，光标移到哪一行就显示那里的证明状态（读法见上文）。第一次打开要加载 mathlib，需等待片刻。

在线编辑器使用最新版的 Lean 与 mathlib，与本目录固定的版本不同，结果可能有以下差别（表中的上标数字对应下列各条；2026 年 11 月 16 日在 Lean v4.36.0-rc2 下逐一核对）：

1. `native_decide` 证明所依赖的附加公理，新版显示为 `…native_decide.ax_1_1` 一类的名称，而不是 `Lean.ofReduceBool`；含义相同，都表示信任编译执行的结果。
2. 例题 5、例题 6 和附表用到的 mathlib 名称或记号在新版中已经改动（模块改名、引理改名、ζ 与 μ 的记号改变作用域），在线运行会报错，因此不给链接。这几例须在本机按本目录固定的版本运行，自动检查保证它们在该版本下通过。
3. 例题 8 与收尾一节引用了其他例题，在线版把所引用的例题依次并入同一个文件，行号与本目录中的文件不同。例题 8 在新版中另有两条提示：`push_neg` 已改名为 `push Not`，不影响证明。

入门实验、例题 8 和收尾例题的链接内嵌代码，其他运行链接读取仓库 main 分支的文件。如在线版本出现兼容性问题，以下方固定版本的本机构建为准。

## 四个阶段与八道例题

| 阶段 | 例题 | 本书出处 | 要点 | 在线运行 |
|---|---|---|---|---|
| **1 认识形式化陈述** | [素数计数与素性判定——三种计算验证方法](BookExamples/S1a_PrimeCount.lean) | 第 1、2 章 | 内核计算与编译执行的信任范围不同 | [运行](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Flichengtong123%2Flichengtong-RH%2Fmain%2F%25E5%2591%25BD%25E9%25A2%2598%25E7%259A%2584%25E5%25BD%25A2%25E5%25BC%258F%25E5%258C%2596%25E9%25AA%258C%25E8%25AF%2581-Lean4%2FBookExamples%2FS1a_PrimeCount.lean)¹ |
| | [黎曼猜想的 Lean 陈述](BookExamples/S1b_RHStatement.lean) | 第 11、22 章 | 读懂形式化陈述；mathlib 的约定值 | [运行](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Flichengtong123%2Flichengtong-RH%2Fmain%2F%25E5%2591%25BD%25E9%25A2%2598%25E7%259A%2584%25E5%25BD%25A2%25E5%25BC%258F%25E5%258C%2596%25E9%25AA%258C%25E8%25AF%2581-Lean4%2FBookExamples%2FS1b_RHStatement.lean) |
| **2 推理自己写** | [有限 Abel 分部求和公式](BookExamples/S2a_AbelSummation.lean) | 附录 B | 归纳法；只用最基本的运算规则 | [运行](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Flichengtong123%2Flichengtong-RH%2Fmain%2F%25E5%2591%25BD%25E9%25A2%2598%25E7%259A%2584%25E5%25BD%25A2%25E5%25BC%258F%25E5%258C%2596%25E9%25AA%258C%25E8%25AF%2581-Lean4%2FBookExamples%2FS2a_AbelSummation.lean) |
| | [3–4–1 不等式](BookExamples/S2b_ThreeFourOne.lean) | 第 9 章、附录 F | 三角恒等式与非负性 | [运行](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Flichengtong123%2Flichengtong-RH%2Fmain%2F%25E5%2591%25BD%25E9%25A2%2598%25E7%259A%2584%25E5%25BD%25A2%25E5%25BC%258F%25E5%258C%2596%25E9%25AA%258C%25E8%25AF%2581-Lean4%2FBookExamples%2FS2b_ThreeFourOne.lean) |
| **3 部分显式引用** | [von Mangoldt 恒等式与 Möbius 反演](BookExamples/S3a_VonMangoldt.lean) | 第 2 章、附录 A | 引用一般结果，主线自己推 | —² |
| | [Chebyshev 上界 θ(n) ≤ n log 4](BookExamples/S3b_Chebyshev.lean) | 第 2 章 | 引用组合估计，分析步骤自己写 | —² |
| **4 全部显式引用** | [ξ 函数](BookExamples/S4a_Xi.lean)：整函数、对称、ξ(0)=ξ(1)=½、临界带内零点与 ζ 一致 | 第 10 章 | 库的约定迫使改用 Λ₀ 定义 ξ | [运行](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Flichengtong123%2Flichengtong-RH%2Fmain%2F%25E5%2591%25BD%25E9%25A2%2598%25E7%259A%2584%25E5%25BD%25A2%25E5%25BC%258F%25E5%258C%2596%25E9%25AA%258C%25E8%25AF%2581-Lean4%2FBookExamples%2FS4a_Xi.lean) |
| | [非平凡零点位于开临界带](BookExamples/S4b_CriticalStrip.lean)，并证明两种黎曼猜想陈述等价 | 第 9–11、22 章 | 由函数方程拼接三块已知结果 | [运行](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0A5AVxCwFMoAVVE6ATxwBkBlM4EgZxwCVWQkA7PgC0SMJAChQkWIhQZs%2BIqQpVaDZlFYc8EPgDd%2BwNqmB8A5hPDR4yNJlwBBPknQ02hnIzAkAxsGcAxAj5vGGAdDnINUx0IEBENbxwAYViwdBIADzExAHoAWgBCMQBiOEAabzgARjhANjTAVus4AHa4QGj5QAyMuAAmQCx%2FwDm8wB%2BzQBxnQGeDQBC3OHoSfjhACTTAB%2FjACH%2FAGnNAMzkKysrAQAZOzrhAA69ASH%2FspZbAWDlAQejAODNABtNRwCztQDAXQBh%2FwCvlQDNtQAM5QDgDQHYLQG%2FowAAcoBDc0ARvqAeH1AGjK8yegDc9QAl0YAx6LgvFs2Dgo0AB4pAwBlfndAEAM2WKpRWgFo5UbzbKANuAABRsACU6MAeumAZz1AIeKgDe0wCdDk9AM7KgBY5QAyroAyPTgAAY4AAeOCcEhwNiSqpwQChiqMuU9AHnagAuEwC%2FCYBJb0AcXJVHKdAklUoouRYOBkiliC12dFwAAG3BIvAEAAkaJA0OxDE64IAEBMAnhl%2FQBfioB6M26gE%2FtAGAcCVALCagAdTOVPQCnQWJKjg4DT6XAALxip5iTrZ%2BWnCNsrlwQBIRJ0ADS1gAsjZrADZG4AyAgWp0AGtqACnVAFeBgDZHFN8OCAf3k5QXa51qXwANSVOkHYsAZjLcEABkRVYtiQCYStLZfLC5VjabANBygCN0soAwBUcs7MkhwOkA4Aoo0AwdqATMVAAhGEym46AMdygCAHt02RwHAgAARNOABccCAECEjYaG6%2FBCCISDToW4qAEmEcDUgANYAwERwOOcGAKiEjYnnAeS7AAVHh44LlUdIMrh8o7tUbE4FAsqnnAORdNkgZ3oAZN6AO%2FK0aAOaO3ROtB8pwYhAYRoAOASxomKZsIAuASANj%2FTrIe6aGiHKSk5rSdLaWITrYUpylpp2nb7vZmlPBiD5WQGgB78V%2BgBvpk8gCySleozahGQKAG9yTyAADmgBwKgCwYRoAy36AF3RFlOkRJFwORXY2X2Q6julE5OU8I5jnAgBzcmKcCAAD6gDTmk8gACRoAp3KzvOS4MoAa8qALIJs6ti2tYdnAnYpRwPEmfKoxaqagAkcoAoAFfoAqzanIAMCrdKSgAUrsp%2FaCkKSqaYA3EqANyuLIcty9poutFZVpye37QSH6ADdyEaAGQquqAO9yTyAADpgCBkYAp%2B6AMoJylbYAaJovIAkOaXc5gCb8YAxtYRhUTa1HU7RwAAHHAn1XKMSUEv2gDFCYA0nJ%2BU8EOTUC8wvBG82AB9ugCL8aMk13oAviptASeQ5NkThxGwYBIN4soAEIQBAADWACiGTPmk7DZPkeTIrIDrknMgCQxncgCScoAqjqVVFgCMOhGgBQcleIbhqMSqAJ3aBJOk%2BL4kEppyAO6xgCwKoA6tr3A8umACmEAZ%2FIAOvLKYAyvqAChygCjcn7ml4lczoAJIAGbR9x0foAGoyAPCGgC4BlGYiTYAnfEqxrWuADHagAWipTi31U17twD%2BgDTXk8pxfYA33KAKrygAVxg8BKTNMgClxoA68oQwCgAyEU82uAHYecKAGFyBujCGgDHkX8gBwcnLqJWvcqsAoAL4F4tRbNW5LGXSjwqFej6VBuPK7tiBBEFyXviFwPpqHCEZVE4XhaWkXAFGYdRdEMXATHLqxacHE4BcR4jOaoAldgwXzBfOAMc45QATtLPIstSSK26FtFUXItR6kNGeE0lkAAmJBo4BkAJt%2B95oyAEMYx2TtdKcA9ALYWe8AAKUAIBgADIACwjABcnh%2BCM94mYLDYRw1clloEBiileCMENGZtBNubE4Lw1ZMzxEjVGVxJqAFnPeYr08SAAbnQCVxABTyoADgtAAxWYAYGDAAvaoAQcjVgVB2DgVGgAgoM3qzMQxDo7SkYYLIWrD2FgAyjAq%2BsEEJIQPgIR%2BGFn4gIqlKYaspQGyilJxOU3FeKKkgcggocAiSL0tOiXE2QO7jjJIAX8Ukz9kAPPWAJOTakAKP6gBvDJBoAHgUniAAO1QAJtZJjeHrZSgAD0zVppUYgAGdUAJ2mgAseUANURgARyLuPeVpBJACgaX8cEUI5i%2BWaX9CGgBsuVxHia8gBttTcjvV8cBAAgKoAFHseHAncWzXIKC4DqiTIAEzSGrsnmYALjkxR4idNSaocFAC4hHSAMgBwYzuBDQAM4njGqBGF54dLiABK5MhEJAAB3oANW9ACmrs6Nw4AnT3LEGc2UcEAV7xBfxCqWFglwCwDQOUkhkGy2KoAecUFphn0YAfFikzdF2DWOAa44DfN%2Bf8qBH9QVwAhV0OAEZioWTTL%2BZ01IxWABJCBkss1xOiePFQAOea60AC6mKYayVD%2BcQ3wxCAyABe3TugBC6MAOnegASJXxFvIl4trZ72VXvMi6qBUznFNA2l9KzXAGIUyuAgBk4DgP2QAgeacgqoAEE1hWijxNC04X5nR0q1dashYYCkOjJI8SyKRrYZBwAAcWfLwAA%2BgALzIBALVH4FGAAcDQAvpq61kbqMEhLiV72LZLUtFaQC8CpRVAN%2Fb0iDsrUgWt9aw2UijbGr%2B1R42AH05EG95cTtMADABAdZGtIrL8sQ3S81onmGSMKQDFTqkAKJpetABYmoATXltJfj1h%2BJ4E55inEALnygA1WP1Ac7IVxrWAFR9Vap6rSPGdPfKJ6Eq18BILO9hVaIDRxQwhqt6Qq0jTArZRUgATIiPKmQ8uYGQ7lFGHT8q1DRUUqB9T6gAF40ANnyl7qiEZlLuMQgAbozEmSDN9K8WcLgFcWRYU8SnWXhDIEjwPLLrgKuwAoMpcf7EqYsgAX6NGDDLdpwvnsh7W63ecEYOGQwtUcjwTYHGeifBxDdbkOofQ4hrDYDqR0oZeAOk2QnmaxkEvdEasnhSUnj4phQs8SAGT4sMowIxMwUQSYoYANB8HgK6AyR8IC%2BlPiURLJgUu%2BOFtkEgfBCFwFC2LCW6Q2A5JKOUOA8N6hNFaB0ZG3QjpckALLy%2BpKpbWWGsOAABOQAyAQbG2LsQ42RSRlEADFympABgSpjRKeMATdAXaqTkrzLrdWbK2fqnY4CAyeNqfs3XhTxKI%2FKVJyoCQnDfIASDlADq6oAJ91vq6sAD9Gnc7aAFNzK4H4wJZnO3AQApkSKm8qZPM5GFgSbgI8QLgAUvUmwN%2FYowBlciuAcCypYAeEfFL5ValTxmAGgvN805ADf%2FoABiVFT8rYAsGUZKqcMmB5UVcuMoU5k2OGzYYKkwdMAAra2odPsmLJfF4gBLJTgN4CAbBqSAAHgAFNZ6TGgZFhJ4gBGVy6dPXN8oXiAF%2BAysx0LIbjgIACBUvtPDa5yHXgBeEP7GdjjF2qimm9l85uiUnhXCRrsMk2iBgjF0S9boUPxgukiXwdLmX%2FRiAWOdPXXJroHDnmg50DDQtOijxtTBcfTT5JOIAPjMwRgfGFDwtYgAA%2B0OHgOzgGX3pZsq%2Bl5QXkEvDeS%2Bl%2BgyH6zGG7MQBQ2hnQTnEMjSrwDxncBQeke3BVFvZe9Lt7g33qtbACBYADGX%2FHBPTKVHl0rroyrpd0gAHrUi3xGsy4vJcy7YIrsHDIp9t5QrB0QSGG1D5pKKbfxrjR1%2BnxOzI5bp02afxX2nArEZChkNVB3DVP3M1vydB%2F1LW8EgAAHcACu8q1gBY4gDkxAAhPUbm8gFy%2F2dDgJwAlzYCrRIAAEcn80CMCh8SC4BAAO4D9TgEDhDgYJnGVSFlaml0%2FxbzNDgFaUAHT9QAC5tk5Rg6lsgodz1RhL12JFR%2BxoVABCmxBlWjJwD3ljRDIQ3wZHmVGG0102LBn3vxMxQPrR70c0wwHxtjgEe0AHm%2FQAMMjAA1t2XRTQjFxEAEd9QAWZUrhAAxvxcVGEAAnlAEFoFmB5DhIrOAOAsQMI8cNgCXLwErGUZwdmZ8dgbmXmUrPxcra2DgJIDQUIbwZwRgGADQMAMNW8QAU2tug0xr8mCA4scixDx5QY9ORCVfRoA3Q4BijgBdA%2FB0AzCeJ4MdBIB5QABveSBCAAXzwlQBrT3is3Qi%2Fjf2mLATgkSTgGxwZBglgQgmInfk%2FiohojgHonnD%2FmYhpTpVgSeUAAbouTflRAp4Q8DjRAoHB3S42WJ0CALAUQEwOAQAC%2FJECkIE5ABL8j3mIgBLk1lmeIDU7CdG6EAAlFK4ZSAcOAZ4qcWjWsFEzSBYNqFE8BDEtgMRCCJ5QAWMU2owxZEUTYRwM9IE53wwpAAYlUADu3QAcAs%2BN5RC5NRAB%2Fs0ACNjH5aoO4gkCCT4748cf4wE9AEEuCMEyiPEyEmlX46oWWNgRsNzJLUwIE2BVAJAXQWUVARAlYgjFEjJc4mgbY6iWWVAMBQAfOUflad%2BSUSGRsdtIlYjxqQMJ%2BUsBt8ON3SiMsBNgONqg%2BJABOU0VXtKePWKPUvjvmeIAG1F8sBsMSBGx58eIABdOAFAOAS0kgM0p5FXQAfr9AByA1OC7UpyI2eOxzgGblzTY3LMFMvkwCcDyNQDeNxI4m6EekaL9SeG3VMiWMLA%2F12HI3rK1J1KzMQMBTbMVADQuKjKeUAFnlc4boQAcQVAA%2B6NxNPFhEAkAFNFesiCJLYoiAO%2BJBKMqAWM%2BMhfEgdAaOCJIw6zLvdMzMmYs0vgaAEAeDIgDM%2BAZ8okuUkAsApMBYJtLUF4pnEc7U3UxA9%2BaCPYxsZ4ncPIUiQsWcy%2BBcpc%2BuNqYqEiJ4Ncjc2sPgBYK472LM1cR42UZ4gc8cbHJ4BecMkfQAbfdAA%2Ftz3LgFy3YXShbNPNjNQEbAQ1METN4pQCSCQDYBgETMfO%2FP1JzKjNHJJTwn9TgApUIyQrgDwBQGIJErEtfIEBIFMBIjNMbKQGbNbLX26HFELBpHtMQO312F3wPyP2spP0cpIJl0QKvxpGsvrKeUMIMms3n3jIDC%2BnpjCm6GeP%2FMNQWD1L4AOE2HgqqEionIOHArHNQGjhJULHmMf38qX3HPHD1MqFbOew3wxMcqwkiprVXB3LX0ADPdLOess8uAGMmYiSrMtKzUiCrMykKEu%2BWfIyOK%2F1DK3qmdTvUwhzefZzSCnidqlKyNOCIdEdfqmlea4a2zetXK6a3U6XD1LahSMjMdQsVDRIvoka9hHAcAKAI8ZwHAMAYAEw9hDarMpAj1H%2BGXG%2BFiOAffPCPIRy8zaBM0hAiAZAk67vdAuOc6vCAAeSgBwBMHQDwhAAIGOtWvYpgEQO72BqzL3081%2FLgEADdFR9XnfnfQxqM%2FKXaXNyzobfZNB61AOguCOg16%2BiZ4yBKmk03M941KkgHANgGgYdd8LtbOaMQAYBjuhAANOUAHvPP1Fi2SrMga1qrmnm4ddm50BGvoigwAsW8W3TFgv2QABfM7xeddM8RiTVpntRhlIBdNJhJAAk41eSF1QtllF1JtcqvywhYsEzgB0BcEatVrIMoK70bFQC6sDvDUDqQMbFRvRuRogGTKgCrWjmcDYCTLgATvQCTpQygBatQFFDNKfBCFltbJcvJtdoqmrLws6H8X%2Fi8veJIL9qoNBthLoMYOpR1oHENTgH8SnGbrwgrtOOXG4JNDJIpLC1gWFKQB%2BN%2BKFkDqFklMLFrvVtQNBrOqCVpslxpsQP8TggoulXokrunOQtNJko6tQDFVet2qOLwmeNlk9V3r7veupRnPpUbKmDjol2IBMBQDCHHB%2FlQCFmVolv0Nm20UAFGDEEboLasqheVALapig4QANCNcT%2BUOC76pazSoACik75RfaF761l6szdhEDgA0Asyh9OLL5mg874AkAsBF8oAStUBMazTmhn6jKq036sAP7QgdAszWynR4zRL3xcSOSeSfle6q7YF%2BHJK%2F6cb9QIwv46whZtIVd6jxQBCO6XjRRVcr1VH1HhyaahZRQAByPecUQjTeg%2Bs0mW1AQVUlSc%2BCH1G%2B9R%2F%2BbfakakQ42%2BuCNVN6k0uAMAAgIwNhzSgAbh6rMDQe4rXEbFy2EtEvEq%2FKzKmqPpSvhjgncfUcrMfrgEoarRAAgEIUCdEoSekodudFiF0qQADHjQeENVGCLLtUAHpzboZRhRiMnR0xjulisp0wcQCCKxoWBDPefxX6ix08tio8xBdAM0j2p8ic1snE8cQsfxflOjHkeRucRiZiautGc4JEm3PgZyPSEhEwWUX46kfxWWZcHAGACANSmARsAAfirSBPIVzQWfUeWYWAhC%2BWKkJPNOdEeaUhFwvHRlGFLKojrBOOcfqqOYGdOfOeYiuZuZQAeaeZpvflcbOeogReudua9U2LgC8cWaxcBULEjmS0RdubMO0r4rwjcy6aQGxqzOPr4CSA9VcfhcuZxczPInxfsfYM3oQh9RJcDSyfFhCBybyYKe%2FL4Es24pZdTMsxMHMEeVlmm0qPNyOxOxFHFClDtwVGqCVFaJUB4hAGRDdDYbyOAAKPQCKJKLgDGJvimOpBmLmKGsWMZYgmdeSz3jfi9RlMLDScheYnxZ1fSTAUAHIiMNlJfewNVslklSUNvVuovV1JA5iXPgUSqAAgEIaAAMQAMaMfx6YWT6z03M3s3rmoBYFmg0KVz1z8JqRE3jw6QngnQ%2FGAm%2BKAwvmVGWK8yKingmjLoaLL1UBksFhyxmiDgmKWK6U2GdBiiMIyGII23UAbM9Knzc6xXpX4BqQuiejnB%2BjENtLhiszZjUBGXq3ZZFza24B62U3mJeRDS7c8Qukx8oCiwoHZip2zSZ30352eGozl3V34nF3RWeZ4BMqVqqCxqMMJqSHnyVWqzEo1C%2FNRgfdhh5gE8bQ5g9EXU2iTWeqjCw8T5DBqC0MsA%2FE95UtD5vQMtiOz4QsKPH7YFS3ijy3oAq2%2FnJC5g4BAAlwjgFJHmAwWFCwU5AumOieFXUPVox7YtJlQg1mEWCdzXPR2JJA23OnEw%2FmFGFuzvDEzNLGZIflBdezqzIKrnNlnAwYbLr1dPGNCeEAA34xjJjEh0YQAM%2BVgrwp7ofwvl6ZrgWSwJzPgDmjtJZCTUzSkAwA0h6UGGjOa0mG%2FnqjwX1m76HiAcpRNGF5G25RIrRRJ3mKzT9yDPfi%2BBxSNSozenmWPUFKlL0oA1bmNLYnqXdL9Lyv3Mgknyc7WvDLjKoyL24BEvwFUubPdxaLjx9XIqmcv3WuDz2KJmCu2vgOzPGsnkBPuO%2BOuOmm1WzdLojtMEZO4AZCJ9qhVpTgycnhqSq0Aw1Pt17ZnYFgyXo4IAAA1VgZ4kkHPHhH5DIQAXHIkr9Pkt2KYuT2szvWq0zSx6J7s7A7KhZ6zX3zvBLXrXbXgAV7T3ksN2wPDPgeTPUACqxAnlow%2FhHFSxkYcBqg3E4TABodySj43dieGJMAFPzDGQAG0UHg%2F0WZZY0xPo1cBCKdk8%2FEHP3oc195COaPw8xorh4tvAqBvB%2FFjMiO%2FRSDQaq1yOCsEsDyMyMgwgQB5R5exe6PSOVe%2FFCtisMjhYsjJYcjEfCiujSigA%3D%3D%3D)³ |
| **收尾** | [怎样检查一个形式化证明](BookExamples/S5_Checking.lean) | 第 22.8 节 | 证明是否完整、依赖哪些公理、陈述是否忠实 | [运行](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0A5AVxCwFMoAVVE6ATxwAUpQSBhCAgOxmA4HMAoUJFiIUGbDnJIAxt2n5oIQiAZMQJQeGjxkaTLmWkKVWjgAyAZTLASAZxwAlGyCQcOALRIwkm4TrH6%2BERGlNRQdJbWdgocAG6uwLaoPAL8APQAtACE%2FADEcIA03nAAjHCAbGmArdZwAO1wgNHygBkZJYBY%2F4AEvoAOpoCF0e2AcHKtgOQGgCRKgFnagCgEo4CQcoCznp2A6d6AMVmAg9GAnaaAqzaAEP%2BANOaAZnJFxYCADABMcIAHXoCQ%2F%2Fz824C0coCbfoBfih3dgL%2BK7XCAA8AAFAAeAJRwgBC3dqAHgVABYRgBh%2FwBuitcPp9igAGeH%2FAC8cEOAFZAEAMmzqgApXQAkclM1ktAJvxgAA5QCS3oB4fXBgFjFXEFaZrEaAVWVAFRy7QBA3B%2FEA%2BAqAE2tACXRgDHowBG%2BlTAGjKgAk0wAP8QDAJmKq3BgFO5QBTyoAcAjmgH05QC%2FAYAdeUAXHKLQBwZoBcAkAb6aAFL1AMr6gEP5QDfcoABuUAEnKYy65fLi6Uyy4uPTYOAwr4cf7yvVwAAGeBQODAalY7C4KTgHAj4OGgEk5A2AWDlAKGxgHH4lOAjoc8E9G5kwAvgW7ANBygCN0gHDQBgLpc4HA0GESCA4HHmGxONw%2BAB9BHwocAazIHBI6DgAC44NGYLH4%2F2k3wSoi4KiMfPUVgaPw222ACYkaTAM9wADUk6g0%2FQl0ACAkVQDf0Xrms3ALAqBsjvfUa6DrwI6IhOU4zhGgDY%2F4ASYqAO%2FKgBwKoA9GayrCo4omi6KQfwEZzvuNARnAgDSckhJrgiSgAziYAV8qAJDmZKADIRgBq3oApq6RmeF5Xre4HoBGbp5Pk0yABwW8zLFSlzFDgrHnpeJA3neD4Rs0gCMrnAZgkK4gKAKGKAlPmygADFvMcDwnAgAMSpuRmIYAZCoGh0gBuet04KAOn6pkYm6x5aYhKlqRwgaABH6gDwOgCZIVIA0F6APF64KAPixgDEsYAAOaABN%2BumAKfmZKAOBKpGITFgDryg6AKABcJgBgSq5bZaYAWgoAoA89ZkoAptZzIAvwmAJDGnnqQCgDcCYAifGACORgCYSkl4JzJsgDVcYAjDqACHmgAIRiabqHBJEYcCgwCxCQQ5sdJCmABKKgBRRoAMCpkmyIxhYAaP6AIvRY2AFzmgAWaoAgB7goAFOpzKdgBQcoAL26AKXGgAL8XRjnGeqgD47qaRVwIA%2BAmAGV6gDX%2Bg5gBYmuCgBi8h9%2BbBYAhTbUYA8375lpvWqeplGIYA%2FkaCiSbIfYAy36ADnmAOAAdq%2FKAADpgCBkYAuRmAGiaDrqsd509B95pI4AmKmAPfR%2F38AAzDNHCKEOHBEApgCf2uy7QPIA98qKej8xcv0JrrHUgBBmnAACcADscCIR0ZzgtmgCj%2Bjp3S8R6cCAHAGgDsFoA0O73IAd7qANRKzQRrkvZcHASDfMAEAgLYEaXIA4aaAG9ygDU5oAfDoApGXtMD7fsB0HcDfgRgDoSvcJKAIbmzbxYAufKAGqxAKABaKuWADaKTaYoAwdqAP02gAC7iauLGY2GaADEqgCo%2Bi2ZJPYAv%2FHGYAqXrgoAAkbKoAzsqAP7yJrY3M4JaoAWPJZ3AfriFggaAMUJgDZcpmXdNiPxcAlXbo3XAABqFhwGwV7XBtgCSioA4BaAHymN3kp9ACSHAAGYQGfNgAO6AkQHYWwSBeB2EDIAPjNABcnoAZPj7iQQAOLABgAACQIOvQAV4GAAqlJKAIRqAC%2B9QADdGAFV9a4WpqK8UALJKZIpgmgBPAxCrY4AAHIABCEAIDjgAKLfCQOAdA0RGB9kTMuf8CYBwpBAmOOSM4WFwDPGAEgHATy2DgBAbyydA62AXAAbTjBAJR3wYAABor7oCQLYWwwBpBIHQDgaQqAIA2JIGYgAigQCAy5bCJhPAAXUuCSCYOcPKY28gCB%2BgAxxSruCQA7oqAGV5FugArlUAAeKOdABryoAZsVABxciaZolwABUf4oCGJIMYiM6xAC%2BKg0BmgA3vX6GcZo%2BI2TVMAKdBgAkuUAB9ugAXUMANQq6x6BwEACmEcA3HGyGohHaLSGgDO3KMs4boikRg8V4nAPjOAngqYAMVUARy0AAbpDTmg3UAAvmbIKSAHe5QAzoqAG%2BfGsFyATNMAMKKrRwQ10ADdyAILmAG8fTpFIiojUAAQJWzABjaerDWgBCKyLACQAlkqAE15L5ZxzQ0xbjXSCYS4CAA34xSNdAAVxvcI5lVACdDuk4EnStoPLZK8X5izIwsAsVYmxdiHFOJcRUwAkAmAEujKujTABPuoAU%2FddpfMANHqgA9dMAF5e4Ihpy2VIAOblrjpPuLtZ5RVsXSrxYAJONriAGj9WZgA0IxFXAegxstQTMAIKKgAO6MnriQAs8qLFWLxd5gByTUrJLS0gA7M0AFgJ7RABm2oADbzBRWqPk2dYvTOXcsxJRLOQSc7gkAC%2FRxoTSACpzYukJABrcsfZsGLqJJK3lQwAC8bghpoAM%2BVXw1wBLKXis15qLWWlJM8BEGH3AhoqnO%2BSjwKJIEolRaiNG%2B39tovRBijGmPMZY6xtj7GOOcdIVxTUOA4AgF%2FBwJATwEBnRwiA6B3GeO8b4gJ2EwkLqXSutdJAN3cUBIAeENAC4BohZox1ADmRnRAm%2B1QpOXbFAAgJBJV4xroAOw9AB52r%2BGAn6SBui0kjJK5I55jznXADa5IqqGirkQmsgBTc1rqQgEiFdqMwBA6fN%2BTWb7A5mqMK1xcRocAAVKgMASD0AEI6AHAANzrVbmPM3RE0AF3RZKKWkQdIAYGDAAvatmLa4JPbe3gFooOBEENkjdhrADGdABhcvcDD%2FBABsptHMkgAgoPWBYdEQ4WBUGkOOFIOBBGuDOIAMB1cTkkJfG%2B2SV6Fy1tEJt0GQ0iXDmuoWwYAZAyQ3TwvhAihGrlEZcTIGQ4BrDJM0LScxMQRhWvWuAktpXUUAApp%2BkATVNenMH6gBxBSwhGTi94IJwEAODGwxFYCUADHaY1oOzHBJTSqVVaqo3RolTEcAPP8A7NALsPYwuSOHKOMCZXZwLiXCuERI3eBmTmbuXCcADztuSzJUrD4IsZCi2sQAMXL3qOk%2BzEsoegxdq6XMl4JZ6zEUsdeCAIwr1e671%2FrUBBviMAlIsbc1uCLXnIuGMn3RHJlHIt9Ee4VuHjbL9haS11vbd26sCYzQZYq0mrNUW4sQAEUQiCOYzEeQ1wNOqPWBsOimkAPiuY0ySAF%2B5BWSsASkUADAB2ZEIW3aC9zzb2PvxiHGTqbMZhHqB1vrZbq2YdY6IIj6LyPmiAAgVdoW07bSpGIlgANQRd86oRWmjE%2BrwHy5hcyW1sUAi49SelDZxT9Ypu5n6wAOslAFgsnr3OTDve7CLGAQ5xH89KAuA303jc6wD3hdtIsoAgDFtL%2FgO24CJQdoSboJp267QGCaQAICqYMPsfe%2Bz8br1mOfRB64JP4%2Fz%2FiQQBccEAgLARAmB8CsLx%2FgQCXpGZACDkRHQAAPqABZNAE8b3NRYKPRZoNFglROPnkCTfaU5qOB3N6R42tvx4KHtuizRm1zqPcu1d67OHoDdAnHgkn%2B2pwX%2BuYCP3q0aFXxMDfPQR90Su%2BPnOk%2Fq7T8TqfufQ3mD891pcMoieHAIFrwvwmAIIvYMboBNtjkPkEUAACzlBVC1CNBwC6zNCAB9wHAK8FsLsJuKcBcPwDiACDioAD%2Fa5cykq8%2BggYPK1EjYTYgAP0YvTM5jTgiYKACPupRPKJmD0IAMdy7QgALqYf58RwA3AAhcaXA3CZhwCYGfC2DoQAC9cAtg8hgASETFD%2FDvAAB6AA3mobYGkIcAAL5wCADJwPIUYf8IAG3A8hvw4INkeS%2FA4kshBsghrwWE00shcIBh6EchChWEQs3hSIcychmhcyihWECBEkN0gALHKAAyroAGR6hkcAAAPHAMuioWkSUHABpOCNgQCIAG9phKgADga%2FjWGAjFFWz5DUEBjXAAiuqSyACGMYUpGNIIHBAV4Cuk4F2K4B4F4EgCoWmEQuGIANnAdhcyOh%2BhhhJh5hlhhwNhdh4I484htWgA4JoShwAVEeH8BLLtEhYwDdHOB9GeDeCAABBEMeCCMXAKMWcRMaiOMQoTeCUGkGoteC8T4QocsYABG2gA3crNKACB5oSg9u4e0FhEsogvwi4IALiEQxkxehBhRhphFhMxvw1RcABoLo2Yr0gA5o43AVxUiZiXDor1GvA3REq1SmyADeGdRMCJiLUevDdECVkaiPCPsKUIACCatwNxcAHUwwSmgAZX7DDAg8hjytIyH%2BFKEqHqHhGPH2GnxqKsnslwAclOTYYpGAAackKSKfwIAEembOcAih88gAB6arAmign9CYg3B7LqiqG2AaH%2FB%2FE8kUpAmmhOSglYSnwklkTVQ0yACcpvKGNLiDcRcZmG2m2JKREXAPITKf8LcRMe8ZobxM2JGP7EOCQAAI4ER5IKlwCAAGRIZMqRyTXOWNcASVWOiTiJAlSJ3LiHHAyWnC2PwAAD6NlfhwCtk%2BoaSACd2h2S2TthkM2QOc2S2axMAF%2FF%2FGQMotwEgFgIIkOPsZ0YcSeKcUgGcQRK2bcW4a8H2a2RGIuYIsuT0S4G4KuWcUOBoktLYBghuSGZ8ehPGQoesK8MsMFGcLuW0R0YeUcb0aeQMemVmR2TcfcXeU8WoS8WouBcUGkPeR%2BRGEwL%2Bf0d4LWl%2FBeahdOEOAAF5kAQC3lqIFlGTmhbEgVylwBpBwCQkgAwkTEjl7lsAhbfA4CUUwlixLTYUlJoVDjva%2B4QDBxAWZFqIAB8KRRFzFSA0JExBFfZ%2FAkIsKVUgAJVmKQ4ISjMT1YexfycC%2B4lJgAVJyyAB1%2Bg0vsPBSkBGEZV%2FDYOgCeEONYuABUgIcIWcPsNhDZTpesBKIAAHeCycenm%2FApS3k9FnR3wXm%2FCdgfmM6IBnCQW4BkBOAAAGsADLuIa4a8OCMGVuYGTdIIWyIALCagAznp1i1TUSZgAjihc78AiwcCLkEDeBzkyRnhfxwD%2BzRlqILiABAhP8G1XuO2vIXAEUj1VFuEUUgeV0SeMeScQMRcW8SUP8ORYcDLqWZmFWM0PhYWaUOaPkSBcoXaQ6cBQoWVTzt2GmZmc1QDu1dGagEZAuCtSEZ8KgAHlkQWeEXOO2m2E1YqVkX1WogNf8ENV%2BSNWNX%2Bd4FkbNZDhLj1lFmtJEmsTkeBddeCPBHWH8flIALPWMNWRSKuIRU8eUYJAayNAVFcAd1MmD1ORAZY0ORBZtgkEEY15WArFWFOFOA4AUABEykpQlNcA76pQsN%2BZhkRUqASA%2F2d18iC4cIp1%2FwUW11kOtN9N7FEATNcY0ZeAuNtg%2BN3Yd1vw7a8eaVcyW5UFrxcA%2BtsFAZgAd24PyADPyoAJ3xccox6wgAVEaAB%2FavUeqAGVQqaC7fKPBKaOPG%2FF5W2FAIArosNUeccYDUgABQEm2PHoAKo63erhbc4IZt1w%2BIlttUlEvSIZcAPQ1ETYVIRUnAP8lljVCVUdUWSNqNtgypsNRwkENcC8N0%2FKOc4c1wgAfkamQXUA5S09CE3FAi1o3XVFTmUzhWUuVa1RbQo1jYYQyACeGVSIAEoG1IRUicqQkWcAXGLQ2BiEoJ6wmVOV%2BVD02V%2Blrur2Hug2aZJ445k572SYs5giAOAAIpfVOTfbVXAK1cXaDdDuDSvAEAGM2M0FuVva8JiJtDXE%2FIANvxjd4c4IgA2fKRgaUcBaWGIERWr82C0ySoAP1P3X0zmv3v3B0%2FknlIVrmQ4X0TnP24PzkEMrkTXtoF2brAH%2Bxj2uHKSV2QUlD7CPm%2FD7CAAceu0MjBqasPsFRkI4ACZpyoaIcAgAI35sHMMRgINIM6VwCKSZ4FT6V4quH6WD2aVDoy7r2HBYGwWoiSngjKRbkAgvnBSvROT7Wn2HXAAXkYW00nVtUdUf1i2S3oRvWf3MOx2ZjwTgiABnupbRnfGdzSoWiXQ9%2FAw8Xcw2lRcRY%2B0K%2BXeeE08Q8XcU8QGUvYHdQwDcQ%2BeZedZRgpHd%2FRPdGak78GLTzVBehHaYbdNeCDPfPYve2svXo5xnAALIYyEaiIobY52PYwzSUgDk1UZKiKUCDeLl%2FTHd3mGXIT09GUZLUJ8EZDUzUHeSEYmTNWiOCCPtPb%2BPCFjVFhRNmLTHyoAMoJGz%2FwAIIpJIgAxtaIR%2BnxNpwZgAiAC%2BmhyUVC5XALov7PuqvevV02EUof0wNoM5eSM8ADkeM2RZI1M8w1tE2BteEaiGLbUEsyk%2F8Fs7C8cL0180ID838zLubYAFLK%2BVGRMkQlhk6wK1xQZwpekZvT0p9p4RYlElTxthXxKx9RgA%2BcqADTmgSaC57sXQBQzUDT1a4%2BdS1SkekfYO9v8LdfdbSx1S9R%2Fe9Wop9T1tNb1RRVCeJR9XAAhUQ6ucDXC%2BHqXcoxS1kcJUZA5CTfCM0Danaoll%2FsM1AF%2FBegVoAH3RLJKRNkG0WR5cgARsbk3wg8gWvZIeSoBqKAAbygc9kZkWGzTQSygITXxRtDXB5QaAVuCIANvugAf25oNC2XX2s%2BPHiGsn5useuqvfOpvRvMMCVwA2twCiV6vsv%2FAEXrANnNh%2B2E3oOE2IIA5sulvLZsuy04WcXcWQBqL1sWvKQVEPGwvDvWqADHkfcDyaiMO7UNYe2gLULaMQDrk6HcQ768OxqxW4hSay1ea8eAHT80a%2BNchfVZxRhXLYTfCCU22EPZZdZUIMw2tMGRGEdYBQG9gYGYacyztXKXSAGweyG7q1Rfq9u%2BCDFPBMIdk4Sw48dTO0ZHdWYqgKMSU20%2BkPHuvQgUcgkckUZOkY2%2BkaUHkYyykdaIAChygAo3LWjEVpN81u59Z2MiuZlDMQBDiX0uNv0KvRslvUcqE4DytStKsycyR0cqvlveOsnDIXvGsDG%2BuXU3vx5Q2ADbamyOqNmAaIUaaACE3eCGsFtA9M0JRxpPa%2FsLS0WxgyW1LfC%2BW66xAIa9W%2BW7W%2FABJ7u%2F23dZ3bzWHlDqq15z54%2BH5ymwF7YMUEF0Lb3aFwNbzTpyoRguOyUgrVAD3Ulxg4OwuGe%2Bl5DmO6%2BxO4ulxUtNO2m%2FCMw6BxMeB9tay22xMZy9s4cBh781hxmWK4MTO7YLh8UCU%2FHuqCx%2Bx6aIAGNGY0zSywgAiCrgiZ6AfVDZnGhFTtEcC2AgZrowDQDtq1Dx6ABLhM0BqYAPeepn4IzOKhTn9TBwbLdhRwcAtUJnhRo8EjHXcyhzqrlb3nqANbQggxuiF1%2BHvd%2BHiCficABA1iG4%2F3bYh3UWgAC4TNCfdqfmjneQKABsjqZwDHAL94TQD%2BAD86gPukARFVwmASFvYPFbAXkHAJps0I5slGyF6GrDsEUIcNNAABxwDaZEHqjHLNg8rIys9mgkhfKxpKiADPgYAIg6NMSUEw4cgA0XJtouEFIFImiWS1aCHq%2FNDURIyAc%2BJQDhAESADPsfmApYlkbyb1ereuqIhmtNaHqDyosHri9RnTTdADbwCBHLqB6vmMdNdohAvA8IAGbRgAUiqSTSAWJQDzS9rQ8QIsLW80AsJpgvXiZf6z7aIETkILz3BMaRjJ8ACC3wPEmwgAy3KADJegCDgklBtBH077zO99mBaoX17%2FhFNBJOr8XDmlXLr4B8fknGfmounAng7JiO%2FoRAzK0vn67BZybeG22ENDTIACD6gAoHY1yIQuiYiazUSABdcoAA8axoSm6oVcGRqCcAY0gA01567Yp4qBQpRca1QLyADVEXBi9JlIv3ANdxnyfln9JnAAXgIYc4VcLOGpiCLq9ZQlkQAAf6AGbJDywaC690UlEJKOqEUjes8UXGU0JZDuZ%2Fov%2B2YJKN6x1AWQto5oa%2FvPAIGJQoBbOQAM8GNMAEBvGmSYhyQOcSiDqEUh79BggAWtNeI9YXEBMDZB1BAACtqAAUe2gTuYfKflK%2BH9SCrlUQqvmfzOTyipU8cARmc8KZj4CwE4A1sOoLFgEzCZyUzSE0JcDQKlAgwcIREOhF3API6ExoLjFdmhi54mwImTEIABXrQAMHx9YfEHRHgThlf8AEEHKNlAiyJ0AzQfRNpTKQjo6UY6RlJOhZQzpt0qydZCohKYX4gIS%2BWHItDCFDpIhZiaIQygnTMpp0s6Q9Iul3ynpz0iQ3dBsn3RP4R4GcAEMElCReRAQ7%2BKpDUnqT7Aw0TYfYDsn2QNJwQrqT1D6n9SBoYk%2FATPCaAAyABRNJbhBo5YOoFwVWj%2Bzw460JABtCaC3wRhShx6PfGegPwKR%2BAcwO7EdAexPYxo%2BwJGMjE6zghkBuMQUGWlJg8hKY9MJmPaFZjsw6I5oTEJnhAFNgAQgAM%2BjAAY34rtAAU4kd5TBemYoOHWgKiJzMXkM4ACD7xlVP8f%2FKTGolALBZOiUBYbFwBmwBDF8Y2EIaiKH4%2F5MR0VULLNjxFpDvsoETIRoDjxRZDQksHEs0DQL6w442BV4JLEAAPnv0BbhKZHUgAecSf6%2FodeM2BhiURi4cGRoW%2FmiQf548csDvKANBAAhAA%2FqmABb9x6D0JAAfWmABkM2NKXJXklEeNCaHigEIr%2BN0HNIAC%2F1TYN60IgPQj8M%2BdEUoMp7Yi4qwAHAGmUKa00tBOgg7G%2F3RQf99ggAF2UeggAObzAAP2aAAcZxoGGjy0PofgPWAYKxpmgrSK1lS1KDMdOO6EMNl1AzFzJoKXXIMZlBrjggZ4tEOiG6GhglkoxsYw0U0jZDetswCw0gdf3WCNtAApkQ5EiKn3AisbH4AyoC2AIb1mqnuD2hAAqvJcYUR8eehK%2BFWAew7q8I1mjkRo6UtOapkUoIABMiDMdTQfZh1suQnKroU3nLvYe6y4xkXAEjYmglMOY9LrXG7qoBjgC4VHikQLaJZZy15KAJsmUZkhJYXSYcdUjxT2hL004y8evUbbjMjCcAG6CaGuCABOC02AG9jIboA6nAHiDSBPE0PUTmdUVYA5SgsrBTuJ2fEadH2A3L7m4zlYyQYWkzZEO2k%2FEEBvxhNY4J8H3HENDxnFE8UtDPFLjBEmtS8ZLFfAc9ueOAUoNpkxBP4YEzSfNLs3XxBoM4oIciCGKRjvIh8WdNAjz0%2BTnJmwHg8EFXCuyygAQl6DMCGLtqY8XBeQRxOoPQkyAsJtgEkd%2Fm0Q2TMJ7AeySRyyDaD8gdQFHF%2BEADq2oAHmFSxvsBmEpJAAcnK5VAAh4oMFLgljQKFMHIKocnIvI0ENAn4AAAxEChoQNpG1igvhZ4kXwTJwACpuUr4tCCKkGwfmxQExIADwif4A9EChshekgAIeUhRZ3QqEmIbDNgTQcADKSVPQgZSvifkrUIAGvldUJYz1zoplcH%2FasRRDjhF8DY6vECer2yopUZ4iEDaIZyoztAg2SmQAF4ZoUN0D9DuYAgdRhKcYPNIpDZJGBbU%2FYGlLgCXT1iEoOONsXaDjAyQdsVjNREmj8AHY30UXkpnGnrUaYr4WUINGaDzSt%2BzocEHdO7oVFqILoG5LxAbLXBteiTV8h5H3J%2FUQ6l7Cao4yvI3lwQ7IuAAKJrgojV6ksECTuXmnFVkp4gnjhVSqo1U769VFeBADPCzhPg80zqoACTCMTjhLcbv1cIWtCZlkTS7kUPGETfKVkXeLzSJZChGXGNKSbBRTQzQCmZenKm1RyBlMWGXAENFCtBsCDWQAHDmjoAAKBAOPt5E5mnU4AvM3CdKzOoLgQAbMmcOVLlnoQnZ7M8qdewi4WsoaaNKppLNRC2AXOhNAHGLUlZRY3Zcyb2QeAraaCLWfjDMM0GCYeQspsFHKWoXvJYsipsFGWT4Szn51omRdD2TOAa7Qg444TAOU8Xg62AgmltONobWgrpyIK%2BU3OTnL2qtNA6JPZhj0CtqURnYW0gEPtMxBwTkJ5UgEJOP6CAAKWKXopBACKiV0ViJipqCTMc8oAA%3D)¹ ³ |

第 2 阶段的“推理自己写”指：不引用 mathlib 中关于所论对象（素数、ζ、Γ 等）的定理，只用最基本的运算规则（如有限和拆出最后一项、二倍角公式）和自动化策略。

每道例题的文件开头列出：书中的结论、mathlib 中的对应对象、显式引用的库定理，以及形式化陈述与书中表述在记号、条件和约定上的差别。不安装 Lean 也可以在 GitHub 上直接阅读。

## 对读第 22 章

读到第 22.8 节时，先在一个小例子上练习核对报告中的三件事。下面的命令已放入相应例题，打开文件后在 InfoView 的 Messages 中查看输出即可。

| 要核对什么 | 在哪里看 | 怎样读结果 |
|---|---|---|
| 最后要证明哪个命题 | [例题 2](BookExamples/S1b_RHStatement.lean)末尾的 `#print RiemannHypothesis` 和 `#print RHBook` | 一个排除平凡零点和极点，一个限定在开临界带内。此处只展开定义。 |
| 两种写法如何衔接 | [例题 8](BookExamples/S4b_CriticalStrip.lean)末尾的 `#check riemannHypothesis_iff_book` | 结论中的 `↔` 表示可以双向转换。若要推出 `RHBook`，还需给出左边命题的证明。 |
| 定理用了哪些前提和公理 | [收尾例题](BookExamples/S5_Checking.lean)的 `#check vacuous` 和 `#print axioms vacuous` | 前一条列出定理的类型，包括两个假设。后一条只列出证明依赖的公理。 |

**试一试。** 例题 8 的等价定理与 `vacuous` 在本项目中都只列出三条标准公理。为什么后者不能排除临界带内的离线零点？

**核对答案。** 它假设 `1 < s.re` 且 `riemannZeta s = 0`。第 9 章的无零点结论说明这两个条件不能同时成立。即使把结论换成别的命题，也可以从这两个条件推出。只读公理列表就会漏掉这个问题。

### 怎样读一份大型证明的核验报告

先定位最终定理，展开所用定义，再沿证明回查主要引理，记下哪一步调用已有数学库、哪一步需要项目新证的估计。第 22.3 节从零点位置推到素数分布的异常。读第 22.5、22.6 节时，可以追问每条路线用什么估计排除这种异常，再按第 22.8.3 节区分能自行复算的步骤和需要查原文的引理。

| 第 22.8.2 节的材料（2026 年） | 阅读任务 |
|---|---|
| 11 月 20 日 Alpöge–Claude 路线（第 22.5 节）与 [11 月 21 日 Lean FRO、Mathlib Initiative 联合声明](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) | 找出陈述比对、独立编译和检查器复核各自回答的问题。声明核验的目标是经典 RH，不可把范围扩大到 GRH。 |
| 12 月 11 日 OpenAI 路线（第 22.6 节）与 [Main.lean](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) | 搜索 `RiemannHypothesis`，从结论回看一般数域定理怎样取有理数域。开临界带内 `s - 1 ≠ 0`，所以乘上这个因子不改变带内零点。该特化的数学理由与整个项目的核验记录要分开查。 |

**对照习题 22.8(l) 和 22.16(d)**，打开 [Andrew Sutherland 的独立核验报告](https://math.mit.edu/~drew/erh/)。报告于 2026 年 12 月 14 日更新，针对 OpenAI 第 384 族。按以下顺序读，可以把版本、证明和陈述分开核对。

1. 在页首找到提交号 [0a7d702ba75d](https://github.com/openai/math/tree/0a7d702ba75d)、Lean 4.34.1 和 Mathlib 版本 `d13f23b7`。阅读仓库当前版本时，先检查它是否仍是报告所核验的版本。
2. 在全项目检查表中找到 `#print axioms`。五个定理均只依赖 `propext`、`Classical.choice`、`Quot.sound`。再看证明重放结果，区分公理依赖检查与证明项检查。
3. 在 `ExtendedRiemannHypothesis` 一节对读经典 RH 和一般数域的陈述。前者的目标是 Mathlib 的 `RiemannHypothesis`。后者对满足 `IsDedekindZeta` 的函数量化，须另读定义，核对它与论文中数学对象的关系。可回到 S5，解释为什么检查公理清单还不足以回答这一步。

**读完后，试着用三句话概括一份报告。** 它证明的命题是什么，前提有哪些？检查了哪一版代码、哪些公理依赖和哪些证明项？哪些结论超出了报告的核验范围？本栏目只用书中小例题练习这些检查，未在此重编两个大型项目。公开代码、独立核验和期刊评议应分别记录。

配合例题 8，可读学习笔记[第 14 篇](../学习笔记/14-黎曼猜想为何有众多等价形式.pdf)，比较“证明两种表述等价”和“给出其中一方的证明”。读完收尾例题，再看[第 13 篇](../学习笔记/13-黎曼猜想的可判定性.pdf)第 8 节，辨认公理依赖清单与跨理论证明之间还差哪些步骤。

先读学习笔记[第 16 篇](../学习笔记/16-计算与证明.pdf)，看怎样严格认证有限高度内的零点计数。再读[第 12 篇](../学习笔记/12-数值证据的逻辑地位.pdf)，对照有限高度和任意高度的量词。核验报告的读法见[学习笔记第 21 篇](../学习笔记/21-AI时代的形式化验证.pdf)。其中第 8 节逐步解读两组核验材料。若想用有限域重根和整数向量两个算例理解重复提升的作用与限度，可对读[第 30 篇](../学习笔记/30-Stepanov方法与theta提升链.pdf)与第 22.5.5、22.5.6 节。附录 H 提供两组可动手复算的例子。第 H.7 节从二次剩余讲到 Gram 行列式，对应第一条路线。第 H.8 节从有限表格讲到张量与数位，对应第二条路线。

## 附表：本书其他命题在 mathlib 中的对应

[A_LibraryMap.lean](BookExamples/A_LibraryMap.lean) 把书中另外一些结论与 mathlib 已有的定理逐条对照：先用 Lean 写出书中的陈述，再直接引用库定理完成证明。它不属于四个阶段，供查阅。此文件用到的若干 mathlib 名称与记号在最新版中已有改动，暂不提供在线运行链接²。

| 本书出处 | 结论 | mathlib 定理 |
|---|---|---|
| 第 2 章、附录 A | ∑_{d∣n} μ(d) = [n = 1]；Möbius 反演 | `coe_moebius_mul_coe_zeta`、`sum_eq_iff_sum_smul_moebius_eq` |
| 附录 B | Abel 求和公式（积分形式） | `sum_mul_eq_sub_integral_mul` |
| 第 5 章 | Euler 乘积（Re s > 1） | `riemannZeta_eulerProduct_tprod` |
| 第 7 章 | Γ 的倍元公式、余元公式 | `Complex.Gamma_mul_Gamma_add_half`、`Complex.Gamma_mul_Gamma_one_sub` |
| 第 9 章 | 函数方程；Re s ≥ 1 时 ζ(s) ≠ 0；ζ(1) 的约定值 | `riemannZeta_one_sub`、`riemannZeta_ne_zero_of_one_le_re`、`riemannZeta_one` |
| — | ζ(2) = π²/6；ζ(−1) = −1/12 | `riemannZeta_two`；后者由 `riemannZeta_neg_nat_eq_bernoulli'` 补写 |

## 学习笔记配套例程

以下两例对应配套学习笔记，不是本书正文的命题，放在 [NotesExamples](NotesExamples/) 中，同样经自动检查：

| 文件 | 内容 | 对应 | 在线运行 |
|---|---|---|---|
| [ShiftStableSum.lean](NotesExamples/ShiftStableSum.lean) | 对全部实数序列要求“首项分离”求和规则会产生矛盾 | 学习笔记第 11 篇 | [运行](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Flichengtong123%2Flichengtong-RH%2Fmain%2F%25E5%2591%25BD%25E9%25A2%2598%25E7%259A%2584%25E5%25BD%25A2%25E5%25BC%258F%25E5%258C%2596%25E9%25AA%258C%25E8%25AF%2581-Lean4%2FNotesExamples%2FShiftStableSum.lean) |
| [Mersenne61.lean](NotesExamples/Mersenne61.lean) | 以 Lucas–Lehmer 计算证书核验 2^61 − 1 的素性 | 学习笔记第 16 篇 | [运行](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Flichengtong123%2Flichengtong-RH%2Fmain%2F%25E5%2591%25BD%25E9%25A2%2598%25E7%259A%2584%25E5%25BD%25A2%25E5%25BC%258F%25E5%258C%2596%25E9%25AA%258C%25E8%25AF%2581-Lean4%2FNotesExamples%2FMersenne61.lean) |

## 参考例题：二项式定理的两种证明

这一例不是本书或学习笔记中的命题，供读者对照参考。它用两种方式证明同一条定理

(a + b)ⁿ = ∑_{k=0}^{n} aᵏ bⁿ⁻ᵏ C(n, k)，

放在 [ReferenceExamples](ReferenceExamples/) 中，同样经自动检查：

| 文件 | 做法 | 适用范围 | `#print axioms` 的输出 |
|---|---|---|---|
| [Binomial.lean](ReferenceExamples/Binomial.lean)（125 行） | 不用 mathlib，只用 Lean 核心库：自己递归定义组合数与有限和，证明 6 条辅助引理，再对 n 归纳 | 自然数 | `propext`、`Quot.sound` |
| [BinomialMathlib.lean](ReferenceExamples/BinomialMathlib.lean)（12 行） | 引用 mathlib 的 `add_pow`，一行完成 | 任意交换半环（含 ℕ、ℤ、ℚ、ℝ、ℂ） | 三条标准公理 |

两个文件的逐行讲解见 [二项式定理验证详解.pdf](ReferenceExamples/二项式定理验证详解.pdf)（20 页）：逐句说明每个定义、引理与策略的作用，以及光标在各行时 InfoView 显示的内容，行号与两个文件一一对应。

两个文件都可以在浏览器中运行（见上文“在浏览器中运行”）：[Binomial.lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Flichengtong123%2Flichengtong-RH%2Fmain%2F%25E5%2591%25BD%25E9%25A2%2598%25E7%259A%2584%25E5%25BD%25A2%25E5%25BC%258F%25E5%258C%2596%25E9%25AA%258C%25E8%25AF%2581-Lean4%2FReferenceExamples%2FBinomial.lean)、[BinomialMathlib.lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Flichengtong123%2Flichengtong-RH%2Fmain%2F%25E5%2591%25BD%25E9%25A2%2598%25E7%259A%2584%25E5%25BD%25A2%25E5%25BC%258F%25E5%258C%2596%25E9%25AA%258C%25E8%25AF%2581-Lean4%2FReferenceExamples%2FBinomialMathlib.lean)。

归纳步的思路与手算相同：(a + b)ⁿ⁺¹ = (a + b)ⁿ·a + (a + b)ⁿ·b，把前一个和的末项、后一个和的首项拆出，中间各项用杨辉三角 C(n, k) + C(n, k + 1) = C(n + 1, k + 1) 两两合并，再把首末两项拼回。两份文件对照，可以看到 mathlib 替使用者完成了哪些工作；前者没有用到选择公理，后者经 mathlib 的有限和与代数结构而依赖它。

前一个文件不依赖 mathlib，也可以在本目录之外单独用 `lean Binomial.lean` 检查。两个文件中都有名为 `binomial_theorem` 的定理，所以它们各自构建，不设汇总入口。

## 在 VS Code 中看到的证明状态

Lean 的 VS Code 插件在编辑器右侧显示 InfoView：光标所在位置的已知条件与待证目标（Tactic state）、定理的检查结果（Messages）。读法见上文“读懂 Lean 代码与 InfoView”。以下截图取自作者本机，Lean 与 mathlib 版本与本目录相同。

**例题 1：两种证明依赖的公理不同。** 光标在 `#print axioms primeCounting_100_native` 上，右侧 Messages 列出这条定理依赖的公理。`decide +kernel` 的证明只依赖三条标准公理 `propext`、`Classical.choice`、`Quot.sound`；`native_decide` 的证明多出 `Lean.ofReduceBool`，表示计算由编译后的程序完成、没有经内核检查，因此要额外信任编译器（见上文“公理”一节）。

![例题 1](截图/S1a_PrimeCount-1.png)

**例题 2：约定值。** 光标在 ζ(1) ≠ 0 的证明末尾。这条证明没有用 `by` 逐步推导，而是直接给出一个表达式 `riemannZeta_ne_zero_of_one_le_re (by simp)`：mathlib 的定理“Re s ≥ 1 时 ζ(s) ≠ 0”，再用 `simp` 验证它的条件 1 ≤ Re 1。Expected type 显示这个表达式证明的命题 `riemannZeta 1 ≠ 0`；Messages 中的 `Goals accomplished!` 表示 Lean 接受了它。它说明 mathlib 给 ζ(1) 规定的约定值不为零。

![例题 2](截图/S1b_RHStatement-1.png)

**例题 3：归纳步中拆出最后一项。** 第一张光标在 `rw [sum_range_succ, sum_range_succ]` 之前。Tactic state 中 `case succ` 表示正在证明归纳步：已知条件列出 a、b、A、hA0、hA、n，以及归纳假设 `ih`（n 时的公式）；⊢ 后的目标是 n + 1 时的公式，两边各有一个 `∑ k ∈ range (n + 1)`。第二张是执行这一行之后：两个和都写成了 `∑ k ∈ range n` 加上 k = n 的一项，左边多出 `a n * b n`，右边多出 `A (n + 1) * (b (n + 1) - b n)`。此时目标与 ih 只差这两项，下一行 `linear_combination ih - b n * hA n` 用 ih 和部分和递推式 hA n 完成证明（手算见文件开头）。

![例题 3 改写前](截图/S2a_AbelSummation-1.png)

![例题 3 改写后](截图/S2a_AbelSummation-2.png)

**例题 4：3–4–1 不等式的最后一步。** 光标在最后一行末尾的 `hSquare` 上。Tactic state 显示 `No goals`：这一行执行后已没有待证目标。Expected type 列出已知条件 θ 与 `hSquare : 0 ≤ (1 + cos θ)²`，以及光标处这一项应证明的命题 `0 ≤ (1 + cos θ)²`。`mul_nonneg` 说“两个非负数之积非负”，要用它证明 0 ≤ 2·(1 + cos θ)²，需要提供 0 ≤ 2（由 `by norm_num` 给出）和 0 ≤ (1 + cos θ)²，后者正是 `hSquare`。

![例题 4](截图/S2b_ThreeFourOne-1.png)

**例题 5：互素乘积的素数幂因子分成两组。** 两张截图都在因子和恒等式的互素乘积情形（`case refine_3`）。第一张是第 77 行 `rw` 执行之前：上一行 `simp only` 已按 Λ 的定义把和改写成只对素数幂因子求和，所以 `ha`、`hb` 和 ⊢ 后的目标都是 `∑ a ∈ … with IsPrimePow a, Real.log ↑a.minFac` 的形式，目标中的因子集是 `(a * b).divisors`。第二张是第 78 行末尾，`rw` 执行之后：由于 a、b 互素，ab 的素数幂因子分成 a 的一组与 b 的一组，且互不相交，目标的左边成了两个和相加，每个和的形式与 `ha`、`hb` 的左边相同。下一行 `rw [ha, hb, …]` 就可以用归纳假设替换它们。这里拆分所依据的两条一般结果（`Nat.mul_divisors_filter_prime_pow` 与 `Nat.disjoint_divisors_filter_isPrimePow`）是从 mathlib 显式引用的。

![例题 5 改写前](截图/S3a_VonMangoldt-1.png)

![例题 5 改写后](截图/S3a_VonMangoldt-2.png)

**例题 6：改写之后留下的附加条件。** 第一张是第 48 行 `rw` 执行之前：目标是 `∑ p ∈ range (n + 1) with Nat.Prime p, Real.log ↑p = Real.log ↑(∏ p ∈ … , p)`，即 θ(n) = log(n#)。第二张是执行之后：`Nat.cast_prod` 与 `Real.log_prod` 把右边的“乘积的对数”改写成“对数之和”，等式两边相同，这个目标自动关闭；但 `Real.log_prod` 要求每个因子非零，这个条件成为新的目标 `case hf`：对集合中每个 x，`↑x ≠ 0`。接下来的几行（`intro p hp` 等）证明的就是这个条件。引用库定理时，它的前提条件也要给出证明。

![例题 6 改写前](截图/S3b_Chebyshev-1.png)

![例题 6 改写后](截图/S3b_Chebyshev-2.png)

**例题 7：用 Λ₀ 改写 Λ。** 第一张是改写之前，目标中是 `completedRiemannZeta s`（即 Λ）；第二张是执行 `rw [completedRiemannZeta_eq]` 之后，Λ 已换成 `completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)`。上方列出的 h0 : s ≠ 0、h1 : s ≠ 1、h1' : 1 − s ≠ 0 是随后 `field_simp` 消去分母所需的条件；第一张中 `1 goal` 表示还剩一个待证目标。

![例题 7 改写前](截图/S4a_Xi-1.png)

![例题 7 改写后](截图/S4a_Xi-2.png)

**例题 8：由书中陈述推出 mathlib 陈述。** 光标在证明最后一行 `exact h s hz h0 h1` 的末尾。Expected type 列出全部已知条件：`h : RHBook`（书中的陈述，作为假设）、`hz` 即 ζ(s) = 0、`hnt` 即 s 不是平凡零点、`x✝` 即 s ≠ 1（引入时用 `_` 没有起名字），以及由临界带结论得到的 `h0 : 0 < s.re`、`h1 : s.re < 1`。`RHBook` 的内容是“对一切 s，若 ζ(s) = 0、0 < Re s、Re s < 1，则 Re s = 1/2”，所以 `exact h s hz h0 h1` 把 s 和三个条件依次交给 `h`，就得到 Re s = 1/2。Tactic state 显示 `No goals`，证明完成。

![例题 8](截图/S4b_CriticalStrip-1.png)

**收尾：互相矛盾的假设。** 右侧同时列出 `h1 : 1 < s.re` 与 `h2 : riemannZeta s = 0`。光标处的表达式由 mathlib 定理证明了 `¬riemannZeta s = 0`（即 ζ(s) ≠ 0），与 `h2` 矛盾；`absurd` 由一对矛盾推出任何结论。所以结论 Re s = 1/2 虽被 Lean 接受，却说明不了任何问题。

![收尾](截图/S5_Checking-1.png)

## 自动检查

仓库配置了自动检查：本目录的文件更新后，GitHub 服务器用固定版本的 Lean 与 mathlib 构建全部例题。构建时任何警告都按错误处理；含 `sorry` 的证明会产生警告，因此通不过检查。工作流还用文本搜索筛查常见的 `axiom` 声明写法。构建通过只能说明所构建的例题通过了上述检查。各例实际依赖哪些公理，可用 `#print axioms` 查看（见例题 1 与收尾一节）。检查记录在仓库的 Actions 页面公开。

Lean 只检查推导，不检查形式化陈述是否忠实于书中原意；这一点须由读者对照判断，见收尾一节。

## 推荐教材

以下为 Lean 社区推荐的正式教材与入门材料（英文，均可免费在线阅读）：

| 教材 | 特点 |
|---|---|
| [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) | 面向数学工作者的标准教材，以 mathlib 为基础，附练习 |
| [The Mechanics of Proof](https://hrmacbeth.github.io/math2001/) | 节奏较缓，适合数学证明经验较少的读者 |
| [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/) | 讲解 Lean 的类型论基础，适合想了解证明助手原理的读者 |
| [Natural Number Game](https://adam.math.hhu.de/#/g/hhu-adam/NNG4) | 浏览器中的交互入门，无需安装 |
| [mathlib 文档](https://leanprover-community.github.io/mathlib4_docs/) | 按名称查找定理及其陈述 |

更多资源见 Lean 社区的 [学习页面](https://leanprover-community.github.io/learn)。

## 在本机运行（可选）

用 VS Code 打开含有 `lakefile.toml` 和 `lean-toolchain` 的 `命题的形式化验证-Lean4` 文件夹。在该文件夹的终端中执行以下命令。

```bash
lake exe cache get   # 下载 mathlib 的预编译文件
lake build           # 构建并检查全部例题
lake env lean BookExamples/FirstSteps.lean  # 单独检查入门实验
```

本目录固定的版本：Lean `v4.22.0-rc4`，mathlib 提交 `e20d25f`（2025-08-06）。

如果遇到 `unknown module prefix 'Mathlib'`，请按[安装说明第 3 节](../运行环境建立与程序安装说明.md)核对工作目录、依赖和运行命令。
