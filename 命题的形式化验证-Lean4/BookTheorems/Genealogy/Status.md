# 谱系图标注的形式化状态

读者从谱系图的 34 个标注进入；每个标注下面列出它依赖的编号定理（地基）。
已验证的标注在 `Labels.lean` 中有同名定理（以标注号开头）。标注号 L01–L34 即谱系图上公式标注的程序号，按谱系图坐标文件的顺序排定。

状态：**已验证**＝陈述与谱系图一致并已证明；**部分**＝所需结论已在各章证明，但尚未写成谱系图上的形式，或只证明了其中一部分；**未验证**＝尚未形式化（注明原因）。

本项目定位于辅助阅读，不追求谱系图全部公式的机器核验。未验证（及部分验证中未证的部分）按外部形式化的现状分为三类，标在说明栏开头：

- 【Tau Ceti 已有】Lean 形式化库 Tau Ceti 中已有对应定理（给出定理名），陈述与谱系图基本一致，相当于引用外部形式化；本项目未接入。
- 【有部件需补证】Tau Ceti 中已有所需的主要工具，但谱系图上的形式还需在其基础上补证。
- 【无现成形式化】Tau Ceti 中未找到所需结果，需要较大的独立工作。

这些命题在数学上都已证明（书内证明或引用文献），"未验证"只说明 Lean 核验的进度。Tau Ceti 的核对依据：TauCetiProject/TauCeti 提交 017645e（2026-12-26），Lean v4.38.0-rc2；本项目为 Lean v4.36.0-rc2，版本不同，故未接入。核对方式为检索源码与阅读文件说明，"未找到"不排除已有而未检索到。

说明栏中的"【试验分支】"：2027 年 1 月 1 日曾在分支 `lean-438-trial` 上升级到 Lean v4.38.0-rc2 并接入 Tau Ceti（快照 main-2026-12-31），把其中几条按书中写法转述为定理，全部编译通过，只依赖三条标准公理。源码见 [Zeros.lean](https://github.com/lichengtong123/lichengtong-RH/blob/2932e1031be720748f636a7cd4b3b7cce12ceb45/%E5%91%BD%E9%A2%98%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E9%AA%8C%E8%AF%81-Lean4/BookTheorems/Genealogy/Zeros.lean)（零点计数、辐角原理、Hadamard 乘积、RH 的计数表述）与 [PNT.lean](https://github.com/lichengtong123/lichengtong-RH/blob/2932e1031be720748f636a7cd4b3b7cce12ceb45/%E5%91%BD%E9%A2%98%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E9%AA%8C%E8%AF%81-Lean4/BookTheorems/Genealogy/PNT.lean)（素数定理），编译记录见 [GitHub 检查](https://github.com/lichengtong123/lichengtong-RH/actions/runs/53134543951)。这些条目在本表中仍记为"未验证"或"未定义"，因为在线环境没有 Tau Ceti，读者不能当场运行；本表的"已验证"只用于 `main` 中能直接编译的定理。

| 标注 | 关系 | 状态 | Lean（`Labels.lean`） | 依赖的编号定理 / 说明 |
|---|---|---|---|---|
| L1 | RH 的各个算术等价 | 部分 | `L01_RH_of_psi_bound`、`L01_RH_of_mertens_bound`、`L01_RH_of_pi_bound` | 已证三条的"误差界 ⇒ RH"：ψ(x) − x、M(x)、π(x) − Li(x) 对每个 δ > 0 为 O(x^{1/2+δ}) 时 RH 成立（Mellin 表示在 Re s > ½ + δ 上解析，加恒等定理与零点阶数论证；π 一条经 L4、L6 转为 ψ 的误差界）。未证的"RH ⇒ 误差界"：ψ、π 两条【有部件需补证】，可由 Tau Ceti 的截断显式公式 `TauCeti.LFunctions.chebyshevPsi_explicitFormula` 加 RH 推出；Mertens 一条【无现成形式化】，书中本身引用文献 |
| L2 | 由 J 回到 π（Möbius 反演） | 已验证 | `L02_pi_eq_sum_mobius_J` | 定理 A.3.1（加权形式），代入 J、π |
| L3 | 由 π 表出 J | 已验证 | `L03_J_eq_sum_pi` | 由定义按指数分组（k ≤ log₂x） |
| L4 | 由 π 表出 θ（Abel 求和） | 已验证 | `L04_theta_eq_pi_log_sub_integral` | mathlib Abel 求和公式（x ≥ 2）；第 2 章 |
| L5 | 由 θ 表出 π（Abel 求和） | 已验证 | `L05_pi_eq_theta_div_log_add_integral` | 同上 |
| L6 | 由 θ 表出 ψ | 已验证 | `L06_psi_eq_sum_theta` | 第 2 章 ψ=Σθ(x^{1/k}) |
| L7 | 由 ψ 表出 θ | 已验证 | `L07_theta_eq_sum_mobius_psi` | 定理 A.3.1（不加权形式），代入 θ、ψ |
| L8 | 由 μ 表出 Λ | 已验证 | `L08_vonMangoldt_eq_neg_sum_mobius_log` | Λ(n) = −Σ_{d∣n} μ(d) log d；例题 S3a |
| L9 | ψ 的定义 | 已验证 | `L09_psi_def` | mathlib `Chebyshev.psi` 的定义 |
| L10 | 素数定理 | 未验证 | — | 【Tau Ceti 已有】强素数定理 `Chebyshev.exists_isBigO_psi_sub_id_mul_exp_neg_mul_sqrt_log`（ψ(x) − x = O(x e^{−c√log x})，Tau Ceti 的 Chebyshev/DeLaValleePoussin.lean），由它得 ψ(x) ∼ x；再到 π(x) ∼ Li(x) 只差一步 Abel 求和，可用本项目的 L4、L5。定理 1.3.1、12.x；解析输入 ζ(1+it) ≠ 0（定理 9.6.2）已验证。【试验分支】按书中写法的转述 L10_prime_number_theorem 已编译通过；新版 mathlib 已有 π(x) ∼ x/log x（Nat.isEquivalent_primeCounting），此条不依赖 Tau Ceti，待升级后并入 |
| L11 | ζ 的积分表示 ζΓ=∫x^{s−1}/(eˣ−1) | 已验证 | `L11_zeta_Gamma_integral` | 不在 122 条清单中，在此补证（Re s > 1）：1/(eˣ−1) 展成几何级数，逐项用 Γ 积分，范数可和保证逐项积分 |
| L12 | 1/ζ 的 Dirichlet 级数 | 已验证 | `L12_inv_zeta` | 定理 5.8.1 |
| L13 | 由 J 表出 ψ | 已验证 | `L13_psi_eq_stieltjes_J` | 第 2 章（ψ 与 J），附录 B 的阶梯 Stieltjes 积分 |
| L14 | 由 ψ 表出 J | 已验证 | `L14_J_eq_stieltjes_psi` | 同上 |
| L15 | Perron 反演：由 ζ 回到 ψ | 未验证 | — | 【有部件需补证】Tau Ceti 有截断 Perron 估计 `TauCeti.exists_norm_truncatedPerron_LSeries_sub_sum_Ioc_floor_le` 与 Dini 点处的逐点 Mellin 反演 `TauCeti.tendsto_truncated_mellinInv_of_dini`（跳跃点取左右平均）；书中 ψ₀ 的形式需在其上补证。定理 4.4.3、6.2.1 |
| L16 | Mellin 变换：由 ψ 到 ζ | 已验证 | `L16_mellin_psi` | 定理 4.3.6 取系数 Λ(n)，接 L17（Re s > 1） |
| L17 | −ζ′/ζ 的 Dirichlet 级数 | 已验证 | `L17_neg_logDeriv_zeta` | 定理 5.8.3 |
| L18 | Perron 反演：由 ζ 回到 J | 未验证 | — | 【有部件需补证】工具同 L15，系数换成 Λ(n)/log n，并需 log ζ 在 Re s > 1 上的级数表示（本项目 L19 已有）。定理 6.2.1 |
| L19 | Mellin 变换：由 J 到 ζ | 已验证 | `L19_mellin_J` | 定理 4.3.6 取系数 Λ(n)/log n；log ζ 取定理 5.8.3 的级数（Re s > 1） |
| L20 | ξ 的定义 | 已验证 | `L20_xi` | 命题 10.2.2、10.2.3 |
| L21 | 由辐角原理计数零点 | 未验证 | — | 【Tau Ceti 已有】用辐角原理证明的 N(T) = ϑ(T)/π + 1 + S(T)：`TauCeti.LFunctions.zeroCountingFunction_eq_riemannSiegelTheta_div_pi_add_one_add_riemannZetaS`（RiemannVonMangoldt/Formula.lean）；与书中 N(T) = (1/π)Δ arg ξ 的写法需换算。定理 3.5.6。【试验分支】按书中写法的转述 L21_argument_principle 已编译通过 |
| L22 | Hadamard 乘积 | 未验证 | — | 【Tau Ceti 已有】ξ 的 Hadamard 乘积 `TauCeti.LFunctions.zetaEntireCompletion_hadamard`（含 e^a = ξ(0)、b = ξ′(0)/ξ(0)），一般的有限阶 Hadamard 因子分解 `TauCeti.finite_order_hadamard`。定理 10.3.1（书中引用文献）。【试验分支】按书中写法的转述 L22_hadamard 已编译通过 |
| L23 | 显式公式的证明路线 | 未验证 | — | 【有部件需补证】Tau Ceti 有矩形上的留数定理 `TauCeti.Contour.rectangle_boundary_integral_eq_residues`、ζ 的有限 Perron 围道（LSeries/RiemannZeta/Perron.lean）与安全高度上 ζ′/ζ 的估计；书中路线的各步需对应写出。定理 14.5.x |
| L24 | 第二法：Jacobi ϑ | 已验证 | `L24_second_method` | 定理 4.2.9（ϑ 的模反演）、9.4.1（对称积分表示）、9.3.1（函数方程） |
| L25 | 第一法：Hankel 围道 | 未验证 | — | 【无现成形式化】Tau Ceti 只有 Γ 的 Hankel 围道（Gamma/HankelLoop.lean），没有 ζ 的。需要无穷长围道上的积分与对数分支。命题 3.6.4、附录 C；ζ 的延拓已由第二法（L24）完成 |
| L26 | 非平凡零点在开临界带内 | 已验证 | `L26_zeros_in_critical_strip` | 推论 9.6.3、定理 9.6.2 |
| L27 | Riemann–von Mangoldt 公式 | 未验证 | — | 【Tau Ceti 已有】`TauCeti.LFunctions.riemannVonMangoldt`：N(T) − (T/2π) log(T/2πe) 的绝对值 ≤ C log T（T ≥ 2）。定理 11.2.1。【试验分支】按书中写法的转述 L27_riemann_von_mangoldt 已编译通过 |
| L28 | RH 的内容 | 已验证 | `L28_RH_statement` | 例题 S1b、S4b（只核对陈述，不证明 RH） |
| L29 | RH 的计数表述 | 未验证 | — | 【有部件需补证】Tau Ceti 有 N(T) 的定义（`riemannZetaData.zeroCountingFunction`），需定义 N₀(T) 并证明 RH ⇔ N₀(T) = N(T)。【试验分支】按书中写法的转述 L29_RH_iff_N0T_eq_NT 已编译通过 |
| L30 | 变量代换 Ξ(z)=ξ(½+iz) | 已验证 | `L30_Xi` | Ξ 为偶函数、在实轴上取实值；RH ⇔ Ξ 的零点全为实数（用命题 10.2.3、例题 S4a，及 mathlib 的 Λ 共轭对称性） |
| L31 | Γ 的递推延拓 | 已验证 | `L31_Gamma_shift` | 推论 7.4.2、定理 7.3.1 |
| L32 | 两种对数积分只差常数 | 已验证 | `L32_Li_eq_li_sub` | 不在 122 条清单中，在此补证：定义主值积分 li（ε → 0+ 的极限，并证明 x > 1 时极限存在），得 Li(x) = li(x) − li(2)（x > 1） |
| L33 | ψ₀ 显式公式 | 未验证 | — | 【有部件需补证】Tau Ceti 有截断显式公式 `TauCeti.LFunctions.chebyshevPsi_explicitFormula`（误差 C x log²x / T，要求 2 ≤ T ≤ x）；书中 T → ∞ 的极限形式还需补证截断误差在 T > x 时受控。定理 14.5.4 |
| L34 | J₀ 显式公式 | 未验证 | — | 【无现成形式化】需定义复的 li(z) 与 Ei、取 li(x^ρ) = Ei(ρ log x)，处理零点和的条件收敛，并由附录 I 确定常数 −log 2；Tau Ceti 中未找到（只有实的 li 与 Weil 型显式公式）。定理 14.6.3、附录 I；实主值积分 li 已在 L32 中定义 |

统计：已验证 22，部分 1，未验证 11。

## 节点框内容

谱系图的 16 个节点框中，有的只写对象名称（定义），有的写有公式或命题。下表逐条列出并编程序号 N01–N28（按节点 J、π、θ、ψ、μ、Λ、Li、Γ、ζ、ξ、N(T)、零点、RH、算术等价、Hadamard 乘积、Ξ 的次序，同一框内从上到下、从左到右），Lean 定理见 `Nodes.lean`（名字以程序号开头），定义见 `Objects.lean` 与 `Labels.lean`。状态：**已定义**＝Lean 中已有定义；**未定义**＝尚无定义；其余同上表。

| 程序号 | 节点 | 框内命题 | 状态 | Lean | 说明 |
|---|---|---|---|---|---|
| N01 | `J` | J(x)（黎曼素数幂计数函数） | 已定义 | `J` | Objects.lean，第 2 章 `BookTheorems.Ch02.J` |
| N02 | `pi` | π(x) | 已定义 | `primePi` | Objects.lean |
| N03 | `th` | θ(x) | 已定义 | `theta` | Objects.lean，mathlib `Chebyshev.theta` |
| N04 | `ps` | ψ(x) | 已定义 | `psi` | Objects.lean，mathlib `Chebyshev.psi` |
| N05 | `mu` | μ(n) | 已定义 | `mu` | Objects.lean，mathlib `ArithmeticFunction.moebius` |
| N06 | `Lam` | Λ(n) | 已定义 | `Lam` | Objects.lean，mathlib `ArithmeticFunction.vonMangoldt` |
| N07 | `Li` | Li(x) = ∫₂ˣ dt/log t | 已定义 | `N07_Li_def` | 定义 `Li` 在 Labels.lean（L32） |
| N08 | `Li` | 复的 li(z)：Ω 上的分支 | 未定义 | — | §13.4。【无现成形式化】需在 Ω = ℂ ∖ ((−∞, 0] ∪ [1, ∞)) 上定义 li 的解析分支；Tau Ceti 只有实的 li |
| N09 | `Li` | li(x^ρ) := Ei(ρ log x) | 未定义 | — | §13.5（命题 13.5.2 为 C 类）。【无现成形式化】需定义复的指数积分 Ei |
| N10 | `gamma` | Γ(s) = ∫₀^∞ t^{s−1}e^{−t} dt（Re s > 0） | 已验证 | `N10_gamma_integral` | §7.2 |
| N11 | `gamma` | 亚纯延拓；极点为 0, −1, −2, … | 已验证 | `N11_gamma_meromorphic` | 定理 7.4.1 |
| N12 | `gamma` | 余元公式、倍元公式 | 已验证 | `N12_gamma_reflection`、`N12_gamma_duplication` | 定理 7.5.1、定理 7.7.1；倍元公式即 Mathlib 的 Complex.Gamma_mul_Gamma_add_half |
| N13 | `gamma` | Stirling 公式 | 已验证 | `N13_stirling` | 定理 7.8.1（含余项的积分表示与误差界 1/(8 sin²(δ/2)·abs(s))）；证明在 `BookTheorems/Ch07/Stirling.lean`，只用 mathlib：Euler 极限公式与 n! 的 Stirling 公式 |
| N14 | `zeta` | ζ(s) = Σ 1/n^s = ∏_p 1/(1 − p^{−s})（Re s > 1） | 已验证 | `N14_zeta_dirichlet_euler` | 定理 5.3.1 |
| N15 | `zeta` | 延拓到 s ∈ ℂ ∖ {1} | 已验证 | `N15_zeta_continuation` | §9.5 |
| N16 | `zeta` | 非对称函数方程 | 已验证 | `N16_zeta_fe_asymmetric` | 定理 9.3.1 |
| N17 | `zeta` | 两种函数方程等价（⇕） | 已验证 | `N17_zeta_fe_equiv`、`gamma_factor_identity` | 在此补证：把 ζ(s)、ζ(1 − s) 换成任意 a、b，两种关系互相推出，差别是 Γ 因子恒等式（Legendre 倍元公式与余元公式） |
| N18 | `zeta` | 对称函数方程 | 已验证 | `N18_zeta_fe_symmetric` | 在此补证（由 mathlib 的 Λ(1 − s) = Λ(s)）；除去 Γ(s/2)、Γ((1−s)/2) 的极点 |
| N19 | `xi` | ξ(s) = ξ(1 − s) | 已验证 | `N19_xi_symm` | 命题 10.2.3（同 L20） |
| N20 | `NT` | N(T)、N₀(T) 的定义 | 未定义 | — | §11.2。【有部件需补证】Tau Ceti 有 N(T)（`riemannZetaData.zeroCountingFunction`），N₀(T) 需另行定义；见 L29。【试验分支】按书中写法的定义 NT、N0T 已编译通过；这两个定义只用 mathlib 写出，待升级后并入 |
| N21 | `zero` | 非平凡零点在开临界带 0 < Re ρ < 1 内 | 已验证 | `N21_zero_strip` | 推论 9.6.3（同 L26） |
| N22 | `zero` | 临界线上的非平凡零点无穷多（Hardy 定理） | 未验证 | — | 定理 G.1.1（C 类）。【无现成形式化】mathlib 与 Tau Ceti 都有 Hardy Z 函数，未找到 Hardy 定理本身 |
| N23 | `zero` | 平凡零点 −2, −4, −6, … | 已验证 | `N23_zero_trivial` | §9.6 |
| N24 | `zero` | 非平凡零点关于实轴与临界线对称 | 已验证 | `N24_zero_symmetry` | 在此补证：ρ̄、1 − ρ、1 − ρ̄ 也是零点 |
| N25 | `rh` | RH：全部非平凡零点满足 Re ρ = ½ | 已验证 | `L28_RH_statement` | 只核对陈述（与 mathlib 的 `RiemannHypothesis` 等价），不证明 RH |
| N26 | `eq` | 三条算术等价与 M(x) 的定义 | 部分 | `mertens`、`L01_RH_of_psi_bound` | 同 L1：三条的"误差界 ⇒ RH"已证 |
| N27 | `prod` | Hadamard 乘积 | 未验证 | — | 同 L22。【Tau Ceti 已有】`TauCeti.LFunctions.zetaEntireCompletion_hadamard`、`TauCeti.finite_order_hadamard`。【试验分支】按书中写法的转述 L22_hadamard 已编译通过 |
| N28 | `xiRH` | Ξ(z) = ξ(½ + iz) 的零点全为实数（⇔ RH） | 已验证 | `L30_Xi` | 同 L30 |

## 推荐阅读的形式化证明

下面几条证明较短，步骤与书中推导一一对应，代码中有中文【导读】注释，适合对照阅读：

- L2：Möbius 反演怎样从抽象形式落到 π 与 J（附录 A）
- L4：Abel 求和把对素数的求和换成对 π 的积分（附录 B）
- L11：1/(eˣ − 1) 展成几何级数后逐项用 Γ 积分（§5.10）
- L30：RH 为什么等价于 Ξ 的零点全为实数（§11.4）
- L1：误差界怎样经 Mellin 变换、恒等定理与零点阶数推出 RH（`L01_RH_of_psi_bound`，§15.2）
