# 谱系图标注的形式化状态

读者从谱系图的 34 个标注进入；每个标注下面列出它依赖的编号定理（地基）。
已验证的标注在 `Labels.lean` 中有同名定理（以标注号开头）。

状态：**已验证**＝陈述与谱系图一致并已证明；**部分**＝所需结论已在各章证明，但尚未写成谱系图上的形式，或只证明了其中一部分；**未验证**＝尚未形式化（注明原因）。

本项目定位于辅助阅读，不追求谱系图全部公式的机器核验。未验证（及部分验证中未证的部分）按外部形式化的现状分为三类，标在说明栏开头：

- 【Tau Ceti 已有】Lean 形式化库 Tau Ceti 中已有对应定理（给出定理名），陈述与谱系图基本一致，相当于引用外部形式化；本项目未接入。
- 【有部件需补证】Tau Ceti 中已有所需的主要工具，但谱系图上的形式还需在其基础上补证。
- 【无现成形式化】Tau Ceti 中未找到所需结果，需要较大的独立工作。

这些命题在数学上都已证明（书内证明或引用文献），"未验证"只说明 Lean 核验的进度。Tau Ceti 的核对依据：TauCetiProject/TauCeti 提交 017645e（2026-12-26），Lean v4.38.0-rc2；本项目为 Lean v4.36.0-rc2，版本不同，故未接入。核对方式为检索源码与阅读文件说明，"未找到"不排除已有而未检索到。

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
| L10 | 素数定理 | 未验证 | — | 【Tau Ceti 已有】强素数定理 `Chebyshev.exists_isBigO_psi_sub_id_mul_exp_neg_mul_sqrt_log`（ψ(x) − x = O(x e^{−c√log x})，Tau Ceti 的 Chebyshev/DeLaValleePoussin.lean），由它得 ψ(x) ∼ x；再到 π(x) ∼ Li(x) 只差一步 Abel 求和，可用本项目的 L4、L5。定理 1.3.1、12.x；解析输入 ζ(1+it) ≠ 0（定理 9.6.2）已验证 |
| L11 | ζ 的积分表示 ζΓ=∫x^{s−1}/(eˣ−1) | 已验证 | `L11_zeta_Gamma_integral` | 不在 121 条清单中，在此补证（Re s > 1）：1/(eˣ−1) 展成几何级数，逐项用 Γ 积分，范数可和保证逐项积分 |
| L12 | 1/ζ 的 Dirichlet 级数 | 已验证 | `L12_inv_zeta` | 定理 5.8.1 |
| L13 | 由 J 表出 ψ | 已验证 | `L13_psi_eq_stieltjes_J` | 第 2 章（ψ 与 J），附录 B 的阶梯 Stieltjes 积分 |
| L14 | 由 ψ 表出 J | 已验证 | `L14_J_eq_stieltjes_psi` | 同上 |
| L15 | Perron 反演：由 ζ 回到 ψ | 未验证 | — | 【有部件需补证】Tau Ceti 有截断 Perron 估计 `TauCeti.exists_norm_truncatedPerron_LSeries_sub_sum_Ioc_floor_le` 与 Dini 点处的逐点 Mellin 反演 `TauCeti.tendsto_truncated_mellinInv_of_dini`（跳跃点取左右平均）；书中 ψ₀ 的形式需在其上补证。定理 4.4.3、6.2.1 |
| L16 | Mellin 变换：由 ψ 到 ζ | 已验证 | `L16_mellin_psi` | 定理 4.3.6 取系数 Λ(n)，接 L17（Re s > 1） |
| L17 | −ζ′/ζ 的 Dirichlet 级数 | 已验证 | `L17_neg_logDeriv_zeta` | 定理 5.8.3 |
| L18 | Perron 反演：由 ζ 回到 J | 未验证 | — | 【有部件需补证】工具同 L15，系数换成 Λ(n)/log n，并需 log ζ 在 Re s > 1 上的级数表示（本项目 L19 已有）。定理 6.2.1 |
| L19 | Mellin 变换：由 J 到 ζ | 已验证 | `L19_mellin_J` | 定理 4.3.6 取系数 Λ(n)/log n；log ζ 取定理 5.8.3 的级数（Re s > 1） |
| L20 | ξ 的定义 | 已验证 | `L20_xi` | 命题 10.2.2、10.2.3 |
| L21 | 由辐角原理计数零点 | 未验证 | — | 【Tau Ceti 已有】用辐角原理证明的 N(T) = ϑ(T)/π + 1 + S(T)：`TauCeti.LFunctions.zeroCountingFunction_eq_riemannSiegelTheta_div_pi_add_one_add_riemannZetaS`（RiemannVonMangoldt/Formula.lean）；与书中 N(T) = (1/π)Δ arg ξ 的写法需换算。定理 3.5.6 |
| L22 | Hadamard 乘积 | 未验证 | — | 【Tau Ceti 已有】ξ 的 Hadamard 乘积 `TauCeti.LFunctions.zetaEntireCompletion_hadamard`（含 e^a = ξ(0)、b = ξ′(0)/ξ(0)），一般的有限阶 Hadamard 因子分解 `TauCeti.finite_order_hadamard`。定理 10.3.1（书中引用文献） |
| L23 | 显式公式的证明路线 | 未验证 | — | 【有部件需补证】Tau Ceti 有矩形上的留数定理 `TauCeti.Contour.rectangle_boundary_integral_eq_residues`、ζ 的有限 Perron 围道（LSeries/RiemannZeta/Perron.lean）与安全高度上 ζ′/ζ 的估计；书中路线的各步需对应写出。定理 14.5.x |
| L24 | 第二法：Jacobi ϑ | 已验证 | `L24_second_method` | 定理 4.2.9（ϑ 的模反演）、9.4.1（对称积分表示）、9.3.1（函数方程） |
| L25 | 第一法：Hankel 围道 | 未验证 | — | 【无现成形式化】Tau Ceti 只有 Γ 的 Hankel 围道（Gamma/HankelLoop.lean），没有 ζ 的。需要无穷长围道上的积分与对数分支。命题 3.6.4、附录 C；ζ 的延拓已由第二法（L24）完成 |
| L26 | 非平凡零点在开临界带内 | 已验证 | `L26_zeros_in_critical_strip` | 推论 9.6.3、定理 9.6.2 |
| L27 | Riemann–von Mangoldt 公式 | 未验证 | — | 【Tau Ceti 已有】`TauCeti.LFunctions.riemannVonMangoldt`：N(T) − (T/2π) log(T/2πe) 的绝对值 ≤ C log T（T ≥ 2）。定理 11.2.1 |
| L28 | RH 的内容 | 已验证 | `L28_RH_statement` | 例题 S1b、S4b（只核对陈述，不证明 RH） |
| L29 | RH 的计数表述 | 未验证 | — | 【有部件需补证】Tau Ceti 有 N(T) 的定义（`riemannZetaData.zeroCountingFunction`），需定义 N₀(T) 并证明 RH ⇔ N₀(T) = N(T) |
| L30 | 变量代换 Ξ(z)=ξ(½+iz) | 已验证 | `L30_Xi` | Ξ 为偶函数、在实轴上取实值；RH ⇔ Ξ 的零点全为实数（用命题 10.2.3、例题 S4a，及 mathlib 的 Λ 共轭对称性） |
| L31 | Γ 的递推延拓 | 已验证 | `L31_Gamma_shift` | 推论 7.4.2、定理 7.3.1 |
| L32 | 两种对数积分只差常数 | 已验证 | `L32_Li_eq_li_sub` | 不在 121 条清单中，在此补证：定义主值积分 li（ε → 0+ 的极限，并证明 x > 1 时极限存在），得 Li(x) = li(x) − li(2)（x > 1） |
| L33 | ψ₀ 显式公式 | 未验证 | — | 【有部件需补证】Tau Ceti 有截断显式公式 `TauCeti.LFunctions.chebyshevPsi_explicitFormula`（误差 C x log²x / T，要求 2 ≤ T ≤ x）；书中 T → ∞ 的极限形式还需补证截断误差在 T > x 时受控。定理 14.5.4 |
| L34 | J₀ 显式公式 | 未验证 | — | 【无现成形式化】需定义复的 li(z) 与 Ei、取 li(x^ρ) = Ei(ρ log x)，处理零点和的条件收敛，并由附录 I 确定常数 −log 2；Tau Ceti 中未找到（只有实的 li 与 Weil 型显式公式）。定理 14.6.3、附录 I；实主值积分 li 已在 L32 中定义 |

统计：已验证 22，部分 1，未验证 11。
