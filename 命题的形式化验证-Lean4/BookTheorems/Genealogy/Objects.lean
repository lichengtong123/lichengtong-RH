import BookTheorems.Ch02.Supplement
import BookExamples.S4a_Xi

/-!
# 谱系图的节点（对象）

谱系图（`知识谱系图/`）共 16 个节点。这里给出它们在 Lean 中对应的定义，作为读者查找的入口。
mathlib 已有的对象直接沿用 mathlib 的定义，这里只起别名，不另行定义。

| 节点 | 记号 | Lean |
|---|---|---|
| 素数计数函数 | π(x) | `primePi`（mathlib `Nat.primeCounting`） |
| 第一 Chebyshev 函数 | θ(x) | `theta`（mathlib `Chebyshev.theta`） |
| 第二 Chebyshev 函数 | ψ(x) | `psi`（mathlib `Chebyshev.psi`） |
| 黎曼素数幂计数函数 | J(x) | `J`（`BookTheorems.Ch02.J`） |
| Möbius 函数 | μ(n) | `mu`（mathlib `ArithmeticFunction.moebius`） |
| von Mangoldt 函数 | Λ(n) | `Lam`（mathlib `ArithmeticFunction.vonMangoldt`） |
| Γ 函数 | Γ(s) | mathlib `Complex.Gamma` |
| 黎曼 ζ 函数 | ζ(s) | mathlib `riemannZeta` |
| ξ 函数 | ξ(s) | `xi`（`BookExamples.Xi.xi`） |
| RH 的实零点表述 | Ξ(z) = ξ(½ + iz) | `Xi` |
| 零点、RH | — | mathlib `RiemannHypothesis`；书中陈述 `BookExamples.RHBook` |
| 对数积分 | Li、li、Ei | 尚未形式化 |
| 零点计数 | N(T)、N₀(T) | 尚未形式化（mathlib 无定义） |
| Hadamard 乘积 | — | 尚未形式化（mathlib 无 Hadamard 因子分解定理） |
| RH 的算术等价 | — | 尚未形式化 |
-/

namespace BookTheorems.Genealogy

/-- 素数计数函数 π(x) = #{p ≤ x : p 为素数}（实变量）。 -/
noncomputable abbrev primePi (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- 第一 Chebyshev 函数 θ(x) = Σ_{p ≤ x} log p。 -/
noncomputable abbrev theta (x : ℝ) : ℝ := Chebyshev.theta x

/-- 第二 Chebyshev 函数 ψ(x) = Σ_{n ≤ x} Λ(n)。 -/
noncomputable abbrev psi (x : ℝ) : ℝ := Chebyshev.psi x

/-- 黎曼素数幂计数函数 J(x) = Σ_{p^k ≤ x} 1/k。 -/
noncomputable abbrev J (x : ℝ) : ℝ := BookTheorems.Ch02.J x

/-- Möbius 函数 μ(n)。 -/
abbrev mu : ArithmeticFunction ℤ := ArithmeticFunction.moebius

/-- von Mangoldt 函数 Λ(n)。 -/
noncomputable abbrev Lam : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt

/-- ξ(s) = ½ s(s − 1) π^{−s/2} Γ(s/2) ζ(s)（整函数）。 -/
noncomputable abbrev xi (s : ℂ) : ℂ := BookExamples.Xi.xi s

/-- Ξ(z) = ξ(½ + iz)。 -/
noncomputable abbrev Xi (z : ℂ) : ℂ := xi (1 / 2 + Complex.I * z)

end BookTheorems.Genealogy
