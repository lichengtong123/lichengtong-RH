/-
The divisor-sum proof below is adapted from ArithmeticFunction.vonMangoldt_sum
in Mathlib/NumberTheory/VonMangoldt.lean, copyright (c) 2022 Bhavik Mehta.
This file is distributed under Apache-2.0; see Apache-2.0.txt in this directory.
The adaptation expands the proof into an annotated learning example.
-/
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# 第 3 阶段 · 例题 5：von Mangoldt 恒等式与 Möbius 反演（本书第 2 章、附录 A）

书中的两个结论：
1. ∑_{d∣n} Λ(d) = log n；
2. Möbius 反演：Λ(n) = ∑_{de=n} μ(d) log e。

mathlib 中两者都已有现成定理（`vonMangoldt_sum` 等）。本例不调用它们，而是：
第一段按素因子分解归纳证明因子和恒等式；第二段把它写成 Dirichlet 卷积；
第三段用 Möbius 函数的卷积逆关系实际完成反演。

## 本阶段的做法：部分显式引用

推理主线自己写；以下一般性结果从 mathlib 显式引用，本例不声称重新证明它们：
* `Nat.recOnPrimeCoprime`：按素数幂与互素乘积归纳；
* `Nat.sum_divisors_prime_pow`：素数幂的因子枚举；
* `Nat.mul_divisors_filter_prime_pow`、`Nat.disjoint_divisors_filter_isPrimePow`：
  互素数之积的素数幂因子分成两组且互不相交；
* `vonMangoldt_apply_pow`、`vonMangoldt_apply_prime`、`vonMangoldt_apply_one`：Λ 的取值；
* `Real.log_pow`、`Real.log_mul`：对数运算；
* `ArithmeticFunction.coe_zeta_mul_coe_moebius`：ζ * μ = 1（这里的 ζ 是恒等于 1 的算术函数）。

## 记号

* `Λ`、`μ`：von Mangoldt 函数与 Möbius 函数，与书中相同。
* `ζ`：在本文件中是**算术函数** ζ(n) = 1（n ≥ 1），不是复变 ζ 函数。
* `f * g`：两个算术函数的 Dirichlet 卷积 (f * g)(n) = ∑_{de=n} f(d) g(e)；
  `1` 是卷积的单位元（在 n = 1 处取 1，其余取 0）。
* `n.divisors`：n 的全部正因子组成的有限集；`∑ d ∈ n.divisors, Λ d` 即 ∑_{d∣n} Λ(d)。
* `(μ : ArithmeticFunction ℝ)`：μ 本来取整数值，这里把它看作取实数值的算术函数，才能与 log 卷积。

## 证明中用到的几种写法

* `refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n`：套用一条归纳原理，三个 `?_` 是留待证明的三种情形，
  之后分别由 `·` 开头的三段证明。
* `intro p k hp`：把情形中的变量和条件引入，起名为 p、k、hp。
* `simp only [...] at ha hb ⊢`：只用列出的引理化简，同时作用于条件 ha、hb 和目标（`⊢`）。
* `calc`：写一串等式，每一步在 `:=` 后单独给出理由。
* `congrArg (fun f => f n) h`：由函数等式 h : F = G 得到 F(n) = G(n)。
* `simpa … using h`：把 h 和目标化简成同一形式，然后用 h 完成证明。
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace BookExamples.VonMangoldt

-- 第一段：证明所有正整数的因子和恒等式。
theorem mangoldt_divisor_sum (n : ℕ) :
    ∑ d ∈ n.divisors, Λ d = Real.log n := by
  -- 一般素因子分解归纳：处理 0、1，素数幂，以及互素乘积。
  -- 库的 log(0) 和 divisors(0) 约定使 n=0 也成立；数学用途是 n≥1。
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  -- 基础情形由 Λ(1)=0、空因子集及 log(1)=0 等定义化简得到。
  · simp
  -- 素数幂情形：p^k 的因子为 1,p,...,p^k。
  · intro p k hp
    -- 枚举因子，把 log(p^k) 改写成 k log p，并单独取出 Λ(1)。
    rw [Nat.sum_divisors_prime_pow hp, Nat.cast_pow, Real.log_pow,
      Finset.sum_range_succ', Nat.pow_zero, vonMangoldt_apply_one]
    -- 每个正次幂 p^(j+1) 的 Λ 值都是 log p；有限常数和为 k log p。
    simp [vonMangoldt_apply_pow (Nat.succ_ne_zero _), vonMangoldt_apply_prime hp]
  -- 互素乘积情形：已知 a、b 的结论，证明 ab 的结论。
  · intro a b haPositive hbPositive hab ha hb
    -- 按 Λ 的定义，只保留因子中的素数幂；其他因子贡献为零。
    simp only [vonMangoldt_apply, ← Finset.sum_filter] at ha hb ⊢
    -- a、b 互素，所以 ab 的素数幂因子来自 a 或 b，且两类不交。
    rw [Nat.mul_divisors_filter_prime_pow hab, Finset.filter_union,
      Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hab)]
    -- 对两个互不相交的因子集合分别使用归纳假设。
    rw [ha, hb, Nat.cast_mul]
    -- a、b 均为正，故可用 log(ab)=log a+log b；最后取等式的反向。
    exact (Real.log_mul
      (Nat.cast_ne_zero.mpr (pos_of_gt haPositive).ne')
      (Nat.cast_ne_zero.mpr (pos_of_gt hbPositive).ne')).symm

-- 第二段：把已经证明的因子和改写成 Dirichlet 卷积。
-- 这里的 ζ 是恒等于 1（在正整数上）的算术函数，不是复变 ζ 函数。
theorem mangoldt_convolution : Λ * (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  -- 两个算术函数相等，只需在每个自然数 n 处取值相等。
  ext n
  -- 与 ζ 卷积就是因子求和；展开后正是第一段的命题。
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  exact mangoldt_divisor_sum n

-- 第三段：在卷积等式右边乘 μ，实际完成反演，而不引用 Λ 的反演结果。
theorem mangoldt_mobius_convolution :
    (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log = Λ := by
  calc
    -- 先交换两个因子的位置，以便随后使用结合律。
    (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log =
        ArithmeticFunction.log * μ := mul_comm _ _
    -- 将第二段得到的 log=Λ*ζ 代入。
    _ = (Λ * ζ) * μ := by rw [mangoldt_convolution]
    -- 卷积结合律允许先计算 ζ*μ。
    _ = Λ * (ζ * μ) := mul_assoc _ _ _
    -- 使用一般 Möbius 逆关系 ζ*μ=1；不是调用本例的目标定理。
    _ = Λ * 1 := by rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
    -- 卷积单位元消去，得到 Λ。
    _ = Λ := mul_one _

-- 最后把函数等式展开为有限和，便于和通常的数学写法对照。
theorem mangoldt_mobius_sum (n : ℕ) :
    ∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℝ) * Real.log p.2 = Λ n := by
  -- 对第三段的算术函数等式，在同一个 n 处取值。
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) mangoldt_mobius_convolution
  -- 展开卷积定义；有序因子对 (d,e) 满足 de=n，故这就是 Σ μ(d)log(n/d)。
  simpa only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.log_apply] using h

end BookExamples.VonMangoldt
