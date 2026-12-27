import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.Basic

/-!
# 附录 A　Möbius 反演公式：直接引用 Mathlib（A 类）

证明直接引用 mathlib。
-/

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace BookTheorems.AppA

/-- 引理 A.1.1：∑_{d∣n} μ(d) = 1（n = 1），= 0（n > 1）。

书中对 n ≥ 1 陈述；n = 0 时左边是空和，右边也是 0，所以这里对一切 n 陈述。 -/
theorem lem_A_1_1 (n : ℕ) : ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  -- mathlib：卷积 μ * ζ = 1（ζ 是恒等于 1 的算术函数，1 是卷积的单位元）。
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- 定理 A.2.1（Möbius 反演公式）：设 f, g 为数论函数，则
g(n) = ∑_{d∣n} f(d)（对一切 n ≥ 1） ⟺ f(n) = ∑_{d∣n} μ(d) g(n/d)（对一切 n ≥ 1）。 -/
theorem thm_A_2_1 {f g : ℕ → ℂ} :
    (∀ n > 0, ∑ d ∈ n.divisors, f d = g n) ↔
      ∀ n > 0, ∑ d ∈ n.divisors, (μ d : ℂ) * g (n / d) = f n := by
  -- mathlib 用有序因子对 (d, e)（de = n）求和，这里换成对因子 d 求和，e = n/d。
  rw [sum_eq_iff_sum_mul_moebius_eq]
  simp only [Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℂ) * g b)]

end BookTheorems.AppA
