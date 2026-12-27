import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# 第 7 章　Γ 函数：直接引用 Mathlib（A 类）

本文件按书中编号给出第 7 章中 mathlib 已有对应定理的各条（A 类）的 Lean 陈述，
证明直接引用 mathlib。

mathlib 的 `Complex.Gamma` 在整个复平面上有定义（在 0, −1, −2, … 处取约定值 0），
定理 0 先说明它在 Re s > 0 上等于书中的积分定义。
-/

open MeasureTheory Set Filter Asymptotics
open scoped Nat Real

namespace BookTheorems.Ch07

/-- 书中的定义与 mathlib 一致：Re s > 0 时 Γ(s) = ∫_0^∞ e^{−x} x^{s−1} dx。 -/
theorem gamma_eq_integral {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s = ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) :=
  Complex.Gamma_eq_integral hs

/-- 定理 7.2.2（收敛性）：Re s > 0 时，积分 ∫_0^∞ x^{s−1} e^{−x} dx 绝对收敛
（`IntegrableOn` 即被积函数的模在 (0, ∞) 上可积）。 -/
theorem thm_7_2_2 {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) :=
  Complex.GammaIntegral_convergent hs

/-- 定理 7.3.1（递推公式）：Re s > 0 时，Γ(s+1) = s Γ(s)。
（mathlib 的结论对一切 s ≠ 0 成立。） -/
theorem thm_7_3_1 {s : ℂ} (hs : 0 < s.re) : Complex.Gamma (s + 1) = s * Complex.Gamma s :=
  Complex.Gamma_add_one s (by rintro rfl; simp at hs)

/-- 定理 7.3.2（阶乘的积分表示）：对任意非负整数 n，n! = ∫_0^∞ x^n e^{−x} dx。 -/
theorem thm_7_3_2 (n : ℕ) : (n ! : ℝ) = ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-x) := by
  -- 由 Γ(n+1) = n! 与 Γ 的积分表示，再把 x^{(n+1)−1} 化为 x^n。
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  congr 1
  funext x
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

/-- 推论 7.3.3（与阶乘的关系）：对任意正整数 n，Γ(n) = (n−1)!。 -/
theorem cor_7_3_3 {n : ℕ} (hn : 1 ≤ n) : Complex.Gamma n = ((n - 1) ! : ℂ) := by
  cases n with
  | zero => omega
  | succ k => simpa using Complex.Gamma_nat_eq_factorial k

/-- 定理 7.5.1（余元公式）：Γ(s)Γ(1−s) = π / sin(πs)。

书中要求 s ∉ ℤ。mathlib 的结论对一切复数 s 成立：在整数点两边都按约定取 0
（Γ 在非正整数处取 0，而 π/0 = 0），所以这里不必加条件。 -/
theorem thm_7_5_1 (s : ℂ) :
    Complex.Gamma s * Complex.Gamma (1 - s) = (π : ℂ) / Complex.sin (π * s) :=
  Complex.Gamma_mul_Gamma_one_sub s

/-- 推论 7.5.2（Γ(1/2) 的值）：Γ(1/2) = √π。 -/
theorem cor_7_5_2 : Real.Gamma (1 / 2) = √π :=
  Real.Gamma_one_half_eq

/-- 定理 7.6.1（Γ 无零点）：Γ 在 ℂ ∖ {0, −1, −2, …} 上处处不为零。 -/
theorem thm_7_6_1 {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : Complex.Gamma s ≠ 0 :=
  Complex.Gamma_ne_zero hs

/-- 定理 7.7.1（倍元公式，Legendre）：Γ(s)Γ(s + 1/2) = 2^{1−2s} √π Γ(2s)。
书中在 2s ∉ {0, −1, −2, …} 时陈述；Mathlib 的形式对一切复数 s 成立（Γ 在极点取值 0）。 -/
theorem thm_7_7_1 (s : ℂ) :
    Complex.Gamma s * Complex.Gamma (s + 1 / 2) = 2 ^ (1 - 2 * s) * (√π : ℂ) * Complex.Gamma (2 * s) := by
  rw [Complex.Gamma_mul_Gamma_add_half]
  ring

/-- 推论 7.8.4（n! 的渐近形式）：n → ∞ 时，n! ~ √(2πn) (n/e)^n。 -/
theorem cor_7_8_4 :
    (fun n : ℕ => (n ! : ℝ)) ~[atTop] fun n => Real.sqrt (2 * n * π) * (n / Real.exp 1) ^ n :=
  Stirling.factorial_isEquivalent_stirling

end BookTheorems.Ch07
