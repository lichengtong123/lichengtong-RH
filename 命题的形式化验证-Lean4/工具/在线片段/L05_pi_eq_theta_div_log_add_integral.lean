import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L05_pi_eq_theta_div_log_add_integral 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- 素数计数函数 π(x) = #{p ≤ x : p 为素数}（实变量）。 -/
noncomputable abbrev primePi (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
/-- 第一 Chebyshev 函数 θ(x) = Σ_{p ≤ x} log p。 -/
noncomputable abbrev theta (x : ℝ) : ℝ := Chebyshev.theta x
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L5　由 θ 表出 π（Abel 求和）：π(x) = θ(x)/log x + ∫_2^x θ(t)/(t log² t) dt（x ≥ 2）。 -/
theorem L05_pi_eq_theta_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    primePi x = theta x / Real.log x + ∫ t in (2 : ℝ)..x, theta t / (t * Real.log t ^ 2) :=
  Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.L05_pi_eq_theta_div_log_add_integral
