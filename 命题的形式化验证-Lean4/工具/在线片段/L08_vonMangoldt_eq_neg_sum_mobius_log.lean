import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L08_vonMangoldt_eq_neg_sum_mobius_log 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- von Mangoldt 函数 Λ(n)。 -/
noncomputable abbrev Lam : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
/-- Möbius 函数 μ(n)。 -/
abbrev mu : ArithmeticFunction ℤ := ArithmeticFunction.moebius
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L8　由 μ 表出 Λ：Λ(n) = −Σ_{d ∣ n} μ(d) log d。 -/
theorem L08_vonMangoldt_eq_neg_sum_mobius_log (n : ℕ) :
    Lam n = -∑ d ∈ n.divisors, (mu d : ℝ) * Real.log d := by
  have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
  simp only [ArithmeticFunction.log_apply] at h
  show ArithmeticFunction.vonMangoldt n
    = -∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log d
  rw [h, neg_neg]
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.L08_vonMangoldt_eq_neg_sum_mobius_log
