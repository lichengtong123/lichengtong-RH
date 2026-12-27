import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L09_psi_def 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- 第二 Chebyshev 函数 ψ(x) = Σ_{n ≤ x} Λ(n)。 -/
noncomputable abbrev psi (x : ℝ) : ℝ := Chebyshev.psi x
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
/-- von Mangoldt 函数 Λ(n)。 -/
noncomputable abbrev Lam : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L9　ψ 的定义：ψ(x) = Σ_{n ≤ x} Λ(n)。 -/
theorem L09_psi_def (x : ℝ) : psi x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Lam n := rfl
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.L09_psi_def
