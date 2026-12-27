import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.Lam 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- von Mangoldt 函数 Λ(n)。 -/
noncomputable abbrev Lam : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
end BookTheorems.Genealogy

end
