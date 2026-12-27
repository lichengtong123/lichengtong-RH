import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.mu 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- Möbius 函数 μ(n)。 -/
abbrev mu : ArithmeticFunction ℤ := ArithmeticFunction.moebius
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.mu
