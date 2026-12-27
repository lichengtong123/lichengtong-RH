import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.primePi 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- 素数计数函数 π(x) = #{p ≤ x : p 为素数}（实变量）。 -/
noncomputable abbrev primePi (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.primePi
