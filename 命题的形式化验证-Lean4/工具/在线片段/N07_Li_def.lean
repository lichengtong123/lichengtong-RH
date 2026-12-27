import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N07_Li_def 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- Li(x) = ∫_2^x dt/log t。 -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open Complex
/-- Li 框（上半）：Li(x) = ∫_2^x dt/log t（定义，见 L32）。 -/
theorem N07_Li_def (x : ℝ) : Li x = ∫ t in (2 : ℝ)..x, 1 / Real.log t := rfl
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.N07_Li_def
