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

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N07_Li_def
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N07_Li_def
