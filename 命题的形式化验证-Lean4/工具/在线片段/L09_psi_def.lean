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

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L09_psi_def
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L09_psi_def
