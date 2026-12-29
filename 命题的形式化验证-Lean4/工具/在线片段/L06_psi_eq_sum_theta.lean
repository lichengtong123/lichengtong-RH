import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L06_psi_eq_sum_theta 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- 第二 Chebyshev 函数 ψ(x) = Σ_{n ≤ x} Λ(n)。 -/
noncomputable abbrev psi (x : ℝ) : ℝ := Chebyshev.psi x
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
/-- 第一 Chebyshev 函数 θ(x) = Σ_{p ≤ x} log p。 -/
noncomputable abbrev theta (x : ℝ) : ℝ := Chebyshev.theta x
end BookTheorems.Genealogy

namespace BookTheorems.Ch02
open Real Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt
/-- 定理（ψ 与 θ）：对 x ≥ 1，ψ(x) = ∑_{k=1}^{ν(x)} θ(x^{1/k})，其中 ν(x) = ⌊log₂ x⌋。

mathlib 的结论对 x ≥ 0 成立，ν(x) 写作 ⌊log x / log 2⌋；`Real.logb 2 x` 按定义就是 log x / log 2。 -/
theorem thm_2_psi_eq_sum_theta {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x
      = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, Chebyshev.theta (x ^ ((1 : ℝ) / k)) := by
  rw [Real.logb]
  exact Chebyshev.psi_eq_sum_theta (by linarith)
end BookTheorems.Ch02

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L6　由 θ 表出 ψ：ψ(x) = Σ_{k ≥ 1} θ(x^{1/k})。

k > log₂ x 时 x^{1/k} < 2，θ(x^{1/k}) = 0，所以和式只到 ⌊log₂ x⌋。（第 2 章） -/
theorem L06_psi_eq_sum_theta {x : ℝ} (hx : 1 ≤ x) :
    psi x = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, theta (x ^ ((1 : ℝ) / k)) :=
  BookTheorems.Ch02.thm_2_psi_eq_sum_theta hx
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L06_psi_eq_sum_theta
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L06_psi_eq_sum_theta
