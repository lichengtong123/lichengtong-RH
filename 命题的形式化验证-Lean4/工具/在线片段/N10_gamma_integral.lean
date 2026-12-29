import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N10_gamma_integral 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch07
open MeasureTheory Set Filter Asymptotics
open scoped Nat Real
/-- 书中的定义与 mathlib 一致：Re s > 0 时 Γ(s) = ∫_0^∞ e^{−x} x^{s−1} dx。 -/
theorem gamma_eq_integral {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s = ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) :=
  Complex.Gamma_eq_integral hs
end BookTheorems.Ch07

namespace BookTheorems.Genealogy
open Complex
/-- Γ 框（上半）：Γ(s) = ∫_0^∞ t^{s−1} e^{−t} dt（Re s > 0）。（§7.2） -/
theorem N10_gamma_integral {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s = ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) :=
  BookTheorems.Ch07.gamma_eq_integral hs
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N10_gamma_integral
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N10_gamma_integral
