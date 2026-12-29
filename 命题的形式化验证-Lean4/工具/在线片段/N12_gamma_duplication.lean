import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N12_gamma_duplication 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
open Complex
/-- Γ 框（下半）：倍元公式 Γ(s)Γ(s + 1/2) = 2^{1−2s} √π Γ(2s)。（§7.7，定理 7.7.1）

【导读】Mathlib 的 `Complex.Gamma_mul_Gamma_add_half` 对一切复数 s 成立：在 2s 为非正整数处，
Mathlib 约定 Γ 在极点取值 0，两端都是 0。书中定理只在 2s ∉ {0, −1, −2, …} 时陈述，是它的特例。 -/
theorem N12_gamma_duplication (s : ℂ) :
    Complex.Gamma s * Complex.Gamma (s + 1 / 2)
      = (2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (2 * s) := by
  rw [Complex.Gamma_mul_Gamma_add_half]
  ring
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N12_gamma_duplication
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N12_gamma_duplication
