import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N11_gamma_meromorphic 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch07
open Filter Topology
open scoped Nat
/-- 定理 7.4.1（Γ 的全平面亚纯定义）之一：Γ 是整个复平面上的亚纯函数，
在 s ≠ 0, −1, −2, … 处解析，在 s = −n 处不连续（是极点）。 -/
theorem thm_7_4_1 :
    MeromorphicOn Complex.Gamma Set.univ ∧
      (∀ s : ℂ, (∀ m : ℕ, s ≠ -m) → DifferentiableAt ℂ Complex.Gamma s) ∧
      ∀ n : ℕ, ¬ ContinuousAt Complex.Gamma (-n) :=
  ⟨MeromorphicOn.Gamma, Complex.differentiableAt_Gamma, Complex.not_continuousAt_Gamma_neg_nat⟩
end BookTheorems.Ch07

namespace BookTheorems.Genealogy
open Complex
/-- Γ 框（下半）：亚纯延拓；极点为 0, −1, −2, …（在其余点可微，在 −n 处不连续）。（§7.4，定理 7.4.1） -/
theorem N11_gamma_meromorphic :
    MeromorphicOn Complex.Gamma Set.univ ∧
      (∀ s : ℂ, (∀ m : ℕ, s ≠ -m) → DifferentiableAt ℂ Complex.Gamma s) ∧
      ∀ n : ℕ, ¬ ContinuousAt Complex.Gamma (-n) :=
  BookTheorems.Ch07.thm_7_4_1
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N11_gamma_meromorphic
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N11_gamma_meromorphic
