import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N19_xi_symm 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookExamples.Xi
open Complex
/-- 书中的 ξ 函数，用 Λ₀ 写成在整个复平面都有定义的形式。 -/
noncomputable def xi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
end BookExamples.Xi

namespace BookTheorems.Genealogy
/-- ξ(s) = ½ s(s − 1) π^{−s/2} Γ(s/2) ζ(s)（整函数）。 -/
noncomputable abbrev xi (s : ℂ) : ℂ := BookExamples.Xi.xi s
end BookTheorems.Genealogy

namespace BookExamples.Xi
open Complex
/-- 结论 2：ξ(1−s) = ξ(s)，由 Λ₀ 的函数方程直接得到。 -/
theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  -- 展开定义后，左边含 Λ₀(1 − s)。
  unfold xi
  -- 用 Λ₀ 的函数方程 Λ₀(1 − s) = Λ₀(s) 改写。
  rw [completedRiemannZeta₀_one_sub]
  -- 剩下 (1 − s)(1 − s − 1) = s(s − 1)，多项式恒等式。
  ring
end BookExamples.Xi

namespace BookTheorems.Ch10
open Complex
open scoped Real
/-- 命题 10.2.3（函数方程）：ξ(s) = ξ(1 − s)。 -/
theorem prop_10_2_3 (s : ℂ) : BookExamples.Xi.xi s = BookExamples.Xi.xi (1 - s) :=
  (BookExamples.Xi.xi_one_sub s).symm
end BookTheorems.Ch10

namespace BookTheorems.Genealogy
open Complex
/-- ξ 框：ξ(s) = ξ(1 − s)。（§10.2，命题 10.2.3；与 L20 相同） -/
theorem N19_xi_symm (s : ℂ) : xi s = xi (1 - s) :=
  BookTheorems.Ch10.prop_10_2_3 s
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N19_xi_symm
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N19_xi_symm
