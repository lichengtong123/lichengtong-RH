import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N15_zeta_continuation 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
open Complex
/-- ζ 框（下半）：ζ 延拓到 s ∈ ℂ ∖ {1}，在那里全纯。（§9.5） -/
theorem N15_zeta_continuation {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta hs
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.N15_zeta_continuation
