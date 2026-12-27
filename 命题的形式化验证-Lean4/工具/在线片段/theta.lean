import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.theta 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- 第一 Chebyshev 函数 θ(x) = Σ_{p ≤ x} log p。 -/
noncomputable abbrev theta (x : ℝ) : ℝ := Chebyshev.theta x
end BookTheorems.Genealogy

end
