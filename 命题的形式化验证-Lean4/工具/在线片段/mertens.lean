import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.mertens 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
/-- Mertens 函数 M(x) = Σ_{n ≤ x} μ(n)。 -/
noncomputable def mertens (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)
end BookTheorems.Genealogy

end
