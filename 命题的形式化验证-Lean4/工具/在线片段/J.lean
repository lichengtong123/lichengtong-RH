import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.J 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch02
open Real Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt
/-- Riemann 素数幂计数函数 J(x) = ∑_{p^k ≤ x} 1/k，按系数写法 J(x) = ∑_{n ≤ x} Λ(n)/log n
（书中第 2 章的“系数写法”）。下面的引理验证它在 p^k 处的跳跃正是书中定义的 1/k。 -/
noncomputable def J (x : ℝ) : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / log n
end BookTheorems.Ch02

namespace BookTheorems.Genealogy
/-- 黎曼素数幂计数函数 J(x) = Σ_{p^k ≤ x} 1/k。 -/
noncomputable abbrev J (x : ℝ) : ℝ := BookTheorems.Ch02.J x
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.J
