import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N23_zero_trivial 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
open Complex
/-- 零点框：平凡零点 ζ(−2(n + 1)) = 0，即 −2, −4, −6, …。（§9.6） -/
theorem N23_zero_trivial (n : ℕ) : riemannZeta (-2 * (n + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one n
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.N23_zero_trivial
