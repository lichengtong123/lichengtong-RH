import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N14_zeta_dirichlet_euler 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch05
open Complex Filter Topology
open scoped ComplexConjugate
/-- 定理 5.3.1（Euler 乘积）：Re s > 1 时，ζ(s) = ∏_p (1 − p^{−s})^{−1}。 -/
theorem thm_5_3_1 {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ :=
  (riemannZeta_eulerProduct_tprod hs).symm
end BookTheorems.Ch05

namespace BookTheorems.Genealogy
open Complex
/-- ζ 框（上半）：ζ(s) = Σ_{n ≥ 1} 1/n^s = ∏_p 1/(1 − p^{−s})（Re s > 1）。（§5.3，定理 5.3.1） -/
theorem N14_zeta_dirichlet_euler {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s ∧
      riemannZeta s = ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ :=
  ⟨zeta_eq_tsum_one_div_nat_add_one_cpow hs, BookTheorems.Ch05.thm_5_3_1 hs⟩
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N14_zeta_dirichlet_euler
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N14_zeta_dirichlet_euler
