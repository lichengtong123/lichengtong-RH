import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L14_J_eq_stieltjes_psi 及其依赖，取自 lichengtong-RH 仓库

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

namespace BookTheorems.Ch02
open Real Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt
/-- 附录 B 的阶梯 Stieltjes 积分 ∫_{(0,x]} f dA，其中 A(x) = ∑_{n ≤ x} a(n)。 -/
noncomputable def stieltjesStep (f : ℝ → ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n * a n
end BookTheorems.Ch02

namespace BookTheorems.Ch02
open Real Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt
/-- 定理（ψ 与 J）之二：J(x) = ∫_{2⁻}^{x} (1/log t) dψ(t)。

ψ(x) = ∑_{n ≤ x} Λ(n)，在 n 处的跳跃为 Λ(n)。 -/
theorem thm_2_J_eq_stieltjes_psi (x : ℝ) :
    J x = stieltjesStep (fun t => 1 / log t) (fun n => Λ n) x := by
  unfold stieltjesStep J
  refine Finset.sum_congr rfl fun n _ => ?_
  show Λ n / log n = 1 / log n * Λ n
  rw [one_div, inv_mul_eq_div]
end BookTheorems.Ch02

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L14　由 ψ 表出 J：J(x) = ∫_{2⁻}^{x} dψ(t)/log t（附录 B 的阶梯 Stieltjes 积分）。 -/
theorem L14_J_eq_stieltjes_psi (x : ℝ) :
    J x = BookTheorems.Ch02.stieltjesStep (fun t => 1 / Real.log t) (fun n => Λ n) x :=
  BookTheorems.Ch02.thm_2_J_eq_stieltjes_psi x
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L14_J_eq_stieltjes_psi
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L14_J_eq_stieltjes_psi
