import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L31_Gamma_shift 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch07
open Filter Topology
open scoped Nat
/-- 推论 7.4.2（移位公式）：对正整数 n，Γ(s + n) = s(s + 1)⋯(s + n − 1) Γ(s)。

在 Γ 的极点之外逐点成立；两边作为亚纯函数相等。n = 0 时右边是空积，结论平凡成立。 -/
theorem cor_7_4_2 (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) :
    Complex.Gamma (s + n) = (∏ k ∈ Finset.range n, (s + k)) * Complex.Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : s + n ≠ 0 := fun h => hs n (by linear_combination h)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring
end BookTheorems.Ch07

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L31　Γ 的递推延拓：Γ(s) = Γ(s + n)/[s(s + 1)⋯(s + n − 1)]（s 不是极点 0, −1, −2, …）。
（推论 7.4.2） -/
theorem L31_Gamma_shift (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) :
    Complex.Gamma s = Complex.Gamma (s + n) / ∏ k ∈ Finset.range n, (s + k) := by
  have hP : ∏ k ∈ Finset.range n, (s + k) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _ hk
    exact hs k (by linear_combination hk)
  rw [BookTheorems.Ch07.cor_7_4_2 s hs n, mul_div_cancel_left₀ _ hP]
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L31_Gamma_shift
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L31_Gamma_shift
