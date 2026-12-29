import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L04_theta_eq_pi_log_sub_integral 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- 第一 Chebyshev 函数 θ(x) = Σ_{p ≤ x} log p。 -/
noncomputable abbrev theta (x : ℝ) : ℝ := Chebyshev.theta x
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
/-- 素数计数函数 π(x) = #{p ≤ x : p 为素数}（实变量）。 -/
noncomputable abbrev primePi (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L4　由 π 表出 θ（Abel 求和）：θ(x) = π(x) log x − ∫_2^x π(t)/t dt（x ≥ 2）。

【导读】θ(x) = Σ_{p ≤ x} log p 是以 log 为权重对素数求和。Abel 求和（分部求和）把"对素数求和"
换成"对 π 的积分"：Σ_{p ≤ x} log p = π(x) log x − ∫_2^x π(t) (log t)′ dt，其中 (log t)′ = 1/t；
下限取 2 是因为 t < 2 时 π(t) = 0。Mathlib 已有这条定理，这里直接引用并换成谱系图的记号。
对照附录 B（Abel 求和与 Stieltjes 积分）。 -/
theorem L04_theta_eq_pi_log_sub_integral {x : ℝ} (hx : 2 ≤ x) :
    theta x = primePi x * Real.log x - ∫ t in (2 : ℝ)..x, primePi t / t :=
  Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hx
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L04_theta_eq_pi_log_sub_integral
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L04_theta_eq_pi_log_sub_integral
