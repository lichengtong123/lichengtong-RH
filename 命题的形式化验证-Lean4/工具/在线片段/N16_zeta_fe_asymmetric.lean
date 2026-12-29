import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N16_zeta_fe_asymmetric 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch09
open Complex
open scoped Real
/-- 定理 9.3.1（函数方程，Riemann）：对 s ∈ ℂ ∖ ℤ，
ζ(s) = 2^s π^{s−1} sin(πs/2) Γ(1−s) ζ(1−s)。

mathlib 给出的是 ζ(1−s) = 2(2π)^{−s} Γ(s) cos(πs/2) ζ(s)。
把其中的 s 换成 1−s，再用 cos(π/2 − x) = sin x 与 2(2π)^{s−1} = 2^s π^{s−1}，即得书中形式。 -/
theorem thm_9_3_1 {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    riemannZeta s
      = 2 ^ s * (π : ℂ) ^ (s - 1) * sin (π * s / 2) * Gamma (1 - s) * riemannZeta (1 - s) := by
  -- mathlib 的函数方程，取 1 − s 代入。
  have h := riemannZeta_one_sub (s := 1 - s)
    (fun n h => hs (n + 1) (by push_cast; linear_combination -h))
    (fun h => hs 0 (by push_cast; linear_combination -h))
  rw [sub_sub_cancel] at h
  -- cos(π(1−s)/2) = sin(πs/2)。
  have hcos : cos (π * (1 - s) / 2) = sin (π * s / 2) := by
    rw [show (π : ℂ) * (1 - s) / 2 = π / 2 - π * s / 2 by ring, cos_pi_div_two_sub]
  -- 2(2π)^{s−1} = 2^s π^{s−1}。
  have hpow : (2 : ℂ) * (2 * π) ^ (-(1 - s)) = 2 ^ s * (π : ℂ) ^ (s - 1) := by
    have h2 : (2 * π : ℂ) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) := by push_cast; ring
    rw [show -(1 - s) = s - 1 by ring, h2, mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le,
      cpow_sub _ _ (by norm_num : ((2 : ℝ) : ℂ) ≠ 0), cpow_one]
    push_cast
    field_simp
  rw [h, hcos, hpow]
  ring
end BookTheorems.Ch09

namespace BookTheorems.Genealogy
open Complex
/-- ζ 框（下半）：非对称函数方程 ζ(s) = 2^s π^{s−1} sin(πs/2) Γ(1 − s) ζ(1 − s)。（§9.3，定理 9.3.1） -/
theorem N16_zeta_fe_asymmetric {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    riemannZeta s = 2 ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2)
      * Complex.Gamma (1 - s) * riemannZeta (1 - s) :=
  BookTheorems.Ch09.thm_9_3_1 hs
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N16_zeta_fe_asymmetric
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N16_zeta_fe_asymmetric
