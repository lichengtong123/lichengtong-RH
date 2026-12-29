import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N18_zeta_fe_symmetric 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
open Complex
/-- ζ 框（下半）：对称函数方程 π^{−s/2}Γ(s/2)ζ(s) = π^{−(1−s)/2}Γ((1−s)/2)ζ(1−s)。（§9.4）

除去 Γ(s/2) 或 Γ((1−s)/2) 的极点，即 s ≠ 0, −2, −4, … 且 s ≠ 1, 3, 5, …；在这些点上书中的等式按
极限理解，Lean 中 Γ 在极点取约定值 0，故排除。由 mathlib 的完备 ζ 函数方程 Λ(1 − s) = Λ(s) 与
Λ(s) = π^{−s/2}Γ(s/2)ζ(s) 得到。 -/
theorem N18_zeta_fe_symmetric {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) (hs' : ∀ n : ℕ, 1 - s ≠ -(2 * n)) :
    (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s
      = (Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) * riemannZeta (1 - s) := by
  have h0 : s ≠ 0 := by simpa using hs 0
  have h1 : 1 - s ≠ 0 := by simpa using hs' 0
  have hG : Gammaℝ s ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    exact hs n hn
  have hG' : Gammaℝ (1 - s) ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    exact hs' n hn
  have e1 : Gammaℝ s * riemannZeta s = completedRiemannZeta s := by
    rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hG]
  have e2 : Gammaℝ (1 - s) * riemannZeta (1 - s) = completedRiemannZeta (1 - s) := by
    rw [riemannZeta_def_of_ne_zero h1, mul_div_cancel₀ _ hG']
  rw [← Gammaℝ_def s, ← Gammaℝ_def (1 - s), e1, e2, completedRiemannZeta_one_sub]
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N18_zeta_fe_symmetric
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N18_zeta_fe_symmetric
