import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N24_zero_symmetry 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch05
open Complex Filter Topology
open scoped ComplexConjugate
/-- 定理 5.6.1（共轭对称性）：ζ(s̄) = \overline{ζ(s)}。

书中对 Re s > 1 陈述；mathlib 的结论对一切复数 s 成立（由恒等定理延拓），
这里直接给出更强的形式。 -/
theorem thm_5_6_1 (s : ℂ) : riemannZeta (conj s) = conj (riemannZeta s) :=
  riemannZeta_conj s
end BookTheorems.Ch05

namespace BookExamples.Xi
open Complex
/-- 书中的 ξ 函数，用 Λ₀ 写成在整个复平面都有定义的形式。 -/
noncomputable def xi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
end BookExamples.Xi

namespace BookExamples.Xi
open Complex
/-- 与书中定义一致：s ≠ 0、1 时，ξ(s) = ½ s(s−1) Λ(s)。 -/
theorem xi_eq (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  -- 先准备 1 − s ≠ 0，后面消去分母 1 − s 时要用。
  -- `Ne.symm h1` 把 s ≠ 1 改写成 1 ≠ s；`sub_ne_zero.mpr` 由 1 ≠ s 得到 1 − s ≠ 0。
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  -- 用 Λ = Λ₀ − 1/s − 1/(1−s) 改写目标右边的 Λ（截图中的“改写前”“改写后”即这一行）。
  rw [completedRiemannZeta_eq]
  -- 展开 ξ 的定义，目标中两边都只含 Λ₀ 与有理式。
  unfold xi
  -- 消去分母 s、1 − s、2；它会在已知条件中找到 h0 : s ≠ 0 与 h1' : 1 − s ≠ 0。
  field_simp
  -- 剩下的是多项式恒等式。
  ring
end BookExamples.Xi

namespace BookExamples.Xi
open Complex
/-- 右半平面 Re s > 0（s ≠ 1）上，ξ(s) = ½ s(s−1) Gammaℝ(s) ζ(s)，即书中的原始公式。 -/
theorem xi_eq_zeta (s : ℂ) (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * Gammaℝ s * riemannZeta s / 2 := by
  -- 由 Re s > 0 得 s ≠ 0：用反证法。`rintro rfl` 假设 s = 0 并把 s 全部换成 0，
  -- 于是 hs 变为 0 < Re 0，`simp at hs` 把它化简为假，矛盾。
  have h0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  -- Re s > 0 时 Gammaℝ(s) ≠ 0（mathlib 定理）。
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  -- 由 ζ = Λ / Gammaℝ 反解出 Λ = Gammaℝ · ζ
  have hΛ : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero h0]
    field_simp
  -- 先用 `xi_eq` 把 ξ 写成 ½ s(s−1) Λ(s)，再把 Λ 换成 Gammaℝ · ζ，最后整理。
  rw [xi_eq s h0 h1, hΛ]
  ring
end BookExamples.Xi

namespace BookExamples.Xi
open Complex
/-- 结论 4：在临界带 0 < Re s < 1 内，ξ(s) = 0 当且仅当 ζ(s) = 0。 -/
theorem xi_eq_zero_iff (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    xi s = 0 ↔ riemannZeta s = 0 := by
  -- 准备四个“不为零”的条件，方法同上：临界带内 s ≠ 0、s ≠ 1。
  have h0 : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have h1 : s ≠ 1 := by
    rintro rfl
    simp at hs1
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  -- 把 ξ(s) 写成 s(s−1) Gammaℝ(s) ζ(s) / 2。
  rw [xi_eq_zeta s hs0 h1]
  -- “当且仅当”拆成两个方向，各用 `·` 证明。
  constructor
  · -- ⇒：乘积为零，而 s、s − 1、Gammaℝ(s)、2 都不为零，所以 ζ(s) = 0。
    intro h
    simpa [h0, h1', hG] using h
  · -- ⇐：ζ(s) = 0 时乘积显然为零。
    intro h
    simp [h]
end BookExamples.Xi

namespace BookExamples.Xi
open Complex
/-- 结论 2：ξ(1−s) = ξ(s)，由 Λ₀ 的函数方程直接得到。 -/
theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  -- 展开定义后，左边含 Λ₀(1 − s)。
  unfold xi
  -- 用 Λ₀ 的函数方程 Λ₀(1 − s) = Λ₀(s) 改写。
  rw [completedRiemannZeta₀_one_sub]
  -- 剩下 (1 − s)(1 − s − 1) = s(s − 1)，多项式恒等式。
  ring
end BookExamples.Xi

namespace BookTheorems.Genealogy
open Complex
/-- 临界带内的零点 ρ，1 − ρ 也是零点（由 ξ(1 − s) = ξ(s)）。 -/
theorem riemannZeta_one_sub_eq_zero_of_strip {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : riemannZeta (1 - ρ) = 0 := by
  have hx : BookExamples.Xi.xi ρ = 0 := (BookExamples.Xi.xi_eq_zero_iff ρ h0 h1).mpr hz
  have h0' : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have h1' : (1 - ρ).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
  exact (BookExamples.Xi.xi_eq_zero_iff (1 - ρ) h0' h1').mp
    (by rw [BookExamples.Xi.xi_one_sub]; exact hx)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open Complex
/-- 零点框：非平凡零点关于实轴与临界线对称：ρ 是零点，则 ρ̄、1 − ρ、1 − ρ̄ 也是零点。
关于实轴的对称来自 ζ(s̄) = ζ(s)‾（定理 5.6.1），关于临界线的对称来自函数方程。 -/
theorem N24_zero_symmetry {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (starRingEnd ℂ ρ) = 0 ∧ riemannZeta (1 - ρ) = 0 ∧
      riemannZeta (1 - starRingEnd ℂ ρ) = 0 := by
  have hc : riemannZeta (starRingEnd ℂ ρ) = 0 := by
    rw [BookTheorems.Ch05.thm_5_6_1, hz, map_zero]
  refine ⟨hc, riemannZeta_one_sub_eq_zero_of_strip hz h0 h1, ?_⟩
  exact riemannZeta_one_sub_eq_zero_of_strip hc (by rwa [Complex.conj_re])
    (by rwa [Complex.conj_re])
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N24_zero_symmetry
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N24_zero_symmetry
