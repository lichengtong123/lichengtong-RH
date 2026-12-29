import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L20_xi 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookExamples.Xi
open Complex
/-- 书中的 ξ 函数，用 Λ₀ 写成在整个复平面都有定义的形式。 -/
noncomputable def xi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
end BookExamples.Xi

namespace BookTheorems.Genealogy
/-- ξ(s) = ½ s(s − 1) π^{−s/2} Γ(s/2) ζ(s)（整函数）。 -/
noncomputable abbrev xi (s : ℂ) : ℂ := BookExamples.Xi.xi s
end BookTheorems.Genealogy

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

namespace BookTheorems.Ch10
open Complex
open scoped Real
/-- 与书中定义一致：s ∉ {1, 0, −2, −4, …} 时，ξ(s) = ½ s(s − 1) π^{−s/2} Γ(s/2) ζ(s)。 -/
theorem xi_eq_book {s : ℂ} (h1 : s ≠ 1) (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    BookExamples.Xi.xi s
      = 1 / 2 * s * (s - 1) * (π : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s := by
  have h0 : s ≠ 0 := by simpa using hs 0
  have hG : Gammaℝ s ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    exact hs n hn
  have hΛ : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero h0]
    field_simp
  rw [BookExamples.Xi.xi_eq s h0 h1, hΛ, Gammaℝ_def]
  ring
end BookTheorems.Ch10

namespace BookExamples.Xi
open Complex
/-- 结论 1：ξ 是整函数（在整个复平面上复可微）。 -/
theorem xi_differentiable : Differentiable ℂ xi := by
  -- mathlib 定理：Λ₀ 是整函数。先把它放进已知条件，供 `fun_prop` 使用。
  have h : Differentiable ℂ completedRiemannZeta₀ := differentiable_completedZeta₀
  unfold xi
  -- ξ 由 s、s − 1、Λ₀(s)、常数经乘法、加法、除以 2 组成，
  -- `fun_prop` 由各部分可微推出 ξ 可微。
  fun_prop
end BookExamples.Xi

namespace BookTheorems.Ch10
open Complex
open scoped Real
/-- 命题 10.2.2（ξ 为整函数）：ξ 在 ℂ 上解析。 -/
theorem prop_10_2_2 : Differentiable ℂ BookExamples.Xi.xi :=
  BookExamples.Xi.xi_differentiable
end BookTheorems.Ch10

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

namespace BookTheorems.Ch10
open Complex
open scoped Real
/-- 命题 10.2.3（函数方程）：ξ(s) = ξ(1 − s)。 -/
theorem prop_10_2_3 (s : ℂ) : BookExamples.Xi.xi s = BookExamples.Xi.xi (1 - s) :=
  (BookExamples.Xi.xi_one_sub s).symm
end BookTheorems.Ch10

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L20　ξ 的定义：ξ(s) = ½ s(s − 1) π^{−s/2} Γ(s/2) ζ(s)（在 s = 1, 0, −2, −4, … 处按可去延拓），
ξ 是整函数，且 ξ(s) = ξ(1 − s)。（命题 10.2.2、10.2.3） -/
theorem L20_xi (s : ℂ) :
    ((s ≠ 1 ∧ ∀ n : ℕ, s ≠ -(2 * n)) →
      xi s = 1 / 2 * s * (s - 1) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)
        * riemannZeta s) ∧
      Differentiable ℂ xi ∧ xi s = xi (1 - s) :=
  ⟨fun h => BookTheorems.Ch10.xi_eq_book h.1 h.2, BookTheorems.Ch10.prop_10_2_2,
    BookTheorems.Ch10.prop_10_2_3 s⟩
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L20_xi
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L20_xi
