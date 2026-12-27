import BookExamples.S4a_Xi

/-!
# 第 10 章　ξ 函数：补充证明（A′ 类）

书中定义 ξ(s) = ½ s(s − 1) π^{−s/2} Γ(s/2) ζ(s)（s ∉ {1, 0, −2, −4, …}），
在所排除的点按可去延拓取值。本仓库例题 7（`BookExamples/S4a_Xi.lean`）用 mathlib 的
Λ₀ 把 ξ 写成在整个复平面上都有定义的形式 `xi`。下面先证明 `xi` 在所排除的点之外与
书中公式一致；`xi` 是整函数，所以它就是书中的可去延拓。
-/

open Complex
open scoped Real

namespace BookTheorems.Ch10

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

/-- 命题 10.2.2（ξ 为整函数）：ξ 在 ℂ 上解析。 -/
theorem prop_10_2_2 : Differentiable ℂ BookExamples.Xi.xi :=
  BookExamples.Xi.xi_differentiable

/-- 命题 10.2.3（函数方程）：ξ(s) = ξ(1 − s)。 -/
theorem prop_10_2_3 (s : ℂ) : BookExamples.Xi.xi s = BookExamples.Xi.xi (1 - s) :=
  (BookExamples.Xi.xi_one_sub s).symm

end BookTheorems.Ch10
