import BookExamples.S4b_CriticalStrip

/-!
# 第 9 章　ζ(s) 的函数方程与 Re s = 1 上无零点：补充证明（A′ 类）

推论 9.6.3 的证明已在本仓库例题 8（`BookExamples/S4b_CriticalStrip.lean`）中完成，
这里按书中编号整理出来。
-/

open Complex

namespace BookTheorems.Ch09

/-- 推论 9.6.3（非平凡零点位于开带）之一：ζ 在直线 Re s = 0 上无零点（包括 s = 0）。

由例题 8：Re s ≤ 0 处的零点只能是平凡零点 −2, −4, …，而它们的实部小于 0。 -/
theorem cor_9_6_3_re_zero (t : ℝ) : riemannZeta (t * I) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := BookExamples.CriticalStrip.trivial_of_re_nonpos h (by simp)
  have hre := congrArg Complex.re hn
  norm_num at hre
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- 推论 9.6.3 之二：全部非平凡零点 ρ（ζ(ρ) = 0 且 ρ 不是 −2, −4, …）满足 0 < Re ρ < 1。 -/
theorem cor_9_6_3 {ρ : ℂ} (hz : riemannZeta ρ = 0) (hnt : ¬∃ n : ℕ, ρ = -2 * (n + 1)) :
    0 < ρ.re ∧ ρ.re < 1 :=
  BookExamples.CriticalStrip.mem_criticalStrip hz hnt

end BookTheorems.Ch09
