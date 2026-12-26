import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# 第 8 章　解析延拓：直接引用 Mathlib（A 类）

零点的孤立性与解析延拓的唯一性。证明直接引用 mathlib。
-/

open Filter Topology Set

namespace BookTheorems.Ch08

/-- 引理 8.2.3（零点孤立性，局部形式）：设 f 在 z₀ 处解析，f(z₀) = 0，且 f 在 z₀ 附近
不恒为零，则存在 δ > 0，使 f 在去心圆盘 0 < |z − z₀| < δ 内无零点。

书中的条件是“f 在 z₀ 处的 Taylor 系数不全为零”。对解析函数，这与“f 在 z₀ 的任何邻域内
都不恒为零”等价，这里采用后一种写法。条件 f(z₀) = 0 在证明中用不到，结论对 f(z₀) ≠ 0
同样成立，所以略去。 -/
theorem lem_8_2_3 {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hne : ¬ ∀ᶠ z in 𝓝 z₀, f z = 0) :
    ∃ δ > 0, ∀ z, z ≠ z₀ → ‖z - z₀‖ < δ → f z ≠ 0 := by
  -- mathlib：解析函数在 z₀ 附近要么恒为零，要么在去心邻域内无零点。
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
  · exact absurd h0 hne
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ, hball⟩ := h1
    exact ⟨δ, hδ, fun z hz hzd => hball (by rwa [dist_eq_norm]) hz⟩

/-- 推论 8.2.4（延拓的唯一性）：设 F₁、F₂ 在连通区域 D 上解析，且在 D 的某个非空开子集 D₀
上相等，则它们在整个 D 上相等。因此，用任何方法得到的解析延拓都是同一个函数。 -/
theorem cor_8_2_4 {D D₀ : Set ℂ} {F₁ F₂ : ℂ → ℂ}
    (hF₁ : AnalyticOnNhd ℂ F₁ D) (hF₂ : AnalyticOnNhd ℂ F₂ D) (hD : IsPreconnected D)
    (hD₀ : IsOpen D₀) (hne : D₀.Nonempty) (hsub : D₀ ⊆ D) (heq : EqOn F₁ F₂ D₀) :
    EqOn F₁ F₂ D := by
  obtain ⟨z₀, hz₀⟩ := hne
  exact hF₁.eqOn_of_preconnected_of_eventuallyEq hF₂ hD (hsub hz₀)
    (Filter.eventually_of_mem (hD₀.mem_nhds hz₀) heq)

end BookTheorems.Ch08
