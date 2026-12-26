import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# 第 5 章　ζ(s) 的 Dirichlet 级数定义与 Euler 乘积：直接引用 Mathlib（A 类）

本文件按书中编号给出第 5 章定理的 Lean 陈述，证明直接引用 mathlib。

mathlib 中的 `riemannZeta` 在整个复平面上有定义（s = 1 处取约定值），
定理 0 先说明它在 Re s > 1 上与书中的定义 ζ(s) = ∑ n^{−s} 一致，
此后各条陈述中的 ζ 即书中的 ζ。
-/

open Complex Filter Topology
open scoped ComplexConjugate

namespace BookTheorems.Ch05

/-- 书中的定义与 mathlib 一致：Re s > 1 时 ζ(s) = ∑_{n≥1} 1/n^s。
（Lean 的和从 n = 0 起，但 1/0^s = 0，不影响结果。） -/
theorem zeta_eq_dirichlet_series {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_cpow hs

/-- 定理 5.2.2（绝对收敛半平面）：Re s > 1 时，∑ n^{−s} 绝对收敛。 -/
theorem thm_5_2_2 {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖1 / (n : ℂ) ^ s‖) :=
  summable_norm_iff.mpr (Complex.summable_one_div_nat_cpow.mpr hs)


/-- 定理 5.3.1（Euler 乘积）：Re s > 1 时，ζ(s) = ∏_p (1 − p^{−s})^{−1}。 -/
theorem thm_5_3_1 {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ :=
  (riemannZeta_eulerProduct_tprod hs).symm

/-- 定理 5.4.2（无零点定理）：Re s > 1 时，ζ(s) ≠ 0。 -/
theorem thm_5_4_2 {s : ℂ} (hs : 1 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re hs

/-- 定理 5.5.1（解析性）：ζ 在半平面 Re s > 1 上解析。 -/
theorem thm_5_5_1 : AnalyticOnNhd ℂ riemannZeta {s : ℂ | 1 < s.re} := by
  -- 复变函数在开集上可微即解析；半平面 Re s > 1 是开集。
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  -- 半平面不含 s = 1，而 ζ 在 s ≠ 1 处可微。
  exact (differentiableAt_riemannZeta (by rintro rfl; simp at hs)).differentiableWithinAt

/-- 定理 5.6.1（共轭对称性）：ζ(s̄) = \overline{ζ(s)}。

书中对 Re s > 1 陈述；mathlib 的结论对一切复数 s 成立（由恒等定理延拓），
这里直接给出更强的形式。 -/
theorem thm_5_6_1 (s : ℂ) : riemannZeta (conj s) = conj (riemannZeta s) :=
  riemannZeta_conj s

/-- 定理 5.8.1（Möbius 函数的 Dirichlet 生成函数）：Re s > 1 时，∑ μ(n)/n^s = 1/ζ(s)。 -/
theorem thm_5_8_1 {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ s = (riemannZeta s)⁻¹ := by
  -- mathlib 的结论：ζ 的 L 级数与 μ 的 L 级数之积为 1。
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  -- 把 L 级数写回书中的形式 ∑ μ(n)/n^s。
  have h2 : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s
      = ∑' n : ℕ, (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ s := by
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp [LSeries.term, hn]
  rw [← h2]
  exact eq_inv_of_mul_eq_one_right h

/-- 引理 5.4.1（绝对收敛无穷乘积的非零性）：设 1 + aₙ ≠ 0 对每个 n 成立，且 ∑ |aₙ| < ∞，
则无穷乘积 ∏ (1 + aₙ) 收敛（`Multipliable`），部分乘积 ∏_{n<N} (1 + aₙ) 收敛，且极限非零。

书中下标从 1 开始，这里从 0 开始，没有实质差别。 -/
theorem lem_5_4_1 {a : ℕ → ℂ} (ha : ∀ n, 1 + a n ≠ 0) (hs : Summable fun n => ‖a n‖) :
    Multipliable (fun n => 1 + a n) ∧ ∏' n, (1 + a n) ≠ 0 ∧
      Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + a n)) atTop (𝓝 (∏' n, (1 + a n))) :=
  ⟨multipliable_one_add_of_summable hs, tprod_one_add_ne_zero_of_summable ha hs,
    (multipliable_one_add_of_summable hs).hasProd.tendsto_prod_nat⟩

end BookTheorems.Ch05
