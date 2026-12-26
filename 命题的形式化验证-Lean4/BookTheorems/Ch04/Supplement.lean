import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.MellinInversion

/-!
# 第 4 章　Fourier 变换、θ 函数与 Mellin 变换：补充证明（A′ 类）

定理“Mellin 变换的性质”：(1) 尺度伸缩、(2) 幂函数乘已写出；
(3) 微分、(4) n 阶对数乘尚待补写。
-/

open Complex
open scoped Real FourierTransform SchwartzMap

namespace BookTheorems.Ch04

/-- 定理（Mellin 变换的性质）(1) 尺度伸缩：M[f(λx)](s) = λ^{−s} Mf(s)，λ > 0。

mathlib 的结论对一切 s 成立（积分不收敛时两边按约定都取 0）。 -/
theorem thm_4_mellin_scale (f : ℝ → ℂ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    mellin (fun x => f (a * x)) s = (a : ℂ) ^ (-s) * mellin f s := by
  rw [mellin_comp_mul_left f s ha, smul_eq_mul]

/-- 定理（Mellin 变换的性质）(2) 幂函数乘：M[x^c f(x)](s) = Mf(s + c)。

同上，mathlib 的结论对一切 s 成立。 -/
theorem thm_4_mellin_cpow (f : ℝ → ℂ) (s c : ℂ) :
    mellin (fun x => (x : ℂ) ^ c * f x) s = mellin f (s + c) := by
  simpa only [smul_eq_mul] using mellin_cpow_smul f s c

end BookTheorems.Ch04
