import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.MellinInversion

/-!
# 第 4 章　Fourier 变换、θ 函数与 Mellin 变换：直接引用 Mathlib（A 类）

mathlib 的 Fourier 变换 `𝓕 f (ξ) = ∫ f(x) e^{−2πixξ} dx` 与本章的归一化一致。
-/

open Complex
open scoped Real FourierTransform SchwartzMap

namespace BookTheorems.Ch04

/-- 引理 4.2.5（实 Gauss 积分）：对 a > 0，∫ e^{−ax²} dx = √(π/a)。

mathlib 的结论不带条件 a > 0（a ≤ 0 时两边按约定都取 0），这里直接引用。 -/
theorem lem_4_2_5 (a : ℝ) : ∫ x : ℝ, Real.exp (-a * x ^ 2) = √(π / a) :=
  integral_gaussian a

/-- 引理 4.2.5 的特例：∫ e^{−πx²} dx = 1。 -/
theorem lem_4_2_5' : ∫ x : ℝ, Real.exp (-π * x ^ 2) = 1 := by
  rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]

/-- 定理 4.2.6（标准 Gauss 函数的自对偶性）：g(x) = e^{−πx²} 的 Fourier 变换是它自己。 -/
theorem thm_4_2_6 :
    (𝓕 fun x : ℝ => cexp (-π * x ^ 2)) = fun ξ : ℝ => cexp (-π * ξ ^ 2) := by
  simpa using fourier_gaussian_pi (b := 1) (by simp)

/-- 定理 4.2.7（伸缩后的 Gauss 型 Fourier 变换）：对 t > 0，
f_t(x) = e^{−πtx²} 的 Fourier 变换是 (1/√t) e^{−πξ²/t}。 -/
theorem thm_4_2_7 {t : ℝ} (ht : 0 < t) :
    (𝓕 fun x : ℝ => cexp (-π * t * x ^ 2))
      = fun ξ : ℝ => 1 / (√t : ℂ) * cexp (-π * ξ ^ 2 / t) := by
  rw [fourier_gaussian_pi (b := (t : ℂ)) (by simpa using ht)]
  funext ξ
  -- mathlib 写的是 t^{1/2}（复数幂）与 −π/t·ξ²，换成 √t 与 −πξ²/t。
  have h1 : ((√t : ℝ) : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow ht.le]; norm_num
  rw [h1, show (-π * ξ ^ 2 / t : ℂ) = -π / t * ξ ^ 2 by ring]

/-- Jacobi θ 函数：θ(x) = ∑_{n∈ℤ} e^{−πn²x}（x > 0）。取复数值，以便与 mathlib 对接。 -/
noncomputable def theta (x : ℝ) : ℂ := ∑' n : ℤ, cexp (-π * (n : ℂ) ^ 2 * x)

/-- 本章的 θ(x) 就是 mathlib 的 `jacobiTheta₂ 0 (i x)`。 -/
lemma theta_eq (x : ℝ) : theta x = jacobiTheta₂ 0 (I * x) := by
  rw [← jacobiTheta_eq_jacobiTheta₂]
  unfold theta jacobiTheta
  refine tsum_congr fun n => ?_
  congr 1
  rw [show (π : ℂ) * I * (n : ℂ) ^ 2 * (I * x) = π * (n : ℂ) ^ 2 * x * (I * I) by ring, I_mul_I]
  ring

/-- 定理 4.2.9（θ 函数的模反演）：对 x > 0，θ(x) = (1/√x) θ(1/x)。 -/
theorem thm_4_2_9 {x : ℝ} (hx : 0 < x) : theta x = 1 / (√x : ℂ) * theta (1 / x) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hτ : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hx'
  -- mathlib 的 θ 函数方程取 τ = ix；下面三步把 −iτ、−1/τ、τ^{1/2} 换成书中的量。
  have h1 : -I * (I * (x : ℂ)) = x := by
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have h2 : -1 / (I * (x : ℂ)) = I * ((1 / x : ℝ) : ℂ) := by
    rw [eq_comm, eq_div_iff hτ,
      show I * ((1 / x : ℝ) : ℂ) * (I * x) = I * I * (((1 / x : ℝ) : ℂ) * x) by ring,
      I_mul_I, ← ofReal_mul, one_div_mul_cancel hx.ne', ofReal_one]
    ring
  have h3 : ((√x : ℝ) : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx.le]; norm_num
  rw [theta_eq, theta_eq, jacobiTheta₂_functional_equation 0 (I * x), h1, h2, h3]
  simp

/-- 定理（Poisson 求和公式）：对 Schwartz 函数 f，∑_{n∈ℤ} f(n) = ∑_{k∈ℤ} f̂(k)。

mathlib 给出的是带平移 x 的形式 ∑ f(x+n) = ∑ f̂(n) e^{2πinx}，这里取 x = 0。 -/
theorem thm_4_poisson (f : 𝓢(ℝ, ℂ)) : ∑' n : ℤ, f (n : ℝ) = ∑' k : ℤ, 𝓕 f (k : ℝ) := by
  simpa [AddCircle.fourier_eval_zero] using SchwartzMap.tsum_eq_tsum_fourier f 0


/-- 定理（逆 Mellin 变换）：f(x) = (1/2πi) ∫_{c−i∞}^{c+i∞} Mf(s) x^{−s} ds。

对照书中条件：`MellinConvergent f c` 即 g(u) = e^{cu} f(e^u) ∈ L¹；
`VerticalIntegrable (mellin f) c` 即 Mf(c+it) 对 t 可积，也就是 ĝ ∈ L¹；
`ContinuousAt f x` 即 f 在 x 处连续。
mathlib 的 `mellinInv c F x` 定义为 (1/2π) ∫ F(c+iy) x^{−(c+iy)} dy，
令 s = c + iy、ds = i dy，正是书中的 (1/2πi) ∫_{c−i∞}^{c+i∞}。 -/
theorem thm_4_mellin_inversion (c : ℝ) (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x)
    (hf : MellinConvergent f c) (hFf : VerticalIntegrable (mellin f) c)
    (hfx : ContinuousAt f x) :
    mellinInv c (mellin f) x = f x :=
  mellinInv_mellin_eq c f hx hf hFf hfx

end BookTheorems.Ch04
