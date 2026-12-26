import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# 第 9 章　ζ(s) 的函数方程与 Re s = 1 上无零点：直接引用 Mathlib（A 类）

证明引用 mathlib；函数方程需要把 mathlib 的形式换算成书中的形式。
-/

open Complex
open scoped Real

namespace BookTheorems.Ch09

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

/-- 定理 9.6.2（直线 Re s = 1 上无零点）：对一切实数 t ≠ 0，ζ(1 + it) ≠ 0。

mathlib 的结论包括 t = 0：mathlib 给极点 s = 1 规定了一个非零的约定值，
所以这里对一切实数 t 陈述；书中的 t ≠ 0 是其特例。 -/
theorem thm_9_6_2 (t : ℝ) : riemannZeta (1 + t * I) ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp)

end BookTheorems.Ch09
