import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Convergence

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

open Finset Filter Asymptotics in
/-- 定理 4.3.6（Dirichlet 级数与部分和的积分联系）：设 A(x) = ∑_{n ≤ x} aₙ，
F(s) = ∑_{n≥1} aₙ n^{−s}。则对 Re s > max(0, σ_a)，F(s) = s ∫_1^∞ A(x) x^{−s−1} dx，
其中 σ_a 是绝对收敛横坐标。

mathlib 的 `LSeries_eq_mul_integral` 要求：部分和 A(n) = O(n^r)（某个 0 ≤ r < Re s），
且级数在 s 处收敛。这里补证书中的条件 Re s > max(0, σ_a) 蕴含这两条：
取 max(0, σ_a) < r < Re s，则 ∑ |aₖ| k^{−r} 收敛，记其和为 C，于是
|A(n)| ≤ ∑_{k≤n} |aₖ| ≤ n^r ∑_{k≤n} |aₖ| k^{−r} ≤ C n^r。 -/
theorem thm_4_3_6 (a : ℕ → ℂ) {s : ℂ} (hs0 : 0 < s.re)
    (hsa : LSeries.abscissaOfAbsConv a < s.re) :
    LSeries a s = s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, a k) * t ^ (-(s + 1)) := by
  -- 取实数 r，使 max(0, σ_a) < r < Re s
  have hmax : max (0 : EReal) (LSeries.abscissaOfAbsConv a) < (s.re : EReal) :=
    max_lt (by exact_mod_cast hs0) hsa
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hmax
  have hr0 : 0 < r := by exact_mod_cast (le_max_left _ _).trans_lt hr1
  have hra : LSeries.abscissaOfAbsConv a < ((r : ℂ).re : EReal) := by
    simpa using (le_max_right _ _).trans_lt hr1
  have hrs : r < s.re := by exact_mod_cast hr2
  -- ∑ |aₖ| k^{−r} 收敛
  have hsum : Summable fun k => ‖LSeries.term a r k‖ :=
    summable_norm_iff.mpr (LSeriesSummable_of_abscissaOfAbsConv_lt_re hra)
  -- 部分和 A(n) = O(n^r)
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n => (n : ℝ) ^ r := by
    refine IsBigO.of_bound (∑' k, ‖LSeries.term a r k‖) (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖∑ k ∈ Icc 1 n, a k‖ ≤ ∑ k ∈ Icc 1 n, ‖a k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Icc 1 n, ‖LSeries.term a r k‖ * (n : ℝ) ^ r := by
          refine sum_le_sum fun k hk => ?_
          have hk1 := (mem_Icc.mp hk).1
          have hkn := (mem_Icc.mp hk).2
          have hk0 : k ≠ 0 := by omega
          have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
          have hle : (k : ℝ) ^ r ≤ (n : ℝ) ^ r :=
            Real.rpow_le_rpow hkpos.le (by exact_mod_cast hkn) hr0.le
          rw [LSeries.norm_term_eq]
          simp only [hk0, ↓reduceIte, ofReal_re]
          rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hkpos r)]
          exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = (∑ k ∈ Icc 1 n, ‖LSeries.term a r k‖) * (n : ℝ) ^ r := (sum_mul _ _ _).symm
      _ ≤ (∑' k, ‖LSeries.term a r k‖) * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (hsum.sum_le_tsum _ fun k _ => norm_nonneg _) (by positivity)
  exact LSeries_eq_mul_integral a hr0.le hrs
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re hsa) hO

end BookTheorems.Ch04
