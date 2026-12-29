import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L11_zeta_Gamma_integral 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- 第 n 项：x^{s−1} e^{−(n+1)x}；对 n 求和得到 x^{s−1}/(eˣ − 1)。 -/
noncomputable def l11Term (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (s - 1) * Complex.exp (-((((n : ℝ) + 1 : ℝ) : ℂ) * (x : ℂ)))
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
theorem l11Term_norm (s : ℂ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖l11Term s n x‖ = x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + 1) * x)) := by
  unfold l11Term
  have harg : -((((n : ℝ) + 1 : ℝ) : ℂ) * (x : ℂ)) = ((-(((n : ℝ) + 1) * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_mul]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, harg, Complex.norm_exp_ofReal,
    Complex.sub_re, Complex.one_re]
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
theorem l11Term_tsum {s : ℂ} {x : ℝ} (hx : 0 < x) :
    ∑' n, l11Term s n x = (x : ℂ) ^ (s - 1) / (Complex.exp x - 1) := by
  set q := Real.exp (-x) with hqdef
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have he1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hterm : ∀ n : ℕ, l11Term s n x = (x : ℂ) ^ (s - 1) * ((q ^ (n + 1) : ℝ) : ℂ) := fun n => by
    unfold l11Term
    congr 1
    rw [hqdef, ← Real.exp_nat_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hgeo : ∑' n : ℕ, q ^ (n + 1) = (Real.exp x - 1)⁻¹ := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have hqe : Real.exp x * q = 1 := by
      rw [hqdef, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    have key : q * (Real.exp x - 1) = 1 - q := by linear_combination hqe
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_right_comm, key, mul_inv_cancel₀ h1q]
  have hr : (((Real.exp x - 1)⁻¹ : ℝ) : ℂ) = (Complex.exp x - 1)⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]
  simp_rw [hterm]
  rw [tsum_mul_left, ← Complex.ofReal_tsum, hgeo, hr, div_eq_mul_inv]
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
theorem l11Term_integrableOn {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    IntegrableOn (l11Term s n) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun x : ℝ => x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + 1) * x)))
      (Set.Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (b := (n : ℝ) + 1)
      (by linarith) one_pos (by positivity)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  refine hg.mono' ?_ ?_
  · exact (by unfold l11Term; fun_prop : Measurable (l11Term s n)).aestronglyMeasurable
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx => (l11Term_norm s n hx).le)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
theorem l11Term_integral {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), l11Term s n x = 1 / ((n : ℂ) + 1) ^ s * Complex.Gamma s := by
  unfold l11Term
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)]
  have harg : ((n : ℂ) + 1).arg ≠ Real.pi := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  congr 1
  push_cast
  rw [one_div, Complex.inv_cpow _ _ harg, one_div]
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L11　ζ 的积分表示：ζ(s)Γ(s) = ∫_0^∞ x^{s−1}/(eˣ − 1) dx（Re s > 1）。

把 1/(eˣ − 1) 展开为 Σ_{n≥1} e^{−nx}，逐项用 Γ(s)/n^s = ∫_0^∞ x^{s−1}e^{−nx} dx，
逐项积分由各项范数积分之和收敛（Σ Γ(σ)/n^σ，σ = Re s > 1）保证。 -/
theorem L11_zeta_Gamma_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * Complex.Gamma s
      = ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) / (Complex.exp x - 1) := by
  -- 【导读】第一步：第 n 项 x^{s−1}e^{−(n+1)x} 的绝对值是 x^{σ−1}e^{−(n+1)x}（σ = Re s），
  -- 它的积分由实的 Γ 积分算出：Γ(σ)/(n+1)^σ。
  have hval : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), ‖l11Term s n x‖
      = (1 / ((n : ℝ) + 1)) ^ s.re * Real.Gamma s.re := fun n => by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => l11Term_norm s n hx)]
    exact Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)
  -- 第二步：σ > 1 时 Σ 1/(n+1)^σ 收敛，所以这些绝对值积分之和有限；这正是逐项积分的条件。
  have hsum : Summable fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), ‖l11Term s n x‖ := by
    simp_rw [hval]
    refine Summable.mul_right _ ?_
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
    refine this.congr fun n => ?_
    push_cast
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  -- 第三步：把被积函数换成级数 Σ x^{s−1}e^{−(n+1)x}，即 1/(eˣ − 1) 的几何级数展开（l11Term_tsum）。
  have h1 : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) / (Complex.exp x - 1)
      = ∫ x in Set.Ioi (0 : ℝ), ∑' n, l11Term s n x :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => (l11Term_tsum hx).symm)
  -- 第四步：交换积分与求和。每一项的积分是 Γ(s)/(n+1)^s（l11Term_integral），
  -- 提出公因子 Γ(s) 后，剩下的级数 Σ 1/(n+1)^s 就是 ζ(s)。
  rw [h1, ← integral_tsum_of_summable_integral_norm (l11Term_integrableOn hs) hsum]
  simp_rw [l11Term_integral hs]
  rw [tsum_mul_right, ← zeta_eq_tsum_one_div_nat_add_one_cpow hs]
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L11_zeta_Gamma_integral
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L11_zeta_Gamma_integral
