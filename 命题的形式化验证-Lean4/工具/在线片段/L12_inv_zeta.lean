import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L12_inv_zeta 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- Möbius 函数 μ(n)。 -/
abbrev mu : ArithmeticFunction ℤ := ArithmeticFunction.moebius
end BookTheorems.Genealogy

namespace BookTheorems.Ch05
open Complex Filter Topology
open scoped ComplexConjugate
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
end BookTheorems.Ch05

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L12　1/ζ 的 Dirichlet 级数：Σ μ(n) n^{−s} = 1/ζ(s)（Re s > 1）。（定理 5.8.1） -/
theorem L12_inv_zeta {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (mu n : ℂ) / (n : ℂ) ^ s = (riemannZeta s)⁻¹ :=
  BookTheorems.Ch05.thm_5_8_1 hs
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.L12_inv_zeta
