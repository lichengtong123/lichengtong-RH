import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L17_neg_logDeriv_zeta 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- von Mangoldt 函数 Λ(n)。 -/
noncomputable abbrev Lam : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
end BookTheorems.Genealogy

namespace BookTheorems.Ch05
open Complex Filter Topology
open scoped ComplexConjugate
open scoped ArithmeticFunction.vonMangoldt in
/-- 定理 5.8.3 之五：Re s > 1 时 ∑_{n≥1} Λ(n)/n^s = −ζ′(s)/ζ(s)。

Lean 的和从 n = 0 起，n = 0 一项按约定为 0。 -/
theorem thm_5_8_3_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (Λ n : ℂ) / (n : ℂ) ^ s = - deriv riemannZeta s / riemannZeta s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  unfold LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
end BookTheorems.Ch05

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L17　−ζ′/ζ 的 Dirichlet 级数：Σ Λ(n) n^{−s} = −ζ′(s)/ζ(s)（Re s > 1）。（定理 5.8.3） -/
theorem L17_neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (Lam n : ℂ) / (n : ℂ) ^ s = -deriv riemannZeta s / riemannZeta s :=
  BookTheorems.Ch05.thm_5_8_3_vonMangoldt hs
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.L17_neg_logDeriv_zeta
