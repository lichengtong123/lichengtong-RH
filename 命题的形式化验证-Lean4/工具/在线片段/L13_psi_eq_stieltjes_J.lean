import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L13_psi_eq_stieltjes_J 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- 第二 Chebyshev 函数 ψ(x) = Σ_{n ≤ x} Λ(n)。 -/
noncomputable abbrev psi (x : ℝ) : ℝ := Chebyshev.psi x
end BookTheorems.Genealogy

namespace BookTheorems.Ch02
open Real Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt
/-- 附录 B 的阶梯 Stieltjes 积分 ∫_{(0,x]} f dA，其中 A(x) = ∑_{n ≤ x} a(n)。 -/
noncomputable def stieltjesStep (f : ℝ → ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n * a n
end BookTheorems.Ch02

namespace BookTheorems.Ch02
open Real Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt
/-- 定理（ψ 与 J）之一：ψ(x) = ∫_{2⁻}^{x} log t dJ(t)。

书中对 x ≥ 2 陈述；这里对一切 x 成立。 -/
theorem thm_2_psi_eq_stieltjes_J (x : ℝ) :
    Chebyshev.psi x = stieltjesStep (fun t => log t) (fun n => Λ n / log n) x := by
  unfold stieltjesStep Chebyshev.psi
  refine Finset.sum_congr rfl fun n _ => ?_
  -- log n · Λ(n)/log n = Λ(n)：n ≥ 2 时 log n ≠ 0；n = 0, 1 时两边都是 0。
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [ArithmeticFunction.vonMangoldt_apply_one]
  · have : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hn)).ne'
    field_simp
end BookTheorems.Ch02

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L13　由 J 表出 ψ：ψ(x) = ∫_{2⁻}^{x} log t dJ(t)（附录 B 的阶梯 Stieltjes 积分）。 -/
theorem L13_psi_eq_stieltjes_J (x : ℝ) :
    psi x = BookTheorems.Ch02.stieltjesStep (fun t => Real.log t) (fun n => Λ n / Real.log n) x :=
  BookTheorems.Ch02.thm_2_psi_eq_stieltjes_J x
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.L13_psi_eq_stieltjes_J
