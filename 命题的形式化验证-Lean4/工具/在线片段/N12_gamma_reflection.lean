import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N12_gamma_reflection 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch07
open MeasureTheory Set Filter Asymptotics
open scoped Nat Real
/-- 定理 7.5.1（余元公式）：Γ(s)Γ(1−s) = π / sin(πs)。

书中要求 s ∉ ℤ。mathlib 的结论对一切复数 s 成立：在整数点两边都按约定取 0
（Γ 在非正整数处取 0，而 π/0 = 0），所以这里不必加条件。 -/
theorem thm_7_5_1 (s : ℂ) :
    Complex.Gamma s * Complex.Gamma (1 - s) = (π : ℂ) / Complex.sin (π * s) :=
  Complex.Gamma_mul_Gamma_one_sub s
end BookTheorems.Ch07

namespace BookTheorems.Genealogy
open Complex
/-- Γ 框（下半）：余元公式 Γ(s)Γ(1 − s) = π / sin(πs)。（§7.5，定理 7.5.1） -/
theorem N12_gamma_reflection (s : ℂ) :
    Complex.Gamma s * Complex.Gamma (1 - s) = (Real.pi : ℂ) / Complex.sin (Real.pi * s) :=
  BookTheorems.Ch07.thm_7_5_1 s
end BookTheorems.Genealogy

end

-- 列出这条声明依赖的公理：至多 propext、Classical.choice、Quot.sound 三条标准公理，说明没有 sorry、未引入新公理
#print axioms BookTheorems.Genealogy.N12_gamma_reflection
