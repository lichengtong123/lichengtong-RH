import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# 附录 D　Weierstrass 无穷乘积：直接引用 Mathlib（A 类）

证明直接引用 mathlib。
-/

open Filter Topology
open scoped Nat

namespace BookTheorems.AppD

/-- 定理 D.2.1（Gauss 极限形式）：Γ(s) = lim_{N→∞} N! N^s / (s(s+1)⋯(s+N))。

书中对 Re s > 0 陈述；mathlib 的结论对一切复数 s 成立
（在 0, −1, −2, … 处两边都按约定取 0），这里直接给出更强的形式。 -/
theorem thm_D_2_1 (s : ℂ) :
    Tendsto (fun N : ℕ => (N : ℂ) ^ s * N ! / ∏ j ∈ Finset.range (N + 1), (s + j))
      atTop (𝓝 (Complex.Gamma s)) :=
  Complex.GammaSeq_tendsto_Gamma s

end BookTheorems.AppD
