import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# 附录 H　Stepanov 方法与 theta 提升简介：补充证明（A′ 类）

引理 H.2.3（重数）：在 𝔽_p 上，前 ℓ − 1 阶导数在 x₀ 处都为 0（ℓ ≤ p）蕴含 (x − x₀)^ℓ 整除 R。
mathlib 有一般整环上的版本，条件是 (ℓ − 1)! 不是零因子；这里补证 ℓ ≤ p 时 (ℓ − 1)! 在 𝔽_p 中非零。
-/

open Polynomial

namespace BookTheorems.AppH

/-- 引理 H.2.3（重数）：设 R ∈ 𝔽_p[x] 非零，1 ≤ ℓ ≤ p。若 R(x₀) = R′(x₀) = ⋯ = R^{(ℓ−1)}(x₀) = 0，
则 (x − x₀)^ℓ ∣ R。 -/
theorem lem_H_2_3 {p : ℕ} [hp : Fact p.Prime] {R : (ZMod p)[X]} (hR : R ≠ 0) {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓp : ℓ ≤ p) {x₀ : ZMod p}
    (hroot : ∀ k < ℓ, (derivative^[k] R).eval x₀ = 0) : (X - C x₀) ^ ℓ ∣ R := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [← le_rootMultiplicity_iff hR]
  have hnzd : ((n.factorial : ℕ) : ZMod p) ∈ nonZeroDivisors (ZMod p) := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := (Nat.Prime.dvd_factorial hp.out).mp h
    omega
  exact lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hR
    (fun m hm => hroot m (by omega)) hnzd

/-- 条件 ℓ ≤ p 不可省：R = x^p 在 0 处直到 p 阶导数都为 0，但 x^{p+1} ∤ x^p
（特征 p 中 (x^p)′ = p x^{p−1} = 0）。 -/
theorem lem_H_2_3_sharp (p : ℕ) [hp : Fact p.Prime] :
    (∀ k < p + 1, (derivative^[k] (X ^ p : (ZMod p)[X])).eval 0 = 0) ∧
      ¬ (X - C (0 : ZMod p)) ^ (p + 1) ∣ (X ^ p : (ZMod p)[X]) := by
  constructor
  · intro k _
    rcases k with _ | j
    · simp [hp.out.ne_zero]
    · rw [Function.iterate_succ_apply, derivative_X_pow, ZMod.natCast_self, C_0, zero_mul,
        Function.iterate_fixed derivative_zero, eval_zero]
  · rw [C_0, sub_zero]
    intro h
    have := natDegree_le_of_dvd h (pow_ne_zero _ X_ne_zero)
    simp at this

end BookTheorems.AppH
