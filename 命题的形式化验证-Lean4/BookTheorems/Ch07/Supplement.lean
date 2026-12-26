import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Meromorphic.Complex

/-!
# 第 7 章　Γ 函数：补充证明（A′ 类）

mathlib 的 `Complex.Gamma` 定义在整个复平面上（极点 0, −1, −2, … 处取约定值 0）。
-/

open Filter Topology
open scoped Nat

namespace BookTheorems.Ch07

/-- 定理 7.4.1（Γ 的全平面亚纯定义）之一：Γ 是整个复平面上的亚纯函数，
在 s ≠ 0, −1, −2, … 处解析，在 s = −n 处不连续（是极点）。 -/
theorem thm_7_4_1 :
    MeromorphicOn Complex.Gamma Set.univ ∧
      (∀ s : ℂ, (∀ m : ℕ, s ≠ -m) → DifferentiableAt ℂ Complex.Gamma s) ∧
      ∀ n : ℕ, ¬ ContinuousAt Complex.Gamma (-n) :=
  ⟨MeromorphicOn.Gamma, Complex.differentiableAt_Gamma, Complex.not_continuousAt_Gamma_neg_nat⟩

/-- 定理 7.4.1 之二：s = −n 是单极点，留数为 (−1)ⁿ/n!，即
s → −n 时 (s + n) Γ(s) → (−1)ⁿ/n!。

极限存在且非零，说明 −n 是单极点、留数等于这个极限。mathlib 只给出 n = 0 的情形，
一般情形由 Γ(s + 1) = s Γ(s) 对 n 归纳得到：(s + n + 1) Γ(s) = (t + n) Γ(t) / s，t = s + 1。 -/
theorem thm_7_4_1_residue (n : ℕ) :
    Tendsto (fun s : ℂ => (s + n) * Complex.Gamma s) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1) ^ n / (n ! : ℂ))) := by
  induction n with
  | zero => simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
    have hn0 : -((n + 1 : ℕ) : ℂ) ≠ 0 := by
      push_cast
      exact neg_ne_zero.mpr (Nat.cast_add_one_ne_zero n)
    -- s ↦ s + 1 把 −(n+1) 的去心邻域映到 −n 的去心邻域
    have hshift : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] (-((n + 1 : ℕ) : ℂ))) (𝓝[≠] (-(n : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] (-((n + 1 : ℕ) : ℂ)))
            (𝓝 (-((n + 1 : ℕ) : ℂ) + 1)) :=
          ((continuous_add_const (1 : ℂ)).tendsto (-((n + 1 : ℕ) : ℂ))).mono_left
            nhdsWithin_le_nhds
        rwa [show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring] at h
      · filter_upwards [self_mem_nhdsWithin] with s hs h
        have h' : s + 1 = -(n : ℂ) := h
        exact hs (show s = -((n + 1 : ℕ) : ℂ) by push_cast; linear_combination h')
    have hinv : Tendsto (fun s : ℂ => s⁻¹) (𝓝[≠] (-((n + 1 : ℕ) : ℂ)))
        (𝓝 (-((n + 1 : ℕ) : ℂ))⁻¹) :=
      (continuousAt_inv₀ hn0).tendsto.mono_left nhdsWithin_le_nhds
    have h := (ih.comp hshift).mul hinv
    have hval : (-1 : ℂ) ^ n / (n ! : ℂ) * (-((n + 1 : ℕ) : ℂ))⁻¹
        = (-1) ^ (n + 1) / ((n + 1)! : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [hval] at h
    refine h.congr' ?_
    have hne : ∀ᶠ s in 𝓝[≠] (-((n + 1 : ℕ) : ℂ)), s ≠ 0 :=
      (eventually_ne_nhds hn0).filter_mono nhdsWithin_le_nhds
    filter_upwards [hne] with s hs
    simp only [Function.comp_apply]
    rw [Complex.Gamma_add_one s hs, mul_comm s (Complex.Gamma s), mul_assoc, mul_assoc,
      mul_inv_cancel₀ hs, mul_one]
    push_cast
    ring

/-- 推论 7.4.2（移位公式）：对正整数 n，Γ(s + n) = s(s + 1)⋯(s + n − 1) Γ(s)。

在 Γ 的极点之外逐点成立；两边作为亚纯函数相等。n = 0 时右边是空积，结论平凡成立。 -/
theorem cor_7_4_2 (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) :
    Complex.Gamma (s + n) = (∏ k ∈ Finset.range n, (s + k)) * Complex.Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : s + n ≠ 0 := fun h => hs n (by linear_combination h)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

end BookTheorems.Ch07
