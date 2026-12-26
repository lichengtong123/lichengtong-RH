import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

/-!
# 附录 D　Weierstrass 无穷乘积：补充证明（A′ 类）

推论 D.4.2（Euler 形式）由 mathlib 的 Gauss 极限 `Complex.GammaSeq_tendsto_Gamma`
（即定理 D.2.1）经代数变形得到。书中的乘积 ∏_{n=1}^{N} 这里写成 ∏_{n<N}（n + 1 代替 n）。
-/

open Filter Topology Complex
open scoped Nat

namespace BookTheorems.AppD

/-- ∏_{j=0}^{N} (s + j) = s · N! · ∏_{n=1}^{N} (1 + s/n)。 -/
lemma prod_range_succ_add (s : ℂ) (N : ℕ) :
    ∏ j ∈ Finset.range (N + 1), (s + j) = s * (N ! : ℂ) * ∏ n ∈ Finset.range N, (1 + s / (n + 1)) := by
  have h1 : ∀ i ∈ Finset.range N, s + ((i + 1 : ℕ) : ℂ) = ((i : ℂ) + 1) * (1 + s / ((i : ℂ) + 1)) := by
    intro i _
    have hi : (i : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero i
    push_cast
    rw [mul_add, mul_one, mul_div_assoc', mul_comm ((i : ℂ) + 1) s, mul_div_assoc, div_self hi,
      mul_one]
    ring
  have h2 : ∏ i ∈ Finset.range N, ((i : ℂ) + 1) = (N ! : ℂ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) (Finset.prod_range_add_one_eq_factorial N)
  rw [Finset.prod_range_succ', Finset.prod_congr rfl h1, Finset.prod_mul_distrib, h2]
  push_cast
  ring

/-- 推论 D.4.2（Euler 形式）之一：对 s ∉ {0, −1, −2, …}，
1/Γ(s) = s · lim_{N→∞} N^{−s} ∏_{n=1}^{N} (1 + s/n)。 -/
theorem cor_D_4_2 {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    Tendsto (fun N : ℕ => s * (N : ℂ) ^ (-s) * ∏ n ∈ Finset.range N, (1 + s / (n + 1)))
      atTop (𝓝 (Gamma s)⁻¹) := by
  have hG := (GammaSeq_tendsto_Gamma s).inv₀ (Gamma_ne_zero hs)
  refine hG.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hNs : (N : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hN))
  have hfac : (N ! : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  rw [GammaSeq, inv_div, prod_range_succ_add, cpow_neg]
  field_simp

/-- ∏_{n=1}^{N} (1 + 1/n)^s = (N + 1)^s（底数为正实数，复数幂可逐项相乘）。 -/
lemma prod_cpow_telescope (s : ℂ) (N : ℕ) :
    ∏ n ∈ Finset.range N, (1 + 1 / ((n : ℂ) + 1)) ^ s = ((N : ℂ) + 1) ^ s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have e1 : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by simp
    have e2 : (1 + 1 / ((N : ℂ) + 1)) = ((1 + 1 / ((N : ℝ) + 1) : ℝ) : ℂ) := by simp
    rw [e2, e1, ← mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    congr 1
    push_cast
    rw [mul_add, mul_one, mul_one_div_cancel hN1]

/-- 推论 D.4.2（Euler 形式）之二：对 s ∉ {0, −1, −2, …}，
Γ(s + 1) = ∏_{n=1}^{∞} (1 + 1/n)^s / (1 + s/n)（部分乘积的极限）。 -/
theorem cor_D_4_2_euler {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, ((1 + 1 / ((n : ℂ) + 1)) ^ s / (1 + s / (n + 1))))
      atTop (𝓝 (Gamma (s + 1))) := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hE := (cor_D_4_2 hs).comp (tendsto_add_atTop_nat 1)
  have hlin : Tendsto (fun N : ℕ => 1 + s * (1 / ((N : ℂ) + 1))) atTop (𝓝 (1 + s * 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul s)
  have hlim := ((tendsto_const_nhds (x := s)).mul hlin).div hE (inv_ne_zero (Gamma_ne_zero hs))
  rw [show s * (1 + s * 0) / (Gamma s)⁻¹ = Gamma (s + 1) by
    rw [Gamma_add_one s hs0]; simp] at hlim
  refine hlim.congr' (Eventually.of_forall fun N => ?_)
  simp only [Pi.div_apply, Function.comp_apply]
  -- 各因子 1 + s/(n+1) 都不为 0
  have hfac : ∀ n : ℕ, (1 : ℂ) + s / ((n : ℂ) + 1) ≠ 0 := by
    intro n h
    apply hs (n + 1)
    have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h' : s / ((n : ℂ) + 1) = -1 := by linear_combination h
    have : s = -1 * ((n : ℂ) + 1) := by rw [← h']; field_simp
    push_cast
    linear_combination this
  have hP : ∏ n ∈ Finset.range N, (1 + s / ((n : ℂ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun n _ => hfac n
  have hN1 : ((N : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero N
  have hNs : ((N : ℂ) + 1) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hN1)
  have hfN := hfac N
  rw [Finset.prod_div_distrib, prod_cpow_telescope, Finset.prod_range_succ, cpow_neg, mul_one_div]
  push_cast
  -- 把乘积、幂和最后一个因子当作整体，只做分式的代数整理
  generalize ∏ n ∈ Finset.range N, (1 + s / ((n : ℂ) + 1)) = P at hP ⊢
  generalize ((N : ℂ) + 1) ^ s = r at hNs ⊢
  generalize (1 : ℂ) + s / ((N : ℂ) + 1) = q at hfN ⊢
  rw [show s * r⁻¹ * (P * q) = (s * q) * (r⁻¹ * P) by ring, div_mul_eq_div_div,
    div_self (mul_ne_zero hs0 hfN), one_div, mul_inv, inv_inv, div_eq_mul_inv]

/-! ## 命题（附录 D，无标签）：Log(1 + s/n) − s/n 的估计 -/

/-- 命题（附录 D）：设 A > 0。对 |s| ≤ A 与整数 n ≥ 2A，|Log(1 + s/n) − s/n| ≤ A²/n²。

由 mathlib 的 |Log(1 + z) − z| ≤ |z|²/(2(1 − |z|))（|z| < 1）与 |z| = |s|/n ≤ 1/2 得到。 -/
theorem prop_D_log_estimate {A : ℝ} {s : ℂ} (hs : ‖s‖ ≤ A) {n : ℕ} (hn : 2 * A ≤ n) (hn0 : 0 < n) :
    ‖log (1 + s / n) - s / n‖ ≤ A ^ 2 / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hz : ‖s / (n : ℂ)‖ = ‖s‖ / n := by rw [norm_div, Complex.norm_natCast]
  have hz2 : ‖s / (n : ℂ)‖ ≤ A / n := by
    rw [hz]
    gcongr
  have hzhalf : ‖s / (n : ℂ)‖ ≤ 1 / 2 := by
    refine hz2.trans ?_
    rw [div_le_iff₀ hn']
    linarith
  have h1 := Complex.norm_log_one_add_sub_self_le (z := s / n) (by linarith)
  have hpos : 0 < 1 - ‖s / (n : ℂ)‖ := by linarith
  have h2 : (1 - ‖s / (n : ℂ)‖)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hpos]
    linarith
  have h3 : ‖s / (n : ℂ)‖ ^ 2 ≤ (A / n) ^ 2 := by gcongr
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖s / (n : ℂ)‖)
  calc ‖log (1 + s / n) - s / n‖ ≤ ‖s / (n : ℂ)‖ ^ 2 * (1 - ‖s / (n : ℂ)‖)⁻¹ / 2 := h1
    _ ≤ ‖s / (n : ℂ)‖ ^ 2 := by linarith
    _ ≤ (A / n) ^ 2 := h3
    _ = A ^ 2 / (n : ℝ) ^ 2 := by rw [div_pow]

open Metric in
/-- 命题（附录 D）之二：故级数 ∑_{n ≥ 2A} [Log(1 + s/n) − s/n] 在 |s| ≤ A 上一致收敛
（Weierstrass M 判别法，控制级数 ∑ A²/n²）。这里取 N₀ = ⌈2A⌉，对 n = k + N₀（k ≥ 0）求和。 -/
theorem prop_D_uniform {A : ℝ} (hA : 0 < A) :
    TendstoUniformlyOn
      (fun t : Finset ℕ => fun s : ℂ =>
        ∑ k ∈ t, (log (1 + s / ((k + ⌈2 * A⌉₊ : ℕ) : ℂ)) - s / ((k + ⌈2 * A⌉₊ : ℕ) : ℂ)))
      (fun s : ℂ => ∑' k : ℕ,
        (log (1 + s / ((k + ⌈2 * A⌉₊ : ℕ) : ℂ)) - s / ((k + ⌈2 * A⌉₊ : ℕ) : ℂ)))
      atTop (closedBall 0 A) := by
  set N0 := ⌈2 * A⌉₊ with hN0
  have hN0pos : 0 < N0 := Nat.ceil_pos.mpr (by linarith)
  have hsum : Summable (fun k : ℕ => A ^ 2 / (((k + N0 : ℕ) : ℝ)) ^ 2) := by
    have h := ((summable_nat_add_iff N0).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left (A ^ 2)
    refine h.congr fun k => ?_
    rw [div_eq_mul_inv]
  refine tendstoUniformlyOn_tsum hsum fun k s hs => ?_
  refine prop_D_log_estimate (mem_closedBall_zero_iff.mp hs) ?_ (by omega)
  calc 2 * A ≤ N0 := Nat.le_ceil _
    _ ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k

/-! ## 定理 D.4.1（1/Γ 的 Weierstrass 乘积） -/

/-- 定理 D.4.1（Weierstrass 乘积）：对任意 s ∈ ℂ，
1/Γ(s) = s e^{γs} ∏_{n=1}^{∞} (1 + s/n) e^{−s/n}（部分乘积的极限）。

非极点处由推论 D.4.2 与 H_N − log N → γ 得到；在极点 s = −m 处，部分乘积从某项起含因子 0，
而 mathlib 约定 Γ(−m) = 0，故 1/Γ(−m) = 0，等式同样成立。 -/
theorem thm_D_4_1 (s : ℂ) :
    Tendsto (fun N : ℕ => s * exp (Real.eulerMascheroniConstant * s) *
        ∏ n ∈ Finset.range N, ((1 + s / ((n : ℂ) + 1)) * exp (-(s / ((n : ℂ) + 1)))))
      atTop (𝓝 (Gamma s)⁻¹) := by
  by_cases hs : ∀ m : ℕ, s ≠ -m
  · -- 非极点：W_N = [s N^{−s} ∏(1 + s/n)] · [N^s e^{γs} e^{−s H_N}]，后一因子 → 1
    have hh : Tendsto (fun N : ℕ => exp (s * ((Real.eulerMascheroniConstant : ℂ)
        - (((harmonic N : ℝ) - Real.log N : ℝ) : ℂ)))) atTop (𝓝 1) := by
      have h1 := (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log
      have h2 := ((tendsto_const_nhds (x := (Real.eulerMascheroniConstant : ℂ))).sub h1).const_mul s
      have h3 := (Complex.continuous_exp.tendsto _).comp h2
      simpa [Function.comp_def] using h3
    have hX : Tendsto (fun N : ℕ => (N : ℂ) ^ s * exp (Real.eulerMascheroniConstant * s)
        * exp (-(s * ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)))) atTop (𝓝 1) := by
      refine hh.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with N hN
      have hH : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) = ((harmonic N : ℝ) : ℂ) := by
        simp [harmonic, one_div]
      have hlog : Complex.log (N : ℂ) = ((Real.log N : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast]
        exact (Complex.ofReal_log (Nat.cast_nonneg N)).symm
      rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hN), hH, hlog, ← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    have hlim := (cor_D_4_2 hs).mul hX
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hNs : (N : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hN))
    have hsum : ∑ n ∈ Finset.range N, -(s / ((n : ℂ) + 1))
        = -(s * ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      simp only [mul_one_div]
    rw [Finset.prod_mul_distrib, ← exp_sum, hsum, cpow_neg]
    generalize ∏ n ∈ Finset.range N, (1 + s / ((n : ℂ) + 1)) = P
    generalize (N : ℂ) ^ s = r at hNs ⊢
    rw [show s * r⁻¹ * P * (r * exp (Real.eulerMascheroniConstant * s)
          * exp (-(s * ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))))
        = s * exp (Real.eulerMascheroniConstant * s)
          * (P * exp (-(s * ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)))) * (r⁻¹ * r) by ring,
      inv_mul_cancel₀ hNs, mul_one]
  · -- 极点 s = −m：两边都为 0
    push Not at hs
    obtain ⟨m, rfl⟩ := hs
    rw [Gamma_neg_nat_eq_zero, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with N hN
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp
    · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
      have hm1 : ((m - 1 : ℕ) : ℂ) + 1 = m := by
        rw [Nat.cast_pred h0]
        ring
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (show m - 1 < N by omega))
        (by rw [hm1, neg_div, div_self hm0]; ring), mul_zero]

/-- 定理 D.4.1（续）：右端定义的 1/Γ 是整函数，零点恰为 s = 0, −1, −2, …。

书中还说明这些零点都是单零点、乘积在紧集上一致收敛；这两点这里没有形式化。 -/
theorem thm_D_4_1_entire :
    Differentiable ℂ (fun s : ℂ => (Gamma s)⁻¹) ∧
      ∀ s : ℂ, (Gamma s)⁻¹ = 0 ↔ ∃ m : ℕ, s = -m :=
  ⟨differentiable_one_div_Gamma, fun s => by rw [inv_eq_zero, Gamma_eq_zero_iff]⟩

end BookTheorems.AppD
