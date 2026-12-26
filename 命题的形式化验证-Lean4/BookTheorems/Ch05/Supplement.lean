import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Convergence

/-!
# 第 5 章　ζ(s) 的 Dirichlet 级数定义与 Euler 乘积：补充证明（A′ 类）

命题 5.2.3：mathlib 只给出 Re s ≤ 1 时级数 ∑ n^{−s} 不绝对收敛；
部分和不收敛的完整证明由本文件补写。
-/

open Complex Filter Topology
open scoped ComplexConjugate

namespace BookTheorems.Ch05

/-! ## 命题 5.2.3 的证明

书中说 Re s ≤ 1 时 ∑ n^{−s} 发散，即部分和 S_N = ∑_{n=1}^{N} n^{−s} 不收敛。
证明分三种情形：

* Re s ≤ 0：通项的模 n^{−Re s} ≥ 1，不趋于 0，部分和不可能收敛；
* s = 1：S_N 是调和级数的部分和，趋于 +∞；
* 0 < Re s ≤ 1，s ≠ 1：把 n^{−s} 与积分 ∫_n^{n+1} x^{−s} dx = F(n+1) − F(n)
  （F(x) = x^{1−s}/(1−s)）比较，两者之差不超过 |s| n^{−Re s−1}，其和收敛。
  于是 S_N 收敛当且仅当 (N+1)^{1−s} 收敛；而辅助引理说明 M^w（w = 1 − s ≠ 0，
  Re w ≥ 0）不收敛。
-/

/-- 辅助引理：w ≠ 0、Re w ≥ 0 时，数列 M^w（M = 0, 1, 2, …）不收敛。

思路：若 M^w → L，则 |L| ≥ 1；沿子列 nM 取极限得 n^w = 1（对一切 n ≥ 1）。
再取 n 充分大，由 n^w = (n+1)^w = 1 得 log(1 + 1/n)·w ∈ 2πiℤ，
而左边的模小于 2π，只能为 0，于是 w = 0，矛盾。 -/
lemma not_tendsto_natCast_cpow {w : ℂ} (hw : w ≠ 0) (hre : 0 ≤ w.re) :
    ¬ ∃ L : ℂ, Tendsto (fun M : ℕ => (M : ℂ) ^ w) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  -- 第一步：M ≥ 1 时 ‖M^w‖ = M^{Re w} ≥ 1，所以 L ≠ 0。
  have hnorm : ∀ M : ℕ, 1 ≤ M → 1 ≤ ‖(M : ℂ) ^ w‖ := by
    intro M hM
    rw [norm_natCast_cpow_of_pos (by omega)]
    exact Real.one_le_rpow (by exact_mod_cast hM) hre
  have hL0 : L ≠ 0 := by
    have h1 : 1 ≤ ‖L‖ :=
      ge_of_tendsto hL.norm (eventually_atTop.mpr ⟨1, fun M hM => hnorm M hM⟩)
    intro h
    rw [h, norm_zero] at h1
    linarith
  -- 第二步：对每个 n ≥ 1，(nM)^w = n^w · M^w → n^w · L，又 → L，故 n^w = 1。
  have hpow : ∀ n : ℕ, 0 < n → (n : ℂ) ^ w = 1 := by
    intro n hn
    have hmul : Tendsto (fun M : ℕ => n * M) atTop atTop :=
      tendsto_atTop_mono (fun M => by show M ≤ n * M; nlinarith) tendsto_id
    have h1 : Tendsto (fun M : ℕ => ((n * M : ℕ) : ℂ) ^ w) atTop (𝓝 L) := hL.comp hmul
    have h2 : Tendsto (fun M : ℕ => ((n * M : ℕ) : ℂ) ^ w) atTop (𝓝 ((n : ℂ) ^ w * L)) :=
      (hL.const_mul ((n : ℂ) ^ w)).congr fun M => by
        rw [Nat.cast_mul, natCast_mul_natCast_cpow]
    have h3 : (n : ℂ) ^ w * L = 1 * L := by rw [tendsto_nhds_unique h2 h1, one_mul]
    exact mul_right_cancel₀ hL0 h3
  -- 第三步：取 n = ⌈‖w‖⌉ + 1。
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = ⌈‖w‖⌉₊ + 1 := ⟨_, rfl⟩
  have hn_pos : 0 < n := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn' : ‖w‖ < n := by
    have := Nat.le_ceil ‖w‖
    rw [hn_def]; push_cast; linarith
  have e1 := hpow n hn_pos
  have e2 := hpow (n + 1) (by omega)
  rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))] at e1 e2
  -- r = log(n+1) − log n = log(1 + 1/n)，满足 exp(r·w) = 1。
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := ⟨_, rfl⟩
  have hexp : exp ((r : ℂ) * w) = 1 := by
    have : (r : ℂ) * w = log ((n + 1 : ℕ) : ℂ) * w - log (n : ℂ) * w := by
      rw [hr_def, ofReal_sub, natCast_log, natCast_log]; ring
    rw [this, exp_sub, e1, e2, div_one]
  obtain ⟨k, hk⟩ := exp_eq_one_iff.mp hexp
  have hr_pos : 0 < r := by
    rw [hr_def, sub_pos]
    exact Real.log_lt_log hn (by push_cast; linarith)
  have hr_le : r ≤ 1 / n := by
    have h1 : r = Real.log (((n + 1 : ℕ) : ℝ) / n) := by
      rw [hr_def, Real.log_div (by positivity) hn.ne']
    rw [h1]
    calc Real.log (((n + 1 : ℕ) : ℝ) / n) ≤ ((n + 1 : ℕ) : ℝ) / n - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / n := by rw [div_sub_one hn.ne']; push_cast; ring
  -- 比较两边的模：r‖w‖ = |k|·2π，而 r‖w‖ < 1，故 k = 0。
  have hnorm_eq : r * ‖w‖ = |(k : ℝ)| * (2 * Real.pi) := by
    have := congrArg norm hk
    simpa [norm_mul, norm_real, norm_intCast, abs_of_pos hr_pos, abs_of_pos Real.pi_pos]
      using this
  have hsmall : r * ‖w‖ < 1 := by
    calc r * ‖w‖ ≤ 1 / n * ‖w‖ := by gcongr
      _ = ‖w‖ / n := by ring
      _ < 1 := by rw [div_lt_one hn]; exact hn'
  have hk0 : k = 0 := by
    by_contra hk0
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    nlinarith [Real.pi_gt_three]
  rw [hk0, Int.cast_zero, zero_mul, mul_eq_zero] at hk
  rcases hk with h | h
  · exact hr_pos.ne' (by exact_mod_cast h)
  · exact hw h

/-- 命题 5.2.3（Re s ≤ 1 上的发散）：Re s ≤ 1 时，部分和
S_N = ∑_{n=1}^{N} n^{−s}（Lean 中写作 ∑_{n<N} 1/(n+1)^s）不收敛。 -/
theorem prop_5_2_3 {s : ℂ} (hs : s.re ≤ 1) :
    ¬ ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s)
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  -- 通项 a_n = S_{n+1} − S_n 趋于 0。
  have hterm : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hL
    simpa [Finset.sum_range_succ] using h1.sub hL
  -- 通项的模：‖1/(n+1)^s‖ = 1/(n+1)^{Re s}。
  have hnormterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ = 1 / ((n : ℝ) + 1) ^ s.re := by
    intro n
    have : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos (by positivity)]
  rcases le_or_gt s.re 0 with hσ | hσ
  · -- 情形一：Re s ≤ 0，通项的模不小于 1，不趋于 0。
    have hge : ∀ n : ℕ, 1 ≤ ‖1 / ((n : ℂ) + 1) ^ s‖ := by
      intro n
      rw [hnormterm, one_le_div (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [n.cast_nonneg (α := ℝ)]) hσ
    have h0 := hterm.norm
    rw [norm_zero] at h0
    have : (1 : ℝ) ≤ 0 := ge_of_tendsto h0 (Filter.Eventually.of_forall hge)
    linarith
  by_cases hs1 : s = 1
  · -- 情形二：s = 1，部分和的实部是调和级数的部分和，趋于 +∞。
    subst hs1
    have hre : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ (1 : ℂ)).re)
        atTop (𝓝 L.re) := (continuous_re.tendsto L).comp hL
    have heq : (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ (1 : ℂ)).re)
        = fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) := by
      funext N
      rw [re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have : (1 : ℂ) / ((n : ℂ) + 1) ^ (1 : ℂ) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
        rw [cpow_one]; push_cast; ring
      rw [this, ofReal_re]
    rw [heq] at hre
    exact not_tendsto_atTop_of_tendsto_nhds hre Real.tendsto_sum_range_one_div_nat_succ_atTop
  -- 情形三：0 < Re s ≤ 1，s ≠ 1。记 w = 1 − s（写作 −s + 1），F(x) = x^w / w。
  have hs0 : s ≠ 0 := by rintro rfl; simp at hσ
  have hneg : -s ≠ -1 := fun h => hs1 (neg_inj.mp h)
  set w : ℂ := -s + 1 with hw_def
  have hw : w ≠ 0 := fun h => hs1 (by linear_combination -h)
  have hwre : 0 ≤ w.re := by simp only [hw_def, add_re, neg_re, one_re]; linarith
  set F : ℝ → ℂ := fun y => (y : ℂ) ^ w / w with hF_def
  -- F′(x) = x^{−s}。
  have hF : ∀ x : ℝ, 0 < x → HasDerivAt F ((x : ℂ) ^ (-s)) x := fun x hx =>
    hasDerivAt_ofReal_cpow_const' hx.ne' hneg
  -- 关键估计：m ≥ 1 时 ‖(F(m+1) − F(m)) − m^{−s}‖ ≤ ‖s‖·m^{−Re s−1}。
  have key : ∀ m : ℝ, 1 ≤ m →
      ‖(F (m + 1) - F m) - (m : ℂ) ^ (-s)‖ ≤ ‖s‖ * m ^ (-s.re - 1) := by
    intro m hm
    have hm0 : 0 < m := by linarith
    set C : ℝ := ‖s‖ * m ^ (-s.re - 1) with hC
    -- (i) 在 [m, m+1] 上，‖x^{−s} − m^{−s}‖ ≤ C：对 y ↦ y^{−s} 用中值不等式。
    have hbound : ∀ x ∈ Set.Icc m (m + 1), ‖(x : ℂ) ^ (-s) - (m : ℂ) ^ (-s)‖ ≤ C := by
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun y : ℝ => (y : ℂ) ^ (-s)) (f' := fun y : ℝ => -s * (y : ℂ) ^ (-s - 1))
        (a := m) (b := m + 1) (C := C)
        (fun x hx => (hasDerivAt_ofReal_cpow_const (by linarith [hx.1]) (neg_ne_zero.mpr hs0)).hasDerivWithinAt)
        (fun x hx => by
          have hx0 : 0 < x := by linarith [hx.1]
          rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx0, hC]
          have : (-s - 1).re = -s.re - 1 := by simp
          rw [this]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hm0 hx.1 (by linarith)) (norm_nonneg s))
      intro x hx
      calc ‖(x : ℂ) ^ (-s) - (m : ℂ) ^ (-s)‖ ≤ C * (x - m) := hmvt x hx
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by rw [hC]; positivity)
        _ = C := mul_one C
    -- (ii) 对 g(y) = F(y) − y·m^{−s} 用中值不等式，g′(y) = y^{−s} − m^{−s}。
    have hmvt2 := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun y : ℝ => F y - (y : ℂ) * (m : ℂ) ^ (-s))
      (f' := fun y : ℝ => (y : ℂ) ^ (-s) - (m : ℂ) ^ (-s))
      (a := m) (b := m + 1) (C := C)
      (fun x hx => by
        have hlin : HasDerivAt (fun y : ℝ => (y : ℂ) * (m : ℂ) ^ (-s)) ((m : ℂ) ^ (-s)) x := by
          simpa using ((hasDerivAt_id x).ofReal_comp).mul_const ((m : ℂ) ^ (-s))
        exact ((hF x (by linarith [hx.1])).sub hlin).hasDerivWithinAt)
      (fun x hx => hbound x (Set.Ico_subset_Icc_self hx))
    have h := hmvt2 (m + 1) ⟨by linarith, le_rfl⟩
    calc ‖(F (m + 1) - F m) - (m : ℂ) ^ (-s)‖
        = ‖(F (m + 1) - ((m + 1 : ℝ) : ℂ) * (m : ℂ) ^ (-s)) - (F m - (m : ℂ) * (m : ℂ) ^ (-s))‖ := by
          congr 1; push_cast; ring
      _ ≤ C * (m + 1 - m) := h
      _ = ‖s‖ * m ^ (-s.re - 1) := by rw [hC]; ring
  -- b_n = (n+1)^{−s} − (F(n+2) − F(n+1))，其模不超过 ‖s‖/(n+1)^{Re s+1}，故可和。
  set b : ℕ → ℂ := fun n => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)
    - (F ((n : ℝ) + 1 + 1) - F ((n : ℝ) + 1)) with hb_def
  have hb : Summable b := by
    refine Summable.of_norm_bounded
      (((Real.summable_one_div_nat_add_rpow 1 (s.re + 1)).mpr (by linarith)).mul_left ‖s‖) ?_
    intro n
    have hk := key ((n : ℝ) + 1) (by linarith [n.cast_nonneg (α := ℝ)])
    rw [hb_def, norm_sub_rev]
    calc _ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := hk
      _ = ‖s‖ * (1 / |(n : ℝ) + 1| ^ (s.re + 1)) := by
        rw [abs_of_pos (by positivity), show -s.re - 1 = -(s.re + 1) by ring,
          Real.rpow_neg (by positivity), one_div]
  -- 望远镜求和：∑_{n<N} b_n = S_N − (F(N+1) − F(1))。
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, b n
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) - (F ((N : ℝ) + 1) - F 1) := by
    intro N
    rw [hb_def, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [cpow_neg, one_div]
      norm_cast
    · have := Finset.sum_range_sub (fun k : ℕ => F ((k : ℝ) + 1)) N
      push_cast at this
      simpa using this
  -- 于是 F(N+1) 收敛，从而 (N+1)^w = w·F(N+1) 收敛，与辅助引理矛盾。
  have hFconv : Tendsto (fun N : ℕ => F ((N : ℝ) + 1)) atTop (𝓝 (L - ∑' n, b n + F 1)) := by
    refine ((hL.sub hb.hasSum.tendsto_sum_nat).add_const (F 1)).congr fun N => ?_
    rw [htel]; ring
  have hpowconv : Tendsto (fun M : ℕ => (M : ℂ) ^ w) atTop
      (𝓝 (w * (L - ∑' n, b n + F 1))) := by
    have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ w) atTop
        (𝓝 (w * (L - ∑' n, b n + F 1))) :=
      (hFconv.const_mul w).congr fun N => by
        rw [hF_def]; push_cast; field_simp
    exact (tendsto_add_atTop_iff_nat (f := fun M : ℕ => (M : ℂ) ^ w) 1).mp h2
  exact not_tendsto_natCast_cpow hw hwre ⟨_, hpowconv⟩

/-! ## 定理 5.8.3（log ζ 与 von Mangoldt 函数的 Dirichlet 生成函数）

记 G(s) = ∑_{n≥2} Λ(n)/log n · n^{−s}（n = 1 一项为 0，所以从 n = 1 起求和也一样）。
注 5.8.2 指定的 log ζ 是 Re s > 1 上满足以下三条的唯一全纯分支：
exp(log ζ) = ζ；σ > 1 时 log ζ(σ) 为实数；σ → +∞ 时 log ζ(σ) → 0。
下面逐条验证 G 满足这些条件，并证明 G 全纯，从而 G 就是书中的 log ζ。
分支的唯一性（两个全纯对数只差常数 2πik）属于注 5.8.2 的内容，这里不再形式化。 -/

open scoped ArithmeticFunction.vonMangoldt in
/-- G 的系数 Λ(n)/log n。 -/
noncomputable def lambdaDivLog (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n / Real.log n

open scoped ArithmeticFunction.vonMangoldt in
lemma norm_lambdaDivLog_le_one (n : ℕ) : ‖lambdaDivLog n‖ ≤ 1 := by
  have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [lambdaDivLog, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg h0]
  exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log h0

lemma abscissa_lambdaDivLog_le : LSeries.abscissaOfAbsConv lambdaDivLog ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => norm_lambdaDivLog_le_one n⟩

/-- 定理 5.8.3 之一：Re s > 1 时 exp G(s) = ζ(s)，即 G 是 ζ 的一个对数。 -/
theorem thm_5_8_3_exp {s : ℂ} (hs : 1 < s.re) : exp (LSeries lambdaDivLog s) = riemannZeta s :=
  riemannZeta_eq_exp_LSeries hs

/-- 定理 5.8.3 之二：G 在 Re s > 1 上全纯。 -/
theorem thm_5_8_3_analytic : AnalyticOnNhd ℂ (LSeries lambdaDivLog) {s : ℂ | 1 < s.re} :=
  (LSeries_analyticOnNhd lambdaDivLog).mono fun s hs => by
    simp only [Set.mem_ofPred_eq] at hs ⊢
    exact abscissa_lambdaDivLog_le.trans_lt (by exact_mod_cast hs)

/-- 定理 5.8.3 之三：σ 为实数时 G(σ) 为实数。 -/
theorem thm_5_8_3_real (σ : ℝ) : (LSeries lambdaDivLog σ).im = 0 := by
  have : LSeries lambdaDivLog σ = ((∑' n : ℕ,
      if n = 0 then 0 else ArithmeticFunction.vonMangoldt n / Real.log n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [ofReal_tsum]
    unfold LSeries
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn]
      simp only [hn, ↓reduceIte]
      rw [lambdaDivLog, ofReal_div, ofReal_div, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
  rw [this, ofReal_im]

/-- 定理 5.8.3 之四：σ → +∞ 时 G(σ) → 0（极限是第一项系数 Λ(1)/log 1 = 0）。 -/
theorem thm_5_8_3_tendsto :
    Tendsto (fun σ : ℝ => LSeries lambdaDivLog σ) atTop (𝓝 0) := by
  have h := LSeries.tendsto_atTop (abscissa_lambdaDivLog_le.trans_lt (by exact_mod_cast EReal.coe_lt_top 1))
  simpa [lambdaDivLog] using h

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
