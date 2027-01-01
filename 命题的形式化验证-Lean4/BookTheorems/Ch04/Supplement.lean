import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Fourier.Convolution

/-!
# 第 4 章　Fourier 变换、θ 函数与 Mellin 变换：补充证明（A′ 类）

定理“Fourier 变换的基本性质”（线性、平移、调制、伸缩、卷积）；推论“Poisson 求和的对称形式”；
定理“Mellin 变换的性质”：(1) 尺度伸缩、(2) 幂函数乘、(3) 微分、(4) n 阶对数乘。

mathlib 的 Fourier 变换 𝓕 f(ξ) = ∫ e^{−2πixξ} f(x) dx 与书中的对称惯例一致。
-/

open Complex
open scoped Real FourierTransform SchwartzMap

namespace BookTheorems.Ch04

/-- 定理（Mellin 变换的性质）(1) 尺度伸缩：M[f(λx)](s) = λ^{−s} Mf(s)，λ > 0。

mathlib 的结论对一切 s 成立（积分不收敛时两边按约定都取 0）。 -/
theorem thm_4_mellin_scale (f : ℝ → ℂ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    mellin (fun x => f (a * x)) s = (a : ℂ) ^ (-s) * mellin f s := by
  rw [mellin_comp_mul_left f s ha, smul_eq_mul]

/-- 定理（Mellin 变换的性质）(2) 幂函数乘：M[x^c f(x)](s) = Mf(s + c)。

同上，mathlib 的结论对一切 s 成立。 -/
theorem thm_4_mellin_cpow (f : ℝ → ℂ) (s c : ℂ) :
    mellin (fun x => (x : ℂ) ^ c * f x) s = mellin f (s + c) := by
  simpa only [smul_eq_mul] using mellin_cpow_smul f s c

open Finset Filter Asymptotics in
/-- 定理 4.3.6（Dirichlet 级数与部分和的积分联系）：设 A(x) = ∑_{n ≤ x} aₙ，
F(s) = ∑_{n≥1} aₙ n^{−s}。则对 Re s > max(0, σ_a)，F(s) = s ∫_1^∞ A(x) x^{−s−1} dx，
其中 σ_a 是绝对收敛横坐标。

mathlib 的 `LSeries_eq_mul_integral` 要求：部分和 A(n) = O(n^r)（某个 0 ≤ r < Re s），
且级数在 s 处收敛。这里补证书中的条件 Re s > max(0, σ_a) 蕴含这两条：
取 max(0, σ_a) < r < Re s，则 ∑ |aₖ| k^{−r} 收敛，记其和为 C，于是
|A(n)| ≤ ∑_{k≤n} |aₖ| ≤ n^r ∑_{k≤n} |aₖ| k^{−r} ≤ C n^r。 -/
theorem thm_4_3_6 (a : ℕ → ℂ) {s : ℂ} (hs0 : 0 < s.re)
    (hsa : LSeries.abscissaOfAbsConv a < s.re) :
    LSeries a s = s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, a k) * t ^ (-(s + 1)) := by
  -- 取实数 r，使 max(0, σ_a) < r < Re s
  have hmax : max (0 : EReal) (LSeries.abscissaOfAbsConv a) < (s.re : EReal) :=
    max_lt (by exact_mod_cast hs0) hsa
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hmax
  have hr0 : 0 < r := by exact_mod_cast (le_max_left _ _).trans_lt hr1
  have hra : LSeries.abscissaOfAbsConv a < ((r : ℂ).re : EReal) := by
    simpa using (le_max_right _ _).trans_lt hr1
  have hrs : r < s.re := by exact_mod_cast hr2
  -- ∑ |aₖ| k^{−r} 收敛
  have hsum : Summable fun k => ‖LSeries.term a r k‖ :=
    summable_norm_iff.mpr (LSeriesSummable_of_abscissaOfAbsConv_lt_re hra)
  -- 部分和 A(n) = O(n^r)
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n => (n : ℝ) ^ r := by
    refine IsBigO.of_bound (∑' k, ‖LSeries.term a r k‖) (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖∑ k ∈ Icc 1 n, a k‖ ≤ ∑ k ∈ Icc 1 n, ‖a k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Icc 1 n, ‖LSeries.term a r k‖ * (n : ℝ) ^ r := by
          refine sum_le_sum fun k hk => ?_
          have hk1 := (mem_Icc.mp hk).1
          have hkn := (mem_Icc.mp hk).2
          have hk0 : k ≠ 0 := by omega
          have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
          have hle : (k : ℝ) ^ r ≤ (n : ℝ) ^ r :=
            Real.rpow_le_rpow hkpos.le (by exact_mod_cast hkn) hr0.le
          rw [LSeries.norm_term_eq]
          simp only [hk0, ↓reduceIte, ofReal_re]
          rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hkpos r)]
          exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = (∑ k ∈ Icc 1 n, ‖LSeries.term a r k‖) * (n : ℝ) ^ r := (sum_mul _ _ _).symm
      _ ≤ (∑' k, ‖LSeries.term a r k‖) * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (hsum.sum_le_tsum _ fun k _ => norm_nonneg _) (by positivity)
  exact LSeries_eq_mul_integral a hr0.le hrs
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re hsa) hO

/-! ### Mellin 变换的性质 (3)：微分 -/

section MellinDeriv

open Set MeasureTheory Filter
open scoped Topology

/-- x ↦ x^r 在 x > 0 处的导数（含 r = 0 的情形）。 -/
lemma hasDerivAt_ofReal_cpow_const_of_pos {x : ℝ} (hx : 0 < x) (r : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x := by
  by_cases hr : r = 0
  · subst hr
    simp only [cpow_zero, zero_mul]
    exact hasDerivAt_const _ _
  · exact hasDerivAt_ofReal_cpow_const hx.ne' hr

/-- 定理（Mellin 变换的性质）(3) 微分：设 f 在 (0, ∞) 上可导，∫_0^∞ f'(x) x^{s−1} dx 与
∫_0^∞ f(x) x^{s−2} dx 绝对收敛，且 f(x) x^{s−1} 在 0⁺ 与 ∞ 处趋于 0，则
M[f'](s) = −(s − 1) Mf(s − 1)。

书中假设 f 局部绝对连续；这里假设 f 在 (0, ∞) 上处处可导（mathlib 的分部积分以此为前提）。
证明：令 H(x) = f(x) x^{s−1}，则 H′ = f′ x^{s−1} + (s − 1) f x^{s−2} 在 (0, ∞) 上可积；
在 (0, 1] 与 (1, ∞) 上分别用带端点极限的微积分基本定理，得 ∫_0^∞ H′ = 0 − 0。 -/
theorem thm_4_mellin_deriv {f f' : ℝ → ℂ} {s : ℂ}
    (hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (h1 : IntegrableOn (fun x : ℝ => f' x * (x : ℂ) ^ (s - 1)) (Ioi 0))
    (h2 : IntegrableOn (fun x : ℝ => f x * (x : ℂ) ^ (s - 2)) (Ioi 0))
    (h0 : Tendsto (fun x : ℝ => f x * (x : ℂ) ^ (s - 1)) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun x : ℝ => f x * (x : ℂ) ^ (s - 1)) atTop (𝓝 0)) :
    mellin f' s = -(s - 1) * mellin f (s - 1) := by
  set H : ℝ → ℂ := fun x => f x * (x : ℂ) ^ (s - 1) with hH
  set H' : ℝ → ℂ := fun x => f' x * (x : ℂ) ^ (s - 1) + (s - 1) * (f x * (x : ℂ) ^ (s - 2))
    with hH'
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x := by
    intro x hx
    have h := (hf x hx).mul (hasDerivAt_ofReal_cpow_const_of_pos hx (s - 1))
    convert h using 1
    simp only [hH']
    rw [show s - 1 - 1 = s - 2 by ring]
    ring
  have hint : IntegrableOn H' (Ioi 0) := h1.add (h2.const_mul (s - 1))
  have hcont1 : ContinuousAt H 1 := (hder 1 (by norm_num : (1 : ℝ) ∈ Ioi 0)).continuousAt
  have hA : ∫ x in Ioc (0 : ℝ) 1, H' x = H 1 - 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (fun x hx => hder x hx.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hint.mono_set Ioc_subset_Ioi_self))
      h0 (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
  have hB : ∫ x in Ioi (1 : ℝ), H' x = 0 - H 1 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont1.continuousWithinAt
      (fun x hx => hder x (mem_Ioi.mpr (zero_lt_one.trans (mem_Ioi.mp hx)))) (hint.mono_set (Ioi_subset_Ioi zero_le_one)) htop
  have htot : ∫ x in Ioi (0 : ℝ), H' x = 0 := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi zero_le_one)), hA, hB]
    ring
  have hsplit : ∫ x in Ioi (0 : ℝ), H' x = (∫ x in Ioi (0 : ℝ), f' x * (x : ℂ) ^ (s - 1))
      + (s - 1) * ∫ x in Ioi (0 : ℝ), f x * (x : ℂ) ^ (s - 2) := by
    rw [integral_add h1 (h2.const_mul (s - 1)), integral_const_mul]
  have hm1 : mellin f' s = ∫ x in Ioi (0 : ℝ), f' x * (x : ℂ) ^ (s - 1) := by
    simp only [mellin, smul_eq_mul, mul_comm]
  have hm2 : mellin f (s - 1) = ∫ x in Ioi (0 : ℝ), f x * (x : ℂ) ^ (s - 2) := by
    simp only [mellin, smul_eq_mul, show s - 1 - 1 = s - 2 by ring, mul_comm]
  rw [hm1, hm2]
  linear_combination htot - hsplit

end MellinDeriv

/-! ### Mellin 变换的性质 (4)：对数乘

mathlib 的 `mellin_hasDerivAt_of_isBigO_rpow` 以 f 在 0 与 ∞ 处的大 O 估计为条件；
书中的条件是 Mellin 积分在带 a < Re s < b 内绝对收敛。下面按书中条件重证：
对 s 取 v > 0 使 [Re s − 2v, Re s + 2v] ⊂ (a, b)，用 |log t| ≤ t^{±v}/v 控制被积函数关于 s 的导数，
再用控制收敛的含参积分求导定理。 -/

section MellinLog

open Set MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma abs_log_le_of_one_le {t v : ℝ} (ht : 1 ≤ t) (hv : 0 < v) : |Real.log t| ≤ t ^ v / v := by
  rw [abs_of_nonneg (Real.log_nonneg ht)]
  exact Real.log_le_rpow_div (by linarith) hv

lemma abs_log_le_of_lt_one {t v : ℝ} (ht0 : 0 < t) (ht : t < 1) (hv : 0 < v) :
    |Real.log t| ≤ t ^ (-v) / v := by
  rw [abs_of_nonpos (Real.log_nonpos ht0.le ht.le), ← Real.log_inv, Real.rpow_neg ht0.le,
    ← Real.inv_rpow ht0.le]
  exact Real.log_le_rpow_div (inv_nonneg.mpr ht0.le) hv

/-- Mellin 积分在某点收敛蕴含 f 在 (0, ∞) 上局部可积。 -/
lemma locallyIntegrableOn_of_mellinConvergent {f : ℝ → E} {σ : ℂ} (h : MellinConvergent f σ) :
    LocallyIntegrableOn f (Ioi 0) := by
  have h1 : LocallyIntegrableOn
      (fun t : ℝ => ((t : ℂ) ^ (1 - σ)) • ((t : ℂ) ^ (σ - 1) • f t)) (Ioi 0) :=
    (IntegrableOn.locallyIntegrableOn h).continuousOn_smul isOpen_Ioi.isLocallyClosed
      (continuousOn_of_forall_continuousAt fun t ht =>
        continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht)))
  refine h1.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  simp only [smul_smul, ← cpow_add _ _ ht0, show 1 - σ + (σ - 1) = 0 by ring, cpow_zero, one_smul]

/-- Mellin 积分在带 a < Re s < b 内绝对收敛时，log t · f(t) 的 Mellin 积分在带内收敛，
且 (Mf)′(s) = M[log t · f(t)](s)。 -/
theorem mellin_hasDerivAt_of_strip {a b : ℝ} {f : ℝ → E}
    (hconv : ∀ σ : ℝ, a < σ → σ < b → MellinConvergent f σ) {s : ℂ}
    (ha : a < s.re) (hb : s.re < b) :
    MellinConvergent (fun t => Real.log t • f t) s ∧
      HasDerivAt (mellin f) (mellin (fun t => Real.log t • f t) s) s := by
  have hfc : LocallyIntegrableOn f (Ioi 0) :=
    locallyIntegrableOn_of_mellinConvergent (hconv s.re ha hb)
  set F : ℂ → ℝ → E := fun (z : ℂ) (t : ℝ) => (t : ℂ) ^ (z - 1) • f t
  set F' : ℂ → ℝ → E := fun (z : ℂ) (t : ℝ) => ((t : ℂ) ^ (z - 1) * (Real.log t : ℂ)) • f t
  -- 取 v > 0，使 [Re s − 2v, Re s + 2v] ⊂ (a, b)
  set v : ℝ := min (s.re - a) (b - s.re) / 3 with hv
  have hmin : 0 < min (s.re - a) (b - s.re) := lt_min (by linarith) (by linarith)
  have hv0 : 0 < v := by rw [hv]; positivity
  have hva : a < s.re - 2 * v := by
    have := min_le_left (s.re - a) (b - s.re); rw [hv]; linarith
  have hvb : s.re + 2 * v < b := by
    have := min_le_right (s.re - a) (b - s.re); rw [hv]; linarith
  set bound : ℝ → ℝ := fun t => (t ^ (s.re + 2 * v - 1) + t ^ (s.re - 2 * v - 1)) / v * ‖f t‖
  have key : ∀ t : ℝ, 0 < t → ∀ z : ℂ, z ∈ Metric.ball s v →
      t ^ (z.re - 1) * |Real.log t| ≤ (t ^ (s.re + 2 * v - 1) + t ^ (s.re - 2 * v - 1)) / v := by
    intro t ht z hz
    rw [mem_ball_iff_norm] at hz
    have hz1 : |z.re - s.re| < v := by
      have := (abs_re_le_norm (z - s)).trans_lt hz
      rwa [sub_re] at this
    have hp1 : 0 ≤ t ^ (s.re + 2 * v - 1) / v := by positivity
    have hp2 : 0 ≤ t ^ (s.re - 2 * v - 1) / v := by positivity
    rcases le_or_gt 1 t with h | h
    · have e1 : t ^ (z.re - 1) ≤ t ^ (s.re + v - 1) :=
        Real.rpow_le_rpow_of_exponent_le h (by linarith [(abs_lt.mp hz1).2])
      have e2 := abs_log_le_of_one_le h hv0
      calc t ^ (z.re - 1) * |Real.log t| ≤ t ^ (s.re + v - 1) * (t ^ v / v) :=
            mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
        _ = t ^ (s.re + 2 * v - 1) / v := by
            rw [mul_div_assoc', ← Real.rpow_add ht]
            congr 2
            ring
        _ ≤ _ := by rw [add_div]; linarith
    · have e1 : t ^ (z.re - 1) ≤ t ^ (s.re - v - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht h.le (by linarith [(abs_lt.mp hz1).1])
      have e2 := abs_log_le_of_lt_one ht h hv0
      calc t ^ (z.re - 1) * |Real.log t| ≤ t ^ (s.re - v - 1) * (t ^ (-v) / v) :=
            mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
        _ = t ^ (s.re - 2 * v - 1) / v := by
            rw [mul_div_assoc', ← Real.rpow_add ht]
            congr 2
            ring
        _ ≤ _ := by rw [add_div]; linarith
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict <| Ioi 0) := fun z => by
    refine AEStronglyMeasurable.smul ?_ hfc.aestronglyMeasurable
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_of_forall_continuousAt fun t ht => ?_
    exact continuousAt_ofReal_cpow_const _ _ (Or.inr <| ne_of_gt ht)
  have h1 : ∀ᶠ z : ℂ in 𝓝 s, AEStronglyMeasurable (F z) (volume.restrict <| Ioi 0) :=
    Eventually.of_forall hmeas
  have h2 : IntegrableOn (F s) (Ioi (0 : ℝ)) := by
    refine Integrable.mono (hconv s.re ha hb) (hmeas s)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    simp only [F, norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, ofReal_re, le_refl]
  have h3 : AEStronglyMeasurable (F' s) (volume.restrict <| Ioi 0) := by
    apply LocallyIntegrableOn.aestronglyMeasurable
    refine hfc.continuousOn_smul isOpen_Ioi.isLocallyClosed
      ((continuousOn_of_forall_continuousAt fun t ht => ?_).mul ?_)
    · exact continuousAt_ofReal_cpow_const _ _ (Or.inr <| ne_of_gt ht)
    · refine continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)
  have h4 : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      ∀ z : ℂ, z ∈ Metric.ball s v → ‖F' z t‖ ≤ bound t := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz => ?_
    have ht' : (0 : ℝ) < t := ht
    simp only [F', bound]
    rw [norm_smul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_real,
      Real.norm_eq_abs, sub_re, one_re]
    exact mul_le_mul_of_nonneg_right (key t ht' z hz) (norm_nonneg _)
  have hint : ∀ σ : ℝ, a < σ → σ < b → IntegrableOn (fun t : ℝ => t ^ (σ - 1) * ‖f t‖) (Ioi 0) := by
    intro σ hσ1 hσ2
    refine IntegrableOn.congr_fun (hconv σ hσ1 hσ2).norm (fun t ht => ?_) measurableSet_Ioi
    show ‖(t : ℂ) ^ ((σ : ℂ) - 1) • f t‖ = t ^ (σ - 1) * ‖f t‖
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, ofReal_re, one_re]
  have h5 : IntegrableOn bound (Ioi 0) := by
    have := ((hint _ (by linarith) (by linarith : s.re + 2 * v < b)).add
      (hint _ (by linarith : a < s.re - 2 * v) (by linarith))).div_const v
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    show (t ^ (s.re + 2 * v - 1) * ‖f t‖ + t ^ (s.re - 2 * v - 1) * ‖f t‖) / v
      = (t ^ (s.re + 2 * v - 1) + t ^ (s.re - 2 * v - 1)) / v * ‖f t‖
    ring
  have h6 : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      ∀ y : ℂ, y ∈ Metric.ball s v → HasDerivAt (fun z : ℂ => F z t) (F' y t) y := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ => ?_
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
    have u1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (z - 1))
        ((t : ℂ) ^ (y - 1) * (Real.log t : ℂ)) y := by
      convert ((hasDerivAt_id' y).sub_const 1).const_cpow (Or.inl ht') using 1
      rw [ofReal_log (le_of_lt ht)]
      ring
    exact u1.smul_const (f t)
  have main :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds _ hv0) h1 h2 h3 h4 h5 h6
  simpa only [F', mul_smul] using! main

/-- 定理（Mellin 变换的性质）(4) 对数乘：设 f 的 Mellin 积分在带 a < Re s < b 内绝对收敛，
则对非负整数 n 与带内的 s，M[(log x)^n f(x)](s) = (dⁿ/dsⁿ) Mf(s)。 -/
theorem thm_4_mellin_log_pow {a b : ℝ} {f : ℝ → ℂ}
    (hconv : ∀ σ : ℝ, a < σ → σ < b → MellinConvergent f σ) (n : ℕ) {s : ℂ}
    (ha : a < s.re) (hb : s.re < b) :
    iteratedDeriv n (mellin f) s = mellin (fun t => (Real.log t : ℂ) ^ n * f t) s := by
  -- 每个 (log t)^n f(t) 的 Mellin 积分都在带内收敛
  have hconvn : ∀ n : ℕ, ∀ σ : ℝ, a < σ → σ < b →
      MellinConvergent (fun t => (Real.log t : ℂ) ^ n * f t) σ := by
    intro n
    induction n with
    | zero => intro σ h1 h2; simpa using hconv σ h1 h2
    | succ n ih =>
      intro σ h1 h2
      have h := (mellin_hasDerivAt_of_strip ih (s := σ) (by simpa using h1) (by simpa using h2)).1
      have e : (fun t : ℝ => (Real.log t : ℂ) ^ (n + 1) * f t)
          = fun t => Real.log t • ((Real.log t : ℂ) ^ n * f t) := by
        funext t
        rw [Complex.real_smul, pow_succ]
        ring
      rw [e]
      exact h
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have hopen : IsOpen {z : ℂ | a < z.re ∧ z.re < b} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    have hev : iteratedDeriv n (mellin f) =ᶠ[𝓝 s]
        mellin (fun t => (Real.log t : ℂ) ^ n * f t) :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨ha, hb⟩) fun z hz => ih hz.1 hz.2
    rw [iteratedDeriv_succ, hev.deriv_eq, ((mellin_hasDerivAt_of_strip (hconvn n) ha hb).2).deriv]
    congr 1
    funext t
    rw [Complex.real_smul, pow_succ]
    ring

end MellinLog

/-! ### Fourier 变换的基本性质

书中对 Schwartz 函数陈述；这里 (2)(3)(4) 对任意 f 成立（不可积时两边按约定都为 0），
(1)(5) 只需 f, g 可积（Schwartz 函数都可积）。 -/

section FourierBasic

open MeasureTheory
open scoped Convolution

/-- Fourier 变换的基本性质 (1) 线性：(af + bg)^ = a f̂ + b ĝ。 -/
theorem thm_4_fourier_linear {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (a b : ℂ)
    (ξ : ℝ) : 𝓕 (fun t => a * f t + b * g t) ξ = a * 𝓕 f ξ + b * 𝓕 g ξ := by
  have h1 := (Real.fourierIntegral_convergent_iff ξ).2 hf
  have h2 := (Real.fourierIntegral_convergent_iff ξ).2 hg
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (h1.const_mul a) (h2.const_mul b)]
  congr 1
  funext v
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-- Fourier 变换的基本性质 (2) 平移：f(t − a)^(ξ) = e^{−2πiaξ} f̂(ξ)。 -/
theorem thm_4_fourier_shift (f : ℝ → ℂ) (a ξ : ℝ) :
    𝓕 (fun t => f (t - a)) ξ = Complex.exp (↑(-2 * π * a * ξ) * I) * 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  have h := integral_sub_right_eq_self (μ := volume)
    (fun v : ℝ => Complex.exp (↑(-2 * π * (v + a) * ξ) * I) • f v) a
  simp only [sub_add_cancel] at h
  rw [h]
  congr 1
  funext v
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Fourier 变换的基本性质 (3) 调制：(e^{2πiat} f(t))^(ξ) = f̂(ξ − a)。 -/
theorem thm_4_fourier_modulation (f : ℝ → ℂ) (a ξ : ℝ) :
    𝓕 (fun t => Complex.exp (↑(2 * π * a * t) * I) * f t) ξ = 𝓕 f (ξ - a) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext v
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Fourier 变换的基本性质 (4) 伸缩：f(at)^(ξ) = (1/|a|) f̂(ξ/a)，a ≠ 0。 -/
theorem thm_4_fourier_scale (f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (ξ : ℝ) :
    𝓕 (fun t => f (a * t)) ξ = ((1 / |a| : ℝ) : ℂ) * 𝓕 f (ξ / a) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h := Measure.integral_comp_mul_left
    (fun y : ℝ => Complex.exp (↑(-2 * π * (y / a) * ξ) * I) • f y) a
  have e : (fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * I) • f (a * v))
      = fun v : ℝ => Complex.exp (↑(-2 * π * (a * v / a) * ξ) * I) • f (a * v) :=
    funext fun v => by rw [mul_div_cancel_left₀ v ha]
  have e' : (fun y : ℝ => Complex.exp (↑(-2 * π * (y / a) * ξ) * I) • f y)
      = fun y : ℝ => Complex.exp (↑(-2 * π * y * (ξ / a)) * I) • f y :=
    funext fun y => by rw [show -2 * π * (y / a) * ξ = -2 * π * y * (ξ / a) by ring]
  rw [e, h, e', Complex.real_smul, abs_inv, one_div]

/-- Fourier 变换的基本性质 (5) 卷积：(f ∗ g)^ = f̂ ĝ，其中 (f ∗ g)(t) = ∫ f(u) g(t − u) du。 -/
theorem thm_4_fourier_conv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun t => ∫ u, f u * g (t - u)) ξ = 𝓕 f ξ * 𝓕 g ξ := by
  have e : (fun t => ∫ u, f u * g (t - u)) = f ⋆[ContinuousLinearMap.mul ℂ ℂ] g := by
    funext t
    simp [convolution_def]
  rw [e]
  exact Real.fourier_mul_convolution_eq hf hg ξ

/-- 偶函数的 Fourier 变换是偶函数。 -/
lemma fourier_even_of_even {f : ℝ → ℂ} (h : ∀ x, f (-x) = f x) (ξ : ℝ) :
    𝓕 f (-ξ) = 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_neg_eq_self (fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * I) • f v) volume]
  congr 1
  funext v
  simp only [h]
  rw [show -2 * π * v * -ξ = -2 * π * -v * ξ by ring]

end FourierBasic

/-! ### 推论：Poisson 求和的对称形式 -/

section PoissonSymm

open Asymptotics Filter

/-- ℤ 上偶函数的求和：∑_{n∈ℤ} g(n) = g(0) + 2 ∑_{n≥1} g(n)。 -/
lemma tsum_int_of_even {g : ℤ → ℂ} (hg : Summable g) (heven : ∀ n, g (-n) = g n) :
    ∑' n : ℤ, g n = g 0 + 2 * ∑' n : ℕ, g ((n : ℤ) + 1) := by
  have h1 : Summable fun n : ℕ => g n := hg.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => g (-(n + 1)) :=
    hg.comp_injective (fun a b h => by simpa using h)
  rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add]
  have e : ∀ n : ℕ, g (-((n : ℤ) + 1)) = g ((n : ℤ) + 1) := fun n => heven _
  simp only [e, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- 推论（Poisson 求和的对称形式）：若 Schwartz 函数 f 是偶函数，则
f(0) + 2 ∑_{n≥1} f(n) = f̂(0) + 2 ∑_{k≥1} f̂(k)。 -/
theorem cor_4_poisson_symm (f : 𝓢(ℝ, ℂ)) (heven : ∀ x, f (-x) = f x) :
    f 0 + 2 * ∑' n : ℕ, f ((n : ℝ) + 1) = 𝓕 f 0 + 2 * ∑' k : ℕ, 𝓕 f ((k : ℝ) + 1) := by
  have hFeven : ∀ x, 𝓕 f (-x) = 𝓕 f x := fun x => fourier_even_of_even heven x
  have hs1 : Summable fun n : ℤ => f (n : ℝ) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have hs2 : Summable fun n : ℤ => 𝓕 f (n : ℝ) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have hP : ∑' n : ℤ, f (n : ℝ) = ∑' k : ℤ, 𝓕 f (k : ℝ) := by
    simpa [AddCircle.fourier_eval_zero] using SchwartzMap.tsum_eq_tsum_fourier f 0
  rw [tsum_int_of_even hs1 (fun n => by rw [Int.cast_neg]; exact heven _),
    tsum_int_of_even hs2 (fun n => by rw [Int.cast_neg]; exact hFeven _)] at hP
  push_cast at hP
  exact hP

end PoissonSymm

end BookTheorems.Ch04
