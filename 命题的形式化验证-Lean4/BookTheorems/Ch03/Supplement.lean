import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.Thickening

/-!
# 第 3 章　复分析基础：补充证明（A′ 类）

## Cauchy–Riemann 方程

mathlib 只有“实可微且导数为复线性”这种抽象形式；这里改写成书中的偏导数形式。

## 复路径积分

mathlib 的 `curveIntegral`（记号 `∫ᶜ z in γ, ω z`）积分的是 1-形式 ω(z)(v)，
路径 γ 定义在 [0, 1] 上。取 ω(z)(v) = f(z)·v，就是复分析中的 ∫_γ f(z) dz，记作 `cint f γ`。

书中的路径是“分段光滑曲线”。这里用 `IsPiecewiseSmooth γ` 表示：除有限个点外可微，
且导数在 [0, 1] 上可积。分段光滑（分段 C¹）的曲线都满足这一条件，所以下面的结论
对书中的曲线都成立。
-/

open Set MeasureTheory Filter Topology
open scoped unitInterval Interval

namespace BookTheorems.Ch03

/-! ## 定理 3.2.2（Cauchy–Riemann 方程） -/

/-- 记 u(x, y) = Re f(x + iy)，v(x, y) = Im f(x + iy)。
`ux f z` 是 ∂u/∂x 在 z = x + iy 处的值，其余三个类推。 -/
noncomputable def ux (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  deriv (fun x : ℝ => (f (x + z.im * Complex.I)).re) z.re

/-- ∂u/∂y。 -/
noncomputable def uy (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  deriv (fun y : ℝ => (f (z.re + y * Complex.I)).re) z.im

/-- ∂v/∂x。 -/
noncomputable def vx (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  deriv (fun x : ℝ => (f (x + z.im * Complex.I)).im) z.re

/-- ∂v/∂y。 -/
noncomputable def vy (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  deriv (fun y : ℝ => (f (z.re + y * Complex.I)).im) z.im

lemma hasDerivAt_horizontal {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt f L z) :
    HasDerivAt (fun x : ℝ => f (x + z.im * Complex.I)) (L 1) z.re := by
  have hp : HasDerivAt (fun x : ℝ => (x : ℂ) + z.im * Complex.I) 1 z.re := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const (z.im * Complex.I : ℂ)
  have hz : ((z.re : ℂ) + z.im * Complex.I) = z := Complex.re_add_im z
  rw [← hz] at h
  exact h.comp_hasDerivAt z.re hp

lemma hasDerivAt_vertical {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt f L z) :
    HasDerivAt (fun y : ℝ => f (z.re + y * Complex.I)) (L Complex.I) z.im := by
  have hp : HasDerivAt (fun y : ℝ => (z.re : ℂ) + y * Complex.I) Complex.I z.im := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_add
      (z.re : ℂ)
  have hz : ((z.re : ℂ) + z.im * Complex.I) = z := Complex.re_add_im z
  rw [← hz] at h
  exact h.comp_hasDerivAt z.im hp

lemma deriv_re_of_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    deriv (fun t => (g t).re) x = g'.re := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  rw [show (⇑Complex.reCLM ∘ g) = fun t => (g t).re from funext fun t => Complex.reCLM_apply _,
    Complex.reCLM_apply] at hc
  exact hc.deriv

lemma deriv_im_of_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    deriv (fun t => (g t).im) x = g'.im := by
  have hc := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  rw [show (⇑Complex.imCLM ∘ g) = fun t => (g t).im from funext fun t => Complex.imCLM_apply _,
    Complex.imCLM_apply] at hc
  exact hc.deriv

/-- 若 f 在 z 处实可微、导数为 L，则 u_x = Re L(1)，v_x = Im L(1)，u_y = Re L(i)，v_y = Im L(i)。 -/
lemma partials_eq {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt f L z) :
    ux f z = (L 1).re ∧ vx f z = (L 1).im ∧
      uy f z = (L Complex.I).re ∧ vy f z = (L Complex.I).im :=
  ⟨deriv_re_of_hasDerivAt (hasDerivAt_horizontal h), deriv_im_of_hasDerivAt (hasDerivAt_horizontal h),
    deriv_re_of_hasDerivAt (hasDerivAt_vertical h), deriv_im_of_hasDerivAt (hasDerivAt_vertical h)⟩

/-- 定理 3.2.2（Cauchy–Riemann 方程）：设 f = u + iv 在开集 D 上，u、v 对实变量 x、y
连续可微（即 f 作为实变量映射是 C¹ 的）。则 f 在 D 上解析当且仅当
u_x = v_y，u_y = −v_x。 -/
theorem thm_3_2_2 {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f D) :
    DifferentiableOn ℂ f D ↔ ∀ z ∈ D, ux f z = vy f z ∧ uy f z = -vx f z := by
  constructor
  · intro hc z hz
    have hd := ((hc z hz).differentiableAt (hD.mem_nhds hz)).hasDerivAt
    obtain ⟨h1, h2, h3, h4⟩ := partials_eq (hd.hasFDerivAt.restrictScalars ℝ)
    simp at h1 h2 h3 h4
    exact ⟨by rw [h1, h4], by rw [h3, h2]⟩
  · intro hCR z hz
    have hdz : DifferentiableAt ℝ f z :=
      (hf.differentiableOn one_ne_zero z hz).differentiableAt (hD.mem_nhds hz)
    have hL : HasFDerivAt f (fderiv ℝ f z) z := hdz.hasFDerivAt
    obtain ⟨h1, h2, h3, h4⟩ := partials_eq hL
    obtain ⟨c1, c2⟩ := hCR z hz
    -- Cauchy–Riemann 方程即 L(i) = i·L(1)
    have hLI : fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 := by
      apply Complex.ext <;> simp <;> linarith
    -- 于是 L(w) = w·L(1)，L 是复线性的
    have hC : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (fderiv ℝ f z 1)) z := by
      refine hasFDerivAt_of_restrictScalars ℝ hL (ContinuousLinearMap.ext fun w => ?_)
      simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, smul_eq_mul]
      have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I := by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
      conv_rhs => rw [hw]
      rw [map_add, map_smul, map_smul, hLI, Complex.real_smul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im w]
      ring
    exact hC.differentiableAt.differentiableWithinAt

/-- 定理 3.2.2（续）：此时 f′(z) = u_x + i v_x = v_y − i u_y。 -/
theorem thm_3_2_2_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    deriv f z = ux f z + vx f z * Complex.I ∧ deriv f z = vy f z - uy f z * Complex.I := by
  obtain ⟨h1, h2, h3, h4⟩ := partials_eq (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  simp at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  constructor <;> apply Complex.ext <;> simp

/-- 复路径积分 ∫_γ f(z) dz。 -/
noncomputable def cint (f : ℂ → ℂ) {a b : ℂ} (γ : Path a b) : ℂ :=
  ∫ᶜ z in γ, f z • ContinuousLinearMap.id ℂ ℂ

lemma curveIntegralFun_eq (f : ℂ → ℂ) {a b : ℂ} (γ : Path a b) (t : ℝ) :
    curveIntegralFun (fun z => f z • ContinuousLinearMap.id ℂ ℂ) γ t
      = f (γ.extend t) * derivWithin γ.extend I t := by
  rw [curveIntegralFun_def]
  simp

/-- ∫_γ f(z) dz = ∫₀¹ f(γ(t)) γ′(t) dt。 -/
lemma cint_eq_integral (f : ℂ → ℂ) {a b : ℂ} (γ : Path a b) :
    cint f γ = ∫ t in 0..1, f (γ.extend t) * derivWithin γ.extend I t := by
  rw [cint, curveIntegral_def]
  simp only [curveIntegralFun_eq]

/-- 分段光滑路径：除有限个点外可微，且导数在 [0, 1] 上可积。 -/
def IsPiecewiseSmooth {a b : ℂ} (γ : Path a b) : Prop :=
  (∃ S : Set ℝ, S.Finite ∧ ∀ t ∈ Ioo (0 : ℝ) 1 \ S, DifferentiableAt ℝ γ.extend t) ∧
    IntervalIntegrable (derivWithin γ.extend I) volume 0 1

/-- C¹ 路径是分段光滑路径。 -/
lemma IsPiecewiseSmooth.of_contDiffOn {a b : ℂ} {γ : Path a b}
    (hγ : ContDiffOn ℝ 1 γ.extend I) : IsPiecewiseSmooth γ := by
  refine ⟨⟨∅, finite_empty, fun t ht => ?_⟩, ?_⟩
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := ht.1
    exact (hγ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht')).differentiableAt
      (Icc_mem_nhds ht'.1 ht'.2)
  · exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (hγ.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl)

lemma pathExtend_mem {a b : ℂ} {γ : Path a b} {U : Set ℂ} (h : ∀ t, γ t ∈ U) (t : ℝ) :
    γ.extend t ∈ U := by
  obtain ⟨u, hu⟩ : γ.extend t ∈ range γ := γ.extend_range ▸ mem_range_self t
  rw [← hu]
  exact h u

/-- 沿路径的 Newton–Leibniz 公式：若在包含路径的集合 U 上 F′ = f（f 连续），
则 ∫_γ f(z) dz = F(终点) − F(起点)。 -/
theorem cint_eq_sub {U : Set ℂ} {F f : ℂ → ℂ} (hF : ∀ z ∈ U, HasDerivAt F (f z) z)
    (hf : ContinuousOn f U) {a b : ℂ} {γ : Path a b} (hγ : IsPiecewiseSmooth γ)
    (hγU : ∀ t, γ t ∈ U) : cint f γ = F b - F a := by
  obtain ⟨⟨S, hS, hd⟩, hint⟩ := hγ
  have hext := pathExtend_mem hγU
  have hfγ : ContinuousOn (fun t => f (γ.extend t)) [[0, 1]] :=
    (hf.comp_continuous γ.continuous_extend hext).continuousOn
  rw [cint_eq_integral]
  have key := integral_eq_of_hasDerivAt_off_countable_of_le (F ∘ γ.extend)
    (fun t => f (γ.extend t) * derivWithin γ.extend I t) zero_le_one hS.countable ?_ ?_
    (hint.continuousOn_mul hfγ)
  · rw [key]
    simp
  · intro t _
    exact ((hF _ (hext t)).continuousAt.comp γ.continuous_extend.continuousAt).continuousWithinAt
  · intro t ht
    have hI : I ∈ 𝓝 t := Icc_mem_nhds ht.1.1 ht.1.2
    show HasDerivAt (F ∘ γ.extend) (f (γ.extend t) * derivWithin γ.extend I t) t
    rw [derivWithin_of_mem_nhds hI]
    exact (hF _ (hext t)).comp t (hd t ht).hasDerivAt

/-! ## 命题 3.3.2（路径积分的性质） -/

/-- 命题 3.3.2 (1) 线性性：∫_C (αf + βg) = α ∫_C f + β ∫_C g（f、g 沿 C 可积）。 -/
theorem prop_3_3_2_linear {f g : ℂ → ℂ} {a b : ℂ} {γ : Path a b} (α β : ℂ)
    (hf : CurveIntegrable (fun z => f z • ContinuousLinearMap.id ℂ ℂ) γ)
    (hg : CurveIntegrable (fun z => g z • ContinuousLinearMap.id ℂ ℂ) γ) :
    cint (fun z => α * f z + β * g z) γ = α * cint f γ + β * cint g γ := by
  have hf' : IntervalIntegrable (fun t => f (γ.extend t) * derivWithin γ.extend I t) volume 0 1 := by
    have e := funext (curveIntegralFun_eq f γ)
    have h := hf
    unfold CurveIntegrable at h
    rwa [e] at h
  have hg' : IntervalIntegrable (fun t => g (γ.extend t) * derivWithin γ.extend I t) volume 0 1 := by
    have e := funext (curveIntegralFun_eq g γ)
    have h := hg
    unfold CurveIntegrable at h
    rwa [e] at h
  simp only [cint_eq_integral]
  calc ∫ t in 0..1, (α * f (γ.extend t) + β * g (γ.extend t)) * derivWithin γ.extend I t
      = ∫ t in 0..1, (α * (f (γ.extend t) * derivWithin γ.extend I t)
          + β * (g (γ.extend t) * derivWithin γ.extend I t)) := by
        congr 1
        funext t
        ring
    _ = _ := by
        rw [intervalIntegral.integral_add (hf'.const_mul α) (hg'.const_mul β),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- 命题 3.3.2 (2) 反向：∫_{−C} f = −∫_C f。 -/
theorem prop_3_3_2_symm (f : ℂ → ℂ) {a b : ℂ} (γ : Path a b) :
    cint f γ.symm = -cint f γ :=
  curveIntegral_symm (fun z => f z • ContinuousLinearMap.id ℂ ℂ) γ

/-- 曲线长度 L = ∫₀¹ |γ′(t)| dt。 -/
noncomputable def pathLength {a b : ℂ} (γ : Path a b) : ℝ :=
  ∫ t in 0..1, ‖derivWithin γ.extend I t‖

/-- 命题 3.3.2 (3) 模估计：若在 C 上 |f| ≤ M，C 长 L，则 |∫_C f(z) dz| ≤ ML。 -/
theorem prop_3_3_2_ML {f : ℂ → ℂ} {a b : ℂ} {γ : Path a b} {M : ℝ} (hγ : IsPiecewiseSmooth γ)
    (hM : ∀ t, ‖f (γ t)‖ ≤ M) : ‖cint f γ‖ ≤ M * pathLength γ := by
  have hext : ∀ t, ‖f (γ.extend t)‖ ≤ M :=
    pathExtend_mem (U := {z | ‖f z‖ ≤ M}) hM
  rw [cint_eq_integral, pathLength, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ (hγ.2.norm.const_mul M)
  refine Eventually.of_forall fun t _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hext t) (norm_nonneg _)

/-! ## 推论 3.3.5 与定理 3.3.4 -/

/-- 推论 3.3.5（原函数的存在性）：若 f 在凸开集 D 上解析，则存在 F 使在 D 上 F′ = f
（于是 F 在 D 上解析），且对 D 内任一从 z₀ 到 z₁ 的分段光滑路径，∫ f = F(z₁) − F(z₀)。

原函数的存在由 mathlib 凸集上的 Poincaré 引理（`Convex.exists_forall_hasDerivWithinAt`）给出；
积分公式由上面的 Newton–Leibniz 公式得到。 -/
theorem cor_3_3_5 {D : Set ℂ} (hD : Convex ℝ D) (hDo : IsOpen D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) :
    ∃ F : ℂ → ℂ, (∀ z ∈ D, HasDerivAt F (f z) z) ∧
      ∀ {z₀ z₁ : ℂ} (γ : Path z₀ z₁), IsPiecewiseSmooth γ → (∀ t, γ t ∈ D) →
        cint f γ = F z₁ - F z₀ := by
  obtain ⟨F, hF⟩ := hD.exists_forall_hasDerivWithinAt hf
  have hF' : ∀ z ∈ D, HasDerivAt F (f z) z := fun z hz => (hF z hz).hasDerivAt (hDo.mem_nhds hz)
  exact ⟨F, hF', fun γ hγ hγD => cint_eq_sub hF' hf.continuousOn hγ hγD⟩

/-- 定理 3.3.4（Cauchy 积分定理，凸域）：若 f 在凸开集 D 上解析，C 是 D 内任意闭合的
分段光滑路径，则 ∮_C f(z) dz = 0。 -/
theorem thm_3_3_4 {D : Set ℂ} (hD : Convex ℝ D) (hDo : IsOpen D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) {a : ℂ} (γ : Path a a) (hγ : IsPiecewiseSmooth γ)
    (hγD : ∀ t, γ t ∈ D) : cint f γ = 0 := by
  obtain ⟨F, -, hF⟩ := cor_3_3_5 hD hDo hf
  rw [hF γ hγ hγD, sub_self]

/-! ## 定理 3.3.7（含参量积分的全纯性） -/

open Metric in
/-- 定理 3.3.7（含参量积分）：设 Ω ⊆ ℂ 为开集，J ⊆ ℝ（书中记作 I；Lean 中 I 已表示单位区间），F : Ω × J → ℂ 满足
对每个 s，t ↦ F(s, t) 可测；对几乎处处的 t，s ↦ F(s, t) 在 Ω 内解析；
对每个紧集 K ⊆ Ω，存在可积的 g_K 使 |F(s, t)| ≤ g_K(t)（s ∈ K）。
则 Φ(s) = ∫_J F(s, t) dt 在 Ω 内解析，且 Φ′(s) = ∫_J ∂F/∂s dt。

mathlib 的求导定理要求控制 ∂F/∂s；书中只控制 F 本身。这里用 Cauchy 估计
|∂F/∂s (s, t)| ≤ g_K(t)/r（K 取 s₀ 附近半径 2r 的闭圆盘）补出对导数的控制；
∂F/∂s 的可测性由差商的极限得到。 -/
theorem thm_3_3_7 {Ω : Set ℂ} (hΩ : IsOpen Ω) {J : Set ℝ} {F : ℂ → ℝ → ℂ}
    (hmeas : ∀ s, AEStronglyMeasurable (F s) (volume.restrict J))
    (hhol : ∀ᵐ t ∂(volume.restrict J), DifferentiableOn ℂ (fun s => F s t) Ω)
    (hdom : ∀ K ⊆ Ω, IsCompact K → ∃ g : ℝ → ℝ, Integrable g (volume.restrict J) ∧
      ∀ᵐ t ∂(volume.restrict J), ∀ s ∈ K, ‖F s t‖ ≤ g t)
    {s₀ : ℂ} (hs₀ : s₀ ∈ Ω) :
    HasDerivAt (fun s => ∫ t in J, F s t) (∫ t in J, deriv (fun s => F s t) s₀) s₀ := by
  -- 取 r > 0，使闭圆盘 B̄(s₀, 2r) ⊆ Ω
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ s₀ hs₀
  set r := ε / 4 with hr_def
  have hr : 0 < r := by positivity
  have hK : closedBall s₀ (2 * r) ⊆ Ω :=
    (closedBall_subset_ball (by rw [hr_def]; linarith)).trans hεΩ
  obtain ⟨g, hg, hgb⟩ := hdom _ hK (isCompact_closedBall s₀ (2 * r))
  -- ball s₀ r 内每一点 s 的闭圆盘 B̄(s, r) 都在 B̄(s₀, 2r) 内
  have hsub : ∀ s ∈ ball s₀ r, closedBall s r ⊆ closedBall s₀ (2 * r) := fun s hs =>
    closedBall_subset_closedBall' (by rw [mem_ball] at hs; linarith)
  -- Cauchy 估计：|∂F/∂s (s, t)| ≤ g(t)/r
  have hbound : ∀ᵐ t ∂(volume.restrict J), ∀ s ∈ ball s₀ r,
      ‖deriv (fun w => F w t) s‖ ≤ g t / r := by
    filter_upwards [hhol, hgb] with t ht hgt s hs
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ fun w hw => ?_
    · refine DifferentiableOn.diffContOnCl (ht.mono ?_)
      rw [closure_ball s hr.ne']
      exact (hsub s hs).trans hK
    · exact hgt w (hsub s hs (sphere_subset_closedBall hw))
  -- ∂F/∂s (s₀, ·) 可测：它是差商的几乎处处极限
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => ?_⟩
    exact one_div_ne_zero (Nat.cast_add_one_ne_zero n)
  have hF'meas : AEStronglyMeasurable (fun t => deriv (fun w => F w t) s₀) (volume.restrict J) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) t => (1 / ((n : ℂ) + 1))⁻¹ • (F (s₀ + 1 / ((n : ℂ) + 1)) t - F s₀ t))
      (fun n => ((hmeas (s₀ + 1 / ((n : ℂ) + 1))).sub (hmeas s₀)).const_smul
        (1 / ((n : ℂ) + 1))⁻¹) ?_
    filter_upwards [hhol] with t ht
    have hd : HasDerivAt (fun w => F w t) (deriv (fun w => F w t) s₀) s₀ :=
      ((ht s₀ hs₀).differentiableAt (hΩ.mem_nhds hs₀)).hasDerivAt
    exact (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hseq
  -- F(s₀, ·) 可积
  have hint : Integrable (F s₀) (volume.restrict J) :=
    hg.mono' (hmeas s₀) (hgb.mono fun t ht => ht s₀ (mem_closedBall_self (by positivity)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ hr)
    (F' := fun s t => deriv (fun w => F w t) s)
    (Eventually.of_forall fun s => hmeas s) hint hF'meas hbound (hg.div_const r) ?_).2
  filter_upwards [hhol] with t ht s hs
  have hsΩ : s ∈ Ω := hK (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hs)
  exact ((ht s hsΩ).differentiableAt (hΩ.mem_nhds hsΩ)).hasDerivAt

/-- 定理 3.3.7 的结论之一：Φ 在 Ω 内解析。 -/
theorem thm_3_3_7_differentiableOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {J : Set ℝ} {F : ℂ → ℝ → ℂ}
    (hmeas : ∀ s, AEStronglyMeasurable (F s) (volume.restrict J))
    (hhol : ∀ᵐ t ∂(volume.restrict J), DifferentiableOn ℂ (fun s => F s t) Ω)
    (hdom : ∀ K ⊆ Ω, IsCompact K → ∃ g : ℝ → ℝ, Integrable g (volume.restrict J) ∧
      ∀ᵐ t ∂(volume.restrict J), ∀ s ∈ K, ‖F s t‖ ≤ g t) :
    DifferentiableOn ℂ (fun s => ∫ t in J, F s t) Ω := fun _ hs =>
  (thm_3_3_7 hΩ hmeas hhol hdom hs).differentiableAt.differentiableWithinAt

/-! ## 定理 3.3.8（无穷区间上的含参积分） -/

/-- 若 g 在 (0, ∞) 上可积，则 ε → 0⁺、X → ∞ 时 ∫_ε^X g → ∫_0^∞ g。 -/
lemma tendsto_intervalIntegral_Ioi {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun εX : ℝ × ℝ => ∫ x in εX.1..εX.2, g x) (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ))
      (𝓝 (∫ x in Ioi 0, g x)) := by
  have key : Tendsto (fun εX : ℝ × ℝ => ∫ x in Ioi 0, (Ioc εX.1 εX.2).indicator g x)
      (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 (∫ x in Ioi 0, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
      (Eventually.of_forall fun εX => hg.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun εX => ae_of_all _ fun x => norm_indicator_le_norm_self g x) hg.norm ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 x := Ioo_mem_nhdsGT hx
    have h2 : ∀ᶠ X in (atTop : Filter ℝ), x ≤ X := eventually_ge_atTop x
    filter_upwards [h1.prod_mk h2] with εX h
    rw [indicator_of_mem (show x ∈ Ioc εX.1 εX.2 from ⟨h.1.2, h.2⟩)]
  refine key.congr' ?_
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  have h2 : ∀ᶠ X in (atTop : Filter ℝ), (1 : ℝ) ≤ X := eventually_ge_atTop 1
  filter_upwards [h1.prod_mk h2] with εX h
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h.1.1.le)),
    intervalIntegral.integral_of_le (by linarith [h.1.2, h.2])]

/-- 截断积分 ∫_ε^X f(x, s) dx 对 s 可导，导数为 ∫_ε^X ∂f/∂s dx（由定理 3.3.7 得到）。 -/
lemma hasDerivAt_truncated {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℝ → ℂ → ℂ}
    (hcont : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Ioi 0 ×ˢ Ω))
    (hhol : ∀ x > 0, DifferentiableOn ℂ (f x) Ω) {ε X : ℝ} (hε : 0 < ε) (hεX : ε ≤ X)
    {s₀ : ℂ} (hs₀ : s₀ ∈ Ω) :
    HasDerivAt (fun s => ∫ x in ε..X, f x s) (∫ x in ε..X, deriv (f x) s₀) s₀ := by
  classical
  -- 把 f 在 Ω 外改为 0，以满足定理 3.3.7 对一切 s 的可测性要求
  set Fp : ℂ → ℝ → ℂ := fun s t => if s ∈ Ω then f t s else 0 with hFp
  have hslice : ∀ s ∈ Ω, ContinuousOn (fun x => f x s) (Ioi 0) := fun s hs =>
    hcont.comp (by fun_prop : Continuous fun x : ℝ => (x, s)).continuousOn fun x hx => ⟨hx, hs⟩
  have hsub : Ioc ε X ⊆ Ioi 0 := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hε.le)
  have hmeas : ∀ s, AEStronglyMeasurable (Fp s) (volume.restrict (Ioc ε X)) := by
    intro s
    by_cases hs : s ∈ Ω
    · have e : Fp s = fun t => f t s := funext fun t => by simp [hFp, hs]
      rw [e]
      exact ((hslice s hs).mono hsub).aestronglyMeasurable measurableSet_Ioc
    · have e : Fp s = fun _ => 0 := funext fun t => by simp [hFp, hs]
      rw [e]
      exact aestronglyMeasurable_const
  have hhol' : ∀ᵐ t ∂(volume.restrict (Ioc ε X)), DifferentiableOn ℂ (fun s => Fp s t) Ω :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      (hhol t (hsub ht)).congr fun s hs => by simp [hFp, hs]
  have hdom : ∀ K ⊆ Ω, IsCompact K → ∃ g : ℝ → ℝ, Integrable g (volume.restrict (Ioc ε X)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioc ε X)), ∀ s ∈ K, ‖Fp s t‖ ≤ g t := by
    intro K hK hKc
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod hKc).exists_bound_of_continuousOn
      (hcont.mono (prod_mono ((Icc_subset_Ioi_iff hεX).mpr hε) hK))
    refine ⟨fun _ => C, integrable_const C, ae_restrict_of_forall_mem measurableSet_Ioc
      fun t ht s hs => ?_⟩
    simp only [hFp, hK hs, ↓reduceIte]
    exact hC (t, s) ⟨Ioc_subset_Icc_self ht, hs⟩
  have h := thm_3_3_7 hΩ hmeas hhol' hdom hs₀
  have hd : (∫ t in Ioc ε X, deriv (fun s => Fp s t) s₀) = ∫ x in ε..X, deriv (f x) s₀ := by
    rw [intervalIntegral.integral_of_le hεX]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact Filter.EventuallyEq.deriv_eq
      (eventually_of_mem (hΩ.mem_nhds hs₀) fun s hs => by simp [hFp, hs])
  rw [← hd]
  refine h.congr_of_eventuallyEq (eventually_of_mem (hΩ.mem_nhds hs₀) fun s hs => ?_)
  show ∫ x in ε..X, f x s = ∫ t in Ioc ε X, Fp s t
  rw [intervalIntegral.integral_of_le hεX]
  congr 1
  funext t
  simp [hFp, hs]

/-- 定理 3.3.8（无穷区间上的含参积分）：设 Ω 为开集，f(x, s) 在 (0, ∞) × Ω 上连续，且
(1) 对每个 x > 0，s ↦ f(x, s) 在 Ω 内解析；
(2) 截断积分 ∫_ε^X f(x, s) dx 当 ε → 0⁺、X → ∞ 时在 Ω 的每个紧集上一致收敛到 F(s)
    （F(s) 即书中的 ∫_0^∞ f(x, s) dx）；
(3) 对每个 s ∈ Ω，∫_0^∞ |∂f/∂s (x, s)| dx < ∞。
则 F 在 Ω 内解析，且 F′(s) = ∫_0^∞ ∂f/∂s (x, s) dx。

书中条件 (1) 还要求 ∂f/∂s 在 (0, ∞) × Ω 上连续；证明用不到这一条，所以略去。 -/
theorem thm_3_3_8 {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℝ → ℂ → ℂ} {F : ℂ → ℂ}
    (hcont : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Ioi 0 ×ˢ Ω))
    (hhol : ∀ x > 0, DifferentiableOn ℂ (f x) Ω)
    (hconv : ∀ K ⊆ Ω, IsCompact K →
      TendstoUniformlyOn (fun (εX : ℝ × ℝ) s => ∫ x in εX.1..εX.2, f x s) F
        (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) K)
    (hdint : ∀ s ∈ Ω, IntegrableOn (fun x => deriv (f x) s) (Ioi 0)) :
    DifferentiableOn ℂ F Ω ∧ ∀ s ∈ Ω, deriv F s = ∫ x in Ioi 0, deriv (f x) s := by
  have hgood : ∀ᶠ εX in 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ), 0 < εX.1 ∧ εX.1 ≤ εX.2 := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    have h2 : ∀ᶠ X in (atTop : Filter ℝ), (1 : ℝ) ≤ X := eventually_ge_atTop 1
    exact (h1.prod_mk h2).mono fun εX h => ⟨h.1.1, by linarith [h.1.2, h.2]⟩
  have hloc : TendstoLocallyUniformlyOn (fun (εX : ℝ × ℝ) s => ∫ x in εX.1..εX.2, f x s) F
      (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) Ω :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mpr hconv
  have hdiffG : ∀ᶠ εX in 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ),
      DifferentiableOn ℂ (fun s => ∫ x in εX.1..εX.2, f x s) Ω :=
    hgood.mono fun εX h s hs =>
      (hasDerivAt_truncated hΩ hcont hhol h.1 h.2 hs).differentiableAt.differentiableWithinAt
  refine ⟨hloc.differentiableOn hdiffG hΩ, fun s hs => ?_⟩
  -- 截断积分的导数一方面收敛到 F′(s)，另一方面等于 ∫_ε^X ∂f/∂s，后者收敛到 ∫_0^∞ ∂f/∂s
  have t1 : Tendsto (fun εX : ℝ × ℝ => deriv (fun s => ∫ x in εX.1..εX.2, f x s) s)
      (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 (deriv F s)) :=
    (hloc.deriv hdiffG hΩ).tendsto_at hs
  have e : (fun εX : ℝ × ℝ => deriv (fun s => ∫ x in εX.1..εX.2, f x s) s)
      =ᶠ[𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)] fun εX => ∫ x in εX.1..εX.2, deriv (f x) s :=
    hgood.mono fun εX h => (hasDerivAt_truncated hΩ hcont hhol h.1 h.2 hs).deriv
  exact tendsto_nhds_unique (t1.congr' e) (tendsto_intervalIntegral_Ioi (hdint s hs))

/-! ## 定理 3.7.4（Phragmén–Lindelöf 原理） -/

/-- 定理 3.7.4 (1)（Phragmén–Lindelöf 原理）：设 a < b，f 在闭带 a ≤ Re s ≤ b 上连续、
在其内部解析，且在整条闭带上 |f(s)| ≤ C (|Im s| + 2)^A。若在边界 Re s = a, b 上 |f| ≤ M，
则带内亦有 |f| ≤ M。

mathlib 的 `PhragmenLindelof.vertical_strip` 允许 f 增长到 exp(B·e^{c|Im s|})（c < π/(b−a)），
比书中的多项式增长宽得多。这里补证多项式增长满足 mathlib 的条件：取 c = π/(2(b−a))，
B = 2|A| + |A|/c + 1，则 (|t| + 2)^A ≤ exp(B e^{c|t|})。 -/
theorem thm_3_7_4_1 {a b M A C : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hcont : ContinuousOn f (Complex.re ⁻¹' Icc a b))
    (hd : DifferentiableOn ℂ f (Complex.re ⁻¹' Ioo a b))
    (hgrowth : ∀ z ∈ Complex.re ⁻¹' Icc a b, ‖f z‖ ≤ C * (|z.im| + 2) ^ A)
    (hle_a : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ M) (hle_b : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ M)
    {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b) : ‖f z‖ ≤ M := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set c : ℝ := Real.pi / (b - a) / 2 with hc_def
  have hc : 0 < c := div_pos (div_pos Real.pi_pos hba) two_pos
  have hcπ : c < Real.pi / (b - a) := half_lt_self (div_pos Real.pi_pos hba)
  set B : ℝ := 2 * |A| + |A| / c + 1 with hB_def
  have hB1 : 2 * |A| ≤ B := by
    have : 0 ≤ |A| / c := div_nonneg (abs_nonneg A) hc.le
    linarith
  have hB2 : |A| ≤ B * c := by
    have h1 : |A| / c * c = |A| := by
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hc.ne', mul_one]
    have h2 : B * c = 2 * |A| * c + |A| + c := by rw [hB_def, add_mul, add_mul, h1, one_mul]
    rw [h2]
    nlinarith [abs_nonneg A]
  -- (|t| + 2)^A ≤ exp(B e^{c|t|})
  have key : ∀ t : ℝ, (|t| + 2) ^ A ≤ Real.exp (B * Real.exp (c * |t|)) := by
    intro t
    have hy : 0 < |t| + 2 := by positivity
    rw [Real.rpow_def_of_pos hy, Real.exp_le_exp]
    have hlog0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hlog : Real.log (|t| + 2) ≤ |t| + 2 := Real.log_le_self hy.le
    have hexp : 1 + c * |t| ≤ Real.exp (c * |t|) := by linarith [Real.add_one_le_exp (c * |t|)]
    have hBt : |A| * |t| ≤ B * c * |t| := mul_le_mul_of_nonneg_right hB2 (abs_nonneg t)
    have hB0 : 0 ≤ B := le_trans (by positivity) hB1
    calc Real.log (|t| + 2) * A ≤ |A| * (|t| + 2) := by
          nlinarith [le_abs_self A, abs_nonneg A]
      _ ≤ B * (1 + c * |t|) := by nlinarith
      _ ≤ B * Real.exp (c * |t|) := mul_le_mul_of_nonneg_left hexp hB0
  have hfd : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo a b) := by
    refine ⟨hd, ?_⟩
    rw [Complex.closure_preimage_re, closure_Ioo hab.ne]
    exact hcont
  refine PhragmenLindelof.vertical_strip hfd ⟨c, hcπ, B, ?_⟩ hle_a hle_b hza hzb
  refine Asymptotics.IsBigO.of_bound |C| (Filter.eventually_inf_principal.mpr
    (Eventually.of_forall fun w hw => ?_))
  have hw' : w ∈ Complex.re ⁻¹' Icc a b := Ioo_subset_Icc_self hw
  calc ‖f w‖ ≤ C * (|w.im| + 2) ^ A := hgrowth w hw'
    _ ≤ |C| * (|w.im| + 2) ^ A := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * Real.exp (B * Real.exp (c * |w.im|)) :=
        mul_le_mul_of_nonneg_left (key _) (abs_nonneg C)
    _ = |C| * ‖Real.exp (B * Real.exp (c * |w.im|))‖ := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]

/-! ## 命题 3.5.2（留数的计算）

书中把留数定义为 Laurent 展开的系数 a₋₁。mathlib 尚无圆环上的 Laurent 展开，
这里用与之等价的围道积分来定义：Res(f, z₀) := (2πi)⁻¹ ∮_{|z−z₀|=r} f(z) dz，
其中 r > 0 取得足够小（下面各条结论对满足假设的每个 r 都成立，说明定义与 r 无关）。
a₋₁ = (2πi)⁻¹ ∮ f 正是 Laurent 系数的积分公式。 -/

section Residue

open Metric

/-- 留数（以小圆周上的积分定义）。 -/
noncomputable def residue (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(z₀, r), f z

/-- 命题 3.5.2 (1) 可去奇点：若 f 在圆周上与闭圆盘上的全纯函数 g 一致，则 Res(f, z₀) = 0。 -/
theorem prop_3_5_2_removable {f g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall z₀ r)) (hfg : EqOn f g (sphere z₀ r)) :
    residue f z₀ r = 0 := by
  rw [residue, circleIntegral.integral_congr hr.le hfg,
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      hg.continuousOn (fun z hz => hg.differentiableAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall)),
    mul_zero]

/-- 命题 3.5.2 (3) m 阶极点：若 f(z) = g(z)/(z − z₀)^m（g 在闭圆盘上全纯），则
Res(f, z₀) = g^{(m−1)}(z₀)/(m − 1)!，其中 g(z) = (z − z₀)^m f(z)（z ≠ z₀）。

书中写成 (1/(m−1)!) lim_{z→z₀} d^{m−1}/dz^{m−1} [(z − z₀)^m f(z)]；由于 (z − z₀)^m f 在 z₀ 附近
（去心）与全纯函数 g 一致，这个极限就是 g^{(m−1)}(z₀)。证明用 Cauchy 高阶导数积分公式。 -/
theorem prop_3_5_2_pole {f g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (m : ℕ) (hm : 0 < m)
    (hg : DifferentiableOn ℂ g (closedBall z₀ r))
    (hfg : ∀ z ∈ sphere z₀ r, f z = g z / (z - z₀) ^ m) :
    residue f z₀ r = iteratedDeriv (m - 1) g z₀ / ((m - 1).factorial : ℂ) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := hg.circleIntegral_one_div_sub_center_pow_smul hr n
  have e : EqOn f (fun z => (1 / (z - z₀) ^ (n + 1)) • g z) (sphere z₀ r) := fun z hz => by
    simp only [hfg z hz, smul_eq_mul]
    ring
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [residue, circleIntegral.integral_congr hr.le e, h, Nat.add_sub_cancel, smul_eq_mul]
  field_simp

/-- 命题 3.5.2 (2) 一阶极点：若 f(z) = g(z)/(z − z₀)（z ≠ z₀，g 在闭圆盘上全纯），则
Res(f, z₀) = g(z₀)，且 Res(f, z₀) = lim_{z→z₀} (z − z₀) f(z)。 -/
theorem prop_3_5_2_simple {f g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall z₀ r))
    (hfg : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → f z = g z / (z - z₀)) :
    residue f z₀ r = g z₀ ∧
      Tendsto (fun z => (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 (residue f z₀ r)) := by
  have h1 : residue f z₀ r = g z₀ := by
    have := prop_3_5_2_pole (f := f) hr 1 one_pos hg (fun z hz => by
      rw [hfg z (sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr.ne'), pow_one])
    simpa using this
  refine ⟨h1, ?_⟩
  rw [h1]
  have hgc : ContinuousAt g z₀ := (hg.differentiableAt (closedBall_mem_nhds z₀ hr)).continuousAt
  have hev : g =ᶠ[𝓝[≠] z₀] fun z => (z - z₀) * f z := by
    filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds z₀ hr), self_mem_nhdsWithin]
      with z hz hne
    have hne' : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
    rw [hfg z hz hne]
    field_simp
  exact (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

/-- 命题 3.5.2 (4)：若 f = G/h，G、h 在 z₀ 附近全纯，h(z₀) = 0，h′(z₀) ≠ 0
（且 h 在去心圆盘上无零点），则 Res(f, z₀) = G(z₀)/h′(z₀)。

证明：h(z) = (z − z₀)·q(z)，q = dslope h z₀ 全纯且 q(z₀) = h′(z₀) ≠ 0，于是
f = (G/q)/(z − z₀)，由 (2) 得 Res = G(z₀)/q(z₀)。 -/
theorem prop_3_5_2_quotient {G h : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (closedBall z₀ r)) (hh : DifferentiableOn ℂ h (closedBall z₀ r))
    (h0 : h z₀ = 0) (hh' : deriv h z₀ ≠ 0) (hne : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → h z ≠ 0) :
    residue (fun z => G z / h z) z₀ r = G z₀ / deriv h z₀ := by
  have hfac : ∀ z, h z = (z - z₀) * dslope h z₀ z := fun z => by
    have := sub_smul_dslope h z₀ z
    rw [h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hq : DifferentiableOn ℂ (dslope h z₀) (closedBall z₀ r) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds z₀ hr)).mpr hh
  have hq0 : ∀ z ∈ closedBall z₀ r, dslope h z₀ z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = z₀
    · rw [hz0, dslope_same]
      exact hh'
    · intro hq'
      apply hne z hz hz0
      rw [hfac z, hq', mul_zero]
  have hGq : DifferentiableOn ℂ (fun z => G z / dslope h z₀ z) (closedBall z₀ r) := hG.div hq hq0
  have key := (prop_3_5_2_simple hr hGq (f := fun z => G z / h z) (fun z _ _ => by
    show G z / h z = G z / dslope h z₀ z / (z - z₀)
    rw [hfac z, div_div, mul_comm (z - z₀)])).1
  rw [key, dslope_same]

end Residue

/-! ## 定理 3.7.4 (2)（Phragmén–Lindelöf 原理的指数插值形式）

证明：令 w(s) = D² − (s − c)²，c = (a + b)/2，D = b − a。在闭带上 Re w ≥ t² + 3D²/4 > 0，
所以 log w 全纯，且 |w| ≍ (|t| + 2)²，|t · arg w| ≤ πD/2（由 Jordan 不等式）。
令 ℓ(s) = α + k(s − a)（k = (β − α)/(b − a)），Φ(s) = exp(−ℓ(s) log w(s)/2)，则
|Φ(σ + it)| ≍ (|t| + 2)^{−ℓ(σ)}（常数与 σ、t 无关）。对 g = fΦ 用 (1)，得 |g| ≤ M，
于是 |f(σ + it)| ≤ M/|Φ| ≪ (|t| + 2)^{ℓ(σ)}。 -/

set_option maxHeartbeats 1000000 in
theorem thm_3_7_4_2 {a b α β A C Ca Cb : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hcont : ContinuousOn f (Complex.re ⁻¹' Icc a b))
    (hd : DifferentiableOn ℂ f (Complex.re ⁻¹' Ioo a b))
    (hgrowth : ∀ z ∈ Complex.re ⁻¹' Icc a b, ‖f z‖ ≤ C * (|z.im| + 2) ^ A)
    (hfa : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ Ca * (|z.im| + 2) ^ α)
    (hfb : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ Cb * (|z.im| + 2) ^ β) :
    ∃ K : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖f z‖ ≤ K * (|z.im| + 2) ^ (α + (β - α) * (z.re - a) / (b - a)) := by
  have hD0' : 0 < b - a := sub_pos.mpr hab
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = b - a := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ hD0'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (β - α) / (b - a) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, w = fun s => (D : ℂ) ^ 2 - (s - c) ^ 2 := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → ℂ, ℓ = fun s => (α : ℂ) + k * (s - a) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ,
      Φ = fun s => Complex.exp (((-1 / 2 : ℝ) : ℂ) * (ℓ s * Complex.log (w s))) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |α| + |β| := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min (1 / 2) (3 * D ^ 2 / 32) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = 1 + D + D ^ 2 := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; exact lt_min (by norm_num) (by positivity)
  have hν0 : 0 < ν := by rw [hν]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = |Real.log μ| + |Real.log ν| := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = L * Λ / 2 + |k| * (Real.pi / 2 * D) / 2 := ⟨_, rfl⟩
  -- w 与 ℓ 的实部、虚部
  have hwre : ∀ s : ℂ, (w s).re = D ^ 2 - (s.re - c) ^ 2 + s.im ^ 2 := fun s => by
    simp only [hw, pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hwim : ∀ s : ℂ, (w s).im = -2 * (s.re - c) * s.im := fun s => by
    simp only [hw, pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hℓre : ∀ s : ℂ, (ℓ s).re = α + k * (s.re - a) := fun s => by
    simp only [hℓ, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hℓim : ∀ s : ℂ, (ℓ s).im = k * s.im := fun s => by
    simp only [hℓ, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- 带内的基本估计
  have hσc : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.re - c| ≤ D / 2 := fun s h1 h2 =>
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hre_lb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s.im ^ 2 + 3 * D ^ 2 / 4 ≤ (w s).re := by
    intro s h1 h2
    have h := hσc s h1 h2
    have h' : (s.re - c) ^ 2 ≤ (D / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [hwre]
    linarith
  have hwpos : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 0 < (w s).re := fun s h1 h2 =>
    lt_of_lt_of_le (by positivity) (hre_lb s h1 h2)
  have hnorm_lb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s.im ^ 2 + 3 * D ^ 2 / 4 ≤ ‖w s‖ :=
    fun s h1 h2 => (hre_lb s h1 h2).trans (Complex.re_le_norm _)
  have him : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |(w s).im| ≤ D * |s.im| := by
    intro s h1 h2
    have h := hσc s h1 h2
    rw [hwim, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith [mul_le_mul_of_nonneg_right h (abs_nonneg s.im)]
  have hnorm_ub : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖w s‖ ≤ s.im ^ 2 + D ^ 2 + D * |s.im| := by
    intro s h1 h2
    have hre := hwpos s h1 h2
    have hre' : (w s).re ≤ D ^ 2 + s.im ^ 2 := by
      rw [hwre]
      linarith [sq_nonneg (s.re - c)]
    calc ‖w s‖ ≤ |(w s).re| + |(w s).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (D ^ 2 + s.im ^ 2) + D * |s.im| := by
          rw [abs_of_pos hre]
          linarith [him s h1 h2]
      _ = s.im ^ 2 + D ^ 2 + D * |s.im| := by ring
  -- |log|w| − 2 log(|t| + 2)| ≤ Λ
  have hlogdiff : ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      |Real.log ‖w s‖ - 2 * Real.log (|s.im| + 2)| ≤ Λ := by
    intro s h1 h2
    have hT : 0 < |s.im| + 2 := by positivity
    have hw0 : 0 < ‖w s‖ := lt_of_lt_of_le (hwpos s h1 h2) (Complex.re_le_norm _)
    have hT2 : (|s.im| + 2) ^ 2 = s.im ^ 2 + 4 * |s.im| + 4 := by
      rw [add_sq, sq_abs]
      ring
    have hμ1 : μ ≤ 1 / 2 := by rw [hμ]; exact min_le_left _ _
    have hμ2 : μ ≤ 3 * D ^ 2 / 32 := by rw [hμ]; exact min_le_right _ _
    have hlb : μ * (|s.im| + 2) ^ 2 ≤ ‖w s‖ := by
      have h4 : 4 * |s.im| ≤ s.im ^ 2 + 4 := by
        linarith [sq_nonneg (|s.im| - 2), sq_abs s.im]
      rw [hT2]
      calc μ * (s.im ^ 2 + 4 * |s.im| + 4) ≤ μ * (2 * s.im ^ 2 + 8) :=
            mul_le_mul_of_nonneg_left (by linarith) hμ0.le
        _ ≤ s.im ^ 2 + 3 * D ^ 2 / 4 := by
            linarith [mul_le_mul_of_nonneg_right hμ1 (sq_nonneg s.im)]
        _ ≤ ‖w s‖ := hnorm_lb s h1 h2
    have hub : ‖w s‖ ≤ ν * (|s.im| + 2) ^ 2 := by
      rw [hT2, hν]
      have := hnorm_ub s h1 h2
      linarith [mul_nonneg hD0.le (sq_nonneg s.im), mul_nonneg (sq_nonneg D) (sq_nonneg s.im),
        mul_nonneg hD0.le (abs_nonneg s.im), mul_nonneg (sq_nonneg D) (abs_nonneg s.im),
        abs_nonneg s.im, sq_nonneg s.im, hD0.le, sq_nonneg D]
    have e1 : Real.log (μ * (|s.im| + 2) ^ 2) = Real.log μ + 2 * Real.log (|s.im| + 2) := by
      rw [Real.log_mul hμ0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
    have e2 : Real.log (ν * (|s.im| + 2) ^ 2) = Real.log ν + 2 * Real.log (|s.im| + 2) := by
      rw [Real.log_mul hν0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
    have l1 := Real.log_le_log (by positivity) hlb
    have l2 := Real.log_le_log hw0 hub
    rw [e1] at l1
    rw [e2] at l2
    rw [hΛ]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log μ), abs_nonneg (Real.log ν)]
    · linarith [le_abs_self (Real.log ν), abs_nonneg (Real.log μ)]
  -- |t · arg w| ≤ πD/2（Jordan 不等式）
  have harg : ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      |s.im| * |Complex.arg (w s)| ≤ Real.pi / 2 * D := by
    intro s h1 h2
    have hre := hwpos s h1 h2
    have hn : 0 < ‖w s‖ := lt_of_lt_of_le hre (Complex.re_le_norm _)
    have hθ : |Complex.arg (w s)| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre.le
    have hj : 2 / Real.pi * |Complex.arg (w s)| ≤ |Real.sin (Complex.arg (w s))| := by
      rcases le_or_gt 0 (Complex.arg (w s)) with h | h
      · rw [abs_of_nonneg h] at hθ ⊢
        exact (Real.mul_le_sin h hθ).trans (le_abs_self _)
      · rw [abs_of_neg h] at hθ ⊢
        have := Real.mul_le_sin (neg_nonneg.mpr h.le) hθ
        rw [Real.sin_neg] at this
        exact this.trans (neg_le_abs _)
    have hsin : |Real.sin (Complex.arg (w s))| = |(w s).im| / ‖w s‖ := by
      rw [Complex.sin_arg, abs_div, abs_of_pos hn]
    rw [hsin] at hj
    have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hθ' : |Complex.arg (w s)| ≤ Real.pi / 2 * (|(w s).im| / ‖w s‖) := by
      have := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      rwa [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp, one_mul] at this
    have himb := him s h1 h2
    have ht2 : s.im ^ 2 / ‖w s‖ ≤ 1 :=
      (div_le_iff₀ hn).mpr (by linarith [hnorm_lb s h1 h2, sq_nonneg D])
    calc |s.im| * |Complex.arg (w s)|
        ≤ |s.im| * (Real.pi / 2 * (|(w s).im| / ‖w s‖)) :=
          mul_le_mul_of_nonneg_left hθ' (abs_nonneg _)
      _ ≤ |s.im| * (Real.pi / 2 * (D * |s.im| / ‖w s‖)) := by gcongr
      _ = Real.pi / 2 * D * (s.im ^ 2 / ‖w s‖) := by rw [← sq_abs s.im]; ring
      _ ≤ Real.pi / 2 * D * 1 := by gcongr
      _ = Real.pi / 2 * D := mul_one _
  -- |ℓ(σ)| ≤ |α| + |β|
  have hℓσ : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |α + k * (s.re - a)| ≤ L := by
    intro s h1 h2
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (s.re - a) / (b - a) := ⟨_, rfl⟩
    have hl0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) hD0'.le
    have hl1 : l ≤ 1 := by rw [hl]; exact (div_le_iff₀ hD0').mpr (by linarith)
    have e : α + k * (s.re - a) = (1 - l) * α + l * β := by rw [hk, hl]; field_simp; ring
    rw [e, hL]
    calc |(1 - l) * α + l * β| ≤ |(1 - l) * α| + |l * β| := abs_add_le _ _
      _ = (1 - l) * |α| + l * |β| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - l), abs_of_nonneg hl0]
      _ ≤ |α| + |β| := by
          linarith [mul_nonneg hl0 (abs_nonneg α), mul_nonneg (sub_nonneg.mpr hl1) (abs_nonneg β)]
  -- log|Φ| 的显式表达
  have hlogΦ : ∀ s : ℂ, Real.log ‖Φ s‖
      = (-1 / 2) * ((α + k * (s.re - a)) * Real.log ‖w s‖ - k * s.im * Complex.arg (w s)) := by
    intro s
    simp only [hΦ, Complex.norm_exp, Real.log_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.log_re, Complex.log_im, hℓre, hℓim, zero_mul, sub_zero]
  -- 核心估计：|log|Φ(s)| + ℓ(σ) log(|t| + 2)| ≤ K0
  have hkey : ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      |Real.log ‖Φ s‖ + (α + k * (s.re - a)) * Real.log (|s.im| + 2)| ≤ K0 := by
    intro s h1 h2
    have e : Real.log ‖Φ s‖ + (α + k * (s.re - a)) * Real.log (|s.im| + 2)
        = (-1 / 2) * ((α + k * (s.re - a)) * (Real.log ‖w s‖ - 2 * Real.log (|s.im| + 2)))
          + 1 / 2 * (k * (s.im * Complex.arg (w s))) := by
      rw [hlogΦ]
      ring
    have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
    have hm1 : |α + k * (s.re - a)| * |Real.log ‖w s‖ - 2 * Real.log (|s.im| + 2)| ≤ L * Λ :=
      mul_le_mul (hℓσ s h1 h2) (hlogdiff s h1 h2) (abs_nonneg _) (by rw [hL]; positivity)
    have hm2 : |k| * (|s.im| * |Complex.arg (w s)|) ≤ |k| * (Real.pi / 2 * D) :=
      mul_le_mul_of_nonneg_left (harg s h1 h2) (abs_nonneg k)
    rw [e]
    calc _ ≤ |(-1 / 2) * ((α + k * (s.re - a)) * (Real.log ‖w s‖ - 2 * Real.log (|s.im| + 2)))|
          + |1 / 2 * (k * (s.im * Complex.arg (w s)))| := abs_add_le _ _
      _ = 1 / 2 * (|α + k * (s.re - a)| * |Real.log ‖w s‖ - 2 * Real.log (|s.im| + 2)|)
          + 1 / 2 * (|k| * (|s.im| * |Complex.arg (w s)|)) := by
          simp only [abs_mul]
          norm_num
      _ ≤ K0 := by rw [hK0]; linarith
  -- 由核心估计得到 |Φ| 的上下界
  have hΦpos : ∀ s : ℂ, 0 < ‖Φ s‖ := fun s => by
    simp only [hΦ, Complex.norm_exp]
    exact Real.exp_pos _
  have hΦe : ∀ s : ℂ, ‖Φ s‖ * (|s.im| + 2) ^ (α + k * (s.re - a))
      = Real.exp (Real.log ‖Φ s‖ + (α + k * (s.re - a)) * Real.log (|s.im| + 2)) := by
    intro s
    have hT : 0 < |s.im| + 2 := by positivity
    rw [Real.exp_add, Real.exp_log (hΦpos s), Real.rpow_def_of_pos hT,
      mul_comm (Real.log (|s.im| + 2)) (α + k * (s.re - a))]
  have hU : ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Φ s‖ * (|s.im| + 2) ^ (α + k * (s.re - a)) ≤ Real.exp K0 := fun s h1 h2 => by
    rw [hΦe]
    exact Real.exp_le_exp.mpr (abs_le.mp (hkey s h1 h2)).2
  have hLo : ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      Real.exp (-K0) ≤ ‖Φ s‖ * (|s.im| + 2) ^ (α + k * (s.re - a)) := fun s h1 h2 => by
    rw [hΦe]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hkey s h1 h2)).1])
  have hΦub : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Φ s‖ ≤ Real.exp K0 * (|s.im| + 2) ^ L := by
    intro s h1 h2
    have hT : 0 < |s.im| + 2 := by positivity
    have hT1 : 1 ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
    have hinv : (|s.im| + 2) ^ (α + k * (s.re - a)) * (|s.im| + 2) ^ (-(α + k * (s.re - a))) = 1 := by
      rw [← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero]
    have hneg : -(α + k * (s.re - a)) ≤ L := by linarith [(abs_le.mp (hℓσ s h1 h2)).1]
    calc ‖Φ s‖ = ‖Φ s‖ * (|s.im| + 2) ^ (α + k * (s.re - a))
          * (|s.im| + 2) ^ (-(α + k * (s.re - a))) := by rw [mul_assoc, hinv, mul_one]
      _ ≤ Real.exp K0 * (|s.im| + 2) ^ (-(α + k * (s.re - a))) :=
          mul_le_mul_of_nonneg_right (hU s h1 h2) (by positivity)
      _ ≤ Real.exp K0 * (|s.im| + 2) ^ L :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 hneg)
            (Real.exp_pos _).le
  -- Φ 的全纯性
  have hwd : ∀ s, DifferentiableAt ℂ w s := fun s => by rw [hw]; fun_prop
  have hℓd : ∀ s, DifferentiableAt ℂ ℓ s := fun s => by rw [hℓ]; fun_prop
  have hΦd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ Φ s := by
    intro s h1 h2
    rw [hΦ]
    exact (((hℓd s).mul ((hwd s).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hwpos s h1 h2))))).const_mul _).cexp
  have hgc : ContinuousOn (fun s => f s * Φ s) (Complex.re ⁻¹' Icc a b) :=
    hcont.mul fun s hs => (hΦd s hs.1 hs.2).continuousAt.continuousWithinAt
  have hgd : DifferentiableOn ℂ (fun s => f s * Φ s) (Complex.re ⁻¹' Ioo a b) :=
    hd.mul fun s hs => (hΦd s hs.1.le hs.2.le).differentiableWithinAt
  have hgg : ∀ z ∈ Complex.re ⁻¹' Icc a b,
      ‖f z * Φ z‖ ≤ (|C| * Real.exp K0) * (|z.im| + 2) ^ (A + L) := by
    intro z hz
    have hT : 0 < |z.im| + 2 := by positivity
    have hfz := hgrowth z hz
    rw [norm_mul, Real.rpow_add hT]
    calc ‖f z‖ * ‖Φ z‖ ≤ (C * (|z.im| + 2) ^ A) * (Real.exp K0 * (|z.im| + 2) ^ L) :=
          mul_le_mul hfz (hΦub z hz.1 hz.2) (norm_nonneg _) ((norm_nonneg _).trans hfz)
      _ ≤ (|C| * (|z.im| + 2) ^ A) * (Real.exp K0 * (|z.im| + 2) ^ L) := by
          gcongr
          exact le_abs_self C
      _ = |C| * Real.exp K0 * ((|z.im| + 2) ^ A * (|z.im| + 2) ^ L) := by ring
  have hkb : α + k * (b - a) = β := by rw [hk]; field_simp; ring
  have hga : ∀ z : ℂ, z.re = a → ‖f z * Φ z‖ ≤ (|Ca| + |Cb|) * Real.exp K0 := by
    intro z hza
    have hU' := hU z hza.ge (by linarith)
    rw [hza, sub_self, mul_zero, add_zero] at hU'
    rw [norm_mul]
    have hP : 0 ≤ ‖Φ z‖ * (|z.im| + 2) ^ α := by positivity
    calc ‖f z‖ * ‖Φ z‖ ≤ Ca * (|z.im| + 2) ^ α * ‖Φ z‖ :=
          mul_le_mul_of_nonneg_right (hfa z hza) (norm_nonneg _)
      _ = Ca * (‖Φ z‖ * (|z.im| + 2) ^ α) := by ring
      _ ≤ |Ca| * (‖Φ z‖ * (|z.im| + 2) ^ α) := mul_le_mul_of_nonneg_right (le_abs_self _) hP
      _ ≤ |Ca| * Real.exp K0 := mul_le_mul_of_nonneg_left hU' (abs_nonneg _)
      _ ≤ (|Ca| + |Cb|) * Real.exp K0 :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cb]) (Real.exp_pos K0).le
  have hgb : ∀ z : ℂ, z.re = b → ‖f z * Φ z‖ ≤ (|Ca| + |Cb|) * Real.exp K0 := by
    intro z hzb
    have hU' := hU z (by linarith) hzb.le
    rw [hzb, hkb] at hU'
    rw [norm_mul]
    have hP : 0 ≤ ‖Φ z‖ * (|z.im| + 2) ^ β := by positivity
    calc ‖f z‖ * ‖Φ z‖ ≤ Cb * (|z.im| + 2) ^ β * ‖Φ z‖ :=
          mul_le_mul_of_nonneg_right (hfb z hzb) (norm_nonneg _)
      _ = Cb * (‖Φ z‖ * (|z.im| + 2) ^ β) := by ring
      _ ≤ |Cb| * (‖Φ z‖ * (|z.im| + 2) ^ β) := mul_le_mul_of_nonneg_right (le_abs_self _) hP
      _ ≤ |Cb| * Real.exp K0 := mul_le_mul_of_nonneg_left hU' (abs_nonneg _)
      _ ≤ (|Ca| + |Cb|) * Real.exp K0 :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Ca]) (Real.exp_pos K0).le
  refine ⟨(|Ca| + |Cb|) * Real.exp K0 * Real.exp K0, fun z h1 h2 => ?_⟩
  have hgM := thm_3_7_4_1 hab hgc hgd hgg hga hgb h1 h2
  have hexp : α + (β - α) * (z.re - a) / (b - a) = α + k * (z.re - a) := by rw [hk]; ring
  rw [hexp]
  have hTpos : 0 ≤ (|z.im| + 2) ^ (α + k * (z.re - a)) := by positivity
  have hfe : ‖f z‖ * Real.exp (-K0) ≤ (|Ca| + |Cb|) * Real.exp K0 *
      (|z.im| + 2) ^ (α + k * (z.re - a)) := by
    calc ‖f z‖ * Real.exp (-K0)
        ≤ ‖f z‖ * (‖Φ z‖ * (|z.im| + 2) ^ (α + k * (z.re - a))) :=
          mul_le_mul_of_nonneg_left (hLo z h1 h2) (norm_nonneg _)
      _ = ‖f z * Φ z‖ * (|z.im| + 2) ^ (α + k * (z.re - a)) := by rw [norm_mul]; ring
      _ ≤ (|Ca| + |Cb|) * Real.exp K0 * (|z.im| + 2) ^ (α + k * (z.re - a)) :=
          mul_le_mul_of_nonneg_right hgM hTpos
  calc ‖f z‖ = ‖f z‖ * Real.exp (-K0) * Real.exp K0 := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (|Ca| + |Cb|) * Real.exp K0 * (|z.im| + 2) ^ (α + k * (z.re - a)) * Real.exp K0 :=
        mul_le_mul_of_nonneg_right hfe (Real.exp_pos _).le
    _ = (|Ca| + |Cb|) * Real.exp K0 * Real.exp K0 * (|z.im| + 2) ^ (α + k * (z.re - a)) := by
        ring

/-! ## 定理 3.7.2（同伦不变性）

书中的同伦只要求连续（不要求光滑），这里用 mathlib 的 `Path.Homotopy`（固定端点的连续同伦）。

证明（标准的细分论证）：同伦 H 的像是 D 中紧集，取 ε > 0 使其 ε-邻域在 D 内；由一致连续性取 N，
使 [0,1]² 中边长 1/N 的小方格被 H 映入某个半径 ε 的圆盘（圆盘在 D 内，f 在其上有原函数）。
记 S(r) 为折线 H(r, 0), H(r, 1/N), …, H(r, 1) 上的积分。
* 对每个小方格，四个顶点在同一圆盘内，用该圆盘上的原函数得：
  上边 − 下边 = 左竖边 − 右竖边；对一行方格求和后竖边相消，首尾竖边退化为一点（端点固定），
  故 S(i/N) = S((i+1)/N)。
* 路径 γ₀ 在 [j/N, (j+1)/N] 上的一段落在一个圆盘内，用原函数得它的积分等于对应线段上的积分，
  故 ∫_{γ₀} f = S(0)；同理 ∫_{γ₁} f = S(1)。 -/

section Homotopy

open Metric

/-- 线段路径是分段光滑路径。 -/
lemma isPiecewiseSmooth_segment (x y : ℂ) : IsPiecewiseSmooth (Path.segment x y) := by
  refine IsPiecewiseSmooth.of_contDiffOn ?_
  have h : ContDiffOn ℝ 1 (fun t : ℝ => t • (y - x) + x) I :=
    (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => t • (y - x) + x)).contDiffOn
  refine h.congr fun t ht => ?_
  rw [Path.eqOn_extend_segment x y ht, AffineMap.lineMap_apply_module']

lemma segment_mem_of_convex {U : Set ℂ} (hU : Convex ℝ U) {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U)
    (t : I) : Path.segment x y t ∈ U :=
  hU.segment_subset hx hy (by rw [← Path.range_segment]; exact mem_range_self t)

/-- 线段上的积分 ∫_{[x, y]} f（作为端点的函数，便于改写端点）。 -/
noncomputable def segInt (f : ℂ → ℂ) (x y : ℂ) : ℂ := cint f (Path.segment x y)

/-- 凸集上有原函数 F 时，线段上的积分等于 F 的增量。 -/
lemma cint_segment {f F : ℂ → ℂ} {U : Set ℂ} (hU : Convex ℝ U) (hf : DifferentiableOn ℂ f U)
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    segInt f x y = F y - F x :=
  cint_eq_sub hF hf.continuousOn (isPiecewiseSmooth_segment x y) (segment_mem_of_convex hU hx hy)

/-- 把分段光滑路径切成 N 段，每段落在一个凸开集内（f 在其上全纯），则路径积分等于
各段端点连成的折线上的积分。 -/
lemma cint_eq_sum_segment {f : ℂ → ℂ} {D : Set ℂ} (hfD : ContinuousOn f D) {U : ℕ → Set ℂ}
    (hUc : ∀ j, Convex ℝ (U j)) (hUo : ∀ j, IsOpen (U j)) (hfU : ∀ j, DifferentiableOn ℂ f (U j))
    {N : ℕ} (hN : 0 < N) {a b : ℂ} {γ : Path a b} (hγ : IsPiecewiseSmooth γ)
    (hγD : ∀ t, γ t ∈ D)
    (hγU : ∀ j < N, ∀ t ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N), γ.extend t ∈ U j) :
    cint f γ = ∑ j ∈ Finset.range N,
      segInt f (γ.extend ((j : ℝ) / N)) (γ.extend (((j : ℝ) + 1) / N)) := by
  obtain ⟨⟨S, hS, hd⟩, hint⟩ := hγ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hfγ : ContinuousOn (fun t => f (γ.extend t)) [[0, 1]] :=
    (hfD.comp_continuous γ.continuous_extend (pathExtend_mem hγD)).continuousOn
  have hgint : IntervalIntegrable (fun t => f (γ.extend t) * derivWithin γ.extend I t)
      volume 0 1 := hint.continuousOn_mul hfγ
  have hmemN : ∀ k : ℕ, k ≤ N → ((k : ℝ) / N) ∈ [[(0 : ℝ), 1]] := by
    intro k hk
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨by positivity, (div_le_iff₀ hNr).mpr (by rw [one_mul]; exact_mod_cast hk)⟩
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => f (γ.extend t) * derivWithin γ.extend I t) (a := fun k : ℕ => (k : ℝ) / N)
    (n := N) (fun k hk => hgint.mono_set
      (Set.uIcc_subset_uIcc (hmemN k hk.le) (hmemN (k + 1) (Nat.succ_le_of_lt hk))))
  simp only [Nat.cast_zero, zero_div, div_self hNr.ne', Nat.cast_add, Nat.cast_one] at hsplit
  rw [cint_eq_integral, ← hsplit]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjN := Finset.mem_range.mp hj
  obtain ⟨F, hF, -⟩ := cor_3_3_5 (hUc j) (hUo j) (hfU j)
  have hle : (j : ℝ) / N ≤ ((j : ℝ) + 1) / N := (div_le_div_iff_of_pos_right hNr).mpr (by linarith)
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
  have hj1 : ((j : ℝ) + 1) / N ≤ 1 :=
    (div_le_iff₀ hNr).mpr (by rw [one_mul]; exact_mod_cast Nat.succ_le_of_lt hjN)
  have hm1 : ((j : ℝ) + 1) / N ∈ [[(0 : ℝ), 1]] := by
    have := hmemN (j + 1) (Nat.succ_le_of_lt hjN)
    push_cast at this
    exact this
  have key := integral_eq_of_hasDerivAt_off_countable_of_le (F ∘ γ.extend)
    (fun t => f (γ.extend t) * derivWithin γ.extend I t) hle hS.countable ?_ ?_
    (hgint.mono_set (Set.uIcc_subset_uIcc (hmemN j hjN.le) hm1))
  · rw [key, cint_segment (hUc j) (hfU j) hF (hγU j hjN _ (left_mem_Icc.2 hle))
      (hγU j hjN _ (right_mem_Icc.2 hle))]
    rfl
  · intro t ht
    exact ((hF _ (hγU j hjN t ht)).continuousAt.comp
      γ.continuous_extend.continuousAt).continuousWithinAt
  · intro t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
    have hI : I ∈ 𝓝 t := Icc_mem_nhds ht01.1 ht01.2
    show HasDerivAt (F ∘ γ.extend) (f (γ.extend t) * derivWithin γ.extend I t) t
    rw [derivWithin_of_mem_nhds hI]
    exact (hF _ (hγU j hjN t (Ioo_subset_Icc_self ht.1))).comp t (hd t ⟨ht01, ht.2⟩).hasDerivAt

/-- [0, 1] 上的截断：ℝ → I。 -/
noncomputable def ptI (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x

lemma dist_ptI (x y : ℝ) : dist (ptI x) (ptI y) ≤ |x - y| := by
  have := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul x y
  simpa [ptI, Real.dist_eq] using this

lemma ptI_zero : ptI 0 = 0 := Subtype.ext (by simp [ptI])

lemma ptI_one : ptI 1 = 1 := Subtype.ext (by simp [ptI])

/-- 定理 3.7.2（同伦不变性）：若 f 在开集 D 内解析，分段光滑路径 γ₀、γ₁ 在 D 内固定端点
（连续）同伦，则 ∫_{γ₀} f = ∫_{γ₁} f。 -/
theorem thm_3_7_2 {D : Set ℂ} (hDo : IsOpen D) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    {p q : ℂ} {γ₀ γ₁ : Path p q} (hγ₀ : IsPiecewiseSmooth γ₀) (hγ₁ : IsPiecewiseSmooth γ₁)
    (H : γ₀.Homotopy γ₁) (hHD : ∀ x, H x ∈ D) : cint f γ₀ = cint f γ₁ := by
  -- ε：像的 ε-邻域在 D 内
  have hK : IsCompact (range H) := isCompact_range (map_continuous H)
  obtain ⟨ε, hε, hεD⟩ := hK.exists_thickening_subset_open hDo (range_subset_iff.mpr hHD)
  have hball : ∀ x, ball (H x) ε ⊆ D := fun x =>
    (ball_subset_thickening (mem_range_self x) ε).trans hεD
  -- δ：一致连续；N：1/N < δ
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (map_continuous H)) ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = n + 1 := ⟨_, rfl⟩
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNδ : 1 / (N : ℝ) < δ := by rw [hNdef]; push_cast; exact hn
  -- 相距不超过 1/N 的格点被映入同一圆盘
  have hnear : ∀ r r' s s' : ℝ, |r - r'| ≤ 1 / N → |s - s'| ≤ 1 / N →
      H (ptI r, ptI s) ∈ ball (H (ptI r', ptI s')) ε := by
    intro r r' s s' h1 h2
    rw [mem_ball]
    apply hUC
    rw [Prod.dist_eq]
    exact max_lt ((dist_ptI r r').trans_lt (h1.trans_lt hNδ))
      ((dist_ptI s s').trans_lt (h2.trans_lt hNδ))
  have hstep : ∀ x : ℝ, |(x + 1) / N - x / N| = 1 / N := fun x => by
    rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
  have hstep' : ∀ x : ℝ, |x / N - (x + 1) / N| = 1 / N := fun x => by
    rw [abs_sub_comm]; exact hstep x
  have hzero : ∀ x : ℝ, |x - x| ≤ 1 / N := fun x => by rw [sub_self, abs_zero]; positivity
  -- 每个圆盘上有原函数
  have hprim : ∀ x, ∃ F : ℂ → ℂ, ∀ z ∈ ball (H x) ε, HasDerivAt F (f z) z := fun x => by
    obtain ⟨F, hF, -⟩ := cor_3_3_5 (convex_ball _ _) isOpen_ball (hf.mono (hball x))
    exact ⟨F, hF⟩
  have hseg_self : ∀ x, segInt f (H x) (H x) = 0 := fun x => by
    obtain ⟨F, hF⟩ := hprim x
    rw [cint_segment (convex_ball _ _) (hf.mono (hball x)) hF (mem_ball_self hε)
      (mem_ball_self hε), sub_self]
  have hpp : segInt f p p = 0 := by
    have := hseg_self (0, 0)
    rwa [H.source] at this
  have hqq : segInt f q q = 0 := by
    have := hseg_self (0, 1)
    rwa [H.target] at this
  -- S(r)：第 r 行折线上的积分
  obtain ⟨Srow, hSrow⟩ : ∃ Srow : ℝ → ℂ, Srow = fun r => ∑ j ∈ Finset.range N,
      segInt f (H (ptI r, ptI ((j : ℝ) / N))) (H (ptI r, ptI (((j : ℝ) + 1) / N))) :=
    ⟨_, rfl⟩
  -- 相邻两行相等
  have hrow : ∀ i : ℕ, Srow ((i : ℝ) / N) = Srow (((i : ℝ) + 1) / N) := by
    intro i
    set r : ℝ := (i : ℝ) / N
    set r' : ℝ := ((i : ℝ) + 1) / N
    have hrr : |r - r'| ≤ 1 / N := (hstep' (i : ℝ)).le
    have hr'r : |r' - r| ≤ 1 / N := (hstep (i : ℝ)).le
    obtain ⟨R, hR⟩ : ∃ R : ℕ → ℂ, R = fun j : ℕ => segInt f (H (ptI r, ptI ((j : ℝ) / N)))
        (H (ptI r', ptI ((j : ℝ) / N))) := ⟨_, rfl⟩
    have hsq : ∀ j : ℕ,
        segInt f (H (ptI r, ptI ((j : ℝ) / N))) (H (ptI r, ptI (((j : ℝ) + 1) / N)))
        - segInt f (H (ptI r', ptI ((j : ℝ) / N))) (H (ptI r', ptI (((j : ℝ) + 1) / N)))
        = R j - R (j + 1) := by
      intro j
      obtain ⟨F, hF⟩ := hprim (ptI r, ptI ((j : ℝ) / N))
      have hc := hf.mono (hball (ptI r, ptI ((j : ℝ) / N)))
      have m1 := hnear r r ((j : ℝ) / N) ((j : ℝ) / N) (hzero r) (hzero _)
      have m2 := hnear r r (((j : ℝ) + 1) / N) ((j : ℝ) / N) (hzero r) (hstep _).le
      have m3 := hnear r' r ((j : ℝ) / N) ((j : ℝ) / N) hr'r (hzero _)
      have m4 := hnear r' r (((j : ℝ) + 1) / N) ((j : ℝ) / N) hr'r (hstep _).le
      have e1 : R (j + 1) = segInt f (H (ptI r, ptI (((j : ℝ) + 1) / N)))
          (H (ptI r', ptI (((j : ℝ) + 1) / N))) := by rw [hR]; simp only [Nat.cast_add, Nat.cast_one]
      rw [e1, hR]
      simp only
      rw [cint_segment (convex_ball _ _) hc hF m1 m2, cint_segment (convex_ball _ _) hc hF m3 m4,
        cint_segment (convex_ball _ _) hc hF m1 m3, cint_segment (convex_ball _ _) hc hF m2 m4]
      ring
    have hR0 : R 0 = 0 := by
      rw [hR]
      simp only [Nat.cast_zero, zero_div, ptI_zero, H.source]
      exact hpp
    have hRN : R N = 0 := by
      rw [hR]
      simp only [div_self hNr.ne', ptI_one, H.target]
      exact hqq
    have hdiff : Srow r - Srow r' = 0 := by
      rw [hSrow]
      simp only
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => hsq j,
        Finset.sum_range_sub', hR0, hRN, sub_zero]
    exact sub_eq_zero.mp hdiff
  have hall : ∀ i : ℕ, Srow 0 = Srow ((i : ℝ) / N) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [ih, hrow i, Nat.cast_succ]
  -- γ₀ 与第 0 行、γ₁ 与第 N 行
  have hext0 : ∀ x : ℝ, γ₀.extend x = H (ptI 0, ptI x) := fun x => by
    rw [ptI_zero, H.apply_zero]
    rfl
  have hext1 : ∀ x : ℝ, γ₁.extend x = H (ptI 1, ptI x) := fun x => by
    rw [ptI_one, H.apply_one]
    rfl
  have hpiece : ∀ (r : ℝ) (j : ℕ) (t : ℝ), t ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) →
      H (ptI r, ptI t) ∈ ball (H (ptI r, ptI ((j : ℝ) / N))) ε := by
    intro r j t ht
    refine hnear r r t _ (hzero r) ?_
    have : ((j : ℝ) + 1) / N = (j : ℝ) / N + 1 / N := by ring
    have hpos : (0 : ℝ) < 1 / N := by positivity
    rw [abs_le]
    exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have h0 : cint f γ₀ = Srow 0 := by
    rw [cint_eq_sum_segment hf.continuousOn (U := fun j : ℕ => ball (H (ptI 0, ptI ((j : ℝ) / N))) ε)
      (fun _ => convex_ball _ _) (fun _ => isOpen_ball) (fun _ => hf.mono (hball _)) hN hγ₀
      (fun t => by have := hHD (0, t); rwa [H.apply_zero] at this)
      (fun j _ t ht => by rw [hext0]; exact hpiece 0 j t ht), hSrow]
    simp only [hext0]
  have h1 : cint f γ₁ = Srow 1 := by
    rw [cint_eq_sum_segment hf.continuousOn (U := fun j : ℕ => ball (H (ptI 1, ptI ((j : ℝ) / N))) ε)
      (fun _ => convex_ball _ _) (fun _ => isOpen_ball) (fun _ => hf.mono (hball _)) hN hγ₁
      (fun t => by have := hHD (1, t); rwa [H.apply_one] at this)
      (fun j _ t ht => by rw [hext1]; exact hpiece 1 j t ht), hSrow]
    simp only [hext1]
  rw [h0, h1, hall N, div_self hNr.ne']

end Homotopy

end BookTheorems.Ch03
