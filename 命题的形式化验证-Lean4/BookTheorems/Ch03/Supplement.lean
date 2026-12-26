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

end BookTheorems.Ch03
