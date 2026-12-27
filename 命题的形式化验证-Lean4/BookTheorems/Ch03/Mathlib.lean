import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# 第 3 章　复分析基础：直接引用 Mathlib（A 类）

证明直接引用 mathlib。
-/

open Filter Topology Set

namespace BookTheorems.Ch03

/-- 定理 3.2.5（恒等定理）：设 D 连通，f 在 D 内解析。若零点集 {z ∈ D : f(z) = 0}
在 D 内有聚点 z₀，则 f ≡ 0 于 D。

`AccPt z₀ (𝓟 Z)` 即“z₀ 是集合 Z 的聚点”。书中 D 是区域（连通开集），
这里只需 D 连通。 -/
theorem thm_3_2_5 {D : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hD : IsPreconnected D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hacc : AccPt z₀ (𝓟 {z ∈ D | f z = 0})) : EqOn f 0 D := by
  refine hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hD hz₀ ?_
  exact (accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz => hz.2

/-- 定理 3.2.5 的等价形式：若 f, g 在连通的 D 内解析，且在集合 E 上 f = g，
E 有聚点 z₀ ∈ D，则 f ≡ g 于 D。

书中还要求 E ⊆ D；证明用不到这一条，所以略去。 -/
theorem thm_3_2_5' {D E : Set ℂ} {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    (hg : AnalyticOnNhd ℂ g D) (hD : IsPreconnected D) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hfg : EqOn f g E) (hacc : AccPt z₀ (𝓟 E)) : EqOn f g D :=
  hf.eqOn_of_preconnected_of_frequently_eq hg hD hz₀
    ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ hz => hfg hz)

/-- 定理 3.3.6（全纯函数项级数，内闭一致收敛）：设 D 为区域，f_n 在 D 内解析。
若部分和 ∑_{n<N} f_n 在 D 的每个紧集上一致收敛到 F，则 F 在 D 内解析，
且导数的部分和 ∑_{n<N} f_n′ 在 D 的每个紧集上一致收敛到 F′，即 F′ = ∑ f_n′。

书中级数从 n = 1 开始，这里从 n = 0 开始，没有实质差别。 -/
theorem thm_3_3_6 {D : Set ℂ} (hD : IsOpen D) {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) D)
    (hconv : ∀ K ⊆ D, IsCompact K →
      TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, f n z) F atTop K) :
    DifferentiableOn ℂ F D ∧
      ∀ K ⊆ D, IsCompact K →
        TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, deriv (f n) z) (deriv F) atTop K := by
  -- 对开集，“每个紧集上一致收敛”等价于局部一致收敛。
  have hloc : TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N, f n z) F atTop D :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mpr hconv
  have hdiff : ∀ᶠ N in atTop,
      DifferentiableOn ℂ (fun z => ∑ n ∈ Finset.range N, f n z) D :=
    Eventually.of_forall fun N => by
      simpa only [Finset.sum_fn] using DifferentiableOn.sum fun n _ => hf n
  refine ⟨hloc.differentiableOn hdiff hD, ?_⟩
  -- mathlib（Weierstrass）：导数也局部一致收敛。
  have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp (hloc.deriv hdiff hD)
  intro K hK hKc
  refine (h K hK hKc).congr (Eventually.of_forall fun N z hz => ?_)
  -- 有限和的导数等于导数的和。
  simp only [Function.comp_apply]
  exact deriv_fun_sum fun n _ => (hf n).differentiableAt (hD.mem_nhds (hK hz))

end BookTheorems.Ch03
