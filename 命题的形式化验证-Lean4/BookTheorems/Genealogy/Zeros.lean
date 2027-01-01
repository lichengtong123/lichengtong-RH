import BookTheorems.Genealogy.Labels
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Formula
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Contour
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Argument
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannXi
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Hadamard
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Contour.Argument.Variation

/-!
# 谱系图中关于零点计数的标注：L21、L22、L27、L29 与节点 N20、N27

这几条依赖 Tau Ceti（https://github.com/TauCetiProject/TauCeti ，Apache 2.0），其中已有 ξ 的 Hadamard
乘积、辐角原理计数与 Riemann–von Mangoldt 公式。这里的定义只用 mathlib 的 ζ 与零点阶数写出，与书中
一致；再证明它们与 Tau Ceti 的对象相等，从而把其定理转述成书中的形式。
-/

open Complex TauCeti.LFunctions

namespace BookTheorems.Genealogy

/-! ### 非平凡零点与 N(T)、N₀(T) 的定义 -/

/-- 非平凡零点的集合：ζ(ρ) = 0 且 0 < Re ρ < 1。 -/
def ntZeros : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- N20　零点计数函数 N(T)：满足 0 < Im ρ ≤ T 的非平凡零点个数，按重数计。（§11.2） -/
noncomputable def NT (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ ntZeros ∧ 0 < ρ.im ∧ ρ.im ≤ T}, analyticOrderNatAt riemannZeta ρ

/-- N20　临界线上的零点计数函数 N₀(T)：N(T) 所计零点中满足 Re ρ = ½ 者的个数，按重数计。（§11.2） -/
noncomputable def N0T (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ ntZeros ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ ρ.re = 1 / 2},
    analyticOrderNatAt riemannZeta ρ

/-! ### 与 Tau Ceti 的对象对照 -/

theorem xi_eq_riemannXi (s : ℂ) : xi s = riemannXi s := (riemannXi_def s).symm

theorem xi_fun_eq : xi = riemannXi := funext xi_eq_riemannXi

/-- 非平凡零点恰是 Tau Ceti 中重数不为零的点。 -/
theorem mem_ntZeros_iff {ρ : ℂ} : ρ ∈ ntZeros ↔ zetaZeroMult ρ ≠ 0 := by
  rw [zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero]
  constructor
  · intro h
    exact zetaEntireCompletion_eq_zero_iff.mpr ⟨h.1, h.2.1⟩
  · intro h
    have hre := re_mem_Ioo_of_zetaEntireCompletion_eq_zero h
    exact ⟨(zetaEntireCompletion_eq_zero_iff.mp h).1, hre.1, hre.2⟩

theorem mem_ntZeros_of_xi_eq_zero {s : ℂ} (h : xi s = 0) : s ∈ ntZeros := by
  rw [mem_ntZeros_iff, zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero,
    ← two_mul_riemannXi, ← xi_eq_riemannXi, h, mul_zero]

theorem order_eq_zetaZeroMult {ρ : ℂ} (h : ρ ∈ ntZeros) :
    analyticOrderNatAt riemannZeta ρ = zetaZeroMult ρ :=
  (zetaZeroMult_eq_analyticOrderNatAt_riemannZeta (Gammaℝ_ne_zero_of_re_pos h.2.1)).symm

theorem NT_eq_zeroCountingFunction (T : ℝ) : NT T = riemannZetaData.zeroCountingFunction T := by
  have h1 : NT T = ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ ntZeros ∧ 0 < ρ.im ∧ ρ.im ≤ T}, zetaZeroMult ρ := by
    unfold NT
    exact finsum_mem_congr rfl fun ρ hρ => order_eq_zetaZeroMult hρ.1
  have h2 : riemannZetaData.zeroCountingFunction T
      = ∑ᶠ ρ ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Ioc (0 : ℝ) T, zetaZeroMult ρ := by
    rw [AnalyticLFunctionData.zeroCountingFunction_def, TauCeti.zeroCount_def]
    exact finsum_mem_congr rfl fun ρ _ => by rw [zetaZeroMult_def, riemannZetaData_completed]
  rw [h1, h2]
  refine finsum_mem_inter_support_eq' _ _ _ fun ρ hρ => ?_
  have hz : ρ ∈ ntZeros := mem_ntZeros_iff.mpr (Function.mem_support.mp hρ)
  rw [mem_reProdIm]
  exact ⟨fun h => ⟨⟨hz.2.1.le, hz.2.2.le⟩, h.2⟩, fun h => ⟨hz, h.2⟩⟩

/-! ### L27：Riemann–von Mangoldt 公式 -/

/-- L27　Riemann–von Mangoldt 公式：N(T) = (T/2π) log(T/2πe) + O(log T)，
即误差的绝对值不超过 C log T（T ≥ 2）。（定理 11.2.1） -/
theorem L27_riemann_von_mangoldt :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      |(NT T : ℝ) - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))|
        ≤ C * Real.log T := by
  obtain ⟨C, hC⟩ := riemannVonMangoldt
  refine ⟨C, fun T hT => ?_⟩
  rw [NT_eq_zeroCountingFunction]
  exact hC T hT

/-! ### L29：RH 的计数表述 -/

/-- L29　RH 的计数表述：RH 成立，当且仅当 N₀(T) = N(T) 对一切 T > 0 成立。（§11.2） -/
theorem L29_RH_iff_N0T_eq_NT : RiemannHypothesis ↔ ∀ T : ℝ, 0 < T → N0T T = NT T := by
  constructor
  · -- RH ⇒ 两个和式的求和范围相同
    intro hRH T _
    have hre := riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mp hRH
    unfold N0T NT
    refine finsum_mem_congr (Set.ext fun ρ => ?_) fun _ _ => rfl
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
      fun h => ⟨h.1, h.2.1, h.2.2, hre ρ (mem_ntZeros_iff.mp h.1)⟩⟩
  · intro hN
    -- 先证上半平面的零点都在临界线上
    have upper : ∀ ρ : ℂ, zetaZeroMult ρ ≠ 0 → 0 < ρ.im → ρ.re = 1 / 2 := by
      intro ρ hρ him
      by_contra hne
      have hbdd : Bornology.IsBounded (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) ρ.im) :=
        (isCompact_Icc.reProdIm isCompact_Icc).isBounded
      have hfin := hbdd.finite_inter_support_zetaZeroMult
      have hmem : ∀ z : ℂ, z ∈ ntZeros → 0 < z.im → z.im ≤ ρ.im → z ∈ hfin.toFinset := by
        intro z hz h1 h2
        rw [Set.Finite.mem_toFinset]
        exact ⟨mem_reProdIm.mpr ⟨⟨hz.2.1.le, hz.2.2.le⟩, ⟨h1.le, h2⟩⟩, mem_ntZeros_iff.mp hz⟩
      have hzero : ∀ z ∈ hfin.toFinset, z ∈ ntZeros ∧ 0 < z.im ∧ z.im ≤ ρ.im := by
        intro z hz
        rw [Set.Finite.mem_toFinset] at hz
        have hm : zetaZeroMult z ≠ 0 := hz.2
        have hb := (mem_reProdIm.mp hz.1).2
        refine ⟨mem_ntZeros_iff.mpr hm, lt_of_le_of_ne hb.1 fun h0 => ?_, hb.2⟩
        exact zetaEntireCompletion_ne_zero_of_im_eq_zero h0.symm
          (zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mp hm)
      -- 把 N(T)、N₀(T)（T = Im ρ）写成有限和
      have h1 : NT ρ.im = ∑ z ∈ hfin.toFinset, analyticOrderNatAt riemannZeta z := by
        unfold NT
        exact finsum_mem_eq_sum_of_subset _ (fun z hz => hmem z hz.1.1 hz.1.2.1 hz.1.2.2)
          fun z hz => hzero z (Finset.mem_coe.mp hz)
      classical
      have h2 : N0T ρ.im
          = ∑ z ∈ hfin.toFinset with z.re = 1 / 2, analyticOrderNatAt riemannZeta z := by
        unfold N0T
        refine finsum_mem_eq_sum_of_subset _ (fun z hz => ?_) fun z hz => ?_
        · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨hmem z hz.1.1 hz.1.2.1 hz.1.2.2.1, hz.1.2.2.2⟩)
        · have h := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
          have h' := hzero z h.1
          exact ⟨h'.1, h'.2.1, h'.2.2, h.2⟩
      -- 两和相等，故不在临界线上的零点的重数之和为零，与 ρ 矛盾
      have h3 : (∑ z ∈ hfin.toFinset with z.re = 1 / 2, analyticOrderNatAt riemannZeta z)
          + (∑ z ∈ hfin.toFinset with ¬ z.re = 1 / 2, analyticOrderNatAt riemannZeta z)
          = ∑ z ∈ hfin.toFinset, analyticOrderNatAt riemannZeta z :=
        Finset.sum_filter_add_sum_filter_not _ _ _
      rw [← h2, ← h1, hN ρ.im him] at h3
      have h5 : ∑ z ∈ hfin.toFinset with ¬ z.re = 1 / 2, analyticOrderNatAt riemannZeta z = 0 :=
        Nat.add_eq_left.mp h3
      have hnt : ρ ∈ ntZeros := mem_ntZeros_iff.mpr hρ
      have h6 := Finset.sum_eq_zero_iff.mp h5 ρ
        (Finset.mem_filter.mpr ⟨hmem ρ hnt him le_rfl, hne⟩)
      rw [order_eq_zetaZeroMult hnt] at h6
      exact hρ h6
    -- 下半平面用共轭对称；实轴上没有非平凡零点
    refine riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mpr fun ρ hρ => ?_
    rcases lt_trichotomy ρ.im 0 with h | h | h
    · have hc : zetaZeroMult (starRingEnd ℂ ρ) ≠ 0 := by rwa [zetaZeroMult_conj]
      have hc' := upper _ hc (by rw [conj_im]; linarith)
      rwa [conj_re] at hc'
    · exact absurd (zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mp hρ)
        (zetaEntireCompletion_ne_zero_of_im_eq_zero h)
    · exact upper ρ hρ h

/-! ### L21：由辐角原理计数零点 -/

/-- 折线 L：2 → 2 + iT → ½ + iT，参数 t ∈ [0, 2]，t = 1 时在拐点 2 + iT。（§11.2 的证明） -/
noncomputable def pathL (T t : ℝ) : ℂ :=
  if t ≤ 1 then 2 + t * T * I else 2 - 3 / 2 * (t - 1) + T * I

theorem pathL_eq (T t : ℝ) : pathL T t = riemannZetaSPath T t := (riemannZetaSPath_def T t).symm

/-- θ 是 ξ 沿折线 L 的连续辐角：θ 在 [0, 2] 上连续，且 ξ = |ξ| e^{iθ}。 -/
def IsArgXiAlongL (T : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Set.Icc 0 2) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 2, xi (pathL T t) = ‖xi (pathL T t)‖ * exp (I * θ t)

/-- T 不是零点纵坐标时，ξ 在折线 L 上不为零。 -/
theorem xi_pathL_ne_zero {T : ℝ} (hT : ∀ ρ ∈ ntZeros, ρ.im ≠ T) (t : ℝ) :
    xi (pathL T t) ≠ 0 := by
  intro h
  have hz := mem_ntZeros_of_xi_eq_zero h
  by_cases ht : t ≤ 1
  · have hre : (pathL T t).re = 2 := by simp [pathL, ht]
    have hlt := hz.2.2
    rw [hre] at hlt
    norm_num at hlt
  · exact hT _ hz (by simp [pathL, ht])

/-- L21　由辐角原理计数零点：T ≥ 0 不是零点纵坐标时，N(T) = (1/π) Δ_L arg ξ(s)。
这里 Δ_L arg ξ 是 ξ 沿折线 L 的连续辐角 θ 的改变量 θ(2) − θ(0)；这样的 θ 存在，且改变量与 θ 的
取法无关。（§11.2，定理 11.2.1 证明的第一步；辐角原理为定理 3.5.6） -/
theorem L21_argument_principle {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ ρ ∈ ntZeros, ρ.im ≠ T) :
    (∃ θ : ℝ → ℝ, IsArgXiAlongL T θ) ∧
      ∀ θ : ℝ → ℝ, IsArgXiAlongL T θ → (NT T : ℝ) = 1 / Real.pi * (θ 2 - θ 0) := by
  have hx : ∀ t, xi (pathL T t) = riemannXi (riemannZetaSPath T t) := fun t => by
    rw [xi_eq_riemannXi, pathL_eq]
  have hne : ∀ t, riemannXi (riemannZetaSPath T t) ≠ 0 := fun t => by
    rw [← hx]
    exact xi_pathL_ne_zero hT t
  have hu : Set.uIcc (0 : ℝ) 2 = Set.Icc 0 2 := Set.uIcc_of_le zero_le_two
  have hp := isPiecewiseC1On_riemannZetaSPath T
  constructor
  · have hpc : ContinuousOn (riemannZetaSPath T) (Set.Icc 0 2) := by
      rw [← hu]
      exact hp.continuousOn
    have hc : ContinuousOn (fun t => riemannXi (riemannZetaSPath T t)) (Set.Icc 0 2) :=
      differentiable_riemannXi.continuous.comp_continuousOn hpc
    obtain ⟨θ, hθ, hlift⟩ :=
      TauCeti.Contour.exists_continuousOn_eq_norm_mul_exp hc fun t _ => hne t
    exact ⟨θ, hθ, fun t ht => by rw [hx]; exact hlift t ht⟩
  · rintro θ ⟨hθ, hlift⟩
    have hint := AbsolutelyContinuousOnInterval.integral_deriv_smul_logDeriv_eq_log_norm_add_I_mul_sub
      (h := riemannXi) (θ := θ) hp.absolutelyContinuousOnInterval
      (fun t _ => differentiable_riemannXi.analyticAt _) (fun t _ => hne t)
      (by rw [hu]; exact hθ)
      (fun t ht => by
        rw [hu] at ht
        have h := hlift t ht
        rw [hx] at h
        exact h)
    have havoid : ∀ σ ∈ Set.Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0 := by
      intro σ hσ h0
      have hre : ((σ : ℂ) + T * I).re = σ := by simp
      have him : ((σ : ℂ) + T * I).im = T := by simp
      refine hT _ ⟨h0, ?_, ?_⟩ him
      · rw [hre]
        linarith [hσ.1]
      · rw [hre]
        exact hσ.2
    have key := pi_mul_zeroCountingFunction_eq_im_integral_logDeriv_zetaEntireCompletion hT0 havoid
    rw [← logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion, hint,
      ← NT_eq_zeroCountingFunction] at key
    simp only [add_im, mul_im, ofReal_im, ofReal_re, I_re, I_im, zero_mul, one_mul,
      zero_add] at key
    rw [← key, one_div, inv_mul_cancel_left₀ Real.pi_ne_zero]

/-! ### L22、N27：Hadamard 乘积 -/

/-- L22　Hadamard 乘积：ξ(s) = ξ(0) e^{b₀ s} ∏_ρ (1 − s/ρ) e^{s/ρ}，b₀ = ξ′(0)/ξ(0)，
ρ 跑遍非平凡零点，按重数计；乘积绝对收敛（`Multipliable`）。（定理 10.3.1） -/
theorem L22_hadamard (s : ℂ) :
    Multipliable (fun ρ : ntZeros =>
        ((1 - s / (ρ : ℂ)) * exp (s / (ρ : ℂ))) ^ analyticOrderNatAt riemannZeta (ρ : ℂ)) ∧
      xi s = xi 0 * exp (deriv xi 0 / xi 0 * s) *
        ∏' ρ : ntZeros,
          ((1 - s / (ρ : ℂ)) * exp (s / (ρ : ℂ))) ^ analyticOrderNatAt riemannZeta (ρ : ℂ) := by
  obtain ⟨a, b, ha, hb, h⟩ := zetaEntireCompletion_hadamard
  obtain ⟨hm, he⟩ := h s
  simp only [← zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion] at hm he
  set F : ℂ → ℂ := fun ρ => weierstrassFactor 1 (ρ⁻¹ * s) ^ zetaZeroMult ρ
  have hG : (fun ρ : ntZeros =>
      ((1 - s / (ρ : ℂ)) * exp (s / (ρ : ℂ))) ^ analyticOrderNatAt riemannZeta (ρ : ℂ))
      = F ∘ Subtype.val := by
    funext ρ
    show _ = weierstrassFactor 1 ((ρ : ℂ)⁻¹ * s) ^ zetaZeroMult (ρ : ℂ)
    rw [weierstrassFactor_one_left, order_eq_zetaZeroMult ρ.2, div_eq_inv_mul]
  -- 集合 ntZeros 以外重数为零，因子等于 1
  have hone : ∀ ρ : ℂ, ρ ∉ Set.range (Subtype.val : ntZeros → ℂ) → F ρ = 1 := by
    intro ρ hρ
    have h0 : zetaZeroMult ρ = 0 := by
      by_contra hne
      exact hρ ⟨⟨ρ, mem_ntZeros_iff.mpr hne⟩, rfl⟩
    show weierstrassFactor 1 (ρ⁻¹ * s) ^ zetaZeroMult ρ = 1
    rw [h0, pow_zero]
  have hsupp : Function.mulSupport F ⊆ Set.range (Subtype.val : ntZeros → ℂ) := by
    intro ρ hρ
    by_contra hn
    exact (Function.mem_mulSupport.mp hρ) (hone ρ hn)
  have hprod : tprod (F ∘ (Subtype.val : ntZeros → ℂ)) = ∏' ρ : ℂ, F ρ :=
    Subtype.val_injective.tprod_eq hsupp
  rw [hG]
  refine ⟨(Subtype.val_injective.multipliable_iff hone).mpr hm, ?_⟩
  rw [hprod]
  have hb' : b = deriv xi 0 / xi 0 := by
    rw [hb, ← logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion, ← xi_fun_eq, logDeriv_apply]
  rw [exp_add, ha, hb', ← two_mul_riemannXi, ← two_mul_riemannXi, ← xi_eq_riemannXi,
    ← xi_eq_riemannXi] at he
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  rw [he]
  ring

/-- L22　常数：ξ(0) = ½。 -/
theorem L22_xi_zero : xi 0 = 1 / 2 := BookExamples.Xi.xi_zero

end BookTheorems.Genealogy
