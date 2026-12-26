import BookExamples.S4b_CriticalStrip
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.MellinTransform

/-!
# 第 9 章　ζ(s) 的函数方程与 Re s = 1 上无零点：补充证明（A′ 类）

推论 9.6.3 的证明已在本仓库例题 8（`BookExamples/S4b_CriticalStrip.lean`）中完成，
这里按书中编号整理出来。
-/

open Complex

namespace BookTheorems.Ch09

/-- 推论 9.6.3（非平凡零点位于开带）之一：ζ 在直线 Re s = 0 上无零点（包括 s = 0）。

由例题 8：Re s ≤ 0 处的零点只能是平凡零点 −2, −4, …，而它们的实部小于 0。 -/
theorem cor_9_6_3_re_zero (t : ℝ) : riemannZeta (t * I) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := BookExamples.CriticalStrip.trivial_of_re_nonpos h (by simp)
  have hre := congrArg Complex.re hn
  norm_num at hre
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- 推论 9.6.3 之二：全部非平凡零点 ρ（ζ(ρ) = 0 且 ρ 不是 −2, −4, …）满足 0 < Re ρ < 1。 -/
theorem cor_9_6_3 {ρ : ℂ} (hz : riemannZeta ρ = 0) (hnt : ¬∃ n : ℕ, ρ = -2 * (n + 1)) :
    0 < ρ.re ∧ ρ.re < 1 :=
  BookExamples.CriticalStrip.mem_criticalStrip hz hnt

/-! ## 定理 9.4.1（ζ 的积分解析延拓形式）

mathlib 用“函数方程对”（`WeakFEPair`）构造完备 ζ：Λ₀ 定义为一个修正函数 `f_modif` 的
Mellin 变换，它在 (1, ∞) 上是 f − f₀，在 (0, 1) 上是 f − ε x^{−k} g₀。
下面先对一般的函数方程对证明 Λ₀ 可以拆成 (1, ∞) 上的两个积分（在 (0, 1) 上作 x ↦ 1/x 换元），
再代入 ζ 的情形：f = g = θ = 1 + 2ω，k = 1/2，ε = 1，f₀ = g₀ = 1，即得书中的公式。 -/

open Set MeasureTheory Filter

section FEPair

variable (P : WeakFEPair ℂ)

lemma notMem_Ioo_zero_one {t : ℝ} (h : 1 ≤ t) : t ∉ Ioo (0 : ℝ) 1 :=
  fun hm => absurd hm.2 (not_lt.mpr h)

lemma f_modif_one : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]

/-- (1, ∞) 上的 Mellin 积分收敛。 -/
lemma integrableOn_Ioi_one (s : ℂ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • (P.f x - P.f₀)) (Ioi 1) := by
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  refine (hconv.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem ht,
    indicator_of_notMem (notMem_Ioo_zero_one (le_of_lt (mem_Ioi.mp ht))), add_zero]

/-- Λ₀(s) = ∫_1^∞ x^{s−1} (f(x) − f₀) dx + ∫_1^∞ x^{−s−1} ε x^k (g(x) − g₀) dx。 -/
lemma Λ₀_eq_integral (s : ℂ) :
    P.Λ₀ s = (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) • (P.f x - P.f₀))
      + ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) • ((P.ε * ((x ^ P.k : ℝ) : ℂ)) • (P.g x - P.g₀)) := by
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  set u : ℝ → ℂ := fun t => (t : ℂ) ^ (s - 1) • P.f_modif t with hu
  -- 在 (0, ∞) 上 u = 1_{(1,∞)} u + 1_{(0,1)} u（x = 1 处 f_modif 为 0）
  have hsplit : ∀ t ∈ Ioi (0 : ℝ), u t = (Ioi 1).indicator u t + (Ioo 0 1).indicator u t := by
    intro t ht
    rcases lt_trichotomy t 1 with h | rfl | h
    · rw [indicator_of_notMem (notMem_Ioi.mpr h.le), indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht, h⟩), zero_add]
    · simp [hu, f_modif_one P]
    · rw [indicator_of_mem (mem_Ioi.mpr h), indicator_of_notMem (notMem_Ioo_zero_one h.le), add_zero]
  have e0 : P.Λ₀ s = ∫ t in Ioi (0 : ℝ), u t := rfl
  rw [e0, setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_add (hconv.indicator measurableSet_Ioi) (hconv.indicator measurableSet_Ioo),
    setIntegral_indicator measurableSet_Ioi, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one), inter_eq_right.mpr Ioo_subset_Ioi_self]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hu, WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem ht,
      indicator_of_notMem (notMem_Ioo_zero_one (le_of_lt (mem_Ioi.mp ht))), add_zero]
  · -- (0, 1) 上作 x ↦ 1/x 换元
    set F : ℝ → ℂ :=
      (Ioi 1).indicator (fun y => (P.ε * ((y ^ P.k : ℝ) : ℂ)) • (P.g y - P.g₀)) with hF
    have hpt : ∀ t ∈ Ioi (0 : ℝ), (Ioo 0 1).indicator u t = (t : ℂ) ^ (s - 1) • F t⁻¹ := by
      intro t ht
      have ht0 : 0 < t := ht
      rcases lt_or_ge t 1 with h | h
      · have hinv : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr h
        rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht0, h⟩), hF, indicator_of_mem (mem_Ioi.mpr hinv)]
        simp only [hu, WeakFEPair.f_modif, Pi.add_apply,
          indicator_of_notMem (notMem_Ioi.mpr h.le), indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht0, h⟩),
          zero_add]
        congr 1
        have hfe := P.h_feq t⁻¹ (inv_pos.mpr ht0)
        rw [one_div, inv_inv] at hfe
        rw [hfe, Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le, smul_sub]
      · have hn : t ∉ Ioo (0 : ℝ) 1 := fun hm => absurd hm.2 (not_lt.mpr h)
        rw [indicator_of_notMem hn, hF,
          indicator_of_notMem (notMem_Ioi.mpr (inv_le_one_of_one_le₀ h)), smul_zero]
    have hmF : ∀ y ∈ Ioi (0 : ℝ), (y : ℂ) ^ (-s - 1) • F y = (Ioi 1).indicator
        (fun y : ℝ => (y : ℂ) ^ (-s - 1) • ((P.ε * ((y ^ P.k : ℝ) : ℂ)) • (P.g y - P.g₀))) y := by
      intro y _
      by_cases hy : y ∈ Ioi (1 : ℝ)
      · rw [hF, indicator_of_mem hy, indicator_of_mem hy]
      · rw [hF, indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    calc ∫ t in Ioo (0 : ℝ) 1, u t
        = ∫ t in Ioi (0 : ℝ), (Ioo 0 1).indicator u t := by
          rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
      _ = mellin (fun t => F t⁻¹) s := setIntegral_congr_fun measurableSet_Ioi hpt
      _ = mellin F (-s) := mellin_comp_inv F s
      _ = _ := by
          rw [mellin, setIntegral_congr_fun measurableSet_Ioi hmF,
            setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]

end FEPair

open scoped Real
open HurwitzZeta

/-- ω(x) = ∑_{n≥1} e^{−πn²x}。 -/
noncomputable def omega (x : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) ^ 2 * x)

/-- mathlib 的偶核 θ(x) = ∑_{n∈ℤ} e^{−πn²x} 等于 1 + 2ω(x)（x > 0）。 -/
lemma evenKernel_zero_eq {x : ℝ} (hx : 0 < x) : (evenKernel 0 x : ℂ) = 1 + 2 * (omega x : ℂ) := by
  have h : (evenKernel 0 x : ℂ) = jacobiTheta₂ 0 (I * x) := by
    have h0 := cosKernel_def 0 x
    rw [AddCircle.coe_zero, ofReal_zero] at h0
    rw [evenKernel_eq_cosKernel_of_zero, h0]
  have hterm : ∀ n : ℕ, cexp (π * I * ((n : ℂ) + 1) ^ 2 * (I * x))
      = ((Real.exp (-π * ((n : ℝ) + 1) ^ 2 * x) : ℝ) : ℂ) := fun n => by
    rw [ofReal_exp]
    congr 1
    push_cast
    linear_combination (π * ((n : ℂ) + 1) ^ 2 * x) * I_sq
  rw [h, ← jacobiTheta_eq_jacobiTheta₂, jacobiTheta_eq_tsum_nat (by simpa using hx), omega,
    ofReal_tsum]
  simp only [hterm]

/-- 定理 9.4.1（ζ(s) 的积分解析延拓形式）：对 s ∉ {1, 0, −2, −4, …}，
π^{−s/2} Γ(s/2) ζ(s) = 1/(s(s−1)) + ∫_1^∞ (x^{s/2−1} + x^{−(s+1)/2}) ω(x) dx。 -/
theorem thm_9_4_1 {s : ℂ} (hs1 : s ≠ 1) (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    (π : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s
      = 1 / (s * (s - 1))
        + ∫ x in Ioi (1 : ℝ), ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ (-(s + 1) / 2)) * omega x := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hG : Gammaℝ s ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    exact hs n hn
  set P := hurwitzEvenFEPair 0 with hP
  -- (1, ∞) 上 f − f₀ = g − g₀ = 2ω
  have hf : ∀ x ∈ Ioi (1 : ℝ), P.f x - P.f₀ = 2 * (omega x : ℂ) := fun x hx => by
    show ((evenKernel 0 x : ℝ) : ℂ) - (if (0 : UnitAddCircle) = 0 then 1 else 0) = _
    split_ifs with h0
    · rw [evenKernel_zero_eq (zero_lt_one.trans hx)]
      ring
    · exact absurd rfl h0
  have hg : ∀ x ∈ Ioi (1 : ℝ), P.g x - P.g₀ = 2 * (omega x : ℂ) := fun x hx => by
    show ((cosKernel 0 x : ℝ) : ℂ) - 1 = _
    rw [← evenKernel_eq_cosKernel_of_zero, evenKernel_zero_eq (zero_lt_one.trans hx)]
    ring
  have hpow : ∀ x ∈ Ioi (1 : ℝ), (x : ℂ) ^ (-(s / 2) - 1) * ((x ^ P.k : ℝ) : ℂ)
      = (x : ℂ) ^ (-(s + 1) / 2) := fun x hx => by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    rw [ofReal_cpow (zero_lt_one.trans hx).le, ← cpow_add _ _ hx0]
    congr 1
    rw [show P.k = 1 / 2 from rfl]
    push_cast
    ring
  -- 两个积分都收敛
  have hint1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s / 2 - 1) * omega x) (Ioi 1) := by
    refine IntegrableOn.congr_fun ((integrableOn_Ioi_one P (s / 2)).const_mul (1 / 2))
      (fun x hx => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, hf x hx]
    ring
  have hint2 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1) / 2) * omega x) (Ioi 1) := by
    refine IntegrableOn.congr_fun ((integrableOn_Ioi_one P ((1 - s) / 2)).const_mul (1 / 2))
      (fun x hx => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, hf x hx]
    rw [show (1 - s) / 2 - 1 = -(s + 1) / 2 by ring]
    ring
  -- Λ₀(s) = ∫ x^{s/2−1} ω + ∫ x^{−(s+1)/2} ω
  have hΛ₀ : completedRiemannZeta₀ s = (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s / 2 - 1) * omega x)
      + ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(s + 1) / 2) * omega x := by
    show P.Λ₀ (s / 2) / 2 = _
    rw [Λ₀_eq_integral P]
    have e1 : ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s / 2 - 1) • (P.f x - P.f₀)
        = ∫ x in Ioi (1 : ℝ), 2 * ((x : ℂ) ^ (s / 2 - 1) * omega x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp only [smul_eq_mul, hf x hx]
        ring
    have e2 : ∫ x in Ioi (1 : ℝ),
          (x : ℂ) ^ (-(s / 2) - 1) • ((P.ε * ((x ^ P.k : ℝ) : ℂ)) • (P.g x - P.g₀))
        = ∫ x in Ioi (1 : ℝ), 2 * ((x : ℂ) ^ (-(s + 1) / 2) * omega x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        have hε : P.ε = 1 := rfl
        simp only [smul_eq_mul, hg x hx, hε, one_mul]
        rw [← hpow x hx]
        ring
    rw [e1, e2, integral_const_mul, integral_const_mul]
    ring
  have hLHS : (π : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s = completedRiemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, ← Gammaℝ_def]
    field_simp
  have hsplit : ∫ x in Ioi (1 : ℝ), ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ (-(s + 1) / 2)) * omega x
      = (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s / 2 - 1) * omega x)
        + ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(s + 1) / 2) * omega x := by
    rw [← integral_add hint1 hint2]
    congr 1
    funext x
    ring
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have halg : 1 / (s * (s - 1)) = -(1 / s) - 1 / (1 - s) := by
    field_simp
    ring
  rw [hLHS, completedRiemannZeta_eq, hΛ₀, hsplit, halg]
  ring

end BookTheorems.Ch09
