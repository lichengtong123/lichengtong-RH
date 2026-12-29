import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L24_second_method 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch04
open Complex
open scoped Real FourierTransform SchwartzMap
/-- Jacobi θ 函数：θ(x) = ∑_{n∈ℤ} e^{−πn²x}（x > 0）。取复数值，以便与 mathlib 对接。 -/
noncomputable def theta (x : ℝ) : ℂ := ∑' n : ℤ, cexp (-π * (n : ℂ) ^ 2 * x)
end BookTheorems.Ch04

namespace BookTheorems.Ch09
open Complex
open Set MeasureTheory Filter
open scoped Real
open HurwitzZeta
/-- ω(x) = ∑_{n≥1} e^{−πn²x}。 -/
noncomputable def omega (x : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) ^ 2 * x)
end BookTheorems.Ch09

namespace BookTheorems.Ch04
open Complex
open scoped Real FourierTransform SchwartzMap
/-- 本章的 θ(x) 就是 mathlib 的 `jacobiTheta₂ 0 (i x)`。 -/
lemma theta_eq (x : ℝ) : theta x = jacobiTheta₂ 0 (I * x) := by
  rw [← jacobiTheta_eq_jacobiTheta₂]
  unfold theta jacobiTheta
  refine tsum_congr fun n => ?_
  congr 1
  rw [show (π : ℂ) * I * (n : ℂ) ^ 2 * (I * x) = π * (n : ℂ) ^ 2 * x * (I * I) by ring, I_mul_I]
  ring
end BookTheorems.Ch04

namespace BookTheorems.Ch04
open Complex
open scoped Real FourierTransform SchwartzMap
/-- 定理 4.2.9（θ 函数的模反演）：对 x > 0，θ(x) = (1/√x) θ(1/x)。 -/
theorem thm_4_2_9 {x : ℝ} (hx : 0 < x) : theta x = 1 / (√x : ℂ) * theta (1 / x) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hτ : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hx'
  -- mathlib 的 θ 函数方程取 τ = ix；下面三步把 −iτ、−1/τ、τ^{1/2} 换成书中的量。
  have h1 : -I * (I * (x : ℂ)) = x := by
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have h2 : -1 / (I * (x : ℂ)) = I * ((1 / x : ℝ) : ℂ) := by
    rw [eq_comm, eq_div_iff hτ,
      show I * ((1 / x : ℝ) : ℂ) * (I * x) = I * I * (((1 / x : ℝ) : ℂ) * x) by ring,
      I_mul_I, ← ofReal_mul, one_div_mul_cancel hx.ne', ofReal_one]
    ring
  have h3 : ((√x : ℝ) : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx.le]; norm_num
  rw [theta_eq, theta_eq, jacobiTheta₂_functional_equation 0 (I * x), h1, h2, h3]
  simp
end BookTheorems.Ch04

namespace BookTheorems.Ch09
open Complex
open Set MeasureTheory Filter
open scoped Real
open HurwitzZeta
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
end BookTheorems.Ch09

namespace BookTheorems.Ch09
open Complex
open Set MeasureTheory Filter
variable (P : WeakFEPair ℂ)
lemma notMem_Ioo_zero_one {t : ℝ} (h : 1 ≤ t) : t ∉ Ioo (0 : ℝ) 1 :=
  fun hm => absurd hm.2 (not_lt.mpr h)
end BookTheorems.Ch09

namespace BookTheorems.Ch09
open Complex
open Set MeasureTheory Filter
variable (P : WeakFEPair ℂ)
/-- (1, ∞) 上的 Mellin 积分收敛。 -/
lemma integrableOn_Ioi_one (s : ℂ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • (P.f x - P.f₀)) (Ioi 1) := by
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  refine (hconv.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem ht,
    indicator_of_notMem (notMem_Ioo_zero_one (le_of_lt (mem_Ioi.mp ht))), add_zero]
end BookTheorems.Ch09

namespace BookTheorems.Ch09
open Complex
open Set MeasureTheory Filter
variable (P : WeakFEPair ℂ)
lemma f_modif_one : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]
end BookTheorems.Ch09

namespace BookTheorems.Ch09
open Complex
open Set MeasureTheory Filter
variable (P : WeakFEPair ℂ)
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
end BookTheorems.Ch09

namespace BookTheorems.Ch09
open Complex
open Set MeasureTheory Filter
open scoped Real
open HurwitzZeta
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

namespace BookTheorems.Ch09
open Complex
open scoped Real
/-- 定理 9.3.1（函数方程，Riemann）：对 s ∈ ℂ ∖ ℤ，
ζ(s) = 2^s π^{s−1} sin(πs/2) Γ(1−s) ζ(1−s)。

mathlib 给出的是 ζ(1−s) = 2(2π)^{−s} Γ(s) cos(πs/2) ζ(s)。
把其中的 s 换成 1−s，再用 cos(π/2 − x) = sin x 与 2(2π)^{s−1} = 2^s π^{s−1}，即得书中形式。 -/
theorem thm_9_3_1 {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    riemannZeta s
      = 2 ^ s * (π : ℂ) ^ (s - 1) * sin (π * s / 2) * Gamma (1 - s) * riemannZeta (1 - s) := by
  -- mathlib 的函数方程，取 1 − s 代入。
  have h := riemannZeta_one_sub (s := 1 - s)
    (fun n h => hs (n + 1) (by push_cast; linear_combination -h))
    (fun h => hs 0 (by push_cast; linear_combination -h))
  rw [sub_sub_cancel] at h
  -- cos(π(1−s)/2) = sin(πs/2)。
  have hcos : cos (π * (1 - s) / 2) = sin (π * s / 2) := by
    rw [show (π : ℂ) * (1 - s) / 2 = π / 2 - π * s / 2 by ring, cos_pi_div_two_sub]
  -- 2(2π)^{s−1} = 2^s π^{s−1}。
  have hpow : (2 : ℂ) * (2 * π) ^ (-(1 - s)) = 2 ^ s * (π : ℂ) ^ (s - 1) := by
    have h2 : (2 * π : ℂ) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) := by push_cast; ring
    rw [show -(1 - s) = s - 1 by ring, h2, mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le,
      cpow_sub _ _ (by norm_num : ((2 : ℝ) : ℂ) ≠ 0), cpow_one]
    push_cast
    field_simp
  rw [h, hcos, hpow]
  ring
end BookTheorems.Ch09

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L24　第二法（Jacobi ϑ）：
θ 的模反演 θ(x) = x^{−1/2} θ(1/x)（定理 4.2.9）；由它得到在全平面有效、关于 s ↔ 1 − s 对称的积分表示
π^{−s/2}Γ(s/2)ζ(s) = 1/(s(s−1)) + ∫_1^∞ (x^{s/2−1} + x^{−(s+1)/2}) ω(x) dx（定理 9.4.1，
ω(x) = Σ_{n≥1} e^{−πn²x}）；以及函数方程（定理 9.3.1）。 -/
theorem L24_second_method :
    (∀ x : ℝ, 0 < x → BookTheorems.Ch04.theta x
        = 1 / ((Real.sqrt x : ℝ) : ℂ) * BookTheorems.Ch04.theta (1 / x)) ∧
      (∀ s : ℂ, s ≠ 1 → (∀ n : ℕ, s ≠ -(2 * n)) →
        (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s
          = 1 / (s * (s - 1)) + ∫ x in Set.Ioi (1 : ℝ),
            ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ (-(s + 1) / 2)) * BookTheorems.Ch09.omega x) ∧
      (∀ s : ℂ, (∀ n : ℤ, s ≠ n) →
        riemannZeta s = 2 ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2)
          * Complex.Gamma (1 - s) * riemannZeta (1 - s)) :=
  ⟨fun _ hx => BookTheorems.Ch04.thm_4_2_9 hx, fun _ h1 h2 => BookTheorems.Ch09.thm_9_4_1 h1 h2,
    fun _ hs => BookTheorems.Ch09.thm_9_3_1 hs⟩
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L24_second_method
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L24_second_method
