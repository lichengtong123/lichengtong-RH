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

set_option maxHeartbeats 1000000 in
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

/-! ## 引理 9.2.1（η 在分母附加零点处为零）

η(s) = Σ (−1)^{n−1} n^{−s} 在 0 < Re s ≤ 1 上只条件收敛，而 mathlib 的 `tsum` 只处理无条件可和的级数
（条件收敛时取值为 0），所以这里用部分和的极限来表述：部分和序列趋于 0。

证明不用 ζ 的解析延拓，与书中思路一致但更直接：记 s = s_k，则 2^{−s} = 1/2，于是
η 的前 2M 项之和 = Σ_{n=M+1}^{2M} n^{−s}；把它与积分 ∫_M^{2M} u^{−s} du 比较，
后者因 2^{1−s} = 1 而恰为 0，逐项误差 ≤ |s|/n²，总误差 = O(1/M)。 -/

open scoped Topology

/-- 分母 1 − 2^{1−s} 的附加零点 s_k = 1 + 2kπi / log 2。 -/
noncomputable def sk (k : ℤ) : ℂ := 1 + ((2 * k * π / Real.log 2 : ℝ) : ℂ) * I

/-- 级数的一般项 n^{−s}。 -/
noncomputable def gT (s : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-s)

/-- η 的部分和 Σ_{n<N} (−1)^n (n+1)^{−s}。 -/
noncomputable def etaPartial (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * gT s (n + 1)

/-- ζ 级数的部分和 Σ_{n<N} n^{−s}（n = 0 项为 0）。 -/
noncomputable def zetaPartial (s : ℂ) (N : ℕ) : ℂ := ∑ n ∈ Finset.range N, gT s n

/-- u^{−s} 的原函数 u^{1−s}/(1−s)。 -/
noncomputable def antideriv (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s + 1) / (-s + 1)

/-- η(s)：部分和的极限。 -/
noncomputable def eta (s : ℂ) : ℂ := limUnder atTop (etaPartial s)

lemma etaPartial_succ (s : ℂ) (N : ℕ) :
    etaPartial s (N + 1) = etaPartial s N + (-1 : ℂ) ^ N * gT s (N + 1) :=
  Finset.sum_range_succ _ _

lemma zetaPartial_succ (s : ℂ) (N : ℕ) : zetaPartial s (N + 1) = zetaPartial s N + gT s N :=
  Finset.sum_range_succ _ _

lemma sk_re (k : ℤ) : (sk k).re = 1 := by
  simp only [sk, add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
    sub_zero, add_zero]

lemma sk_ne_zero (k : ℤ) : sk k ≠ 0 := fun h => by
  have h1 := sk_re k
  rw [h, zero_re] at h1
  norm_num at h1

lemma sk_ne_one {k : ℤ} (hk : k ≠ 0) : sk k ≠ 1 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have him : (sk k).im = 2 * k * π / Real.log 2 := by
    simp only [sk, add_im, one_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
      add_zero, zero_add]
  have hne : (sk k).im ≠ 0 := by
    rw [him]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk))
      Real.pi_ne_zero) hl
  intro h
  exact hne (by rw [h, one_im])

/-- 关键：2^{−s_k} = 1/2（因为 2^{−2kπi/log 2} = e^{−2kπi} = 1）。 -/
lemma two_cpow_neg_sk (k : ℤ) : (2 : ℂ) ^ (-sk k) = 1 / 2 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog : Complex.log 2 = (Real.log 2 : ℂ) := by rw [ofReal_log zero_le_two, ofReal_ofNat]
  have e : Real.log 2 * (2 * k * π / Real.log 2) = 2 * k * π := by field_simp
  have e' : (Real.log 2 : ℂ) * ((2 * k * π / Real.log 2 : ℝ) : ℂ) = 2 * k * π := by
    exact_mod_cast e
  have hexp : (Real.log 2 : ℂ) * -sk k = -(Real.log 2 : ℂ) + ((-k : ℤ) : ℂ) * (2 * π * I) := by
    simp only [sk, Int.cast_neg]
    linear_combination (-I) * e'
  rw [cpow_def_of_ne_zero two_ne_zero, hlog, hexp, exp_add, exp_int_mul_two_pi_mul_I, mul_one,
    ← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log two_pos]
  push_cast
  ring

/-- 偶数项加倍：(2n)^{−s_k} = (1/2) n^{−s_k}。 -/
lemma gT_two_mul (k : ℤ) (n : ℕ) : gT (sk k) (2 * n) = 1 / 2 * gT (sk k) n := by
  rw [gT, gT, Nat.cast_mul, natCast_mul_cpow, Nat.cast_ofNat, two_cpow_neg_sk]

/-- η 的前 2M 项 = ζ 级数第 M+1 到 2M 项之和（以 zetaPartial 之差表示）。 -/
lemma etaPartial_two_mul (k : ℤ) (M : ℕ) :
    etaPartial (sk k) (2 * M) = zetaPartial (sk k) (2 * M + 1) - zetaPartial (sk k) (M + 1) := by
  induction M with
  | zero => simp [etaPartial, zetaPartial]
  | succ M ih =>
    have e1 : 2 * (M + 1) = 2 * M + 1 + 1 := by ring
    have hp1 : (-1 : ℂ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
    have hp2 : (-1 : ℂ) ^ (2 * M + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hhalf : gT (sk k) (2 * M + 1 + 1) = 1 / 2 * gT (sk k) (M + 1) := by
      rw [← e1, gT_two_mul]
    rw [e1, etaPartial_succ, etaPartial_succ, ih, zetaPartial_succ _ (2 * M + 1 + 1),
      zetaPartial_succ _ (2 * M + 1), zetaPartial_succ _ (M + 1), hp1, hp2]
    linear_combination (-2 : ℂ) * hhalf

/-- 原函数的倍增不变性：G(2M) = G(M)（因为 2^{1−s_k} = 1）。 -/
lemma antideriv_two_mul (k : ℤ) (M : ℕ) :
    antideriv (sk k) ((2 * M : ℕ) : ℝ) = antideriv (sk k) (M : ℝ) := by
  have h2 : (2 : ℂ) ^ (-sk k + 1) = 1 := by
    rw [cpow_add _ _ two_ne_zero, two_cpow_neg_sk, cpow_one]
    norm_num
  have hc : (((2 * M : ℕ) : ℝ) : ℂ) = ((2 : ℕ) : ℂ) * (M : ℂ) := by push_cast; ring
  simp only [antideriv]
  rw [hc, natCast_mul_cpow, Nat.cast_ofNat, h2, one_mul, ofReal_natCast]

/-- u^{−s} 的增量估计：Re s = 1，1 ≤ a ≤ x 时 |x^{−s} − a^{−s}| ≤ |s|(x − a)/a²。 -/
lemma norm_cpow_sub_le {s : ℂ} (hs : s.re = 1) (hs0 : s ≠ 0) {a x : ℝ} (ha : 1 ≤ a)
    (hx : a ≤ x) : ‖(x : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤ ‖s‖ / a ^ 2 * (x - a) := by
  have ha0 : 0 < a := by linarith
  refine norm_image_sub_le_of_norm_deriv_le_segment' (b := x) (f := fun y : ℝ => (y : ℂ) ^ (-s))
    (f' := fun y => -s * (y : ℂ) ^ (-s - 1)) (fun y hy => ?_) (fun y hy => ?_) x ⟨hx, le_rfl⟩
  · exact (hasDerivAt_ofReal_cpow_const (ha0.trans_le hy.1).ne' (neg_ne_zero.mpr hs0)).hasDerivWithinAt
  · have hy0 : 0 < y := ha0.trans_le hy.1
    show ‖-s * (y : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ / a ^ 2
    have hre : (-s - 1).re = -2 := by rw [sub_re, neg_re, one_re, hs]; norm_num
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0, hre, div_eq_mul_inv]
    have hb : y ^ (-2 : ℝ) ≤ (a ^ 2)⁻¹ := by
      calc y ^ (-2 : ℝ) ≤ a ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos ha0 hy.1 (by norm_num)
        _ = (a ^ 2)⁻¹ := by rw [Real.rpow_neg ha0.le, Real.rpow_two]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- 和与积分的逐项比较：|(G(a+1) − G(a)) − a^{−s}| ≤ |s|/a²。 -/
lemma norm_term_sub_le {s : ℂ} (hs : s.re = 1) (hs0 : s ≠ 0) (hs1 : s ≠ 1) {a : ℝ}
    (ha : 1 ≤ a) : ‖(antideriv s (a + 1) - antideriv s a) - (a : ℂ) ^ (-s)‖ ≤ ‖s‖ / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hr : -s ≠ -1 := fun h => hs1 (neg_inj.mp h)
  have hder : ∀ y ∈ Icc a (a + 1), HasDerivWithinAt
      (fun y : ℝ => antideriv s y - (y : ℂ) * (a : ℂ) ^ (-s))
      ((y : ℂ) ^ (-s) - (a : ℂ) ^ (-s)) (Icc a (a + 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := (ha0.trans_le hy.1).ne'
    have h1 : HasDerivAt (fun y : ℝ => antideriv s y) ((y : ℂ) ^ (-s)) y :=
      hasDerivAt_ofReal_cpow_const' hy0 hr
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * (a : ℂ) ^ (-s)) (((1 : ℝ) : ℂ) * (a : ℂ) ^ (-s)) y :=
      (hasDerivAt_id y).ofReal_comp.mul_const _
    have h3 := h1.sub h2
    rw [ofReal_one, one_mul] at h3
    exact h3.hasDerivWithinAt
  have hbd : ∀ y ∈ Ico a (a + 1), ‖(y : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤ ‖s‖ / a ^ 2 := by
    intro y hy
    have hc : 0 ≤ ‖s‖ / a ^ 2 := by positivity
    have hya : y - a ≤ 1 := by linarith [hy.2]
    exact (norm_cpow_sub_le hs hs0 ha hy.1).trans (mul_le_of_le_one_right hc hya)
  have hφ := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd (a + 1) ⟨by linarith, le_rfl⟩
  have e : (antideriv s (a + 1) - ((a + 1 : ℝ) : ℂ) * (a : ℂ) ^ (-s))
      - (antideriv s a - (a : ℂ) * (a : ℂ) ^ (-s))
      = (antideriv s (a + 1) - antideriv s a) - (a : ℂ) ^ (-s) := by push_cast; ring
  calc ‖(antideriv s (a + 1) - antideriv s a) - (a : ℂ) ^ (-s)‖
      ≤ ‖s‖ / a ^ 2 * (a + 1 - a) := by rw [← e]; exact hφ
    _ = ‖s‖ / a ^ 2 := by ring

lemma norm_gT (k : ℤ) {n : ℕ} (hn : 0 < n) : ‖gT (sk k) n‖ = 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [gT, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn', neg_re, sk_re, Real.rpow_neg_one,
    one_div]

/-- 偶数项部分和的估计：|η_{2M}(s_k)| ≤ (|s_k| + 2)/M。 -/
lemma norm_etaPartial_two_mul_le (k : ℤ) (hk : k ≠ 0) {M : ℕ} (hM : 1 ≤ M) :
    ‖etaPartial (sk k) (2 * M)‖ ≤ (‖sk k‖ + 2) / M := by
  set s := sk k with hs_def
  have hre : s.re = 1 := sk_re k
  have hs0 : s ≠ 0 := sk_ne_zero k
  have hs1 : s ≠ 1 := sk_ne_one hk
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hM0' : (M : ℝ) ≠ 0 := hM0.ne'
  -- 原函数的望远镜和为 0
  have tele : ∑ j ∈ Finset.range M,
      (antideriv s (((M + j : ℕ) : ℝ) + 1) - antideriv s ((M + j : ℕ) : ℝ)) = 0 := by
    have h := Finset.sum_range_sub (fun j => antideriv s ((M + j : ℕ) : ℝ)) M
    have e : ∀ j ∈ Finset.range M,
        antideriv s (((M + j : ℕ) : ℝ) + 1) - antideriv s ((M + j : ℕ) : ℝ)
          = (fun j => antideriv s ((M + j : ℕ) : ℝ)) (j + 1)
            - (fun j => antideriv s ((M + j : ℕ) : ℝ)) j := by
      intro j _
      dsimp only
      congr 2
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl e, h]
    simp only [add_zero]
    rw [← two_mul, hs_def, antideriv_two_mul k M, sub_self]
  -- ζ 级数第 M 到 2M−1 项
  have hK : zetaPartial s (2 * M) - zetaPartial s M = ∑ j ∈ Finset.range M, gT s (M + j) := by
    rw [two_mul]
    exact Finset.sum_range_add_sub_sum_range _ _ _
  have hdec : etaPartial s (2 * M) = (∑ j ∈ Finset.range M, (gT s (M + j)
      - (antideriv s (((M + j : ℕ) : ℝ) + 1) - antideriv s ((M + j : ℕ) : ℝ))))
      + gT s (2 * M) - gT s M := by
    rw [hs_def, etaPartial_two_mul k M, zetaPartial_succ, zetaPartial_succ, ← hs_def,
      Finset.sum_sub_distrib, tele]
    linear_combination hK
  have hterm : ∀ j ∈ Finset.range M, ‖gT s (M + j)
      - (antideriv s (((M + j : ℕ) : ℝ) + 1) - antideriv s ((M + j : ℕ) : ℝ))‖ ≤ ‖s‖ / (M : ℝ) ^ 2 := by
    intro j _
    have ha : (M : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M j
    have h := norm_term_sub_le hre hs0 hs1 (hMr.trans ha)
    rw [ofReal_natCast, norm_sub_rev] at h
    refine h.trans ?_
    gcongr
  have h1 : ‖∑ j ∈ Finset.range M, (gT s (M + j)
      - (antideriv s (((M + j : ℕ) : ℝ) + 1) - antideriv s ((M + j : ℕ) : ℝ)))‖ ≤ ‖s‖ / M := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have h2 : ‖gT s (2 * M)‖ ≤ 1 / M := by
    rw [hs_def, norm_gT k (by omega)]
    exact one_div_le_one_div_of_le hM0 (by exact_mod_cast Nat.le_mul_of_pos_left M two_pos)
  have h3 : ‖gT s M‖ = 1 / M := by rw [hs_def, norm_gT k (by omega)]
  rw [hdec]
  calc _ ≤ ‖(∑ j ∈ Finset.range M, (gT s (M + j)
        - (antideriv s (((M + j : ℕ) : ℝ) + 1) - antideriv s ((M + j : ℕ) : ℝ))))‖
        + ‖gT s (2 * M)‖ + ‖gT s M‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖s‖ / M + 1 / M + 1 / M := by linarith
    _ = (‖s‖ + 2) / M := by ring

/-- 奇数项部分和的估计：|η_{2M+1}(s_k)| ≤ (|s_k| + 3)/M。 -/
lemma norm_etaPartial_odd_le (k : ℤ) (hk : k ≠ 0) {M : ℕ} (hM : 1 ≤ M) :
    ‖etaPartial (sk k) (2 * M + 1)‖ ≤ (‖sk k‖ + 3) / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hp : (-1 : ℂ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
  have hg : ‖gT (sk k) (2 * M + 1)‖ ≤ 1 / M := by
    rw [norm_gT k (by omega)]
    exact one_div_le_one_div_of_le hM0 (by push_cast; linarith)
  rw [etaPartial_succ, hp, one_mul]
  calc _ ≤ ‖etaPartial (sk k) (2 * M)‖ + ‖gT (sk k) (2 * M + 1)‖ := norm_add_le _ _
    _ ≤ (‖sk k‖ + 2) / M + 1 / M := add_le_add (norm_etaPartial_two_mul_le k hk hM) hg
    _ = (‖sk k‖ + 3) / M := by ring

/-- 引理 9.2.1（η 在分母附加零点处为零）：对 k ≠ 0，s_k = 1 + 2kπi/log 2，
交错级数 Σ (−1)^{n−1} n^{−s_k} 的部分和趋于 0。 -/
theorem lem_9_2_1 (k : ℤ) (hk : k ≠ 0) : Tendsto (etaPartial (sk k)) atTop (𝓝 0) := by
  set C := ‖sk k‖ + 3
  have hbound : ∀ N ≥ 2, ‖etaPartial (sk k) N‖ ≤ C / ((N / 2 : ℕ) : ℝ) := by
    intro N hN
    obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' N
    · have hM : 1 ≤ M := by omega
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
      rw [show 2 * M / 2 = M by omega]
      calc _ ≤ (‖sk k‖ + 2) / M := norm_etaPartial_two_mul_le k hk hM
        _ ≤ C / M := by rw [div_le_div_iff_of_pos_right hM0]; linarith
    · have hM : 1 ≤ M := by omega
      rw [show (2 * M + 1) / 2 = M by omega]
      exact norm_etaPartial_odd_le k hk hM
  have hlim : Tendsto (fun N : ℕ => C / ((N / 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop two_ne_zero))
  exact squeeze_zero_norm' (eventually_atTop.mpr ⟨2, hbound⟩) hlim

/-- 引理 9.2.1 的另一表述：η(s_k) = 0。 -/
theorem lem_9_2_1_eta (k : ℤ) (hk : k ≠ 0) : eta (sk k) = 0 :=
  (lem_9_2_1 k hk).limUnder_eq

end BookTheorems.Ch09
