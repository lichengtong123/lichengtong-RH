import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L32_Li_eq_li_sub 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- 主值积分的截断：∫_0^{1−ε} dt/log t + ∫_{1+ε}^x dt/log t。 -/
noncomputable def liPV (ε x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1 - ε, 1 / Real.log t) + ∫ t in 1 + ε..x, 1 / Real.log t
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- Li(x) = ∫_2^x dt/log t。 -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- 主值积分 li(x) = lim_{ε→0+} liPV(ε, x)（x > 1 时极限存在，见 `liPV_tendsto`）。 -/
noncomputable def li (x : ℝ) : ℝ := limUnder (𝓝[>] (0 : ℝ)) fun ε => liPV ε x
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- 1/log t 减去它在 t = 1 处的奇异部分 1/(t − 1)。 -/
noncomputable def liG (t : ℝ) : ℝ := 1 / Real.log t - 1 / (t - 1)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- 对 t ≥ 0，0 ≤ 1/log t − 1/(t − 1) ≤ 1（由 1 − 1/t ≤ log t ≤ t − 1）。 -/
theorem liG_bound {t : ℝ} (ht : 0 ≤ t) : 0 ≤ liG t ∧ liG t ≤ 1 := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    norm_num [liG]
  by_cases h1 : t = 1
  · subst h1
    norm_num [liG]
  have ht0 : t ≠ 0 := hpos.ne'
  have hLa : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos hpos
  have hLb : t - 1 ≤ Real.log t * t := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - t⁻¹ = (t - 1) / t := by rw [sub_div, div_self ht0, one_div]
    rw [e, div_le_iff₀ hpos] at h
    exact h
  have hprod : 0 < Real.log t * (t - 1) := by
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have ha0 : t - 1 < 0 := by linarith
      exact mul_pos_of_neg_of_neg (lt_of_le_of_lt hLa ha0) ha0
    · exact mul_pos (Real.log_pos hgt) (by linarith)
  have hL0 : Real.log t ≠ 0 := fun h => by rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod
  have ha0 : t - 1 ≠ 0 := fun h => by rw [h, mul_zero] at hprod; exact lt_irrefl 0 hprod
  have e : liG t = (1 * (t - 1) - Real.log t * 1) / (Real.log t * (t - 1)) :=
    div_sub_div 1 1 hL0 ha0
  rw [e]
  refine ⟨div_nonneg (by linarith) hprod.le, (div_le_one₀ hprod).mpr ?_⟩
  linarith [show Real.log t * t = Real.log t * (t - 1) + Real.log t by ring]
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem nm_uIcc_lt {a b c : ℝ} (ha : a < c) (hb : b < c) : c ∉ uIcc a b := by
  intro h
  rw [mem_uIcc] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem nm_uIcc_gt {a b c : ℝ} (ha : c < a) (hb : c < b) : c ∉ uIcc a b := by
  intro h
  rw [mem_uIcc] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem one_div_log_eq (t : ℝ) : 1 / Real.log t = liG t + 1 / (t - 1) := by
  unfold liG
  ring
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem liG_measurable : Measurable liG := by
  unfold liG
  exact (measurable_const.div Real.measurable_log).sub (measurable_const.div (measurable_id.sub_const 1))
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem liG_ii {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable liG volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun liG_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 ≤ t := (lt_of_le_of_lt (le_min ha hb) ht.1).le
  obtain ⟨h1, h2⟩ := liG_bound ht0
  show ‖liG t‖ ≤ |(1 : ℝ)|
  rw [Real.norm_eq_abs, abs_of_nonneg h1, abs_one]
  exact h2
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem ii_inv_sub_one {a b : ℝ} (h : (1 : ℝ) ∉ uIcc a b) :
    IntervalIntegrable (fun t : ℝ => 1 / (t - 1)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine ContinuousOn.div continuousOn_const (continuous_sub_right 1).continuousOn fun t ht => ?_
  refine sub_ne_zero.mpr ?_
  rintro rfl
  exact h ht
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem int_one_div_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : (1 : ℝ) ∉ uIcc a b) :
    ∫ t in a..b, 1 / Real.log t = (∫ t in a..b, liG t) + ∫ t in a..b, 1 / (t - 1) := by
  simp_rw [one_div_log_eq]
  exact intervalIntegral.integral_add (liG_ii ha hb) (ii_inv_sub_one h1)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem int_inv_sub_one {a b : ℝ} (h : (0 : ℝ) ∉ uIcc (a - 1) (b - 1)) :
    ∫ t in a..b, 1 / (t - 1) = Real.log ((b - 1) / (a - 1)) := by
  have e := intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / u) (a := a) (b := b) 1
  rw [e, integral_one_div h]
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem liPV_eq {x ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hεx : 1 + ε < x) :
    liPV ε x = (∫ t in (0 : ℝ)..x, liG t) - (∫ t in 1 - ε..1 + ε, liG t) + Real.log (x - 1) := by
  have h0 : (0 : ℝ) ≤ 1 - ε := by linarith
  have h0' : (0 : ℝ) ≤ 1 + ε := by linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hm1 : (1 : ℝ) ∉ uIcc 0 (1 - ε) := nm_uIcc_lt (by norm_num) (by linarith)
  have hm2 : (0 : ℝ) ∉ uIcc (0 - 1) (1 - ε - 1) := nm_uIcc_lt (by norm_num) (by linarith)
  have hm3 : (1 : ℝ) ∉ uIcc (1 + ε) x := nm_uIcc_gt (by linarith) (by linarith)
  have hm4 : (0 : ℝ) ∉ uIcc (1 + ε - 1) (x - 1) := nm_uIcc_gt (by linarith) (by linarith)
  unfold liPV
  rw [int_one_div_log le_rfl h0 hm1, int_one_div_log h0' hx0 hm3, int_inv_sub_one hm2,
    int_inv_sub_one hm4]
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals (liG_ii le_rfl h0) (liG_ii h0 h0')
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (liG_ii le_rfl h0') (liG_ii h0' hx0)
  have hlog : Real.log ((1 - ε - 1) / (0 - 1)) + Real.log ((x - 1) / (1 + ε - 1))
      = Real.log (x - 1) := by
    rw [show (1 - ε - 1) / (0 - 1) = ε by ring, show 1 + ε - 1 = ε by ring,
      Real.log_div (by linarith : (0 : ℝ) < x - 1).ne' hε.ne']
    ring
  linarith [hadd1, hadd2, hlog]
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- x > 1 时主值积分存在：liPV(ε, x) → ∫_0^x (1/log t − 1/(t − 1)) dt + log(x − 1)（ε → 0+）。 -/
theorem liPV_tendsto {x : ℝ} (hx : 1 < x) :
    Tendsto (fun ε => liPV ε x) (𝓝[>] 0)
      (𝓝 ((∫ t in (0 : ℝ)..x, liG t) + Real.log (x - 1))) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (min 1 ((x - 1) / 2)) :=
    Ioo_mem_nhdsGT (lt_min one_pos (by linarith))
  have hI : Tendsto (fun ε => ∫ t in 1 - ε..1 + ε, liG t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (?_ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖∫ t in 1 - ε..1 + ε, liG t‖ ≤ 1 * |1 + ε - (1 - ε)|) ?_
    · filter_upwards [hev] with ε hε
      have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have ht0 : 0 ≤ t :=
        (lt_of_le_of_lt (le_min (by linarith [hε.1]) (by linarith [hε.1])) ht.1).le
      obtain ⟨h1, h2⟩ := liG_bound ht0
      rw [Real.norm_eq_abs, abs_of_nonneg h1]
      exact h2
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      have h := (by fun_prop : Continuous fun ε : ℝ => 1 * |1 + ε - (1 - ε)|).tendsto 0
      simpa using h
  have h2 := (hI.const_sub (∫ t in (0 : ℝ)..x, liG t)).add_const (Real.log (x - 1))
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hev] with ε hε
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε2 : ε < (x - 1) / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
  exact (liPV_eq hε.1 hε1 (by linarith)).symm
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem Li_eq {x : ℝ} (hx : 1 < x) : Li x = (∫ t in (2 : ℝ)..x, liG t) + Real.log (x - 1) := by
  unfold Li
  rw [int_one_div_log (by norm_num) (by linarith) (nm_uIcc_gt (by norm_num) hx),
    int_inv_sub_one (nm_uIcc_gt (by norm_num) (by linarith)),
    show (2 : ℝ) - 1 = 1 by norm_num, div_one]
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem li_eq {x : ℝ} (hx : 1 < x) : li x = (∫ t in (0 : ℝ)..x, liG t) + Real.log (x - 1) :=
  (liPV_tendsto hx).limUnder_eq
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- L32　两种对数积分只差常数：对 x > 1，主值积分 li(x) 存在，且 Li(x) = li(x) − li(2)。 -/
theorem L32_Li_eq_li_sub {x : ℝ} (hx : 1 < x) :
    (∃ L, Tendsto (fun ε => liPV ε x) (𝓝[>] 0) (𝓝 L)) ∧ Li x = li x - li 2 := by
  refine ⟨⟨_, liPV_tendsto hx⟩, ?_⟩
  rw [Li_eq hx, li_eq hx, li_eq (by norm_num : (1 : ℝ) < 2)]
  have h := intervalIntegral.integral_interval_sub_left (liG_ii le_rfl (by linarith : (0 : ℝ) ≤ x))
    (liG_ii le_rfl (by norm_num : (0 : ℝ) ≤ 2))
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one]
  linarith
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L32_Li_eq_li_sub
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L32_Li_eq_li_sub
