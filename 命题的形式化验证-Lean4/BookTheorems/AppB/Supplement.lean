import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 附录 B　Abel 求和与阶梯函数上的 Stieltjes 积分：补充证明（A′ 类）

## 阶梯函数与 Stieltjes 积分的表示

右连续阶梯函数 A 在有界区间上只有有限个跳跃点。这里用有限个跳跃点 xᵢ（i ∈ s）、
跳跃量 cᵢ 和常数 A₀ 表示：A(t) = A₀ + ∑_{xᵢ ≤ t} cᵢ（`stepFn`）。
其左极限 A(t⁻) = A₀ + ∑_{xᵢ < t} cᵢ（`stepFnLeft`）。

附录 B 的工作定义：∫_{(a,b]} f dA = ∑_{a < xᵢ ≤ b} f(xᵢ) cᵢ（`stieltjesIoc`）；
∫_{a⁻}^{b} f dA = ∑_{a ≤ xᵢ ≤ b} f(xᵢ) cᵢ（`stieltjesIcc`，含 a 处的跳跃）。
-/

open Set Finset MeasureTheory Filter Topology
open scoped Interval

namespace BookTheorems.AppB

variable {ι : Type*}

/-- 右连续阶梯函数 A(t) = A₀ + ∑_{xᵢ ≤ t} cᵢ。 -/
noncomputable def stepFn (A0 : ℂ) (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℂ :=
  A0 + ∑ i ∈ s.filter (fun i => x i ≤ t), c i

/-- 左极限 A(t⁻) = A₀ + ∑_{xᵢ < t} cᵢ。 -/
noncomputable def stepFnLeft (A0 : ℂ) (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℂ :=
  A0 + ∑ i ∈ s.filter (fun i => x i < t), c i

/-- ∫_{(a,b]} f dA = ∑_{a < xᵢ ≤ b} f(xᵢ) cᵢ。 -/
noncomputable def stieltjesIoc (f : ℝ → ℂ) (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ) (a b : ℝ) : ℂ :=
  ∑ i ∈ s.filter (fun i => a < x i ∧ x i ≤ b), f (x i) * c i

/-- ∫_{a⁻}^{b} f dA = ∑_{a ≤ xᵢ ≤ b} f(xᵢ) cᵢ。 -/
noncomputable def stieltjesIcc (f : ℝ → ℂ) (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ) (a b : ℝ) : ℂ :=
  ∑ i ∈ s.filter (fun i => a ≤ x i ∧ x i ≤ b), f (x i) * c i

/-- 单个跳跃的贡献：∫_a^b 1[t ≥ x] f′(t) dt = f(b) − f(max(a, min(x, b)))。
用 G(t) = f(max(t, min(x, b)))：它在一点之外可导且 G′ = 1[t ≥ x] f′，再用微积分基本定理。 -/
lemma integral_indicator_Ici {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' volume a b) (x : ℝ) :
    ∫ t in a..b, (Ici x).indicator f' t = f b - f (max a (min x b)) := by
  set c := min x b with hc
  have hcb : c ≤ b := min_le_right _ _
  have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => f (max t c))
    ((Ici x).indicator f') hab (countable_singleton c) ?_ ?_
    ⟨hint.1.indicator measurableSet_Ici, hint.2.indicator measurableSet_Ici⟩
  · rw [key]
    simp only [max_eq_left hcb]
  · exact hcont.comp (continuous_id.max continuous_const).continuousOn
      fun t ht => ⟨le_max_of_le_left ht.1, max_le ht.2 hcb⟩
  · intro t ht
    obtain ⟨⟨hat, htb⟩, htc⟩ := ht
    rcases lt_or_gt_of_ne (htc : t ≠ c) with h | h
    · -- t < c：G 在 t 附近为常数，且 t < x
      have hx : t < x := lt_of_lt_of_le h (min_le_left _ _)
      rw [indicator_of_notMem (by simpa using hx)]
      refine (hasDerivAt_const t (f c)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with u hu
      simp only [max_eq_right (le_of_lt (Set.mem_Iio.mp hu))]
    · -- t > c：G 在 t 附近等于 f，且 x ≤ t
      have hxt : x ≤ t := by
        rw [hc] at h
        rcases le_total x b with hxb | hxb
        · rw [min_eq_left hxb] at h
          exact h.le
        · rw [min_eq_right hxb] at h
          linarith
      rw [indicator_of_mem (Set.mem_Ici.mpr hxt)]
      refine (hderiv t ⟨hat, htb⟩).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with u hu
      simp only [max_eq_left (le_of_lt (Set.mem_Ioi.mp hu))]

/-- ∫_a^b A(t) f′(t) dt = A₀ (f(b) − f(a)) + ∑ᵢ cᵢ (f(b) − f(max(a, min(xᵢ, b))))。 -/
lemma integral_stepFn_mul {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' volume a b) (A0 : ℂ) (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ) :
    ∫ t in a..b, stepFn A0 s x c t * f' t
      = A0 * (f b - f a) + ∑ i ∈ s, c i * (f b - f (max a (min (x i) b))) := by
  have hpt : ∀ t, stepFn A0 s x c t * f' t
      = A0 * f' t + ∑ i ∈ s, c i * (Ici (x i)).indicator f' t := by
    intro t
    simp only [stepFn, add_mul, Finset.sum_mul, Finset.sum_filter]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x i ≤ t <;> simp [Set.indicator, h]
  have hint_i : ∀ i ∈ s, IntervalIntegrable (fun t => c i * (Ici (x i)).indicator f' t) volume a b :=
    fun i _ => by
      have hind : IntervalIntegrable ((Ici (x i)).indicator f') volume a b :=
        ⟨hint.1.indicator measurableSet_Ici, hint.2.indicator measurableSet_Ici⟩
      exact hind.const_mul (c i)
  have hS : IntervalIntegrable (fun t => ∑ i ∈ s, c i * (Ici (x i)).indicator f' t) volume a b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s hint_i
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (hint.const_mul A0) hS, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hint_i,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_indicator_Ici hab hcont hderiv hint]

/-- 定理 B.4.1（阶梯 Stieltjes 分部积分），半开区间形式：
∫_{(a,b]} f dA = f(b)A(b) − f(a)A(a) − ∫_a^b A(t) f′(t) dt。

书中要求 f ∈ C¹[a, b]；这里只需 f 在 [a, b] 上连续、在 (a, b) 内可导且导数可积。 -/
theorem thm_B_4_1_Ioc {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' volume a b) (A0 : ℂ) (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ) :
    stieltjesIoc f s x c a b
      = f b * stepFn A0 s x c b - f a * stepFn A0 s x c a
        - ∫ t in a..b, stepFn A0 s x c t * f' t := by
  rw [integral_stepFn_mul hab hcont hderiv hint]
  simp only [stieltjesIoc, stepFn, Finset.sum_filter]
  calc ∑ i ∈ s, (if a < x i ∧ x i ≤ b then f (x i) * c i else 0)
      = ∑ i ∈ s, (f b * (if x i ≤ b then c i else 0) - f a * (if x i ≤ a then c i else 0)
          - c i * (f b - f (max a (min (x i) b)))) := by
        refine sum_congr rfl fun i _ => ?_
        rcases le_or_gt (x i) a with h1 | h1
        · have hb : x i ≤ b := h1.trans hab
          have hna : ¬ a < x i := not_lt.mpr h1
          rw [min_eq_left hb, max_eq_left h1]
          simp only [hna, hb, h1, false_and, ↓reduceIte]
          ring
        · rcases le_or_gt (x i) b with h2 | h2
          · have hn1 : ¬ x i ≤ a := not_le.mpr h1
            rw [min_eq_left h2, max_eq_right h1.le]
            simp only [h1, h2, hn1, and_self, ↓reduceIte]
            ring
          · have hn2 : ¬ x i ≤ b := not_le.mpr h2
            have hn1 : ¬ x i ≤ a := not_le.mpr h1
            rw [min_eq_right h2.le, max_eq_right hab]
            simp only [h1, hn2, hn1, and_false, ↓reduceIte]
            ring
    _ = _ := by
        rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
        ring

/-- 定理 B.4.1（阶梯 Stieltjes 分部积分）：
∫_{a⁻}^{b} f dA = f(b)A(b) − f(a)A(a⁻) − ∫_a^b A(t) f′(t) dt。 -/
theorem thm_B_4_1 {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' volume a b) (A0 : ℂ) (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ) :
    stieltjesIcc f s x c a b
      = f b * stepFn A0 s x c b - f a * stepFnLeft A0 s x c a
        - ∫ t in a..b, stepFn A0 s x c t * f' t := by
  rw [integral_stepFn_mul hab hcont hderiv hint]
  simp only [stieltjesIcc, stepFn, stepFnLeft, Finset.sum_filter]
  calc ∑ i ∈ s, (if a ≤ x i ∧ x i ≤ b then f (x i) * c i else 0)
      = ∑ i ∈ s, (f b * (if x i ≤ b then c i else 0) - f a * (if x i < a then c i else 0)
          - c i * (f b - f (max a (min (x i) b)))) := by
        refine sum_congr rfl fun i _ => ?_
        rcases lt_or_ge (x i) a with h1 | h1
        · have hb : x i ≤ b := h1.le.trans hab
          have hna : ¬ a ≤ x i := not_le.mpr h1
          rw [min_eq_left hb, max_eq_left h1.le]
          simp only [hna, hb, h1, false_and, ↓reduceIte]
          ring
        · rcases le_or_gt (x i) b with h2 | h2
          · have hn1 : ¬ x i < a := not_lt.mpr h1
            rw [min_eq_left h2, max_eq_right h1]
            simp only [h1, h2, hn1, and_self, ↓reduceIte]
            ring
          · have hn2 : ¬ x i ≤ b := not_le.mpr h2
            have hn1 : ¬ x i < a := not_lt.mpr h1
            rw [min_eq_right h2.le, max_eq_right hab]
            simp only [h1, hn2, hn1, and_false, ↓reduceIte]
            ring
    _ = _ := by
        rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
        ring

end BookTheorems.AppB
