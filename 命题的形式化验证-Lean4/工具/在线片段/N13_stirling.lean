import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N13_stirling 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- μ(w) = (w + ½)(Log(w + 1) − Log w) − 1，即 −∫₀¹ (v − ½)/(w + v) dv。 -/
noncomputable def stirlingMu (w : ℂ) : ℂ := (w + 1 / 2) * (log (w + 1) - log w) - 1
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- 余项 E_Γ(s) = Σ_{k ≥ 0} μ(s + k)。 -/
noncomputable def stirlingE (s : ℂ) : ℂ := ∑' k : ℕ, stirlingMu (s + k)
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- log Γ 在 ℂ ∖ (−∞, 0] 上的全纯分支（正实轴上取实值），由 Stirling 公式右端给出。 -/
noncomputable def logGammaBranch (s : ℂ) : ℂ :=
  (s - 1 / 2) * log s - s + (1 / 2 * Real.log (2 * Real.pi) : ℝ) + stirlingE s
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- 书中的被积函数 P₁(u)/(s + u)，P₁(u) = {u} − ½。 -/
noncomputable def stirlingIntegrand (s : ℂ) (u : ℝ) : ℂ :=
  ((Int.fract u - 1 / 2 : ℝ) : ℂ) / (s + u)
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
theorem add_ofReal_mem_slitPlane {s : ℂ} (hs : s ∈ slitPlane) {x : ℝ} (hx : 0 ≤ x) :
    s + x ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hs ⊢
  rw [add_re, add_im, ofReal_re, ofReal_im, add_zero]
  exact hs.imp (fun h => by linarith) id
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
theorem intervalIntegrable_stirlingIntegrand {s : ℂ} (hs : s ∈ slitPlane) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (stirlingIntegrand s) MeasureTheory.volume a b := by
  have hfloor : IntervalIntegrable (fun u : ℝ => (⌊u⌋ : ℝ)) MeasureTheory.volume a b :=
    Monotone.intervalIntegrable fun _ _ h => Int.cast_le.mpr (Int.floor_le_floor h)
  have hid : IntervalIntegrable (fun u : ℝ => u) MeasureTheory.volume a b :=
    continuous_id.intervalIntegrable a b
  have hf : IntervalIntegrable (fun u : ℝ => Int.fract u - 1 / 2) MeasureTheory.volume a b :=
    (hid.sub hfloor).sub intervalIntegrable_const
  have hc : ContinuousOn (fun u : ℝ => (s + u)⁻¹) (Set.uIcc a b) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun u hu => ?_
    exact slitPlane_ne_zero (add_ofReal_mem_slitPlane hs ((le_min ha hb).trans hu.1))
  have hfC : IntervalIntegrable (fun u : ℝ => ((Int.fract u - 1 / 2 : ℝ) : ℂ))
      MeasureTheory.volume a b :=
    ⟨MeasureTheory.Integrable.ofReal hf.1, MeasureTheory.Integrable.ofReal hf.2⟩
  have h := hfC.mul_continuousOn hc
  have e : stirlingIntegrand s = fun u : ℝ => ((Int.fract u - 1 / 2 : ℝ) : ℂ) * (s + u)⁻¹ :=
    funext fun u => div_eq_mul_inv _ _
  rw [e]
  exact h
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- 在 [k, k + 1] 上 ∫ P₁(u)/(s + u) du = −μ(s + k)。 -/
theorem integral_stirlingIntegrand_nat {s : ℂ} (hs : s ∈ slitPlane) (k : ℕ) :
    ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), stirlingIntegrand s u = -stirlingMu (s + k) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hmem : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), s + u ∈ slitPlane := fun u hu =>
    add_ofReal_mem_slitPlane hs (hk.trans ((le_min le_rfl hle).trans hu.1))
  have hcongr : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), stirlingIntegrand s u
      = ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((u : ℂ) - k - 1 / 2) / (s + u) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ ((k + 1 : ℕ) : ℝ) := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [hne] with u hu hmem'
    rw [Set.uIoc_of_le hle] at hmem'
    have hlt : u < (k : ℝ) + 1 := by
      have h := lt_of_le_of_ne hmem'.2 hu
      push_cast at h
      exact h
    have hfr : Int.fract u = u - k :=
      Int.fract_eq_iff.mpr ⟨by linarith [hmem'.1], by linarith, k, by push_cast; ring⟩
    rw [stirlingIntegrand, hfr]
    push_cast
    rfl
  have hderiv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt
      (fun u : ℝ => (u : ℂ) - (s + k + 1 / 2) * log (s + u))
      (((u : ℂ) - k - 1 / 2) / (s + u)) u := by
    intro u hu
    have hne : s + u ≠ 0 := slitPlane_ne_zero (hmem u hu)
    have hid : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have h := hid.sub (((hid.const_add s).clog_real (hmem u hu)).const_mul (s + k + 1 / 2))
    refine h.congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ => ((u : ℂ) - k - 1 / 2) / (s + u))
      MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    exact fun u hu => slitPlane_ne_zero (hmem u hu)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, stirlingMu]
  push_cast
  rw [show s + ((k : ℂ) + 1) = s + k + 1 by ring]
  ring
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
theorem mem_slitPlane_of_abs_arg_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs0 : s ≠ 0)
    (hs : |s.arg| ≤ Real.pi - δ) : s ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg]
  refine ⟨fun h => ?_, hs0⟩
  rw [h, abs_of_pos Real.pi_pos] at hs
  linarith
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- 设 w 在割线平面内，且 |w + v| ≥ S (r + v)（0 ≤ v ≤ 1），则
|μ(w)| ≤ (1/(8S²)) (1/r − 1/(r + 1))。
证明：v(1 − v)/(2(w + v)²) 有原函数 −v(1 − v)/(2(w + v)) + (w + ½) Log(w + v) − v，
它在 [0, 1] 上的增量是 μ(w)；而 v(1 − v) ≤ ¼。 -/
theorem norm_stirlingMu_le {w : ℂ} (hw : w ∈ slitPlane) {S r : ℝ} (hS : 0 < S) (hr : 0 < r)
    (h : ∀ v : ℝ, 0 ≤ v → S * (r + v) ≤ ‖w + v‖) :
    ‖stirlingMu w‖ ≤ 1 / (8 * S ^ 2) * (1 / r - 1 / (r + 1)) := by
  have hw' : ∀ v : ℝ, 0 ≤ v → w + v ∈ slitPlane := fun v hv => add_ofReal_mem_slitPlane hw hv
  have hderiv : ∀ v : ℝ, 0 ≤ v → HasDerivAt
      (fun v : ℝ => -((v : ℂ) * (1 - v) / (2 * (w + v))) + (w + 1 / 2) * log (w + v) - v
        - (w + 1 / 2) * log w)
      ((v : ℂ) * (1 - v) / (2 * (w + v) ^ 2)) v := by
    intro v hv
    have hne : w + v ≠ 0 := slitPlane_ne_zero (hw' v hv)
    have hid : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := by
      simpa using (hasDerivAt_id v).ofReal_comp
    have hadd : HasDerivAt (fun v : ℝ => w + (v : ℂ)) 1 v := hid.const_add w
    have hlog := hadd.clog_real (hw' v hv)
    have hq := (hid.mul (hid.const_sub 1)).div (hadd.const_mul 2) (mul_ne_zero two_ne_zero hne)
    have hall := ((hq.neg.add (hlog.const_mul (w + 1 / 2))).sub hid).sub_const
      ((w + 1 / 2) * log w)
    refine hall.congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hB : ∀ v : ℝ, 0 ≤ v → HasDerivAt
      (fun v : ℝ => 1 / (8 * S ^ 2) * (1 / r - 1 / (r + v)))
      (1 / (8 * S ^ 2) * (1 / (r + v) ^ 2)) v := by
    intro v hv
    have hne : r + v ≠ 0 := by linarith
    have h1 := (((hasDerivAt_id' v).const_add r).fun_inv hne).const_sub (1 / r)
    have h2 := h1.const_mul (1 / (8 * S ^ 2))
    simp only [one_div] at h2 ⊢
    refine h2.congr_deriv ?_
    rw [neg_div, neg_neg, one_div]
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
    (fun v hv => (hderiv v hv.1).continuousAt.continuousWithinAt)
    (fun v hv => (hderiv v hv.1).hasDerivWithinAt) (by simp)
    (fun v hv => (hB v hv.1).continuousAt.continuousWithinAt)
    (fun v hv => (hB v hv.1).hasDerivWithinAt)
    (fun v hv => by
      have hv0 : 0 ≤ v := hv.1
      have hrv : 0 < r + v := by linarith
      have hn : 0 < S * (r + v) := mul_pos hS hrv
      have hle := h v hv0
      have hnum : ‖(v : ℂ) * (1 - v)‖ ≤ 1 / 4 := by
        have e : (v : ℂ) * (1 - v) = ((v * (1 - v) : ℝ) : ℂ) := by push_cast; ring
        rw [e, norm_real, Real.norm_of_nonneg (mul_nonneg hv0 (by linarith [hv.2]))]
        nlinarith [sq_nonneg (v - 1 / 2)]
      rw [norm_div, norm_mul (2 : ℂ), norm_pow, norm_ofNat]
      calc ‖(v : ℂ) * (1 - v)‖ / (2 * ‖w + v‖ ^ 2)
          ≤ (1 / 4) / (2 * (S * (r + v)) ^ 2) := by gcongr
        _ = 1 / (8 * S ^ 2) * (1 / (r + v) ^ 2) := by
            field_simp
            norm_num)
    (Set.right_mem_Icc.mpr zero_le_one)
  refine le_trans (le_of_eq (congrArg norm ?_)) key
  rw [stirlingMu]
  push_cast
  ring
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- |arg s| ≤ π − δ、x ≥ 0 时，|s + x| ≥ sin(δ/2) (|s| + x)。 -/
theorem sin_half_mul_le_norm_add {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (hs : |s.arg| ≤ Real.pi - δ) {x : ℝ} (hx : 0 ≤ x) :
    Real.sin (δ / 2) * (‖s‖ + x) ≤ ‖s + x‖ := by
  have hS0 : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hS1 : Real.sin (δ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  -- cos(arg s) ≥ −cos δ = 2 sin²(δ/2) − 1
  have hcosδ : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
    have h := Real.cos_two_mul (δ / 2)
    have h2 := Real.sin_sq_add_cos_sq (δ / 2)
    rw [show 2 * (δ / 2) = δ by ring] at h
    linarith
  have hcos : 2 * Real.sin (δ / 2) ^ 2 - 1 ≤ Real.cos s.arg := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s.arg) (by linarith) hs
    rw [Real.cos_pi_sub, Real.cos_abs] at h
    linarith
  have hre : s.re = ‖s‖ * Real.cos s.arg := (norm_mul_cos_arg s).symm
  have hn : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  have hnx : ‖s + x‖ ^ 2 = ‖s‖ ^ 2 + 2 * x * (‖s‖ * Real.cos s.arg) + x ^ 2 := by
    rw [← hre, hn, Complex.sq_norm, normSq_apply, add_re, add_im, ofReal_re, ofReal_im]
    ring
  refine (sq_le_sq₀ (mul_nonneg hS0 (add_nonneg (norm_nonneg s) hx)) (norm_nonneg _)).mp ?_
  rw [hnx, mul_pow]
  have h1 : 0 ≤ x * ‖s‖ * (Real.cos s.arg - (2 * Real.sin (δ / 2) ^ 2 - 1)) :=
    mul_nonneg (mul_nonneg hx (norm_nonneg s)) (by linarith)
  have h2 : 0 ≤ (1 - Real.sin (δ / 2) ^ 2) * (‖s‖ - x) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith [h1, h2, show ‖s‖ ^ 2 + 2 * x * (‖s‖ * Real.cos s.arg) + x ^ 2
      - Real.sin (δ / 2) ^ 2 * (‖s‖ + x) ^ 2
      = 2 * (x * ‖s‖ * (Real.cos s.arg - (2 * Real.sin (δ / 2) ^ 2 - 1)))
        + (1 - Real.sin (δ / 2) ^ 2) * (‖s‖ - x) ^ 2 by ring]
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- 级数各项的界：在扇形 |arg s| ≤ π − δ 内，
|μ(s + k)| ≤ (1/(8 sin²(δ/2))) (1/(|s| + k) − 1/(|s| + k + 1))。 -/
theorem norm_stirlingMu_add_nat_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (hs0 : s ≠ 0) (hs : |s.arg| ≤ Real.pi - δ) (k : ℕ) :
    ‖stirlingMu (s + k)‖
      ≤ 1 / (8 * Real.sin (δ / 2) ^ 2) * (1 / (‖s‖ + k) - 1 / (‖s‖ + k + 1)) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmem : s + k ∈ slitPlane := by
    have h := add_ofReal_mem_slitPlane (mem_slitPlane_of_abs_arg_le hδ hs0 hs) hk
    rwa [ofReal_natCast] at h
  refine norm_stirlingMu_le hmem
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hs0) hk) fun v hv => ?_
  have h := sin_half_mul_le_norm_add hδ hδπ hs (add_nonneg hk hv)
  rw [ofReal_add, ofReal_natCast, ← add_assoc, ← add_assoc] at h
  exact h
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
theorem sum_norm_stirlingMu_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (hs0 : s ≠ 0) (hs : |s.arg| ≤ Real.pi - δ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖stirlingMu (s + k)‖ ≤ 1 / (8 * Real.sin (δ / 2) ^ 2 * ‖s‖) := by
  have hr : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      1 / (8 * Real.sin (δ / 2) ^ 2) * (1 / (‖s‖ + k) - 1 / (‖s‖ + k + 1))
      = 1 / (8 * Real.sin (δ / 2) ^ 2) * (1 / ‖s‖ - 1 / (‖s‖ + n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc]
      ring
  refine (Finset.sum_le_sum fun k _ => norm_stirlingMu_add_nat_le hδ hδπ hs0 hs k).trans ?_
  rw [htel, show 1 / (8 * Real.sin (δ / 2) ^ 2 * ‖s‖)
    = 1 / (8 * Real.sin (δ / 2) ^ 2) * (1 / ‖s‖) from one_div_mul_one_div _ _ |>.symm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : 0 ≤ 1 / (‖s‖ + n) := by positivity
  linarith
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
theorem summable_stirlingMu {s : ℂ} (hs : s ∈ slitPlane) :
    Summable fun k : ℕ => stirlingMu (s + k) := by
  have hs0 := slitPlane_ne_zero hs
  have harg : |s.arg| < Real.pi :=
    lt_of_le_of_ne (abs_arg_le_pi s) fun h => by
      rcases abs_eq Real.pi_pos.le |>.mp h with h | h
      · exact (mem_slitPlane_iff_arg.mp hs).1 h
      · exact (neg_pi_lt_arg s).ne' h
  exact Summable.of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _)
    (sum_norm_stirlingMu_le (δ := Real.pi - |s.arg|) (by linarith)
      (by linarith [abs_nonneg s.arg]) hs0 (by linarith)))
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- 余项的积分表示：E_Γ(s) = −∫₀^∞ P₁(u)/(s + u) du，
反常积分按 lim_{X → ∞} ∫₀^X 理解（它只条件收敛）。 -/
theorem tendsto_integral_stirlingIntegrand {s : ℂ} (hs : s ∈ slitPlane) :
    Tendsto (fun X : ℝ => -∫ u in (0 : ℝ)..X, stirlingIntegrand s u) atTop (𝓝 (stirlingE s)) := by
  -- 整点处的积分是级数的部分和
  have hnat : ∀ n : ℕ, ∫ u in (0 : ℝ)..n, stirlingIntegrand s u
      = -∑ k ∈ Finset.range n, stirlingMu (s + k) := by
    intro n
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := stirlingIntegrand s)
      (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ)) (n := n) fun k _ =>
        intervalIntegrable_stirlingIntegrand hs (Nat.cast_nonneg k) (Nat.cast_nonneg (k + 1))
    simp only [Nat.cast_zero] at h
    rw [← h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => integral_stirlingIntegrand_nat hs k
  have hfl : Tendsto (fun X : ℝ => ⌊X⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have h1 : Tendsto (fun X : ℝ => ∑ k ∈ Finset.range ⌊X⌋₊, stirlingMu (s + k)) atTop
      (𝓝 (stirlingE s)) :=
    (summable_stirlingMu hs).hasSum.tendsto_sum_nat.comp hfl
  -- 剩下的一段 [⌊X⌋, X] 上的积分趋于 0
  have h2 : Tendsto (fun X : ℝ => ∫ u in (⌊X⌋₊ : ℝ)..X, stirlingIntegrand s u) atTop (𝓝 0) := by
    have hlim : Tendsto (fun X : ℝ => 1 / ((⌊X⌋₊ : ℝ) - ‖s‖)) atTop (𝓝 0) := by
      have h : Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ) - ‖s‖) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hfl)
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp h
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (‖s‖ + 2)] with X hX
    have hX0 : 0 ≤ X := by linarith [norm_nonneg s]
    have hf1 := Nat.floor_le hX0
    have hf2 := Nat.lt_floor_add_one X
    have hpos : 0 < (⌊X⌋₊ : ℝ) - ‖s‖ := by linarith
    have hbd : ∀ u ∈ Set.uIoc (⌊X⌋₊ : ℝ) X,
        ‖stirlingIntegrand s u‖ ≤ 1 / ((⌊X⌋₊ : ℝ) - ‖s‖) := by
      intro u hu
      rw [Set.uIoc_of_le hf1] at hu
      have hu0 : 0 ≤ u := (Nat.cast_nonneg _).trans hu.1.le
      have hden : (⌊X⌋₊ : ℝ) - ‖s‖ ≤ ‖s + u‖ := by
        have h := norm_sub_norm_le (u : ℂ) (-s)
        rw [norm_neg, sub_neg_eq_add, norm_real, Real.norm_of_nonneg hu0, add_comm (u : ℂ) s] at h
        linarith [hu.1]
      have hnum : ‖((Int.fract u - 1 / 2 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Int.fract_nonneg u, Int.fract_lt_one u]
      rw [stirlingIntegrand, norm_div]
      exact div_le_div₀ zero_le_one hnum hpos hden
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ?_
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [abs_le]
    constructor <;> linarith
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_stirlingIntegrand hs le_rfl (Nat.cast_nonneg ⌊X⌋₊))
    (intervalIntegrable_stirlingIntegrand hs (Nat.cast_nonneg ⌊X⌋₊) hX), hnat]
  ring
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- 余项估计：|arg s| ≤ π − δ 时 |E_Γ(s)| ≤ 1/(8 sin²(δ/2) |s|)。 -/
theorem norm_stirlingE_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (hs0 : s ≠ 0) (hs : |s.arg| ≤ Real.pi - δ) :
    ‖stirlingE s‖ ≤ 1 / (8 * Real.sin (δ / 2) ^ 2 * ‖s‖) := by
  have hsum := summable_of_sum_range_le (fun _ => norm_nonneg _)
    (sum_norm_stirlingMu_le hδ hδπ hs0 hs)
  exact (norm_tsum_le_tsum_norm hsum).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_stirlingMu_le hδ hδπ hs0 hs))
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- E_Γ 在 ℂ ∖ (−∞, 0] 上全纯。 -/
theorem differentiableOn_stirlingE : DifferentiableOn ℂ stirlingE slitPlane := by
  intro z hz
  have hz0 := slitPlane_ne_zero hz
  have harg : |z.arg| < Real.pi :=
    lt_of_le_of_ne (abs_arg_le_pi z) fun h => by
      rcases abs_eq Real.pi_pos.le |>.mp h with h | h
      · exact (mem_slitPlane_iff_arg.mp hz).1 h
      · exact (neg_pi_lt_arg z).ne' h
  set δ : ℝ := (Real.pi - |z.arg|) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδπ : δ ≤ Real.pi := by rw [hδdef]; linarith [abs_nonneg z.arg, Real.pi_pos]
  set ε : ℝ := ‖z‖ / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; exact half_pos (norm_pos_iff.mpr hz0)
  -- z 的一个开邻域，其中 |s| > ε 且 |arg s| < π − δ
  let U : Set ℂ := slitPlane ∩ {s | ε < ‖s‖ ∧ |s.arg| < Real.pi - δ}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨hs, hs1, hs2⟩
    filter_upwards [isOpen_slitPlane.mem_nhds hs,
      continuous_norm.continuousAt.eventually (lt_mem_nhds hs1),
      (continuousAt_arg hs).abs.eventually (gt_mem_nhds hs2)] with w h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hzU : z ∈ U := by
    refine ⟨hz, ?_, ?_⟩
    · show ε < ‖z‖
      rw [hεdef]
      exact half_lt_self (norm_pos_iff.mpr hz0)
    · show |z.arg| < Real.pi - δ
      rw [hδdef]
      linarith
  have hS : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (fun s => stirlingMu (s + k)) U := by
    intro k s hs
    have h0 : s + k ∈ slitPlane := by
      have h := add_ofReal_mem_slitPlane hs.1 (Nat.cast_nonneg (α := ℝ) k)
      rwa [ofReal_natCast] at h
    have h1 : s + k + 1 ∈ slitPlane := by
      have h := add_ofReal_mem_slitPlane h0 zero_le_one
      rwa [ofReal_one] at h
    unfold stirlingMu
    exact (by fun_prop (disch := assumption) : DifferentiableAt ℂ
      (fun s => (s + k + 1 / 2) * (log (s + k + 1) - log (s + k)) - 1) s).differentiableWithinAt
  have hbound : ∀ (k : ℕ) (s : ℂ), s ∈ U → ‖stirlingMu (s + k)‖
      ≤ 1 / (8 * Real.sin (δ / 2) ^ 2) * (1 / (ε + k) - 1 / (ε + k + 1)) := by
    intro k s hs
    refine (norm_stirlingMu_add_nat_le hδ hδπ (slitPlane_ne_zero hs.1) hs.2.2.le k).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : ∀ r : ℝ, 0 < r → 1 / (r + k) - 1 / (r + k + 1) = 1 / ((r + k) * (r + k + 1)) := by
      intro r hr
      have h1 : r + k ≠ 0 := by positivity
      have h2 : r + k + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hlt : ε < ‖s‖ := hs.2.1
    rw [e _ hε, e _ (hε.trans hlt)]
    gcongr
  have hsum : Summable fun k : ℕ =>
      1 / (8 * Real.sin (δ / 2) ^ 2) * (1 / (ε + k) - 1 / (ε + k + 1)) := by
    refine Summable.mul_left _ (summable_of_sum_range_le (c := 1 / ε) (fun k => ?_) fun n => ?_)
    · rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · have h : ∑ k ∈ Finset.range n, (1 / (ε + k) - 1 / (ε + k + 1)) = 1 / ε - 1 / (ε + n) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc]
          ring
      rw [h]
      have : 0 ≤ 1 / (ε + n) := by positivity
      linarith
  exact ((differentiableOn_tsum_of_summable_norm hsum hdiff hU hbound).differentiableAt
    (hU.mem_nhds hzU)).differentiableWithinAt
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- Log(1 + s/n) 的两个极限合成：(s + n + ½) Log(1 + s/n) → s。 -/
theorem tendsto_mul_log_one_add (s : ℂ) :
    Tendsto (fun n : ℕ => (s + n + 1 / 2) * log (1 + s / n)) atTop (𝓝 s) := by
  have hg : Tendsto (fun x : ℝ => (x : ℂ) * (s / x)) atTop (𝓝 s) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [mul_div_cancel₀ s (ofReal_ne_zero.mpr hx.ne')]
  have h1 : Tendsto (fun n : ℕ => (n : ℂ) * log (1 + s / n)) atTop (𝓝 s) := by
    have h := (tendsto_mul_log_one_add_of_tendsto hg).comp tendsto_natCast_atTop_atTop
    refine h.congr fun n => ?_
    simp
  have h0 : Tendsto (fun n : ℕ => s / (n : ℂ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat s
  have h2 : Tendsto (fun n : ℕ => log (1 + s / n)) atTop (𝓝 0) := by
    have hc : ContinuousAt log (1 + 0) := by
      rw [add_zero]
      exact continuousAt_clog one_mem_slitPlane
    have h := hc.tendsto.comp (h0.const_add 1)
    rw [add_zero, log_one] at h
    exact h
  have h := h1.add (h2.const_mul (s + 1 / 2))
  rw [mul_zero, add_zero] at h
  exact h.congr fun n => by ring
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- 部分和的封闭形式。 -/
theorem exp_partial_mul_prod {s : ℂ} (hs : s ∈ slitPlane) (n : ℕ) :
    exp ((s - 1 / 2) * log s + ∑ k ∈ Finset.range n, stirlingMu (s + k))
        * ∏ k ∈ Finset.range n, (s + k)
      = exp ((s + n - 1 / 2) * log (s + n) - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : s + n ∈ slitPlane := by
      have h := add_ofReal_mem_slitPlane hs (Nat.cast_nonneg (α := ℝ) n)
      rwa [ofReal_natCast] at h
    have hne : s + n ≠ 0 := slitPlane_ne_zero hmem
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← add_assoc, exp_add]
    calc exp ((s - 1 / 2) * log s + ∑ k ∈ Finset.range n, stirlingMu (s + k))
          * exp (stirlingMu (s + n)) * ((∏ k ∈ Finset.range n, (s + k)) * (s + n))
        = exp ((s - 1 / 2) * log s + ∑ k ∈ Finset.range n, stirlingMu (s + k))
          * (∏ k ∈ Finset.range n, (s + k)) * (exp (stirlingMu (s + n)) * (s + n)) := by ring
      _ = exp ((s + n - 1 / 2) * log (s + n) - n)
          * (exp (stirlingMu (s + n)) * exp (log (s + n))) := by rw [ih, exp_log hne]
      _ = exp ((s + (n + 1 : ℕ) - 1 / 2) * log (s + (n + 1 : ℕ)) - (n + 1 : ℕ)) := by
          rw [← exp_add, ← exp_add, stirlingMu]
          push_cast
          rw [show s + ((n : ℂ) + 1) = s + n + 1 by ring]
          congr 1
          ring
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- n ≥ 1 时，部分和的指数等于 Euler 序列 `GammaSeq s n` 乘以一个极限为 eˢ/√(2π) 的因子。 -/
theorem exp_partial_eq {s : ℂ} (hs : s ∈ slitPlane) {n : ℕ} (hn : 0 < n) :
    exp ((s - 1 / 2) * log s + ∑ k ∈ Finset.range n, stirlingMu (s + k))
      = GammaSeq s n * (exp ((s + n + 1 / 2) * log (1 + s / n))
          / ((√2 * Stirling.stirlingSeq n : ℝ) : ℂ)) := by
  have hmem : ∀ k : ℕ, s + k ≠ 0 := fun k => by
    have h := add_ofReal_mem_slitPlane hs (Nat.cast_nonneg (α := ℝ) k)
    rw [ofReal_natCast] at h
    exact slitPlane_ne_zero h
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hP : ∏ k ∈ Finset.range n, (s + k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hmem k
  have hfac : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  -- Log(s + n) = log n + Log(1 + s/n)
  have hlog : log (s + n) = (Real.log n : ℂ) + log (1 + s / n) := by
    have e : s + n = ((n : ℝ) : ℂ) * (1 + s / n) := by
      rw [ofReal_natCast]
      field_simp
      ring
    have hne : 1 + s / n ≠ 0 := fun h0 => hmem n (by rw [e, h0, mul_zero])
    rw [e, log_ofReal_mul hnR hne]
  -- √2 · stirlingSeq n = n! / (n^{n+½} e^{−n})
  have hst : ((√2 * Stirling.stirlingSeq n : ℝ) : ℂ) * exp ((n + 1 / 2) * (Real.log n : ℂ) - n)
      = (n ! : ℕ) := by
    have hreal : √2 * Stirling.stirlingSeq n * Real.exp ((n + 1 / 2) * Real.log n - n)
        = (n ! : ℕ) := by
      have e1 : Real.exp ((n + 1 / 2) * Real.log n - n) = √n * (n / Real.exp 1) ^ n := by
        have e2 : ((n : ℝ) + 1 / 2) * Real.log n - n
            = Real.log n * (1 / 2) + (Real.log n - 1) * n := by ring
        rw [e2, Real.exp_add, Real.exp_mul, Real.exp_mul, Real.exp_log hnR,
          ← Real.sqrt_eq_rpow, Real.exp_sub, Real.exp_log hnR, Real.rpow_natCast]
      have h2 : √(2 : ℝ) ≠ 0 := by positivity
      have h3 : √(n : ℝ) ≠ 0 := by positivity
      have h4 : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
      rw [e1, Stirling.stirlingSeq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    have h := congrArg (fun x : ℝ => (x : ℂ)) hreal
    push_cast at h ⊢
    exact h
  have hpart := exp_partial_mul_prod hs n
  have hstne : ((√2 * Stirling.stirlingSeq n : ℝ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hst
    exact hfac hst.symm
  have hexp : exp ((s + n - 1 / 2) * log (s + n) - n) * (s + n)
      = (n : ℂ) ^ s * exp ((n + 1 / 2) * (Real.log n : ℂ) - n)
        * exp ((s + n + 1 / 2) * log (1 + s / n)) := by
    have e0 : exp (log (s + n)) = s + n := exp_log (hmem n)
    have e1 : (n : ℂ) ^ s = exp ((Real.log n : ℂ) * s) := by
      rw [cpow_def_of_ne_zero hnC, ← ofReal_natCast n, ← ofReal_log hnR.le]
    calc exp ((s + n - 1 / 2) * log (s + n) - n) * (s + n)
        = exp ((s + n - 1 / 2) * log (s + n) - n) * exp (log (s + n)) := by rw [e0]
      _ = _ := by
          rw [e1, ← exp_add, ← exp_add, ← exp_add, hlog]
          congr 1
          ring
  rw [GammaSeq, Finset.prod_range_succ, ← hst]
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero hP (hmem n)) hstne)]
  linear_combination ((√2 * Stirling.stirlingSeq n : ℝ) : ℂ) * (s + n) * hpart
    + ((√2 * Stirling.stirlingSeq n : ℝ) : ℂ) * hexp
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- 定理 7.8.1（Stirling 公式，精确形式）：对 s ∈ ℂ ∖ (−∞, 0]，
Γ(s) = √(2π) exp((s − ½) Log s − s + E_Γ(s))。 -/
theorem Gamma_eq_stirling {s : ℂ} (hs : s ∈ slitPlane) :
    Gamma s = (√(2 * Real.pi) : ℝ) * exp ((s - 1 / 2) * log s - s + stirlingE s) := by
  have hsum := (summable_stirlingMu hs).hasSum.tendsto_sum_nat
  have hL : Tendsto (fun n : ℕ =>
      exp ((s - 1 / 2) * log s + ∑ k ∈ Finset.range n, stirlingMu (s + k))) atTop
      (𝓝 (exp ((s - 1 / 2) * log s + stirlingE s))) :=
    (continuous_exp.tendsto _).comp (hsum.const_add _)
  have hpi : ((√2 * √Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hst : Tendsto (fun n : ℕ => ((√2 * Stirling.stirlingSeq n : ℝ) : ℂ)) atTop
      (𝓝 ((√2 * √Real.pi : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp (Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul √2)
  have hR := (GammaSeq_tendsto_Gamma s).mul
    (((continuous_exp.tendsto s).comp (tendsto_mul_log_one_add s)).div hst hpi)
  have hEq : exp ((s - 1 / 2) * log s + stirlingE s)
      = Gamma s * (exp s / ((√2 * √Real.pi : ℝ) : ℂ)) := by
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (exp_partial_eq hs hn).symm
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (s - 1 / 2) * log s - s + stirlingE s = ((s - 1 / 2) * log s + stirlingE s) - s by ring,
    exp_sub, hEq]
  field_simp
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- E_Γ 在正实轴上取实值。 -/
theorem stirlingE_ofReal_im {x : ℝ} (hx : 0 < x) : (stirlingE x).im = 0 := by
  have h : ∀ k : ℕ, stirlingMu ((x : ℂ) + k)
      = (((x + k + 1 / 2) * (Real.log (x + k + 1) - Real.log (x + k)) - 1 : ℝ) : ℂ) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [stirlingMu]
    push_cast [ofReal_log (show (0 : ℝ) ≤ x + k by positivity),
      ofReal_log (show (0 : ℝ) ≤ x + k + 1 by positivity)]
    ring
  rw [stirlingE, tsum_congr h, ← ofReal_tsum, ofReal_im]
end BookTheorems.Ch07

namespace BookTheorems.Ch07
open Complex Filter Topology
open scoped Nat
/-- 定理 7.8.1（Stirling 公式）：ℂ ∖ (−∞, 0] 上存在全纯函数 L = log Γ，满足 e^{L(s)} = Γ(s)，
在正实轴上取实值，并且 L(s) = (s − ½) Log s − s + ½ log(2π) + E(s)，其中
E(s) = −∫₀^∞ ({u} − ½)/(s + u) du（按 X → ∞ 时 ∫₀^X 的极限理解）；
对 0 < δ ≤ π，在扇形 |arg s| ≤ π − δ 内 |E(s)| ≤ 1/(8 sin²(δ/2) |s|)。 -/
theorem thm_7_8_1 : ∃ L E : ℂ → ℂ, DifferentiableOn ℂ L slitPlane ∧
    (∀ s ∈ slitPlane, exp (L s) = Gamma s) ∧ (∀ x : ℝ, 0 < x → (L x).im = 0) ∧
    (∀ s ∈ slitPlane,
      L s = (s - 1 / 2) * log s - s + (1 / 2 * Real.log (2 * Real.pi) : ℝ) + E s) ∧
    (∀ s ∈ slitPlane, Tendsto
      (fun X : ℝ => -∫ u in (0 : ℝ)..X, ((Int.fract u - 1 / 2 : ℝ) : ℂ) / (s + u)) atTop
      (𝓝 (E s))) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ Real.pi → ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ Real.pi - δ →
      ‖E s‖ ≤ 1 / (8 * Real.sin (δ / 2) ^ 2 * ‖s‖) := by
  refine ⟨logGammaBranch, stirlingE, ?_, fun s hs => ?_, fun x hx => ?_, fun _ _ => rfl,
    fun s hs => tendsto_integral_stirlingIntegrand hs,
    fun δ hδ hδπ s hs0 hs => norm_stirlingE_le hδ hδπ hs0 hs⟩
  · unfold logGammaBranch
    refine DifferentiableOn.add (fun s hs => ?_) differentiableOn_stirlingE
    have hs' : s ∈ slitPlane := hs
    exact (by fun_prop (disch := assumption) : DifferentiableAt ℂ (fun s => (s - 1 / 2) * log s - s
      + (1 / 2 * Real.log (2 * Real.pi) : ℝ)) s).differentiableWithinAt
  · have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have hc : exp ((1 / 2 * Real.log (2 * Real.pi) : ℝ) : ℂ) = (√(2 * Real.pi) : ℝ) := by
      rw [← ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2π, mul_comm (1 / 2 : ℝ)]
    rw [Gamma_eq_stirling hs, ← hc, ← exp_add, logGammaBranch]
    congr 1
    ring
  · rw [logGammaBranch, add_im, stirlingE_ofReal_im hx, ← ofReal_log hx.le]
    have e : ((x : ℂ) - 1 / 2) * (Real.log x : ℂ) - x + (1 / 2 * Real.log (2 * Real.pi) : ℝ)
        = (((x - 1 / 2) * Real.log x - x + 1 / 2 * Real.log (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, ofReal_im, add_zero]
end BookTheorems.Ch07

namespace BookTheorems.Genealogy
open Complex
/-- Γ 框（下半）：Stirling 公式。ℂ ∖ (−∞, 0] 上存在全纯函数 L = log Γ（正实轴上取实值），
L(s) = (s − ½) Log s − s + ½ log(2π) + E(s)，E(s) = −∫₀^∞ ({u} − ½)/(s + u) du，
且 |arg s| ≤ π − δ 时 |E(s)| ≤ 1/(8 sin²(δ/2) |s|)。（§7.8，定理 7.8.1）

【导读】证明只用 Mathlib：先把 E 写成级数 Σ_k μ(s + k)，μ(w) = (w + ½)(Log(w + 1) − Log w) − 1，
由 Euler 极限公式与 n! 的 Stirling 公式得 Γ(s) = √(2π) exp((s − ½) Log s − s + E(s))；
再逐项估计 μ 并裂项求和，得到余项的界；最后在每个 [k, k + 1] 上积分，证明 E 等于书中的积分。
反常积分只条件收敛，写成 X → ∞ 时 ∫₀^X 的极限。 -/
theorem N13_stirling : ∃ L E : ℂ → ℂ, DifferentiableOn ℂ L slitPlane ∧
    (∀ s ∈ slitPlane, Complex.exp (L s) = Complex.Gamma s) ∧
    (∀ x : ℝ, 0 < x → (L x).im = 0) ∧
    (∀ s ∈ slitPlane, L s = (s - 1 / 2) * Complex.log s - s
      + (1 / 2 * Real.log (2 * Real.pi) : ℝ) + E s) ∧
    (∀ s ∈ slitPlane, Filter.Tendsto
      (fun X : ℝ => -∫ u in (0 : ℝ)..X, ((Int.fract u - 1 / 2 : ℝ) : ℂ) / (s + u)) Filter.atTop
      (nhds (E s))) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ Real.pi → ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ Real.pi - δ →
      ‖E s‖ ≤ 1 / (8 * Real.sin (δ / 2) ^ 2 * ‖s‖) :=
  BookTheorems.Ch07.thm_7_8_1
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N13_stirling
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N13_stirling
