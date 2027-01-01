import BookTheorems.Genealogy.Labels
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# 谱系图标注 L10：素数定理

mathlib 已有素数定理 π(x) ~ x/log x（`Nat.isEquivalent_primeCounting`）。书中写成 π(x) ~ Li(x)，
其中 Li(x) = ∫_2^x dt/log t。这里用分部积分证明 Li(x) ~ x/log x，两式相接即得。
本文件只用到 mathlib。
-/

open Filter Asymptotics MeasureTheory

namespace BookTheorems.Genealogy

/-- 分部积分：Li(x) = x/log x − 2/log 2 + ∫_2^x dt/log² t（x ≥ 2）。 -/
theorem Li_eq_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    Li x = x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
  have hx1 : 1 < x := by linarith
  have h1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 x :=
    ii_one_div_log (by norm_num) hx1
  have h2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) hx1
  have hderiv : ∀ t ∈ Set.uIcc 2 x,
      HasDerivAt (fun t : ℝ => t / Real.log t) (1 / Real.log t - 1 / Real.log t ^ 2) t := by
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := (le_min le_rfl hx).trans ht.1
    have ht0 : t ≠ 0 := by linarith
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h := (hasDerivAt_id' t).div (Real.hasDerivAt_log ht0) hl
    refine h.congr_deriv ?_
    have e : Real.log t / Real.log t ^ 2 = 1 / Real.log t := by field_simp
    rw [mul_inv_cancel₀ ht0, one_mul, sub_div, e]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (h1.sub h2)
  rw [intervalIntegral.integral_sub h1 h2] at h
  unfold Li
  linarith

/-- Li(x) ~ x/log x（x → ∞）。 -/
theorem Li_isEquivalent_div_log : Li ~[atTop] fun x : ℝ => x / Real.log x := by
  -- 1 = o(x/log x)
  have hone : (fun _ : ℝ => (1 : ℝ)) =o[atTop] fun x : ℝ => x / Real.log x := by
    have h := (isBigO_refl (fun x : ℝ => 1 / Real.log x) atTop).mul_isLittleO
      Real.isLittleO_log_id_atTop
    refine h.congr' ?_ (Eventually.of_forall fun x => ?_)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_mul_cancel₀ (1 : ℝ) (Real.log_pos hx).ne'
    · show 1 / Real.log x * x = x / Real.log x
      ring
  -- x/log² x = o(x/log x)
  have hsq : (fun x : ℝ => x / Real.log x ^ 2) =o[atTop] fun x : ℝ => x / Real.log x := by
    have h0 : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have h1 : (fun x : ℝ => (Real.log x)⁻¹) =o[atTop] fun _ : ℝ => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).mpr h0
    have h := (isBigO_refl (fun x : ℝ => x / Real.log x) atTop).mul_isLittleO h1
    exact h.congr (fun x => by ring) (fun x => by ring)
  have hint := Chebyshev.integral_one_div_log_sq_isBigO.trans_isLittleO hsq
  have hsub := hint.sub (hone.const_mul_left (2 / Real.log 2))
  refine IsLittleO.isEquivalent (hsub.congr' ?_ EventuallyEq.rfl)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Pi.sub_apply, Li_eq_div_log_add_integral hx]
  ring

/-- L10　素数定理：π(x) ~ Li(x)（x → ∞）。（定理 1.3.1） -/
theorem L10_prime_number_theorem : primePi ~[atTop] Li :=
  IsEquivalent.trans Nat.isEquivalent_primeCounting Li_isEquivalent_div_log.symm

/-- L10　素数定理的等价写法：ψ(x) ~ x（x → ∞）。 -/
theorem L10_psi_isEquivalent : psi ~[atTop] fun x : ℝ => x :=
  Chebyshev.isEquivalent_psi_id

end BookTheorems.Genealogy
