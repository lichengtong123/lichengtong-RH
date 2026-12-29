import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.N17_zeta_fe_equiv 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
open Complex
/-- 两种函数方程只差 Γ 因子的恒等式：对非整数 s，
π^{−s/2}Γ(s/2) · 2^s π^{s−1} sin(πs/2) Γ(1 − s) = π^{−(1−s)/2}Γ((1−s)/2)。
由 Legendre 倍元公式（取 z = (1 − s)/2）与余元公式（取 z = s/2）得到。 -/
theorem gamma_factor_identity {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)
        * (2 ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s))
      = (Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) := by
  have hP : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hQ : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hQP : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  -- s 不是整数，所以 Γ(1 − s/2) ≠ 0，sin(πs/2) ≠ 0
  have hg2 : Complex.Gamma (1 - s / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm => hs (2 * m + 2) ?_
    push_cast
    linear_combination -2 * hm
  have hS : Complex.sin (Real.pi * s / 2) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    refine hs (2 * k) ?_
    push_cast
    apply mul_left_cancel₀ hP
    linear_combination 2 * hk
  -- 倍元公式（z = (1 − s)/2）：Γ((1 − s)/2) Γ(1 − s/2) = Γ(1 − s) 2^s √π
  have dup := Complex.Gamma_mul_Gamma_add_half ((1 - s) / 2)
  rw [show (1 : ℂ) - 2 * ((1 - s) / 2) = s by ring, show 2 * ((1 - s) / 2) = 1 - s by ring,
    show (1 - s) / 2 + 1 / 2 = 1 - s / 2 by ring] at dup
  -- 余元公式（z = s/2）：Γ(s/2) Γ(1 − s/2) sin(πs/2) = π
  have hrefl : Complex.Gamma (s / 2) * Complex.Gamma (1 - s / 2) * Complex.sin (Real.pi * s / 2)
      = (Real.pi : ℂ) := by
    have h := Complex.Gamma_mul_Gamma_one_sub (s / 2)
    rw [show (Real.pi : ℂ) * (s / 2) = Real.pi * s / 2 by ring] at h
    rw [h, div_mul_cancel₀ _ hS]
  -- π 的幂次：π^{−s/2} π^{s−1} π = π^{s/2} = π^{−(1−s)/2} √π
  have e1 : (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s - 1) * (Real.pi : ℂ)
      = (Real.pi : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ hP, show -s / 2 + (s - 1) = s / 2 - 1 by ring,
      Complex.cpow_sub _ _ hP, Complex.cpow_one, div_mul_cancel₀ _ hP]
  have e2 : (Real.pi : ℂ) ^ (-(1 - s) / 2) * ((Real.sqrt Real.pi : ℝ) : ℂ)
      = (Real.pi : ℂ) ^ (s / 2) := by
    rw [hQP, ← Complex.cpow_add _ _ hP]
    congr 1
    ring
  have pw := e1.trans e2.symm
  apply mul_right_cancel₀ (mul_ne_zero hg2 hQ)
  linear_combination
    ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s - 1) * 2 ^ s * Complex.Gamma (1 - s)
        * ((Real.sqrt Real.pi : ℝ) : ℂ)) * hrefl
      - ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s - 1) * (Real.pi : ℂ)) * dup
      + (Complex.Gamma ((1 - s) / 2) * Complex.Gamma (1 - s / 2)) * pw
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open Complex
/-- ζ 框中的 ⇕：两种函数方程等价。把 ζ(s)、ζ(1 − s) 换成任意的 a、b，二者作为 a、b 之间的关系
互相推出，差别只是 Γ 因子的恒等式 `gamma_factor_identity`（§9.5；Γ 的性质见 §7.4）。 -/
theorem N17_zeta_fe_equiv {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) (a b : ℂ) :
    a = 2 ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s) * b
      ↔ (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * a
        = (Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) * b := by
  have hK := gamma_factor_identity hs
  have hG1 : (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero fun m hm => hs (-(2 * m)) ?_)
    · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      exact Complex.exp_ne_zero _
    · push_cast
      linear_combination 2 * hm
  constructor
  · intro h
    rw [h, ← hK]
    ring
  · intro h
    apply mul_left_cancel₀ hG1
    rw [h, ← hK]
    ring
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.N17_zeta_fe_equiv
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.N17_zeta_fe_equiv
