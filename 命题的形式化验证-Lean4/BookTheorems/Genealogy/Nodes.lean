import BookTheorems.Genealogy.Labels
import BookTheorems.Ch07.Mathlib
import BookTheorems.Ch07.Stirling

/-!
# 谱系图节点框内的公式与命题

谱系图 16 个节点框中写有公式或命题的框是 ζ、Γ、ξ、零点、Li、N(T) 六个。这里把其中的命题写成
定理，名字以程序号开头（N01–N28，按节点 J、π、θ、ψ、μ、Λ、Li、Γ、ζ、ξ、N(T)、零点、RH、算术等价、
Hadamard 乘积、Ξ 的次序，同一框内从上到下、从左到右编号；N01–N06 等只是定义，没有定理）；多数直接引用各章已证的定理，三条在此补证（对称函数方程的书中写法、
两种函数方程只差 Γ 因子的恒等式、非平凡零点的对称性）。
未形式化的框内内容（Hardy 定理、复的 li 与 Ei、N(T) 的定义）及其理由见 `Status.md`。
-/

open Complex

namespace BookTheorems.Genealogy

/-! ### ζ 框 -/

/-- ζ 框（上半）：ζ(s) = Σ_{n ≥ 1} 1/n^s = ∏_p 1/(1 − p^{−s})（Re s > 1）。（§5.3，定理 5.3.1） -/
theorem N14_zeta_dirichlet_euler {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s ∧
      riemannZeta s = ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ :=
  ⟨zeta_eq_tsum_one_div_nat_add_one_cpow hs, BookTheorems.Ch05.thm_5_3_1 hs⟩

/-- ζ 框（下半）：ζ 延拓到 s ∈ ℂ ∖ {1}，在那里全纯。（§9.5） -/
theorem N15_zeta_continuation {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta hs

/-- ζ 框（下半）：非对称函数方程 ζ(s) = 2^s π^{s−1} sin(πs/2) Γ(1 − s) ζ(1 − s)。（§9.3，定理 9.3.1） -/
theorem N16_zeta_fe_asymmetric {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    riemannZeta s = 2 ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2)
      * Complex.Gamma (1 - s) * riemannZeta (1 - s) :=
  BookTheorems.Ch09.thm_9_3_1 hs

/-- ζ 框（下半）：对称函数方程 π^{−s/2}Γ(s/2)ζ(s) = π^{−(1−s)/2}Γ((1−s)/2)ζ(1−s)。（§9.4）

除去 Γ(s/2) 或 Γ((1−s)/2) 的极点，即 s ≠ 0, −2, −4, … 且 s ≠ 1, 3, 5, …；在这些点上书中的等式按
极限理解，Lean 中 Γ 在极点取约定值 0，故排除。由 mathlib 的完备 ζ 函数方程 Λ(1 − s) = Λ(s) 与
Λ(s) = π^{−s/2}Γ(s/2)ζ(s) 得到。 -/
theorem N18_zeta_fe_symmetric {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) (hs' : ∀ n : ℕ, 1 - s ≠ -(2 * n)) :
    (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s
      = (Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) * riemannZeta (1 - s) := by
  have h0 : s ≠ 0 := by simpa using hs 0
  have h1 : 1 - s ≠ 0 := by simpa using hs' 0
  have hG : Gammaℝ s ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    exact hs n hn
  have hG' : Gammaℝ (1 - s) ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    exact hs' n hn
  have e1 : Gammaℝ s * riemannZeta s = completedRiemannZeta s := by
    rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hG]
  have e2 : Gammaℝ (1 - s) * riemannZeta (1 - s) = completedRiemannZeta (1 - s) := by
    rw [riemannZeta_def_of_ne_zero h1, mul_div_cancel₀ _ hG']
  rw [← Gammaℝ_def s, ← Gammaℝ_def (1 - s), e1, e2, completedRiemannZeta_one_sub]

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

/-! ### Γ 框 -/

/-- Γ 框（上半）：Γ(s) = ∫_0^∞ t^{s−1} e^{−t} dt（Re s > 0）。（§7.2） -/
theorem N10_gamma_integral {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s = ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) :=
  BookTheorems.Ch07.gamma_eq_integral hs

/-- Γ 框（下半）：亚纯延拓；极点为 0, −1, −2, …（在其余点可微，在 −n 处不连续）。（§7.4，定理 7.4.1） -/
theorem N11_gamma_meromorphic :
    MeromorphicOn Complex.Gamma Set.univ ∧
      (∀ s : ℂ, (∀ m : ℕ, s ≠ -m) → DifferentiableAt ℂ Complex.Gamma s) ∧
      ∀ n : ℕ, ¬ ContinuousAt Complex.Gamma (-n) :=
  BookTheorems.Ch07.thm_7_4_1

/-- Γ 框（下半）：余元公式 Γ(s)Γ(1 − s) = π / sin(πs)。（§7.5，定理 7.5.1） -/
theorem N12_gamma_reflection (s : ℂ) :
    Complex.Gamma s * Complex.Gamma (1 - s) = (Real.pi : ℂ) / Complex.sin (Real.pi * s) :=
  BookTheorems.Ch07.thm_7_5_1 s

/-- Γ 框（下半）：倍元公式 Γ(s)Γ(s + 1/2) = 2^{1−2s} √π Γ(2s)。（§7.7，定理 7.7.1）

【导读】Mathlib 的 `Complex.Gamma_mul_Gamma_add_half` 对一切复数 s 成立：在 2s 为非正整数处，
Mathlib 约定 Γ 在极点取值 0，两端都是 0。书中定理只在 2s ∉ {0, −1, −2, …} 时陈述，是它的特例。 -/
theorem N12_gamma_duplication (s : ℂ) :
    Complex.Gamma s * Complex.Gamma (s + 1 / 2)
      = (2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (2 * s) := by
  rw [Complex.Gamma_mul_Gamma_add_half]
  ring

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

/-! ### ξ 框 -/

/-- ξ 框：ξ(s) = ξ(1 − s)。（§10.2，命题 10.2.3；与 L20 相同） -/
theorem N19_xi_symm (s : ℂ) : xi s = xi (1 - s) :=
  BookTheorems.Ch10.prop_10_2_3 s

/-! ### 零点框 -/

/-- 零点框：平凡零点 ζ(−2(n + 1)) = 0，即 −2, −4, −6, …。（§9.6） -/
theorem N23_zero_trivial (n : ℕ) : riemannZeta (-2 * (n + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one n

/-- 零点框：非平凡零点在开临界带 0 < Re ρ < 1 内。（推论 9.6.3；与 L26 相同） -/
theorem N21_zero_strip {ρ : ℂ} (hz : riemannZeta ρ = 0) (hnt : ¬∃ n : ℕ, ρ = -2 * (n + 1)) :
    0 < ρ.re ∧ ρ.re < 1 :=
  L26_zeros_in_critical_strip hz hnt

/-- 临界带内的零点 ρ，1 − ρ 也是零点（由 ξ(1 − s) = ξ(s)）。 -/
theorem riemannZeta_one_sub_eq_zero_of_strip {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : riemannZeta (1 - ρ) = 0 := by
  have hx : BookExamples.Xi.xi ρ = 0 := (BookExamples.Xi.xi_eq_zero_iff ρ h0 h1).mpr hz
  have h0' : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have h1' : (1 - ρ).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
  exact (BookExamples.Xi.xi_eq_zero_iff (1 - ρ) h0' h1').mp
    (by rw [BookExamples.Xi.xi_one_sub]; exact hx)

/-- 零点框：非平凡零点关于实轴与临界线对称：ρ 是零点，则 ρ̄、1 − ρ、1 − ρ̄ 也是零点。
关于实轴的对称来自 ζ(s̄) = ζ(s)‾（定理 5.6.1），关于临界线的对称来自函数方程。 -/
theorem N24_zero_symmetry {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (starRingEnd ℂ ρ) = 0 ∧ riemannZeta (1 - ρ) = 0 ∧
      riemannZeta (1 - starRingEnd ℂ ρ) = 0 := by
  have hc : riemannZeta (starRingEnd ℂ ρ) = 0 := by
    rw [BookTheorems.Ch05.thm_5_6_1, hz, map_zero]
  refine ⟨hc, riemannZeta_one_sub_eq_zero_of_strip hz h0 h1, ?_⟩
  exact riemannZeta_one_sub_eq_zero_of_strip hc (by rwa [Complex.conj_re])
    (by rwa [Complex.conj_re])

/-! ### Li 框 -/

/-- Li 框（上半）：Li(x) = ∫_2^x dt/log t（定义，见 L32）。 -/
theorem N07_Li_def (x : ℝ) : Li x = ∫ t in (2 : ℝ)..x, 1 / Real.log t := rfl

end BookTheorems.Genealogy
