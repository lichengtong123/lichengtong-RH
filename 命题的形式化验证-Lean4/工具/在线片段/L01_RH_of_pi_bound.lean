import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L01_RH_of_pi_bound 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- 素数计数函数 π(x) = #{p ≤ x : p 为素数}（实变量）。 -/
noncomputable abbrev primePi (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- Li(x) = ∫_2^x dt/log t。 -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
/-- 第二 Chebyshev 函数 ψ(x) = Σ_{n ≤ x} Λ(n)。 -/
noncomputable abbrev psi (x : ℝ) : ℝ := Chebyshev.psi x
end BookTheorems.Genealogy

namespace BookExamples
/-- 书中的陈述：临界带内的零点实部都等于 1/2。
`def` 给一个对象起名字；`RHBook : Prop` 表示它是一个命题（Prop），
`:=` 后面是这个命题的内容。本例只定义命题。例题 8 证明两种陈述等价。现代证明及核验范围见本书第 22.8 节。 -/
def RHBook : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2
end BookExamples

namespace BookTheorems.Ch09
open Complex
open Set MeasureTheory Filter
open scoped Real
open HurwitzZeta
/-- ω(x) = ∑_{n≥1} e^{−πn²x}。 -/
noncomputable def omega (x : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) ^ 2 * x)
end BookTheorems.Ch09

namespace BookExamples.CriticalStrip
open Complex
open scoped Real
/-- 第一步：若 ζ(s) = 0 且 Re s ≤ 0，则 s 是平凡零点。 -/
theorem trivial_of_re_nonpos {s : ℂ} (hz : riemannZeta s = 0) (hre : s.re ≤ 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  -- 记 s = 1 − w，则 Re w ≥ 1。
  -- `obtain ⟨w, rfl⟩ : ∃ w, s = 1 - w := …`：先证明“存在 w 使 s = 1 − w”（取 w = 1 − s），
  -- 再取出这个 w，并用 `rfl` 把条件和目标中的 s 全部替换为 1 − w。
  obtain ⟨w, rfl⟩ : ∃ w, s = 1 - w := ⟨1 - s, by ring⟩
  have hwre : 1 ≤ w.re := by
    -- hre 原为 Re(1 − w) ≤ 0；按 Re(a − b) = Re a − Re b、Re 1 = 1 改写成 1 − Re w ≤ 0。
    rw [sub_re, one_re] at hre
    -- 由线性不等式 1 − Re w ≤ 0 推出 1 ≤ Re w。
    linarith
  -- w ≠ 1：否则 s = 0，而 ζ(0) = −1/2 ≠ 0。
  have hw1 : w ≠ 1 := by
    -- 反证：假设 w = 1，并代入。
    rintro rfl
    rw [sub_self, riemannZeta_zero] at hz
    norm_num at hz
  -- w 不是非正整数（它的实部 ≥ 1）。
  have hwn : ∀ n : ℕ, w ≠ -n := by
    -- 反证：任取自然数 n，假设 w = −n（记作 h），则 Re w = −n ≤ 0，与 Re w ≥ 1 矛盾。
    intro n h
    rw [h, neg_re, natCast_re] at hwre
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  -- 函数方程：0 = ζ(1 − w) = 2 (2π)^(−w) Γ(w) cos(πw/2) ζ(w)。
  -- `riemannZeta_one_sub` 需要两个条件：w 不是非正整数（hwn）、w ≠ 1（hw1）。
  have hfe := riemannZeta_one_sub hwn hw1
  -- 已知 ζ(1 − w) = 0（hz），代入函数方程左边。
  rw [hz] at hfe
  have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
  have hΓ : Gamma w ≠ 0 := Gamma_ne_zero hwn
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (2 * (π : ℂ)) ^ (-w) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero hπ))
  -- 其余因子都不为零，所以 cos(πw/2) = 0。
  have hcos : cos (π * w / 2) = 0 := by
    -- `hfe.symm` 把等式两边对调：乘积 = 0。
    have h0 := hfe.symm
    -- `mul_eq_zero`：乘积为零当且仅当某个因子为零。再用已知的“不为零”逐个排除，
    -- 只剩 cos(πw/2) = 0。
    simp only [mul_eq_zero, hζw, hΓ, hpow, two_ne_zero, or_false, false_or] at h0
    exact h0
  -- cos(πw/2) = 0 推出 w = 2k + 1。
  -- `cos_eq_zero_iff`：cos θ = 0 当且仅当存在整数 k 使 θ = (2k + 1)π/2。取出这个 k。
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp hcos
  have hwk : w = 2 * k + 1 := by
    have h2 : (π : ℂ) * (w - (2 * k + 1)) = 0 := by linear_combination 2 * hk
    -- 乘积为零，分两种情形：π = 0（与 hπ 矛盾）或 w − (2k + 1) = 0。
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hπ
    · linear_combination h
  -- `subst` 把 w 全部替换为 2k + 1。
  subst hwk
  -- 于是 s = −2k；由 Re s ≤ 0 得 k ≥ 0，由 s ≠ 0 得 k ≠ 0。
  have hk0' : 0 ≤ k := by
    have h3 : (1 : ℂ) - (2 * k + 1) = ((-2 * k : ℤ) : ℂ) := by push_cast; ring
    rw [h3, intCast_re] at hre
    have h4 : -2 * k ≤ 0 := by exact_mod_cast hre
    -- `omega` 处理整数的线性算术：由 −2k ≤ 0 得 0 ≤ k。
    omega
  have hkne : k ≠ 0 := by
    rintro rfl
    simp at hw1
  -- 取 n = k − 1，即 s = −2(n + 1)。
  -- 要证“存在 n”，`refine ⟨(k - 1).toNat, ?_⟩` 给出 n = k − 1（化为自然数），
  -- `?_` 是剩下要证的等式 s = −2(n + 1)。
  refine ⟨(k - 1).toNat, ?_⟩
  have hn : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have hnC : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by exact_mod_cast hn
  rw [hnC]
  ring
end BookExamples.CriticalStrip

namespace BookExamples.CriticalStrip
open Complex
open scoped Real
/-- 第二步：非平凡零点都在开临界带 0 < Re s < 1 内。 -/
theorem mem_criticalStrip {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  -- 目标是“0 < Re s 且 Re s < 1”，`constructor` 拆成两个目标。
  constructor
  · -- 反证：假设 ¬(0 < Re s)，`push Not` 化为 Re s ≤ 0。
    -- 由第一步，s 是平凡零点，与条件 hnt（s 不是平凡零点）矛盾。
    by_contra h
    push Not at h
    exact hnt (trivial_of_re_nonpos hz h)
  · -- 反证：假设 ¬(Re s < 1)，即 1 ≤ Re s。此时 ζ(s) ≠ 0，与 hz 矛盾。
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hz
end BookExamples.CriticalStrip

namespace BookExamples.CriticalStrip
open Complex
open scoped Real
/-- 推论：mathlib 的黎曼猜想陈述与书中的陈述等价。 -/
theorem riemannHypothesis_iff_book : RiemannHypothesis ↔ RHBook := by
  constructor
  · -- mathlib 陈述 ⇒ 书中陈述：临界带内的零点不是平凡零点，也不是 s = 1。
    -- h 是 mathlib 陈述（作为假设）；再引入 s 与书中陈述的三个条件。
    intro h s hz h0 h1
    -- 用 h 推出 Re s = 1/2，还要提供 h 的另两个条件，它们成为两个新目标：
    -- s 不是平凡零点；s ≠ 1。
    apply h s hz
    · -- 若 s = −2(n + 1)，则 Re s < 0，与 0 < Re s（h0）矛盾。
      rintro ⟨n, rfl⟩
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp at h0
      linarith
    · -- 若 s = 1，则 Re s = 1，与 Re s < 1（h1）矛盾。
      rintro rfl
      simp at h1
  · -- 书中陈述 ⇒ mathlib 陈述：由第二步，非平凡零点都在临界带内。
    -- 条件 s ≠ 1 用不到，用 `_` 引入而不起名字（InfoView 中显示为 x✝）。
    intro h s hz hnt _
    obtain ⟨h0, h1⟩ := mem_criticalStrip hz hnt
    exact h s hz h0 h1
end BookExamples.CriticalStrip

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L28　RH 的内容：临界带内的零点实部都等于 ½。它与 mathlib 的陈述 `RiemannHypothesis` 等价。
本书主线不以 RH 为前提；这里只核对陈述，不证明 RH。 -/
theorem L28_RH_statement :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  BookExamples.CriticalStrip.riemannHypothesis_iff_book
end BookTheorems.Genealogy

namespace BookExamples.Xi
open Complex
/-- 书中的 ξ 函数，用 Λ₀ 写成在整个复平面都有定义的形式。 -/
noncomputable def xi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
end BookExamples.Xi

namespace BookExamples.Xi
open Complex
/-- 与书中定义一致：s ≠ 0、1 时，ξ(s) = ½ s(s−1) Λ(s)。 -/
theorem xi_eq (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  -- 先准备 1 − s ≠ 0，后面消去分母 1 − s 时要用。
  -- `Ne.symm h1` 把 s ≠ 1 改写成 1 ≠ s；`sub_ne_zero.mpr` 由 1 ≠ s 得到 1 − s ≠ 0。
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  -- 用 Λ = Λ₀ − 1/s − 1/(1−s) 改写目标右边的 Λ（截图中的“改写前”“改写后”即这一行）。
  rw [completedRiemannZeta_eq]
  -- 展开 ξ 的定义，目标中两边都只含 Λ₀ 与有理式。
  unfold xi
  -- 消去分母 s、1 − s、2；它会在已知条件中找到 h0 : s ≠ 0 与 h1' : 1 − s ≠ 0。
  field_simp
  -- 剩下的是多项式恒等式。
  ring
end BookExamples.Xi

namespace BookExamples.Xi
open Complex
/-- 右半平面 Re s > 0（s ≠ 1）上，ξ(s) = ½ s(s−1) Gammaℝ(s) ζ(s)，即书中的原始公式。 -/
theorem xi_eq_zeta (s : ℂ) (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * Gammaℝ s * riemannZeta s / 2 := by
  -- 由 Re s > 0 得 s ≠ 0：用反证法。`rintro rfl` 假设 s = 0 并把 s 全部换成 0，
  -- 于是 hs 变为 0 < Re 0，`simp at hs` 把它化简为假，矛盾。
  have h0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  -- Re s > 0 时 Gammaℝ(s) ≠ 0（mathlib 定理）。
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  -- 由 ζ = Λ / Gammaℝ 反解出 Λ = Gammaℝ · ζ
  have hΛ : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero h0]
    field_simp
  -- 先用 `xi_eq` 把 ξ 写成 ½ s(s−1) Λ(s)，再把 Λ 换成 Gammaℝ · ζ，最后整理。
  rw [xi_eq s h0 h1, hΛ]
  ring
end BookExamples.Xi

namespace BookExamples.Xi
open Complex
/-- 结论 4：在临界带 0 < Re s < 1 内，ξ(s) = 0 当且仅当 ζ(s) = 0。 -/
theorem xi_eq_zero_iff (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    xi s = 0 ↔ riemannZeta s = 0 := by
  -- 准备四个“不为零”的条件，方法同上：临界带内 s ≠ 0、s ≠ 1。
  have h0 : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have h1 : s ≠ 1 := by
    rintro rfl
    simp at hs1
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  -- 把 ξ(s) 写成 s(s−1) Gammaℝ(s) ζ(s) / 2。
  rw [xi_eq_zeta s hs0 h1]
  -- “当且仅当”拆成两个方向，各用 `·` 证明。
  constructor
  · -- ⇒：乘积为零，而 s、s − 1、Gammaℝ(s)、2 都不为零，所以 ζ(s) = 0。
    intro h
    simpa [h0, h1', hG] using h
  · -- ⇐：ζ(s) = 0 时乘积显然为零。
    intro h
    simp [h]
end BookExamples.Xi

namespace BookExamples.Xi
open Complex
/-- 结论 2：ξ(1−s) = ξ(s)，由 Λ₀ 的函数方程直接得到。 -/
theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  -- 展开定义后，左边含 Λ₀(1 − s)。
  unfold xi
  -- 用 Λ₀ 的函数方程 Λ₀(1 − s) = Λ₀(s) 改写。
  rw [completedRiemannZeta₀_one_sub]
  -- 剩下 (1 − s)(1 − s − 1) = s(s − 1)，多项式恒等式。
  ring
end BookExamples.Xi

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
/-- 只要 ζ 在 ½ < Re s < 1 内没有零点，RH 就成立（左半边的零点由 ξ(1 − s) = ξ(s) 对称过来）。 -/
theorem RH_of_no_zeros_right
    (h : ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 < ρ.re → ρ.re < 1 → False) : RiemannHypothesis := by
  rw [L28_RH_statement]
  intro s hs h0 h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hx : BookExamples.Xi.xi s = 0 := (BookExamples.Xi.xi_eq_zero_iff s h0 h1).mpr hs
    have h0' : 0 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have h1' : (1 - s).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hz := (BookExamples.Xi.xi_eq_zero_iff (1 - s) h0' h1').mp
      (by rw [BookExamples.Xi.xi_one_sub]; exact hx)
    exact h (1 - s) hz (by rw [Complex.sub_re, Complex.one_re]; linarith) h1'
  · exact h s hs hgt h1
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
/-- 尾部函数：t > 1 时取 E(t)，否则取 0。它的 Mellin 变换在 −s 处就是 ∫_1^∞ E(t) t^{−s−1} dt。 -/
noncomputable def tailFn (E : ℝ → ℝ) : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun t => (E t : ℂ)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem tailFn_measurable {E : ℝ → ℝ} (hE : Measurable E) : Measurable (tailFn E) :=
  (Complex.measurable_ofReal.comp hE).indicator measurableSet_Ioi
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem tailFn_locInt {E : ℝ → ℝ} (hE : Measurable E) {β C : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ t : ℝ, 1 ≤ t → |E t| ≤ C * t ^ β) : LocallyIntegrableOn (tailFn E) (Ioi 0) := by
  have hC : 0 ≤ C := by
    have h := hb 1 le_rfl
    rw [Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  have hcont : Continuous fun t : ℝ => C * (|t| + 1) ^ β :=
    continuous_const.mul ((continuous_abs.add continuous_const).rpow_const fun _ => Or.inr hβ)
  refine (LocallyIntegrable.mono hcont.locallyIntegrable (tailFn_measurable hE).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)).locallyIntegrableOn _
  show ‖tailFn E t‖ ≤ ‖C * (|t| + 1) ^ β‖
  have hpos : 0 ≤ C * (|t| + 1) ^ β := mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  rw [Real.norm_of_nonneg hpos]
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    rw [tailFn, indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
    calc |E t| ≤ C * t ^ β := hb t ht1
      _ ≤ C * (|t| + 1) ^ β := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact Real.rpow_le_rpow (by linarith) (by rw [abs_of_nonneg (by linarith)]; linarith) hβ
  · rw [tailFn, indicator_of_notMem ht, norm_zero]
    exact hpos
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem tailFn_top {E : ℝ → ℝ} {β C : ℝ} (hb : ∀ t : ℝ, 1 ≤ t → |E t| ≤ C * t ^ β) :
    tailFn E =O[atTop] (· ^ (-(-β))) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [tailFn, indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht), Complex.norm_real, Real.norm_eq_abs,
    neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact hb t ht.le
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem tailFn_bot (E : ℝ → ℝ) (b : ℝ) : tailFn E =O[𝓝[>] 0] (· ^ (-b)) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
  have hnot : t ∉ Ioi (1 : ℝ) := fun h => absurd ht.2 (not_lt.mpr (le_of_lt h))
  exact (indicator_of_notMem hnot _).symm
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem tailFn_smul_eq (E : ℝ → ℝ) (s : ℂ) :
    (fun t : ℝ => (t : ℂ) ^ (-s - 1) • tailFn E t)
      = (Ioi (1 : ℝ)).indicator (fun t => (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  funext t
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [tailFn, indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul,
      show -s - 1 = -(s + 1) by ring]
    ring
  · rw [tailFn, indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem tailFn_integrableOn {E : ℝ → ℝ} (hE : Measurable E) {β C : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ t : ℝ, 1 ≤ t → |E t| ≤ C * t ^ β) {s : ℂ} (hs : β < s.re) :
    IntegrableOn (fun t => (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hc := mellinConvergent_of_isBigO_rpow (a := -β) (b := (-s).re - 1) (s := -s)
    (tailFn_locInt hE hβ hb) (tailFn_top hb) (by rw [Complex.neg_re]; linarith) (tailFn_bot E _)
    (by linarith)
  unfold MellinConvergent at hc
  rw [tailFn_smul_eq, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)]
    at hc
  exact hc
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem psi_sub_measurable : Measurable fun t : ℝ => psi t - t :=
  ((measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Ioc 0 n, Λ k)).comp
    Nat.measurable_floor).sub measurable_id
end BookTheorems.Genealogy

namespace BookTheorems.Ch04
open Complex
open scoped Real FourierTransform SchwartzMap
open Finset Filter Asymptotics in
/-- 定理 4.3.6（Dirichlet 级数与部分和的积分联系）：设 A(x) = ∑_{n ≤ x} aₙ，
F(s) = ∑_{n≥1} aₙ n^{−s}。则对 Re s > max(0, σ_a)，F(s) = s ∫_1^∞ A(x) x^{−s−1} dx，
其中 σ_a 是绝对收敛横坐标。

mathlib 的 `LSeries_eq_mul_integral` 要求：部分和 A(n) = O(n^r)（某个 0 ≤ r < Re s），
且级数在 s 处收敛。这里补证书中的条件 Re s > max(0, σ_a) 蕴含这两条：
取 max(0, σ_a) < r < Re s，则 ∑ |aₖ| k^{−r} 收敛，记其和为 C，于是
|A(n)| ≤ ∑_{k≤n} |aₖ| ≤ n^r ∑_{k≤n} |aₖ| k^{−r} ≤ C n^r。 -/
theorem thm_4_3_6 (a : ℕ → ℂ) {s : ℂ} (hs0 : 0 < s.re)
    (hsa : LSeries.abscissaOfAbsConv a < s.re) :
    LSeries a s = s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, a k) * t ^ (-(s + 1)) := by
  -- 取实数 r，使 max(0, σ_a) < r < Re s
  have hmax : max (0 : EReal) (LSeries.abscissaOfAbsConv a) < (s.re : EReal) :=
    max_lt (by exact_mod_cast hs0) hsa
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hmax
  have hr0 : 0 < r := by exact_mod_cast (le_max_left _ _).trans_lt hr1
  have hra : LSeries.abscissaOfAbsConv a < ((r : ℂ).re : EReal) := by
    simpa using (le_max_right _ _).trans_lt hr1
  have hrs : r < s.re := by exact_mod_cast hr2
  -- ∑ |aₖ| k^{−r} 收敛
  have hsum : Summable fun k => ‖LSeries.term a r k‖ :=
    summable_norm_iff.mpr (LSeriesSummable_of_abscissaOfAbsConv_lt_re hra)
  -- 部分和 A(n) = O(n^r)
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n => (n : ℝ) ^ r := by
    refine IsBigO.of_bound (∑' k, ‖LSeries.term a r k‖) (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖∑ k ∈ Icc 1 n, a k‖ ≤ ∑ k ∈ Icc 1 n, ‖a k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Icc 1 n, ‖LSeries.term a r k‖ * (n : ℝ) ^ r := by
          refine sum_le_sum fun k hk => ?_
          have hk1 := (mem_Icc.mp hk).1
          have hkn := (mem_Icc.mp hk).2
          have hk0 : k ≠ 0 := by omega
          have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
          have hle : (k : ℝ) ^ r ≤ (n : ℝ) ^ r :=
            Real.rpow_le_rpow hkpos.le (by exact_mod_cast hkn) hr0.le
          rw [LSeries.norm_term_eq]
          simp only [hk0, ↓reduceIte, ofReal_re]
          rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hkpos r)]
          exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = (∑ k ∈ Icc 1 n, ‖LSeries.term a r k‖) * (n : ℝ) ^ r := (sum_mul _ _ _).symm
      _ ≤ (∑' k, ‖LSeries.term a r k‖) * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (hsum.sum_le_tsum _ fun k _ => norm_nonneg _) (by positivity)
  exact LSeries_eq_mul_integral a hr0.le hrs
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re hsa) hO
end BookTheorems.Ch04

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L16　Mellin 变换：由 ψ 到 ζ：−ζ′(s)/ζ(s) = s ∫_1^∞ ψ(x) x^{−s−1} dx（Re s > 1）。

由定理 4.3.6（Dirichlet 级数与部分和的积分联系）取系数 Λ(n)，再用 L17。 -/
theorem L16_mellin_psi {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s
      = s * ∫ t in Set.Ioi (1 : ℝ), ((psi t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have habs : LSeries.abscissaOfAbsConv (fun n => (Λ n : ℂ)) < s.re :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y hy =>
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)).trans_lt
      (by exact_mod_cast hs)
  have hI : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (Λ k : ℂ)) = ((psi t : ℝ) : ℂ) := fun t => by
    have hset : Finset.Icc 1 ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [show psi t = ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, Λ n from rfl, Complex.ofReal_sum, hset]
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    BookTheorems.Ch04.thm_4_3_6 _ (by linarith) habs]
  simp_rw [hI]
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem tailFn_mellin_eq (E : ℝ → ℝ) (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), (E t : ℂ) * (t : ℂ) ^ (-(s + 1)) = mellin (tailFn E) (-s) := by
  unfold mellin
  rw [tailFn_smul_eq, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem halfPlane_diff_one_isOpen (β : ℝ) : IsOpen ({s : ℂ | β < s.re} \ {1}) :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem riemannZeta_analyticOnNhd (β : ℝ) :
    AnalyticOnNhd ℂ riemannZeta ({s : ℂ | β < s.re} \ {1}) :=
  DifferentiableOn.analyticOnNhd (fun _ hs => (differentiableAt_riemannZeta hs.2).differentiableWithinAt)
    (halfPlane_diff_one_isOpen β)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem tailFn_differentiableAt {E : ℝ → ℝ} (hE : Measurable E) {β C : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ t : ℝ, 1 ≤ t → |E t| ≤ C * t ^ β) {s : ℂ} (hs : β < s.re) :
    DifferentiableAt ℂ (fun s => mellin (tailFn E) (-s)) s := by
  have h := mellin_differentiableAt_of_isBigO_rpow (a := -β) (b := (-s).re - 1) (s := -s)
    (tailFn_locInt hE hβ hb) (tailFn_top hb) (by rw [Complex.neg_re]; linarith) (tailFn_bot E _)
    (by linarith)
  exact h.comp s differentiableAt_id.neg
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
/-- 半平面 Re s > β 去掉 s = 1 后仍是连通的（β < 1）。 -/
theorem halfPlane_diff_one_isPreconnected {β : ℝ} (hβ : β < 1) :
    IsPreconnected ({s : ℂ | β < s.re} \ {1}) := by
  have hU : {s : ℂ | β < s.re} \ {1}
      = ((({s : ℂ | β < s.re} ∩ {s : ℂ | s.re < 1}) ∪ ({s : ℂ | β < s.re} ∩ {s : ℂ | 0 < s.im}))
        ∪ {s : ℂ | 1 < s.re}) ∪ ({s : ℂ | β < s.re} ∩ {s : ℂ | s.im < 0}) := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy s.re 1 with h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨h1, h⟩))
      · rcases lt_trichotomy s.im 0 with h' | h' | h'
        · exact Or.inr ⟨h1, h'⟩
        · exact absurd (Complex.ext (by simp [h]) (by simp [h'])) h2
        · exact Or.inl (Or.inl (Or.inr ⟨h1, h'⟩))
      · exact Or.inl (Or.inr h)
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | h) | ⟨h1, h2⟩)
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨by linarith, fun h' => by rw [h'] at h; simp at h⟩
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
  rw [hU]
  have c1 := ((convex_halfSpace_re_gt β).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have c3 := ((convex_halfSpace_re_gt β).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have c2 := (convex_halfSpace_re_gt 1).isPreconnected
  have c4 := ((convex_halfSpace_re_gt β).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have h13 := c1.union (⟨(β + 1) / 2, 1⟩ : ℂ)
    (show β < (β + 1) / 2 ∧ (β + 1) / 2 < 1 from ⟨by linarith, by linarith⟩)
    (show β < (β + 1) / 2 ∧ (0 : ℝ) < 1 from ⟨by linarith, one_pos⟩) c3
  have h132 := h13.union (⟨2, 1⟩ : ℂ)
    (Or.inr (show β < 2 ∧ (0 : ℝ) < 1 from ⟨by linarith, one_pos⟩))
    (show (1 : ℝ) < 2 by norm_num) c2
  exact h132.union (⟨2, -1⟩ : ℂ) (Or.inr (show (1 : ℝ) < 2 by norm_num))
    (show β < 2 ∧ (-1 : ℝ) < 0 from ⟨by linarith, by norm_num⟩) c4
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
theorem two_mem_halfPlane_diff_one {β : ℝ} (hβ : β < 1) :
    (⟨2, 0⟩ : ℂ) ∈ {s : ℂ | β < s.re} \ {1} :=
  ⟨show β < 2 by linarith, fun h => by
    have h' := congrArg Complex.re h
    norm_num at h'⟩
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
/-- 恒等定理：在 {Re s > β} \ {1} 上解析、且在 Re s > 1 上相等的两个函数处处相等。 -/
theorem eqOn_halfPlane_diff_one {β : ℝ} (hβ : β < 1) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f ({s : ℂ | β < s.re} \ {1}))
    (hg : AnalyticOnNhd ℂ g ({s : ℂ | β < s.re} \ {1}))
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) : EqOn f g ({s : ℂ | β < s.re} \ {1}) := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg (halfPlane_diff_one_isPreconnected hβ)
    (two_mem_halfPlane_diff_one hβ) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (⟨2, 0⟩ : ℂ) ∈ {s : ℂ | 1 < s.re} from show (1 : ℝ) < 2 by norm_num)] with s hs
  exact h s hs
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
/-- L1（ψ 一条的充分性）：若对每个 δ > 0 都有 |ψ(x) − x| ≤ C x^{1/2+δ}（x ≥ 1），则 RH 成立。
证明：−ζ′/ζ(s) − s/(s − 1) = s ∫_1^∞ (ψ(x) − x) x^{−s−1} dx 的右边在 Re s > ½ + δ 上解析；
由恒等定理 ζ′ = −ζ · A 在 {Re s > ½ + δ} \ {1} 上成立（A 解析）。若 ζ(ρ) = 0 且阶为 m + 1，
则左边在 ρ 的阶为 m，右边的阶至少为 m + 1，矛盾。 -/
theorem L01_RH_of_psi_bound
    (hψ : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |psi x - x| ≤ C * x ^ (1 / 2 + δ)) :
    RiemannHypothesis := by
  refine RH_of_no_zeros_right fun ρ hρ h1 h2 => ?_
  -- 【导读】只需证明 ½ < Re ρ < 1 处 ζ(ρ) ≠ 0（左半边的零点由函数方程对称过来）。
  -- 取 β 介于 ½ 与 Re ρ 之间，使用 δ = β − ½ 时的误差界 |ψ(x) − x| ≤ C x^β。
  set β := (1 / 2 + ρ.re) / 2 with hβdef
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β < 1 := by linarith
  have hβρ : β < ρ.re := by linarith
  obtain ⟨C, hC⟩ := hψ (β - 1 / 2) (by linarith)
  have hb : ∀ t : ℝ, 1 ≤ t → |(fun t : ℝ => psi t - t) t| ≤ C * t ^ β := fun t ht => by
    have h := hC t ht
    rwa [show 1 / 2 + (β - 1 / 2) = β by ring] at h
  set E : ℝ → ℝ := fun t => psi t - t with hEdef
  set F : ℂ → ℂ := fun s => mellin (tailFn E) (-s) with hFdef
  set A : ℂ → ℂ := fun s => s * (F s + 1 / (s - 1)) with hAdef
  -- 第一步（Re s > 1）：由 L16，−ζ′/ζ(s) = s ∫₁^∞ ψ(x) x^{−s−1} dx。把 ψ(x) 拆成 (ψ(x) − x) + x，
  -- x 那一部分积出 s/(s − 1)，于是 −ζ′/ζ = s·(F(s) + 1/(s − 1)) = A(s)，即 ζ′ = −ζ·A。
  -- 这里 F(s) = ∫₁^∞ (ψ(x) − x) x^{−s−1} dx，写成尾部函数 tailFn 的 Mellin 变换。
  have hid : ∀ s : ℂ, 1 < s.re → deriv riemannZeta s = -(riemannZeta s * A s) := by
    intro s hs
    have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
    have hs1 : s - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    have hs1' : -s + 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
    have hsplit : ∫ t in Ioi (1 : ℝ), ((psi t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
        = (∫ t in Ioi (1 : ℝ), (E t : ℂ) * (t : ℂ) ^ (-(s + 1)))
          + ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) := by
      rw [← integral_add (tailFn_integrableOn psi_sub_measurable hβ0 hb (by linarith))
        (integrableOn_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) zero_lt_one)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
      have hc : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        rw [show -s = -(s + 1) + 1 by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]
        ring
      rw [hc]
      push_cast
      ring
    have hpow : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
      rw [integral_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) zero_lt_one,
        Complex.ofReal_one, Complex.one_cpow, eq_div_iff hs1, div_mul_eq_mul_div, div_eq_iff hs1']
      ring
    have h16 := L16_mellin_psi hs
    rw [hsplit, hpow, tailFn_mellin_eq] at h16
    have h16' : -deriv riemannZeta s = A s * riemannZeta s := by
      rw [div_eq_iff hz] at h16
      exact h16
    linear_combination (-1 : ℂ) * h16'
  -- 第二步：误差界保证 F 在 Re s > β 上解析，所以 A 在 {Re s > β} 去掉 s = 1 的区域上解析。
  -- 这个区域连通，由恒等定理，ζ′ = −ζ·A 在整个区域上成立，而不只是在 Re s > 1 上。
  have hD := halfPlane_diff_one_isOpen β
  have hζ := riemannZeta_analyticOnNhd β
  have hAd : DifferentiableOn ℂ A ({s : ℂ | β < s.re} \ {1}) := fun s hs =>
    (differentiableAt_id.mul ((tailFn_differentiableAt psi_sub_measurable hβ0 hb hs.1).add
      ((differentiableAt_const _).div (differentiableAt_id.sub_const 1)
        (sub_ne_zero.mpr hs.2)))).differentiableWithinAt
  have hAa := hAd.analyticOnNhd hD
  have hR : AnalyticOnNhd ℂ (fun s => -(riemannZeta s * A s)) ({s : ℂ | β < s.re} \ {1}) :=
    (hζ.mul hAa).neg
  have hEq := eqOn_halfPlane_diff_one hβ1 hζ.deriv hR hid
  have hρD : ρ ∈ {s : ℂ | β < s.re} \ {1} :=
    ⟨hβρ, fun h => by rw [h] at h2; simp at h2⟩
  -- 第三步：零点阶数的矛盾。ζ 不恒为零，所以它在 ρ 处的零点阶有限，记为 m + 1（≥ 1，因为 ζ(ρ) = 0）。
  -- 求导后 ζ′ 在 ρ 处的阶是 m；而 −ζ·A 的阶是 (m + 1) 加上 A 的阶，至少为 m + 1。两者相等，矛盾。
  have hζρ : AnalyticAt ℂ riemannZeta ρ := hζ ρ hρD
  have hfin : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hζ
      (halfPlane_diff_one_isPreconnected hβ1) (two_mem_halfPlane_diff_one hβ1) hρD ?_
    rw [(hζ _ (two_mem_halfPlane_diff_one hβ1)).analyticOrderAt_eq_zero.mpr
      (riemannZeta_ne_zero_of_one_lt_re (show (1 : ℝ) < 2 by norm_num))]
    simp
  set n := (analyticOrderAt riemannZeta ρ).toNat with hndef
  have hn : analyticOrderAt riemannZeta ρ = n := (ENat.natCast_toNat_eq_self.mpr hfin).symm
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, hζρ.analyticOrderAt_eq_zero] at hn
    exact hn hρ
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hderiv := analyticOrderAt_deriv_of_pos hζρ (n := m) (by rw [hn, hm, Nat.cast_succ])
  have hev : deriv riemannZeta =ᶠ[𝓝 ρ] -(riemannZeta * A) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hρD) hEq
  rw [analyticOrderAt_congr hev, analyticOrderAt_neg, analyticOrderAt_mul hζρ (hAa ρ hρD), hn, hm]
    at hderiv
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by
    rw [← hderiv]
    exact le_self_add
  have : m + 1 ≤ m := by exact_mod_cast hle
  omega
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
/-- 第一 Chebyshev 函数 θ(x) = Σ_{p ≤ x} log p。 -/
noncomputable abbrev theta (x : ℝ) : ℝ := Chebyshev.theta x
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem primePi_monotone : Monotone primePi := fun _ _ hab =>
  Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_le_floor hab))
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem continuousOn_inv_uIcc {x : ℝ} (hx : 2 ≤ x) : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc 2 x) :=
  continuousOn_inv₀.mono fun _ ht => mem_compl_singleton_iff.mpr
    (lt_of_lt_of_le two_pos ((le_min le_rfl hx).trans ht.1)).ne'
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem continuousOn_one_div_log : ContinuousOn (fun u : ℝ => 1 / Real.log u) (Ioi 1) :=
  continuousOn_const.div
    (Real.continuousOn_log.mono fun u (hu : u ∈ Ioi (1 : ℝ)) =>
      mem_compl_singleton_iff.mpr (zero_lt_one.trans hu).ne')
    fun u (hu : u ∈ Ioi (1 : ℝ)) => (Real.log_pos hu).ne'
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem ii_one_div_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun u : ℝ => 1 / Real.log u) volume a b :=
  (continuousOn_one_div_log.mono fun u (hu : u ∈ uIcc a b) =>
    show (1 : ℝ) < u from lt_of_lt_of_le (lt_min ha hb) hu.1).intervalIntegrable
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem hasDerivAt_Li {t : ℝ} (ht : 1 < t) : HasDerivAt Li (1 / Real.log t) t := by
  unfold Li
  exact intervalIntegral.integral_hasDerivAt_right (ii_one_div_log (by norm_num) ht)
    (continuousOn_one_div_log.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (continuousOn_one_div_log.continuousAt (Ioi_mem_nhds ht))
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem continuousOn_Li {x : ℝ} (hx : 2 ≤ x) : ContinuousOn Li (uIcc 2 x) := fun _ ht =>
  (hasDerivAt_Li (by have := (le_min le_rfl hx).trans ht.1; linarith)).continuousAt.continuousWithinAt
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L4　由 π 表出 θ（Abel 求和）：θ(x) = π(x) log x − ∫_2^x π(t)/t dt（x ≥ 2）。

【导读】θ(x) = Σ_{p ≤ x} log p 是以 log 为权重对素数求和。Abel 求和（分部求和）把"对素数求和"
换成"对 π 的积分"：Σ_{p ≤ x} log p = π(x) log x − ∫_2^x π(t) (log t)′ dt，其中 (log t)′ = 1/t；
下限取 2 是因为 t < 2 时 π(t) = 0。Mathlib 已有这条定理，这里直接引用并换成谱系图的记号。
对照附录 B（Abel 求和与 Stieltjes 积分）。 -/
theorem L04_theta_eq_pi_log_sub_integral {x : ℝ} (hx : 2 ≤ x) :
    theta x = primePi x * Real.log x - ∫ t in (2 : ℝ)..x, primePi t / t :=
  Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hx
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
theorem Li_two : Li 2 = 0 := intervalIntegral.integral_same
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- 分部积分：∫_2^x Li(t)/t dt = Li(x) log x − (x − 2)。 -/
theorem integral_Li_div {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, Li t / t = Li x * Real.log x - (x - 2) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := Li)
    (u' := fun t => 1 / Real.log t) (v := Real.log) (v' := fun t => t⁻¹) (a := 2) (b := x)
    (fun t ht => hasDerivAt_Li (by have := (le_min le_rfl hx).trans ht.1; linarith))
    (fun t ht => Real.hasDerivAt_log
      (lt_of_lt_of_le two_pos ((le_min le_rfl hx).trans ht.1)).ne')
    (ii_one_div_log (by norm_num) (by linarith)) (continuousOn_inv_uIcc hx).intervalIntegrable
  have h1 : ∫ t in (2 : ℝ)..x, 1 / Real.log t * Real.log t = ∫ t in (2 : ℝ)..x, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      have h2 : (2 : ℝ) ≤ t := (le_min le_rfl hx).trans ht.1
      exact div_mul_cancel₀ (1 : ℝ) (Real.log_pos (by linarith)).ne'
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one, Li_two, zero_mul, sub_zero] at h
  simp_rw [div_eq_mul_inv]
  exact h
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- 由 π 的误差界得到 θ 的误差界：|θ(x) − x| ≤ 2 + 2C x^β log x（x ≥ 2）。 -/
theorem theta_sub_bound {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hb : ∀ t : ℝ, 2 ≤ t → |primePi t - Li t| ≤ C * t ^ β) {x : ℝ} (hx : 2 ≤ x) :
    |theta x - x| ≤ 2 + 2 * C * x ^ β * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hπi : IntervalIntegrable (fun t => primePi t / t) volume 2 x := by
    have h := primePi_monotone.intervalIntegrable.mul_continuousOn (continuousOn_inv_uIcc hx)
      (μ := volume) (a := 2) (b := x)
    simp_rw [← div_eq_mul_inv] at h
    exact h
  have hLii : IntervalIntegrable (fun t => Li t / t) volume 2 x :=
    ((continuousOn_Li hx).div continuousOn_id fun t ht =>
      (lt_of_lt_of_le two_pos ((le_min le_rfl hx).trans ht.1)).ne').intervalIntegrable
  have hsplit : ∫ t in (2 : ℝ)..x, primePi t / t
      = (∫ t in (2 : ℝ)..x, Li t / t) + ∫ t in (2 : ℝ)..x, (primePi t / t - Li t / t) := by
    rw [← intervalIntegral.integral_add hLii (hπi.sub hLii)]
    congr 1
    ext t
    ring
  have hI : |∫ t in (2 : ℝ)..x, (primePi t / t - Li t / t)| ≤ C * x ^ β * Real.log x := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hx
      (f := fun t => primePi t / t - Li t / t) (g := fun t => C * x ^ β * t⁻¹) (Eventually.of_forall fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        show ‖primePi t / t - Li t / t‖ ≤ C * x ^ β * t⁻¹
        rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ((hb t (by linarith [ht.1])).trans ?_)
          (inv_nonneg.mpr ht0.le)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le ht.2 hβ) hC)
      ((continuousOn_const.mul (continuousOn_inv_uIcc hx)).intervalIntegrable)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inv_of_pos two_pos hx0]
      at hle
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (Real.rpow_nonneg hx0.le _)))
    exact Real.log_le_log (by linarith) (by linarith)
  have hE := hb x hx
  rw [L04_theta_eq_pi_log_sub_integral hx, hsplit, integral_Li_div hx]
  have expr : primePi x * Real.log x - (Li x * Real.log x - (x - 2)
      + ∫ t in (2 : ℝ)..x, (primePi t / t - Li t / t)) - x
      = (primePi x - Li x) * Real.log x - 2 - ∫ t in (2 : ℝ)..x, (primePi t / t - Li t / t) := by
    ring
  rw [expr]
  have h1 := abs_le.mp hE
  have h2 := abs_le.mp hI
  have h3 := mul_le_mul_of_nonneg_right h1.2 hlog0
  have h4 := mul_le_mul_of_nonneg_right h1.1 hlog0
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [h2.1, h2.2, h3, h4]
end BookTheorems.Genealogy

namespace BookTheorems.Ch02
open Real Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt
/-- 定理（ψ 与 θ）：对 x ≥ 1，ψ(x) = ∑_{k=1}^{ν(x)} θ(x^{1/k})，其中 ν(x) = ⌊log₂ x⌋。

mathlib 的结论对 x ≥ 0 成立，ν(x) 写作 ⌊log x / log 2⌋；`Real.logb 2 x` 按定义就是 log x / log 2。 -/
theorem thm_2_psi_eq_sum_theta {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x
      = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, Chebyshev.theta (x ^ ((1 : ℝ) / k)) := by
  rw [Real.logb]
  exact Chebyshev.psi_eq_sum_theta (by linarith)
end BookTheorems.Ch02

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L6　由 θ 表出 ψ：ψ(x) = Σ_{k ≥ 1} θ(x^{1/k})。

k > log₂ x 时 x^{1/k} < 2，θ(x^{1/k}) = 0，所以和式只到 ⌊log₂ x⌋。（第 2 章） -/
theorem L06_psi_eq_sum_theta {x : ℝ} (hx : 1 ≤ x) :
    psi x = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, theta (x ^ ((1 : ℝ) / k)) :=
  BookTheorems.Ch02.thm_2_psi_eq_sum_theta hx
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- ψ(x) − θ(x) = Σ_{k ≥ 2} θ(x^{1/k}) ∈ [0, 2√x log x]（x ≥ 2）。 -/
theorem psi_sub_theta_bound {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ psi x - theta x ∧ psi x - theta x ≤ 2 * Real.log x * x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  rw [L06_psi_eq_sum_theta hx1]
  have hK1 : 1 ≤ ⌊Real.logb 2 x⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one, Real.le_logb_iff_rpow_le (by norm_num) hx0, Real.rpow_one]
    exact hx)
  have hmem : 1 ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩
  rw [← Finset.add_sum_erase _ _ hmem, Nat.cast_one, div_one, Real.rpow_one, add_sub_cancel_left]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  constructor
  · exact Finset.sum_nonneg fun k _ => Chebyshev.theta_nonneg _
  have hterm : ∀ k ∈ (Finset.Icc 1 ⌊Real.logb 2 x⌋₊).erase 1,
      theta (x ^ ((1 : ℝ) / k)) ≤ Real.log 4 * x ^ (1 / 2 : ℝ) := by
    intro k hk
    have hk1 := Finset.ne_of_mem_erase hk
    have hk2 : 2 ≤ k := by
      have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).1
      omega
    refine (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le _)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
      (Real.log_nonneg (by norm_num))
    exact one_div_le_one_div_of_le two_pos (by exact_mod_cast hk2)
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hcard : (((Finset.Icc 1 ⌊Real.logb 2 x⌋₊).erase 1).card : ℝ) ≤ Real.logb 2 x := by
    have h1 : ((Finset.Icc 1 ⌊Real.logb 2 x⌋₊).erase 1).card ≤ ⌊Real.logb 2 x⌋₊ :=
      Finset.card_erase_le.trans (by simp)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.logb_nonneg (by norm_num) hx1))
  have hlogb : Real.logb 2 x * Real.log 2 = Real.log x := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
  calc _ ≤ _ := hsum
    _ ≤ Real.logb 2 x * (Real.log 4 * x ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (Real.log_nonneg (by norm_num)) hR0)
    _ = 2 * Real.log x * x ^ (1 / 2 : ℝ) := by
        rw [hlog4, ← hlogb]
        ring
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set
/-- L1（von Koch 一条的充分性）：若对每个 δ > 0 都有 |π(x) − Li(x)| ≤ C x^{1/2+δ}（x ≥ 2），则 RH 成立。
证明：由 Abel 求和（L4）与 Li 的分部积分得 θ 的误差界，加上 ψ − θ = O(√x log x)（L6），
得到 ψ 的误差界，再用 `L01_RH_of_psi_bound`。 -/
theorem L01_RH_of_pi_bound
    (hπ : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |primePi x - Li x| ≤ C * x ^ (1 / 2 + δ)) :
    RiemannHypothesis := by
  refine L01_RH_of_psi_bound fun δ hδ => ?_
  obtain ⟨C, hC⟩ := hπ (δ / 2) (by linarith)
  have hC0 : 0 ≤ C := by
    by_contra hneg
    have hp : 0 < (2 : ℝ) ^ (1 / 2 + δ / 2) := Real.rpow_pos_of_pos two_pos _
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hp
    linarith [(abs_nonneg _).trans (hC 2 le_rfl)]
  refine ⟨(4 + 4 * C) / δ + 2, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hX1 : 1 ≤ x ^ (1 / 2 + δ) := Real.one_le_rpow hx (by linarith)
  have hK : 2 ≤ (4 + 4 * C) / δ + 2 := by
    have : 0 ≤ (4 + 4 * C) / δ := div_nonneg (by linarith) hδ.le
    linarith
  rcases lt_or_ge x 2 with hx2 | hx2
  · have h0 : psi x = 0 := Chebyshev.psi_eq_zero_of_lt_two hx2
    rw [h0, zero_sub, abs_neg, abs_of_pos hxpos]
    calc x ≤ 2 * 1 := by linarith
      _ ≤ ((4 + 4 * C) / δ + 2) * x ^ (1 / 2 + δ) :=
          mul_le_mul hK hX1 zero_le_one (by linarith)
  have hθ := theta_sub_bound (by linarith) hC0 hC hx2
  obtain ⟨hψ0, hψ1⟩ := psi_sub_theta_bound hx2
  set L := Real.log x with hLdef
  set P := x ^ (1 / 2 + δ / 2) with hPdef
  set Q := x ^ (δ / 2) with hQdef
  set R := x ^ (1 / 2 : ℝ) with hRdef
  set X := x ^ (1 / 2 + δ) with hXdef
  have hL0 : 0 ≤ L := Real.log_nonneg hx
  have hP0 : 0 ≤ P := Real.rpow_nonneg hxpos.le _
  have hR0 : 0 ≤ R := Real.rpow_nonneg hxpos.le _
  have hL : L * (δ / 2) ≤ Q := (le_div_iff₀ (by linarith)).mp (Real.log_le_rpow_div hxpos.le (by linarith))
  have e1 : P * Q = X := by
    rw [hPdef, hQdef, hXdef, ← Real.rpow_add hxpos]
    ring_nf
  have e2 : R * Q ≤ X := by
    rw [hRdef, hQdef, hXdef, ← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hS : |psi x - x| ≤ 2 * L * R + (2 + 2 * C * P * L) := by
    have h := abs_le.mp hθ
    have hLR : 0 ≤ L * R := mul_nonneg hL0 hR0
    refine abs_le.mpr ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  have t1 : 2 * L * R * δ ≤ 4 * X := by
    have h := mul_le_mul_of_nonneg_left hL hR0
    nlinarith [h, e2]
  have t2 : 2 * C * P * L * δ ≤ 4 * C * X := by
    have h := mul_le_mul_of_nonneg_left hL (mul_nonneg hC0 hP0)
    have e1' : C * (P * Q) = C * X := by rw [e1]
    nlinarith [h, e1']
  have t3 : 2 * δ ≤ 2 * δ * X := by nlinarith [hX1, hδ]
  have key : δ * |psi x - x| ≤ 4 * X + 4 * C * X + 2 * δ * X := by
    have h := mul_le_mul_of_nonneg_left hS hδ.le
    nlinarith [h, t1, t2, t3]
  have h1 : |psi x - x| - 2 * X ≤ (4 + 4 * C) * X / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith [key]
  calc |psi x - x| ≤ (4 + 4 * C) * X / δ + 2 * X := by linarith
    _ = ((4 + 4 * C) / δ + 2) * X := by ring
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L01_RH_of_pi_bound
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L01_RH_of_pi_bound
