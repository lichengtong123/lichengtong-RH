import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L30_Xi 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookExamples.Xi
open Complex
/-- 书中的 ξ 函数，用 Λ₀ 写成在整个复平面都有定义的形式。 -/
noncomputable def xi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
end BookExamples.Xi

namespace BookTheorems.Genealogy
/-- ξ(s) = ½ s(s − 1) π^{−s/2} Γ(s/2) ζ(s)（整函数）。 -/
noncomputable abbrev xi (s : ℂ) : ℂ := BookExamples.Xi.xi s
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
/-- Ξ(z) = ξ(½ + iz)。 -/
noncomputable abbrev Xi (z : ℂ) : ℂ := xi (1 / 2 + Complex.I * z)
end BookTheorems.Genealogy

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

namespace BookExamples.Xi
open Complex
/-- 结论 3：ξ(0) = ½。 -/
theorem xi_zero : xi 0 = 1 / 2 := by
  -- 展开定义：ξ(0) = (0 · (0 − 1) · Λ₀(0) + 1) / 2，第一项为 0。
  -- 这里不需要知道 Λ₀(0) 的值，这正是改用 Λ₀ 定义的好处。
  simp [xi]
end BookExamples.Xi

namespace BookExamples.Xi
open Complex
/-- 结论 3：ξ(1) = ½。 -/
theorem xi_one : xi 1 = 1 / 2 := by
  -- 同理，ξ(1) = (1 · 0 · Λ₀(1) + 1) / 2 = ½。
  simp [xi]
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

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- ξ 的共轭对称性：ξ(s̄) = ξ(s)‾。由 mathlib 的 `completedRiemannZeta_conj` 得到。 -/
theorem xi_conj (s : ℂ) :
    BookExamples.Xi.xi (starRingEnd ℂ s) = starRingEnd ℂ (BookExamples.Xi.xi s) := by
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat _ 2
  by_cases h0 : s = 0
  · subst h0
    simp [BookExamples.Xi.xi_zero, h2]
  by_cases h1 : s = 1
  · subst h1
    simp [BookExamples.Xi.xi_one, h2]
  have h0' : starRingEnd ℂ s ≠ 0 := by simpa using h0
  have h1' : starRingEnd ℂ s ≠ 1 := by
    intro h
    apply h1
    simpa using congrArg (starRingEnd ℂ) h
  rw [BookExamples.Xi.xi_eq s h0 h1, BookExamples.Xi.xi_eq _ h0' h1', completedRiemannZeta_conj]
  simp [map_div₀, map_mul, map_sub, h2]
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

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- Re s ≥ 1 时 ξ(s) ≠ 0（s = 1 时 ξ(1) = ½；其余用 ζ(s) ≠ 0）。 -/
theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : BookExamples.Xi.xi s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    rw [BookExamples.Xi.xi_one]
    norm_num
  have h0 : s ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hs
    linarith
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith)
  have hz := riemannZeta_ne_zero_of_one_le_re hs
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [BookExamples.Xi.xi_eq_zeta s (by linarith) h1]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1') hG) hz) two_ne_zero
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- ξ 的零点都在开临界带 0 < Re s < 1 内（Re s ≤ 0 的情形由 ξ(1 − s) = ξ(s) 化归）。 -/
theorem xi_zero_mem_strip {s : ℂ} (h : BookExamples.Xi.xi s = 0) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra hc
    have hc' := not_lt.mp hc
    apply xi_ne_zero_of_one_le_re (s := 1 - s) (by rw [Complex.sub_re, Complex.one_re]; linarith)
    rw [BookExamples.Xi.xi_one_sub]
    exact h
  · by_contra hc
    exact xi_ne_zero_of_one_le_re (not_lt.mp hc) h
end BookTheorems.Genealogy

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

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
theorem re_half_add_I_mul (w : ℂ) : (1 / 2 + Complex.I * w).re = 1 / 2 - w.im := by
  simp
  ring
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L30　变量代换 Ξ(z) = ξ(½ + iz)：Ξ 是偶函数，在实轴上取实值；
并且 RH 等价于 Ξ 的零点全为实数。 -/
theorem L30_Xi :
    (∀ z : ℂ, Xi (-z) = Xi z) ∧ (∀ t : ℝ, (Xi t).im = 0) ∧
      (RiemannHypothesis ↔ ∀ z : ℂ, Xi z = 0 → z.im = 0) := by
  -- 【导读】第一部分：Ξ 是偶函数。½ − iz = 1 − (½ + iz)，所以 Ξ(−z) = ξ(1 − s) = ξ(s) = Ξ(z)，
  -- 用的是函数方程 ξ(1 − s) = ξ(s)。
  have heven : ∀ z : ℂ, Xi (-z) = Xi z := fun z => by
    show BookExamples.Xi.xi (1 / 2 + Complex.I * -z) = BookExamples.Xi.xi (1 / 2 + Complex.I * z)
    rw [← BookExamples.Xi.xi_one_sub (1 / 2 + Complex.I * z)]
    congr 1
    ring
  refine ⟨heven, fun t => ?_, ?_⟩
  -- 第二部分：t 为实数时 Ξ(t) 是实数。ξ 满足 ξ(s̄) = ξ(s)‾（xi_conj），½ + it 的共轭是 ½ − it，
  -- 于是 Ξ(t)‾ = Ξ(−t) = Ξ(t)，虚部为 0。
  · have hc : starRingEnd ℂ (Xi t) = Xi t := by
      show starRingEnd ℂ (BookExamples.Xi.xi (1 / 2 + Complex.I * t))
        = BookExamples.Xi.xi (1 / 2 + Complex.I * t)
      rw [← xi_conj]
      have harg : starRingEnd ℂ (1 / 2 + Complex.I * (t : ℂ)) = 1 / 2 + Complex.I * -(t : ℂ) := by
        apply Complex.ext <;> simp
      rw [harg]
      exact heven (t : ℂ)
    exact Complex.conj_eq_iff_im.mp hc
  -- 第三部分：RH ⇔ Ξ 的零点全为实数。关键是 Re(½ + iz) = ½ − Im z（re_half_add_I_mul），
  -- 所以"零点的实部为 ½"与"z 是实数"是同一件事；再用临界带内 ξ 与 ζ 的零点相同（xi_eq_zero_iff）。
  · rw [L28_RH_statement]
    constructor
    -- （⇒）设 RH 成立且 Ξ(z) = 0。令 s = ½ + iz，则 ξ(s) = 0；ξ 的零点都在临界带内（xi_zero_mem_strip），
    -- 那里 ζ(s) = 0，由 RH 得 Re s = ½，即 Im z = 0。
    · intro h z hz
      have hx : BookExamples.Xi.xi (1 / 2 + Complex.I * z) = 0 := hz
      obtain ⟨h0, h1⟩ := xi_zero_mem_strip hx
      have hζ := (BookExamples.Xi.xi_eq_zero_iff _ h0 h1).mp hx
      have hre := h _ hζ h0 h1
      rw [re_half_add_I_mul] at hre
      linarith
    -- （⇐）设 Ξ 的零点都是实数，ζ(s) = 0 且 s 在临界带内。取 z = −i(s − ½)，则 ½ + iz = s，
    -- 于是 Ξ(z) = ξ(s) = 0，z 是实数，所以 Re s = ½。
    · intro h s hz h0 h1
      have hx := (BookExamples.Xi.xi_eq_zero_iff s h0 h1).mpr hz
      have hs : 1 / 2 + Complex.I * (-Complex.I * (s - 1 / 2)) = s := by
        linear_combination (-(s - 1 / 2)) * Complex.I_sq
      have him := h (-Complex.I * (s - 1 / 2)) (by
        show BookExamples.Xi.xi (1 / 2 + Complex.I * (-Complex.I * (s - 1 / 2))) = 0
        rw [hs]
        exact hx)
      have hre := re_half_add_I_mul (-Complex.I * (s - 1 / 2))
      rw [hs, him] at hre
      linarith
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L30_Xi
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L30_Xi
