import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L01_RH_of_mertens_bound 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open Filter Topology Set Asymptotics
/-- Mertens 函数 M(x) = Σ_{n ≤ x} μ(n)。 -/
noncomputable def mertens (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)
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
theorem mertens_measurable : Measurable mertens :=
  (measurable_from_nat (f := fun n : ℕ =>
    ∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℝ))).comp Nat.measurable_floor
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
/-- L1（Mertens 一条的充分性）：若对每个 δ > 0 都有 |M(x)| ≤ C x^{1/2+δ}（x ≥ 1），则 RH 成立。
证明：1/ζ(s) = s ∫_1^∞ M(x) x^{−s−1} dx 的右边在 Re s > ½ + δ 上解析，由恒等定理
ζ(s) · s∫… = 1 在 {Re s > ½ + δ} \ {1} 上成立，故 ζ 在那里没有零点。 -/
theorem L01_RH_of_mertens_bound
    (hM : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |mertens x| ≤ C * x ^ (1 / 2 + δ)) :
    RiemannHypothesis := by
  refine RH_of_no_zeros_right fun ρ hρ h1 h2 => ?_
  set β := (1 / 2 + ρ.re) / 2 with hβdef
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β < 1 := by linarith
  have hβρ : β < ρ.re := by linarith
  obtain ⟨C, hC⟩ := hM (β - 1 / 2) (by linarith)
  have hb : ∀ t : ℝ, 1 ≤ t → |mertens t| ≤ C * t ^ β := fun t ht => by
    have h := hC t ht
    rwa [show 1 / 2 + (β - 1 / 2) = β by ring] at h
  have hid : ∀ s : ℂ, 1 < s.re → riemannZeta s * (s * mellin (tailFn mertens) (-s)) = 1 := by
    intro s hs
    have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
        < s.re := by
      rw [ArithmeticFunction.abscissaOfAbsConv_moebius]
      exact_mod_cast hs
    have hpart : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius k : ℤ) : ℂ))
        = ((mertens t : ℝ) : ℂ) := fun t => by
      rw [mertens, Complex.ofReal_sum]
      simp
    have hL : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s
        = s * mellin (tailFn mertens) (-s) := by
      rw [BookTheorems.Ch04.thm_4_3_6 _ (by linarith) habs]
      simp_rw [hpart]
      rw [tailFn_mellin_eq]
    rw [← hL, ← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hG : AnalyticOnNhd ℂ (fun s => riemannZeta s * (s * mellin (tailFn mertens) (-s)))
      ({s : ℂ | β < s.re} \ {1}) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) (halfPlane_diff_one_isOpen β)
    exact ((differentiableAt_riemannZeta hs.2).mul (differentiableAt_id.mul
      (tailFn_differentiableAt mertens_measurable hβ0 hb hs.1))).differentiableWithinAt
  have hEq := eqOn_halfPlane_diff_one hβ1 hG analyticOnNhd_const hid
  have hρD : ρ ∈ {s : ℂ | β < s.re} \ {1} :=
    ⟨hβρ, fun h => by rw [h] at h2; simp at h2⟩
  have := hEq hρD
  simp [hρ] at this
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L01_RH_of_mertens_bound
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L01_RH_of_mertens_bound
