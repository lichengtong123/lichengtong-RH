import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L19_mellin_J 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Ch05
open Complex Filter Topology
open scoped ComplexConjugate
open scoped ArithmeticFunction.vonMangoldt in
/-- G 的系数 Λ(n)/log n。 -/
noncomputable def lambdaDivLog (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n / Real.log n
end BookTheorems.Ch05

namespace BookTheorems.Ch02
open Real Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt
/-- Riemann 素数幂计数函数 J(x) = ∑_{p^k ≤ x} 1/k，按系数写法 J(x) = ∑_{n ≤ x} Λ(n)/log n
（书中第 2 章的“系数写法”）。下面的引理验证它在 p^k 处的跳跃正是书中定义的 1/k。 -/
noncomputable def J (x : ℝ) : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / log n
end BookTheorems.Ch02

namespace BookTheorems.Genealogy
/-- 黎曼素数幂计数函数 J(x) = Σ_{p^k ≤ x} 1/k。 -/
noncomputable abbrev J (x : ℝ) : ℝ := BookTheorems.Ch02.J x
end BookTheorems.Genealogy

namespace BookTheorems.Ch05
open Complex Filter Topology
open scoped ComplexConjugate
/-- 定理 5.8.3 之一：Re s > 1 时 exp G(s) = ζ(s)，即 G 是 ζ 的一个对数。 -/
theorem thm_5_8_3_exp {s : ℂ} (hs : 1 < s.re) : exp (LSeries lambdaDivLog s) = riemannZeta s :=
  riemannZeta_eq_exp_LSeries hs
end BookTheorems.Ch05

namespace BookTheorems.Ch05
open Complex Filter Topology
open scoped ComplexConjugate
open scoped ArithmeticFunction.vonMangoldt in
lemma norm_lambdaDivLog_le_one (n : ℕ) : ‖lambdaDivLog n‖ ≤ 1 := by
  have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [lambdaDivLog, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg h0]
  exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log h0
end BookTheorems.Ch05

namespace BookTheorems.Ch05
open Complex Filter Topology
open scoped ComplexConjugate
lemma abscissa_lambdaDivLog_le : LSeries.abscissaOfAbsConv lambdaDivLog ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => norm_lambdaDivLog_le_one n⟩
end BookTheorems.Ch05

namespace BookTheorems.Ch09
open Complex
open Set MeasureTheory Filter
open scoped Real
open HurwitzZeta
/-- ω(x) = ∑_{n≥1} e^{−πn²x}。 -/
noncomputable def omega (x : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) ^ 2 * x)
end BookTheorems.Ch09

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
/-- L19　Mellin 变换：由 J 到 ζ：log ζ(s) = s ∫_1^∞ J(x) x^{−s−1} dx（Re s > 1）。

这里 log ζ(s) 取 Σ Λ(n)/(n^s log n)（定理 5.8.3：它的指数是 ζ(s)，在实轴上取实值）；
由定理 4.3.6 取系数 Λ(n)/log n 得到。 -/
theorem L19_mellin_J {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries BookTheorems.Ch05.lambdaDivLog s) = riemannZeta s ∧
      LSeries BookTheorems.Ch05.lambdaDivLog s
        = s * ∫ t in Set.Ioi (1 : ℝ), ((J t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  refine ⟨BookTheorems.Ch05.thm_5_8_3_exp hs, ?_⟩
  have habs := BookTheorems.Ch05.abscissa_lambdaDivLog_le.trans_lt
    (show (1 : EReal) < s.re by exact_mod_cast hs)
  have hI : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, BookTheorems.Ch05.lambdaDivLog k)
      = ((J t : ℝ) : ℂ) := fun t => by
    rw [show J t = ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, Λ n / Real.log n from rfl, Complex.ofReal_sum]
    have hset : Finset.Icc 1 ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hset]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [BookTheorems.Ch05.lambdaDivLog]
  rw [BookTheorems.Ch04.thm_4_3_6 _ (by linarith) habs]
  simp_rw [hI]
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L19_mellin_J
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L19_mellin_J
