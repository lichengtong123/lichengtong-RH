import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L03_J_eq_sum_pi 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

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

namespace BookTheorems.Genealogy
/-- 素数计数函数 π(x) = #{p ≤ x : p 为素数}（实变量）。 -/
noncomputable abbrev primePi (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- J(x) 只在素数幂处有贡献。 -/
lemma J_eq_sum_primePow (x : ℝ) :
    J x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with IsPrimePow n, Λ n / Real.log n := by
  show BookTheorems.Ch02.J x = _
  rw [BookTheorems.Ch02.J, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs with h
  · rfl
  · simp [ArithmeticFunction.vonMangoldt_apply, h]
end BookTheorems.Genealogy

namespace BookTheorems.Ch09
open Complex
open Set MeasureTheory Filter
open scoped Real
open HurwitzZeta
/-- ω(x) = ∑_{n≥1} e^{−πn²x}。 -/
noncomputable def omega (x : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) ^ 2 * x)
end BookTheorems.Ch09

namespace BookTheorems.Ch02
open Real Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt
/-- J 在素数幂 p^k（k ≥ 1）处的跳跃为 1/k，与书中定义 (J_def) 一致。 -/
lemma J_jump {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Λ (p ^ k) / log ((p ^ k : ℕ) : ℝ) = 1 / k := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp,
    Nat.cast_pow, Real.log_pow]
  have : log (p : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
  field_simp
end BookTheorems.Ch02

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- 区间 (0, N] 中的素数个数就是 π(N)。 -/
lemma card_primes_Ioc (N : ℕ) : ((Finset.Ioc 0 N).filter Nat.Prime).card = Nat.primeCounting N := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.primesLE, Nat.primesBelow, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L3　由 π 表出 J：J(x) = Σ_{k ≥ 1} (1/k) π(x^{1/k})。

p^k ≤ x 当且仅当 p ≤ x^{1/k}；把素数幂按指数 k 分组，每组贡献 (1/k) π(x^{1/k})。
k > log₂ x 时 π(x^{1/k}) = 0，所以和式只到 ⌊log₂ x⌋。 -/
theorem L03_J_eq_sum_pi {x : ℝ} (hx : 0 ≤ x) :
    J x = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, 1 / (k : ℝ) * primePi (x ^ ((1 : ℝ) / k)) := by
  rw [J_eq_sum_primePow, Chebyshev.sum_PrimePow_eq_sum_sum _ hx, Real.logb]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  rw [Finset.sum_congr rfl fun p hp => BookTheorems.Ch02.J_jump (Finset.mem_filter.mp hp).2 hk0,
    Finset.sum_const, nsmul_eq_mul, card_primes_Ioc]
  exact mul_comm _ _
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L03_J_eq_sum_pi
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L03_J_eq_sum_pi
