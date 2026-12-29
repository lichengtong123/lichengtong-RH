import Mathlib

-- 程序号对应的 Lean 声明 BookTheorems.Genealogy.L02_pi_eq_sum_mobius_J 及其依赖，取自 lichengtong-RH 仓库

noncomputable section

namespace BookTheorems.Genealogy
/-- 素数计数函数 π(x) = #{p ≤ x : p 为素数}（实变量）。 -/
noncomputable abbrev primePi (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)
end BookTheorems.Genealogy

namespace BookTheorems.Genealogy
/-- Möbius 函数 μ(n)。 -/
abbrev mu : ArithmeticFunction ℤ := ArithmeticFunction.moebius
end BookTheorems.Genealogy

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

namespace BookTheorems.AppA
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
/-- ν(x) = ⌊log₂ x⌋。 -/
noncomputable def nu (x : ℝ) : ℕ := ⌊Real.logb 2 x⌋₊
end BookTheorems.AppA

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

namespace BookTheorems.AppA
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
lemma one_le_rpow_one_div {y : ℝ} (hy : 1 ≤ y) (k : ℕ) : 1 ≤ y ^ (1 / (k : ℝ)) :=
  Real.one_le_rpow hy (by positivity)
end BookTheorems.AppA

namespace BookTheorems.AppA
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
/-- k > ν(y) 时 y^{1/k} < 2。 -/
lemma rpow_one_div_lt_two {y : ℝ} (hy : 1 ≤ y) {k : ℕ} (hk : nu y < k) : y ^ (1 / (k : ℝ)) < 2 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have h1 : Real.logb 2 y < k := Nat.lt_of_floor_lt hk
  have hy0 : 0 < y := by linarith
  rw [Real.logb, div_lt_iff₀ (Real.log_pos one_lt_two)] at h1
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hy0 _) two_pos, Real.log_rpow hy0, one_div,
    inv_mul_lt_iff₀ hk0]
  exact h1
end BookTheorems.AppA

namespace BookTheorems.AppA
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
/-- 求和上限可以放大到任意 N ≥ ν(y)：多出的项 F(y^{1/k}) 中 1 ≤ y^{1/k} < 2，都为 0。 -/
lemma sum_extend {F : ℝ → ℂ} (hF0 : ∀ y, 1 ≤ y → y < 2 → F y = 0) {y : ℝ} (hy : 1 ≤ y)
    {N : ℕ} (hN : nu y ≤ N) (c : ℕ → ℂ) :
    ∑ k ∈ Icc 1 N, c k * F (y ^ (1 / (k : ℝ))) = ∑ k ∈ Icc 1 (nu y), c k * F (y ^ (1 / (k : ℝ))) := by
  symm
  refine sum_subset (Icc_subset_Icc_right hN) fun k hk hk' => ?_
  have : nu y < k := by
    rw [mem_Icc] at hk hk'
    omega
  rw [hF0 _ (one_le_rpow_one_div hy k) (rpow_one_div_lt_two hy this), mul_zero]
end BookTheorems.AppA

namespace BookTheorems.AppA
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
/-- n ≥ 1 时 ν(x^{1/n}) ≤ ν(x)。 -/
lemma nu_rpow_le {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) : nu (x ^ (1 / (n : ℝ))) ≤ nu x := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply Nat.floor_le_floor
  apply Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos (by linarith) _)
  calc x ^ (1 / (n : ℝ)) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by rw [div_le_one hn0]; exact_mod_cast hn)
    _ = x := Real.rpow_one x
end BookTheorems.AppA

namespace BookTheorems.AppA
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
/-- 引理 A.1.1：∑_{d∣n} μ(d) = 1（n = 1），= 0（n > 1）。

书中对 n ≥ 1 陈述；n = 0 时左边是空和，右边也是 0，所以这里对一切 n 陈述。 -/
theorem lem_A_1_1 (n : ℕ) : ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  -- mathlib：卷积 μ * ζ = 1（ζ 是恒等于 1 的算术函数，1 是卷积的单位元）。
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
end BookTheorems.AppA

namespace BookTheorems.AppA
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
/-- 定理 A.3.1（Möbius 反演，幂次族）的一般形式：设 F(y) = 0（1 ≤ y < 2），
w 完全积性且 w(1) = 1。若对一切 y ≥ 1，G(y) = ∑_{k=1}^{ν(y)} w(k) F(y^{1/k})，
则对一切 x ≥ 1，F(x) = ∑_{n=1}^{ν(x)} μ(n) w(n) G(x^{1/n})。

书中还假设 G(y) = 0（1 ≤ y < 2）；它由 G 的表达式自动成立，证明用不到，所以略去。 -/
theorem thm_A_3_1 {F G : ℝ → ℂ} (w : ℕ → ℂ) (hw : ∀ m n, w (m * n) = w m * w n)
    (hw1 : w 1 = 1) (hF0 : ∀ y, 1 ≤ y → y < 2 → F y = 0)
    (hG : ∀ y, 1 ≤ y → G y = ∑ k ∈ Icc 1 (nu y), w k * F (y ^ (1 / (k : ℝ))))
    {x : ℝ} (hx : 1 ≤ x) :
    F x = ∑ n ∈ Icc 1 (nu x), (μ n : ℂ) * w n * G (x ^ (1 / (n : ℝ))) := by
  set M := nu x with hM
  -- 第一步：把 G(x^{1/n}) 展开，求和上限统一取 M = ν(x)
  have step1 : ∀ n ∈ Icc 1 M, G (x ^ (1 / (n : ℝ)))
      = ∑ k ∈ Icc 1 M, w k * F (x ^ (1 / ((n * k : ℕ) : ℝ))) := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hy : 1 ≤ x ^ (1 / (n : ℝ)) := one_le_rpow_one_div hx n
    rw [hG _ hy, ← sum_extend hF0 hy (nu_rpow_le hx hn1) w]
    refine sum_congr rfl fun k _ => ?_
    rw [← Real.rpow_mul (by linarith),
      show (1 / (n : ℝ)) * (1 / (k : ℝ)) = 1 / ((n * k : ℕ) : ℝ) by push_cast; ring]
  -- 第二步：写成 (n, k) 上的二重和
  have step2 : ∑ n ∈ Icc 1 M, (μ n : ℂ) * w n * G (x ^ (1 / (n : ℝ)))
      = ∑ p ∈ Icc 1 M ×ˢ Icc 1 M,
          (μ p.1 : ℂ) * w (p.1 * p.2) * F (x ^ (1 / ((p.1 * p.2 : ℕ) : ℝ))) := by
    rw [sum_product]
    refine sum_congr rfl fun n hn => ?_
    rw [step1 n hn, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hw]
    ring
  -- 第三步：nk > M 的项为 0，只保留 nk ≤ M 的项
  have step3 : ∑ p ∈ Icc 1 M ×ˢ Icc 1 M,
        (μ p.1 : ℂ) * w (p.1 * p.2) * F (x ^ (1 / ((p.1 * p.2 : ℕ) : ℝ)))
      = ∑ p ∈ (Icc 1 M ×ˢ Icc 1 M).filter (fun p => p.1 * p.2 ≤ M),
          (μ p.1 : ℂ) * w (p.1 * p.2) * F (x ^ (1 / ((p.1 * p.2 : ℕ) : ℝ))) := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with hle
    · rfl
    · have hlt : nu x < p.1 * p.2 := by omega
      rw [hF0 _ (one_le_rpow_one_div hx _) (rpow_one_div_lt_two hx hlt), mul_zero]
  -- 第四步：按 m = nk 分组；每组恰是 m 的因子对
  have step4 : ∀ j ∈ Icc 1 M,
      ∑ p ∈ ((Icc 1 M ×ˢ Icc 1 M).filter (fun p => p.1 * p.2 ≤ M)).filter
          (fun p => p.1 * p.2 = j),
        (μ p.1 : ℂ) * w (p.1 * p.2) * F (x ^ (1 / ((p.1 * p.2 : ℕ) : ℝ)))
      = (if j = 1 then 1 else 0) * (w j * F (x ^ (1 / (j : ℝ)))) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hjM : j ≤ M := (mem_Icc.mp hj).2
    have hfib : ((Icc 1 M ×ˢ Icc 1 M).filter (fun p => p.1 * p.2 ≤ M)).filter
        (fun p => p.1 * p.2 = j) = Nat.divisorsAntidiagonal j := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
      constructor
      · rintro ⟨_, hab⟩
        exact ⟨hab, by omega⟩
      · rintro ⟨hab, _⟩
        have ha : a ∣ j := ⟨b, hab.symm⟩
        have hb : b ∣ j := ⟨a, by rw [← hab, mul_comm]⟩
        have ha' := Nat.le_of_dvd (by omega) ha
        have hb' := Nat.le_of_dvd (by omega) hb
        have ha0 := Nat.pos_of_dvd_of_pos ha (by omega)
        have hb0 := Nat.pos_of_dvd_of_pos hb (by omega)
        exact ⟨⟨⟨⟨ha0, by omega⟩, hb0, by omega⟩, by rw [hab]; exact hjM⟩, hab⟩
    rw [hfib]
    have hterm : ∀ p ∈ Nat.divisorsAntidiagonal j,
        (μ p.1 : ℂ) * w (p.1 * p.2) * F (x ^ (1 / ((p.1 * p.2 : ℕ) : ℝ)))
          = (μ p.1 : ℂ) * (w j * F (x ^ (1 / (j : ℝ)))) := by
      intro p hp
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
      ring
    rw [sum_congr rfl hterm, ← sum_mul,
      Nat.sum_divisorsAntidiagonal (fun a _ => (μ a : ℂ))]
    have h := congrArg (Int.cast : ℤ → ℂ) (lem_A_1_1 j)
    push_cast at h
    rw [h]
  -- 第五步：只剩 m = 1 一项，即 F(x)
  rw [step2, step3, ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
    (t := Icc 1 M) (fun p hp => ?_), sum_congr rfl step4]
  · rw [sum_eq_single 1 (fun b _ hb => by simp [hb]) (fun h1 => ?_)]
    · simp [hw1]
    · have hM0 : nu x < 1 := by rw [mem_Icc] at h1; omega
      rw [hF0 _ (one_le_rpow_one_div hx 1) (rpow_one_div_lt_two hx hM0), mul_zero, mul_zero]
  · rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hp
    exact mem_Icc.mpr ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
end BookTheorems.AppA

namespace BookTheorems.AppA
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
/-- 定理 A.3.1（加权形式）：若 G(x) = ∑_{k=1}^{ν(x)} (1/k) F(x^{1/k})，
则 F(x) = ∑_{n=1}^{ν(x)} (μ(n)/n) G(x^{1/n})。 -/
theorem thm_A_3_1_weighted {F G : ℝ → ℂ} (hF0 : ∀ y, 1 ≤ y → y < 2 → F y = 0)
    (hG : ∀ y, 1 ≤ y → G y = ∑ k ∈ Icc 1 (nu y), 1 / (k : ℂ) * F (y ^ (1 / (k : ℝ))))
    {x : ℝ} (hx : 1 ≤ x) :
    F x = ∑ n ∈ Icc 1 (nu x), (μ n : ℂ) / n * G (x ^ (1 / (n : ℝ))) := by
  rw [thm_A_3_1 (fun k => 1 / (k : ℂ))
    (fun m n => by push_cast; rw [one_div_mul_one_div]) (by simp) hF0 hG hx]
  refine sum_congr rfl fun n _ => ?_
  ring
end BookTheorems.AppA

namespace BookTheorems.Genealogy
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
/-- L2　由 J 回到 π：π(x) = Σ_{n ≥ 1} (μ(n)/n) J(x^{1/n})（x ≥ 1，有限和）。

由 L3 与 Möbius 反演（幂次族，加权形式，定理 A.3.1）得到。 -/
theorem L02_pi_eq_sum_mobius_J {x : ℝ} (hx : 1 ≤ x) :
    primePi x = ∑ n ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, (mu n : ℝ) / n * J (x ^ ((1 : ℝ) / n)) := by
  -- 【导读】思路与附录 A 相同：L3 给出 J(x) = Σ (1/k) π(x^{1/k})，再用 Möbius 反演把它"倒过来"。
  -- 第一步：y < 2 时 π(y) = 0。这是反演定理的起点条件，保证各个和式都只有有限项。
  have hF0 : ∀ y : ℝ, 1 ≤ y → y < 2 → ((primePi y : ℝ) : ℂ) = 0 := by
    intro y h1 h2
    have hfl : ⌊y⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast h1, by push_cast; linarith⟩
    simp [primePi, hfl]
  -- 第二步：把 L3 写成反演定理要求的形式（取复数值，求和上界 ν(y) = ⌊log₂ y⌋）。
  have hG : ∀ y : ℝ, 1 ≤ y → ((J y : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 (BookTheorems.AppA.nu y),
      1 / (k : ℂ) * ((primePi (y ^ (1 / (k : ℝ))) : ℝ) : ℂ) := by
    intro y hy
    rw [show BookTheorems.AppA.nu y = ⌊Real.logb 2 y⌋₊ from rfl, L03_J_eq_sum_pi (by linarith),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  -- 第三步：代入定理 A.3.1（加权形式）：由 G(y) = Σ (1/k) F(y^{1/k}) 得 F(y) = Σ (μ(n)/n) G(y^{1/n})。
  -- 最后 exact_mod_cast 把复数等式转回实数等式。
  have h := BookTheorems.AppA.thm_A_3_1_weighted (F := fun y => ((primePi y : ℝ) : ℂ))
    (G := fun y => ((J y : ℝ) : ℂ)) hF0 hG hx
  exact_mod_cast h
end BookTheorems.Genealogy

end

-- 检查结果：只依赖 propext、Classical.choice、Quot.sound 三条标准公理时，提示"形式化检查完成"；
-- 否则（例如证明中有 sorry，或引入了新公理）给出警告。提示由检查得出，不是写死的文字。
open Lean Elab Command in
run_cmd do
  let n := `BookTheorems.Genealogy.L02_pi_eq_sum_mobius_J
  let axs ← Lean.collectAxioms n
  if axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    logInfo m!"✓ 形式化检查完成：{n} 编译通过，只依赖标准公理 {axs}，没有 sorry，也没有新增公理"
  else
    logWarning m!"✗ {n} 依赖标准公理以外的内容：{axs}"

-- 依赖的公理列表
#print axioms BookTheorems.Genealogy.L02_pi_eq_sum_mobius_J
