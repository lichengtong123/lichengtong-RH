import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# 第 2 章　Chebyshev 函数：补充证明（A′ 类）

mathlib 的 `Chebyshev.theta x` 即 θ(x) = ∑_{p ≤ x} log p，
`Chebyshev.psi x` 即 ψ(x) = ∑_{n ≤ x} Λ(n)。
-/

open Real Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt

namespace BookTheorems.Ch02

/-- 定理 2.7.3（Chebyshev 型上下界）上界：对一切 x > 0，θ(x) < (log 4) x。

mathlib 只给出不严格的 θ(x) ≤ (log 4) x。严格不等式由下面的推导补出：
x < 2 时 θ(x) = 0；x ≥ 2 时 θ(x) = log(⌊x⌋#)，而 ⌊x⌋# ≤ 4^⌊x⌋ 且两者不等
（⌊x⌋# 无平方因子，不被 4 整除；4^⌊x⌋ 被 4 整除）。 -/
theorem thm_2_7_3_upper {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < log 4 * x := by
  rcases lt_or_ge x 2 with h2 | h2
  · rw [Chebyshev.theta_eq_zero_of_lt_two h2]
    have : 0 < log 4 := log_pos (by norm_num)
    positivity
  rw [Chebyshev.theta_eq_log_primorial]
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  -- ⌊x⌋# < 4^⌊x⌋
  have hlt : primorial ⌊x⌋₊ < 4 ^ ⌊x⌋₊ := by
    refine lt_of_le_of_ne (primorial_le_four_pow _) fun heq => ?_
    have h4 : 2 * 2 ∣ primorial ⌊x⌋₊ := by
      rw [heq, show (2 : ℕ) * 2 = 4 by norm_num]
      exact dvd_pow_self 4 (by omega)
    have := Nat.isUnit_iff.mp (squarefree_primorial _ 2 h4)
    omega
  calc log ((primorial ⌊x⌋₊ : ℕ) : ℝ) < log ((4 ^ ⌊x⌋₊ : ℕ) : ℝ) := by
        apply log_lt_log (by exact_mod_cast primorial_pos _)
        exact_mod_cast hlt
    _ = ⌊x⌋₊ * log 4 := by push_cast; rw [log_pow]
    _ ≤ log 4 * x := by
        rw [mul_comm]
        have : 0 < log 4 := log_pos (by norm_num)
        gcongr
        exact Nat.floor_le hx.le

/-- 定理 2.7.3（Chebyshev 型上下界）下界：对任意 ε > 0，当 x 充分大时 θ(x) > (log 2 − ε) x。

mathlib 给出显式下界 θ(x) ≥ (x − 1) log 2 − log(x + 2) − 2√x log x（x ≥ 1）。
这里证明后三项之和是 o(x)，从而得到书中的形式。 -/
theorem thm_2_7_3_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, (log 2 - ε) * x < Chebyshev.theta x := by
  -- log 2 = o(x)
  have h0 : (fun _ : ℝ => log 2) =o[atTop] id := isLittleO_const_id_atTop (log 2)
  -- log(x + 2) = o(x)
  have h1 : (fun x : ℝ => log (x + 2)) =o[atTop] id := by
    have := isLittleO_log_id_atTop.comp_tendsto (tendsto_atTop_add_const_right _ 2 tendsto_id)
    refine this.trans_isBigO (IsBigO.of_bound 2 ?_)
    filter_upwards [eventually_ge_atTop 2] with x hx
    simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  -- 2√x log x = o(x)：log x = o(x^{1/2})，再乘以 2√x
  have h2 : (fun x : ℝ => 2 * √x * log x) =o[atTop] id := by
    have hl : log =o[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) := isLittleO_log_rpow_atTop (by norm_num)
    have hs : (fun x : ℝ => 2 * √x) =O[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) := by
      refine IsBigO.of_bound 2 ?_
      filter_upwards with x
      rw [Real.sqrt_eq_rpow, norm_mul]
      simp
    refine (hs.mul_isLittleO hl).congr' (Eventually.of_forall fun x => rfl) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_add hx]
    norm_num
  have h := (h0.add h1).add h2
  filter_upwards [h.def (half_pos hε), eventually_ge_atTop 1] with x hx hx1
  have hθ := Chebyshev.theta_ge' hx1
  have hx0 : 0 < x := by linarith
  simp only [Real.norm_eq_abs, id_eq] at hx
  rw [abs_of_pos hx0] at hx
  have habs := le_abs_self (log 2 + log (x + 2) + 2 * √x * log x)
  have hεx : 0 < ε * x := mul_pos hε hx0
  linarith

/-- 定理（ψ 与 θ）：对 x ≥ 1，ψ(x) = ∑_{k=1}^{ν(x)} θ(x^{1/k})，其中 ν(x) = ⌊log₂ x⌋。

mathlib 的结论对 x ≥ 0 成立，ν(x) 写作 ⌊log x / log 2⌋；`Real.logb 2 x` 按定义就是 log x / log 2。 -/
theorem thm_2_psi_eq_sum_theta {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x
      = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, Chebyshev.theta (x ^ ((1 : ℝ) / k)) := by
  rw [Real.logb]
  exact Chebyshev.psi_eq_sum_theta (by linarith)

/-- 推论 2.8.3（ψ(x) = O(x)）之一：ψ(x) = θ(x) + O(√x)。 -/
theorem cor_2_8_3_psi_sub_theta : (Chebyshev.psi - Chebyshev.theta) =O[atTop] Real.sqrt :=
  Chebyshev.isBigO_psi_sub_theta_sqrt

/-- 推论 2.8.3 之二：ψ(x) < (log 4) x + O(√x)，即存在常数 C，对一切 x > 0 有
ψ(x) < (log 4) x + C√x。由定理 2.7.3 的严格上界与 ψ − θ ≤ C√x 得到。 -/
theorem cor_2_8_3_upper : ∃ C, ∀ x : ℝ, 0 < x → Chebyshev.psi x < log 4 * x + C * √x := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  exact ⟨C, fun x hx => by linarith [hC x, thm_2_7_3_upper hx]⟩

/-- 推论 2.8.3 之三：ψ(x) = O(x)。 -/
theorem cor_2_8_3_bigO : Chebyshev.psi =O[atTop] id := by
  refine IsBigO.of_bound (log 4 + 4) ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg (Chebyshev.psi_nonneg x),
    abs_of_nonneg hx]
  exact Chebyshev.psi_le_const_mul_self hx

/-- 推论 2.8.3 之四：对任意 ε > 0，当 x 充分大时 ψ(x) > (log 2 − ε) x。
由 ψ ≥ θ 与定理 2.7.3 的下界得到。 -/
theorem cor_2_8_3_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, (log 2 - ε) * x < Chebyshev.psi x := by
  filter_upwards [thm_2_7_3_lower hε] with x hx
  exact hx.trans_le (Chebyshev.theta_le_psi x)

/-! ## 素数定理的三个初等等价形式

π(x) 取 `Nat.primeCounting ⌊x⌋₊`；`u ~[atTop] v` 即 x → ∞ 时 u ~ v。
这里证明三个渐近命题互相等价，不涉及素数定理本身是否成立。 -/

/-- √x = o(x)。 -/
lemma sqrt_isLittleO_id : Real.sqrt =o[atTop] (id : ℝ → ℝ) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop ((1 / c) ^ 2)] with x hx
  have hx0 : 0 ≤ x := le_trans (sq_nonneg _) hx
  have h1 : 1 / c ≤ √x := by
    have := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq (by positivity)] at this
  have h2 : 1 ≤ √x * c := (div_le_iff₀ hc).mp h1
  have hxx : √x * √x = x := Real.mul_self_sqrt hx0
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg x), id_eq, Real.norm_of_nonneg hx0]
  nlinarith [Real.sqrt_nonneg x]

/-- 定理（素数定理的三个初等等价形式）之一：θ(x) ~ x ⟺ ψ(x) ~ x。

由 ψ(x) − θ(x) = O(√x) = o(x) 得到（推论 2.8.3 之一）。 -/
theorem thm_2_theta_iff_psi : Chebyshev.theta ~[atTop] id ↔ Chebyshev.psi ~[atTop] id := by
  have hD : (Chebyshev.psi - Chebyshev.theta) =o[atTop] id :=
    Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO sqrt_isLittleO_id
  constructor
  · intro h
    simpa using h.add_isLittleO hD
  · intro h
    -- θ = ψ + (−(ψ − θ))
    refine (h.add_isLittleO hD.neg_left).congr_left (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

/-- 定理（素数定理的三个初等等价形式）之二：π(x) ~ x / log x ⟺ θ(x) ~ x。

mathlib 由 Abel 分部求和给出 π(x) = θ(x)/log x + ∫₂ˣ θ(t)/(t log² t) dt，
并证明右端的积分是 o(x/log x)。于是 π(x) 与 θ(x)/log x 只差 o(x/log x)，
两边同乘 log x 即得等价性。 -/
theorem thm_2_pi_iff_theta :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x => x / log x) ↔
      Chebyshev.theta ~[atTop] id := by
  -- E(x) = π(x) − θ(x)/log x = o(x/log x)
  have hE : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / log x)
      =o[atTop] fun x => x / log x := by
    refine Chebyshev.integral_theta_div_log_sq_isLittleO.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with x hx
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
    ring
  have hlog : (fun x : ℝ => log x) ~[atTop] fun x => log x := IsEquivalent.refl
  constructor
  · intro h
    -- θ(x)/log x = π(x) − E(x) ~ x/log x
    have h1 : (fun x => Chebyshev.theta x / log x) ~[atTop] fun x => x / log x := by
      refine (h.add_isLittleO hE.neg_left).congr_left (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply]
      ring
    -- 两边乘以 log x
    refine ((h1.mul hlog).congr_left ?_).congr_right ?_
    · filter_upwards [eventually_gt_atTop 1] with x hx
      have : log x ≠ 0 := (log_pos hx).ne'
      simp only [Pi.mul_apply]
      field_simp
    · filter_upwards [eventually_gt_atTop 1] with x hx
      have : log x ≠ 0 := (log_pos hx).ne'
      simp only [Pi.mul_apply, id_eq]
      field_simp
  · intro h
    -- θ(x)/log x ~ x/log x，再加上 E(x) = o(x/log x)
    have h1 : (fun x => Chebyshev.theta x / log x) ~[atTop] fun x => x / log x :=
      ((h.div hlog).congr_left (Eventually.of_forall fun _ => rfl)).congr_right
        (Eventually.of_forall fun _ => rfl)
    refine (hE.add_isEquivalent h1).congr_left (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring

/-! ## ψ 与 J 的 Stieltjes 积分关系

附录 B 的工作定义：对右连续阶梯函数 A，∫_{(a,b]} f dA = ∑_{a < xᵢ ≤ b} f(xᵢ) aᵢ，
即“f 在跳跃点的值 × 跳跃量”之和。本节的 A 只在正整数处跳跃，A(x) = ∑_{n ≤ x} a(n)，
此时 ∫_{(0,x]} f dA = ∑_{n ≤ x} f(n) a(n)（附录 B 式 (app-stieltjes-sum)）。
ψ 与 J 在 (0, 2) 内没有跳跃，所以 ∫_{(0,x]} 与书中的 ∫_{2⁻}^{x} 相同。 -/

/-- 附录 B 的阶梯 Stieltjes 积分 ∫_{(0,x]} f dA，其中 A(x) = ∑_{n ≤ x} a(n)。 -/
noncomputable def stieltjesStep (f : ℝ → ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n * a n

/-- Riemann 素数幂计数函数 J(x) = ∑_{p^k ≤ x} 1/k，按系数写法 J(x) = ∑_{n ≤ x} Λ(n)/log n
（书中第 2 章的“系数写法”）。下面的引理验证它在 p^k 处的跳跃正是书中定义的 1/k。 -/
noncomputable def J (x : ℝ) : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / log n

/-- J 在素数幂 p^k（k ≥ 1）处的跳跃为 1/k，与书中定义 (J_def) 一致。 -/
lemma J_jump {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Λ (p ^ k) / log ((p ^ k : ℕ) : ℝ) = 1 / k := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp,
    Nat.cast_pow, Real.log_pow]
  have : log (p : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
  field_simp

/-- 定理（ψ 与 J）之一：ψ(x) = ∫_{2⁻}^{x} log t dJ(t)。

书中对 x ≥ 2 陈述；这里对一切 x 成立。 -/
theorem thm_2_psi_eq_stieltjes_J (x : ℝ) :
    Chebyshev.psi x = stieltjesStep (fun t => log t) (fun n => Λ n / log n) x := by
  unfold stieltjesStep Chebyshev.psi
  refine Finset.sum_congr rfl fun n _ => ?_
  -- log n · Λ(n)/log n = Λ(n)：n ≥ 2 时 log n ≠ 0；n = 0, 1 时两边都是 0。
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [ArithmeticFunction.vonMangoldt_apply_one]
  · have : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hn)).ne'
    field_simp

/-- 定理（ψ 与 J）之二：J(x) = ∫_{2⁻}^{x} (1/log t) dψ(t)。

ψ(x) = ∑_{n ≤ x} Λ(n)，在 n 处的跳跃为 Λ(n)。 -/
theorem thm_2_J_eq_stieltjes_psi (x : ℝ) :
    J x = stieltjesStep (fun t => 1 / log t) (fun n => Λ n) x := by
  unfold stieltjesStep J
  refine Finset.sum_congr rfl fun n _ => ?_
  show Λ n / log n = 1 / log n * Λ n
  rw [one_div, inv_mul_eq_div]

end BookTheorems.Ch02
